import MathDiscovery.GroupMaps.Machine.AbelianTime
import MathDiscovery.GroupMaps.Machine.SparseBuild
import MathDiscovery.GroupMaps.Machine.SparseEval

/-! All six binary answers for words of length at most two or
at most two total occurrences per generator. Parse and compile once,
then evaluate the same instruction list on a fixed family of targets. -/
namespace GroupMaps.Machine.SparseTime
open Code Sparse

abbrev Job := ℕ × Compiler.Plan

/-- The first coordinate counts every declared generator, including unused ones. -/
def prepare (x : Bits) : Meter (Option Job) :=
  match parse x with
  | none => ⟨none,Parser.steps x+1⟩
  | some D =>
    let t := SparseBuild.compile D.2
    ⟨t.val.map (Prod.mk D.1),Parser.steps x+t.steps+2⟩

theorem prepare_eq (x : Bits) :
    (prepare x).val = (parse x).bind (fun D => (Compiler.compile? D.2).map (Prod.mk D.1)) := by
  cases h : parse x <;> simp [prepare,h,SparseBuild.compile_eq]

theorem prepare_fast : Fast (fun x => (prepare x).steps) := by
  refine (SparseBuild.fast.add (Raw.constant 2)).down (fun x => ?_)
  cases h : parse x <;> simp only [prepare,SparseBuild.rawTime,h] <;> omega

/-- The default is used only for bounding the cost along failed branches. -/
def sample (x : Bits) : Job := (prepare x).val.getD (0,⟨[],0⟩)

theorem sample_bound (x : Bits) :
    (sample x).1 + (sample x).2.ops.length ≤ 4*x.length + 1 := by
  unfold sample
  cases h : parse x with
  | none => simp [prepare,h]
  | some D =>
    cases e : (SparseBuild.compile D.2).val with
    | none => simp [prepare,h,e]
    | some q =>
      have hl := ((SparseBuild.emitted D.2).2 q e).1
      have hs := Parser.size_ok h
      have hn : D.1 ≤ size D.2 := by simp [size]; omega
      unfold SparseBuild.room at hl
      simp only [prepare,h,e,Option.map_some,Option.getD_some]
      omega

def bits (t : Compiler.Target) (u : Job) := SparseEval.count t u.1 u.2

def time (t : Compiler.Target) (u : Job) :=
  (bits t u).steps + 8*((bits t u).val.length+1)

theorem run (t : Compiler.Target) :
    Fast (fun x => (bits t (sample x)).steps) ∧
    Fast (fun x => (bits t (sample x)).val.length) := by
  have ht : Fast (fun x => (sample x).1 + (sample x).2.ops.length) :=
    Fast.lift (((Poly.c 4).mul .n).add (.c 1)) sample_bound
  exact ⟨(ht.apply (SparseEval.polynomial t .n)).down
      (fun x => (SparseEval.spec t (sample x).1 (sample x).2).2.2),
    (ht.apply (SparseEval.poly_width t .n)).down
      (fun x => (SparseEval.spec t (sample x).1 (sample x).2).2.1)⟩

theorem timed (t : Compiler.Target) : Fast (fun x => time t (sample x)) :=
  (run t).1.add ((run t).2.apply ((Poly.c 8).mul (Poly.n.add (.c 1))))

variable (d : Compiler.Data) (l : List d.I)

def parts (u : Job) := l.map (fun i => (d.negative i,(bits (d.groupAt i) u).val))
def width (u : Job) := (l.map fun i => (bits (d.groupAt i) u).val.length).sum
def epi (u : Job) := SumBits.sum (parts d l u)

theorem epi_ok (u : Job) :
    Decode.val (epi d l u).val = ((parts d l u).map SumBits.signed).sum.toNat ∧
    (epi d l u).val.length ≤ width d l u + l.length ∧
    (epi d l u).steps ≤ SumBits.cost l.length (width d l u) := by
  have h (y : Bool × Bits) (hy : y ∈ parts d l u) : y.2.length ≤ width d l u := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact List.le_sum_of_mem (List.mem_map_of_mem hi)
  simpa only [epi,parts,List.length_map] using SumBits.sum_spec _ h

def elapsed (u : Job) :=
  time d.target u + (l.map (fun i => time (d.groupAt i) u)).sum +
    (epi d l u).steps + 8*((epi d l u).val.length + l.length + 1)

theorem elapsed_fast : Fast (fun x => elapsed d l (sample x)) := by
  have w : Fast (fun x => width d l (sample x)) :=
    Raw.batch l (fun i x => (bits (d.groupAt i) (sample x)).val.length) (fun _ => (run _).2)
  have h := (w.apply (SumBits.polynomial l.length .n)).down
    (g := fun x => (epi d l (sample x)).steps) (fun x => (epi_ok d l (sample x)).2.2)
  have b := (w.add (Raw.constant l.length)).down
    (g := fun x => (epi d l (sample x)).val.length) (fun x => (epi_ok d l (sample x)).2.1)
  have t := Raw.batch l (fun i x => time (d.groupAt i) (sample x)) (fun _ => timed _)
  exact (((timed d.target).add t).add h).add
    (b.apply ((Poly.c 8).mul ((Poly.n.add (.c l.length)).add (.c 1))))

def evaluate (u : Job) {p : ℕ} (hp : 0 < p) : Meter Raw.Output :=
  let h := (bits d.target u).val
  let e := (epi d l u).val
  ⟨⟨h,e,Raw.larger h,e.any id,Raw.rem hp h,Raw.rem hp e⟩,elapsed d l u⟩

def order (d : Compiler.Data) (l : List d.I) : Prop := l.Nodup ∧ ∀ i, i ∈ l

theorem order_exists : ∃ l, order d l := by
  let _ := d.index
  exact ⟨Finset.univ.toList,Finset.nodup_toList _,by simp⟩

theorem evaluate_eq (u : Job) {p : ℕ} (hp : 0 < p) (ho : order d l) :
    (evaluate d l u hp).val.meaning = d.read u.1 p u.2 := by
  classical
  let _ := d.index
  have all : l.toFinset = Finset.univ := by ext i; simp [ho.2 i]
  have hv (t : Compiler.Target) : Decode.val (bits t u).val = t.value u.1 u.2 :=
    (SparseEval.spec t u.1 u.2).1
  have he : Decode.val (epi d l u).val =
      (∑ i, (if d.negative i then (-1 : ℤ) else 1) *
        ((d.groupAt i).value u.1 u.2 : ℤ)).toNat := by
    rw [(epi_ok d l u).1,← all,List.sum_toFinset _ ho.1]
    simp [parts,SumBits.signed,Function.comp_def,hv]
  simp [evaluate,Raw.Output.meaning,Compiler.Data.read,Raw.larger_ok,
    Raw.any,Raw.rem_ok,he,hv]

/-- Malformed input and failure of both sparsity restrictions both yield none. -/
def compute (x : Bits) {p : ℕ} (hp : 0 < p) : Meter (Option Raw.Output) :=
  let r := prepare x
  match r.val with
  | none => ⟨none,r.steps+1⟩
  | some u =>
    let a := evaluate d l u hp
    ⟨some a.val,r.steps+a.steps+1⟩

theorem fast {p : ℕ} (hp : 0 < p) : Fast (fun x => (compute d l x hp).steps) := by
  refine ((prepare_fast.add (elapsed_fast d l)).add (Raw.constant 1)).down (fun x => ?_)
  cases h : (prepare x).val with
  | none => simp only [compute,h]; omega
  | some u => simp [compute,evaluate,h,sample]

/-- A linear bound on the two returned bit lists, including high padding.
The only dependence on the presentation is through the length of its encoding. -/
def stride (t : Compiler.Target) := (SparseEval.g t).size + SparseEval.slots t

def span (s : ℕ) := 1 + (4*s+1) * (stride d.target + (l.map fun i => stride (d.groupAt i)).sum)

theorem widths (x : Bits) {p : ℕ} (hp : 0 < p) {a : Raw.Output}
    (h : (compute d l x hp).val = some a) :
    a.hom.length ≤ span d l x.length ∧ a.epi.length ≤ span d l x.length + l.length := by
  cases e : (prepare x).val with
  | none => simp [compute,e] at h
  | some u =>
    have hu := sample_bound x
    simp [sample,e] at hu
    have hb (t : Compiler.Target)
        (ht : stride t ≤ stride d.target + (l.map fun i => stride (d.groupAt i)).sum) :
        (bits t u).val.length ≤ span d l x.length := by
      refine (SparseEval.spec t u.1 u.2).2.1.trans ?_
      unfold SparseEval.width span
      rw [Nat.add_assoc 1,← Nat.mul_add]
      exact Nat.add_le_add_left (Nat.mul_le_mul hu ht) _
    have he (y : Bool × Bits) (hy : y ∈ parts d l u) : y.2.length ≤ span d l x.length := by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
      refine hb (d.groupAt i) (le_trans ?_ (Nat.le_add_left _ _))
      exact List.le_sum_of_mem (List.mem_map_of_mem hi)
    simp only [compute,e,Option.some.injEq] at h
    subst a
    refine ⟨hb d.target (Nat.le_add_right _ _),?_⟩
    have hw := (SumBits.sum_spec (parts d l u) he).2.1
    rw [show (parts d l u).length = l.length by simp [parts]] at hw
    exact hw

theorem meaning (x : Bits) {p : ℕ} (hp : 0 < p) (ho : order d l) :
    (compute d l x hp).val.map Raw.Output.meaning = Binary.sparse d x p := by
  simp only [compute,prepare_eq,Binary.sparse,Compiler.Data.solve?]
  cases parse x with
  | none => rfl
  | some D =>
    simp only [Option.bind_some,Fintype.card_fin]
    cases Compiler.compile? D.2 with
    | none => rfl
    | some q => exact congrArg some (evaluate_eq d l (D.1,q) hp ho)

theorem six (G : Type) [Group G] [Finite G] :
    ∃ (t : Compiler.Data) (o : List t.I), order t o ∧
      ∀ p : ℕ, ∀ hp : 0 < p, Fast (fun x => (compute t o x hp).steps) ∧
        ∀ x, (parse x = none → (compute t o x hp).val = none) ∧
        ∀ D, parse x = some D →
          ((compute t o x hp).val = none ↔ ¬ Compiler.Easy D.2) ∧
          (Compiler.Easy D.2 → ∃ a, (compute t o x hp).val = some a ∧
            Compiler.Specification (Binary.Source D) G p a.meaning) := by
  obtain ⟨t,ht⟩ := Binary.sparse_spec G
  obtain ⟨o,ho⟩ := order_exists t
  refine ⟨t,o,ho,fun p hp => ⟨fast t o hp,fun x => ?_⟩⟩
  have h := ht x p
  rw [← meaning t o x hp ho] at h
  simp only [Option.map_eq_none_iff] at h
  refine ⟨h.1,fun D e => ⟨(h.2 D e).1,fun g => ?_⟩⟩
  obtain ⟨a,ha,hv⟩ := (h.2 D e).2 g
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp ha
  exact ⟨b,hb,hv⟩

end GroupMaps.Machine.SparseTime
