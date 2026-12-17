import MathDiscovery.GroupMaps.Machine.Raw
import MathDiscovery.GroupMaps.Machine.SumBits

/-! All six abelian outputs. Exact outputs are little-endian binary strings,
with zero padding allowed. The integer casts occur only in the specification. -/
namespace GroupMaps.Machine.Raw
open Code

structure Output where
  hom : Bits
  epi : Bits
  nontrivial : Bool
  onto : Bool
  homMod : ℕ
  epiMod : ℕ

def Output.meaning (a : Output) : Sparse.Compiler.Answers :=
  ⟨Decode.val a.hom,Decode.val a.epi,a.nontrivial,a.onto,a.homMod,a.epiMod⟩

variable (d : Easy.Data) (l : List d.I) (x : Bits)

def parts := l.map fun i => (d.negative i,(digits (d.groupAt i) x).val)
def width := (l.map fun i => (digits (d.groupAt i) x).val.length).sum
def epi := SumBits.sum (parts d l x)

theorem epi_ok :
    Decode.val (epi d l x).val = ((parts d l x).map SumBits.signed).sum.toNat ∧
    (epi d l x).val.length ≤ width d l x + l.length ∧
    (epi d l x).steps ≤ SumBits.cost l.length (width d l x) := by
  have h (y : Bool × Bits) (hy : y ∈ parts d l x) : y.2.length ≤ width d l x := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact List.le_sum_of_mem (List.mem_map_of_mem hi)
  simpa only [epi,parts,List.length_map] using SumBits.sum_spec _ h

def elapsed :=
  Parser.steps x + time d.target x + (l.map (fun i => time (d.groupAt i) x)).sum +
    (epi d l x).steps + 8*((epi d l x).val.length+l.length+1)

theorem fast : Fast (elapsed d l) := by
  have w : Fast (width d l) :=
    batch l (fun i y => (digits (d.groupAt i) y).val.length) (fun _ => (run _).2)
  have h := (w.apply (SumBits.polynomial l.length .n)).down
    (g := fun y => (epi d l y).steps) (fun y => (epi_ok d l y).2.2)
  have u := (w.add (constant l.length)).down
    (g := fun y => (epi d l y).val.length) (fun y => (epi_ok d l y).2.1)
  have t := batch l (fun i => time (d.groupAt i)) (fun _ => timed _)
  exact (((Parser.fast.add (timed _)).add t).add h).add
    (u.apply ((Poly.c 8).mul ((Poly.n.add (.c l.length)).add (.c 1))))

def compute {p : ℕ} (hp : 0 < p) : Meter (Option Output) :=
  let h := (digits d.target x).val
  let e := (epi d l x).val
  ⟨(parse x).map (fun _ => ⟨h,e,larger h,e.any id,rem hp h,rem hp e⟩),elapsed d l x⟩

def order (d : Easy.Data) (l : List d.I) : Prop := l.Nodup ∧ ∀ i, i ∈ l

theorem order_exists : ∃ l, order d l := by
  let _ := d.index
  exact ⟨Finset.univ.toList,Finset.nodup_toList _,by simp⟩

theorem meaning {p : ℕ} (hp : 0 < p) (ho : order d l) :
    (compute d l x hp).val.map Output.meaning = Binary.abelian d x p := by
  classical
  let _ := d.index
  have all : l.toFinset = Finset.univ := by ext i; simp [ho.2 i]
  cases e : parse x with
  | none => simp [compute,Binary.abelian,e]
  | some D =>
    have hv : Decode.val (epi d l x).val =
        (∑ i, (if d.negative i then (-1 : ℤ) else 1) *
          ((d.groupAt i).value (List.finRange D.1) D.2 : ℤ)).toNat := by
      rw [(epi_ok d l x).1,← all,List.sum_toFinset _ ho.1]
      simp [parts,SumBits.signed,Function.comp_def,value _ e]
    simp [compute,Output.meaning,Binary.abelian,Easy.Data.read,e,larger_ok,
      any,rem_ok,hv,value _ e]

theorem abelian (G : Type) [CommGroup G] [Finite G] :
    ∃ (t : Easy.Data) (l : List t.I), order t l ∧
      ∀ p : ℕ, ∀ hp : 0 < p, Fast (fun s => (compute t l s hp).steps) ∧
        ∀ s, ((compute t l s hp).val = none ↔ parse s = none) ∧ ∀ D, parse s = some D →
          ∃ a, (compute t l s hp).val = some a ∧
            Sparse.Compiler.Specification (Binary.Source D) G p a.meaning := by
  obtain ⟨t,ht⟩ := Binary.abelian_spec G
  obtain ⟨o,ho⟩ := order_exists t
  refine ⟨t,o,ho,fun p hp => ⟨fast t o,fun s => ⟨by simp [compute],?_⟩⟩⟩
  intro D hs
  obtain ⟨a,ha,h⟩ := (ht s p).2 D hs
  rw [← meaning t o s hp ho,Option.map_eq_some_iff] at ha
  obtain ⟨b,hb,rfl⟩ := ha
  exact ⟨b,hb,h⟩

end GroupMaps.Machine.Raw
