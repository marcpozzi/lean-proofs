import MathDiscovery.GroupMaps.Circuit

/-! A parsimonious Boolean compiler. Each binary connective adds two wires,
negation uses the same input twice, and the empty formula has a specified value. -/
noncomputable section
open scoped Classical
namespace GroupMaps

inductive Formula (I : Type)
| var (i : I)
| const (b : Bool)
| neg (x : Formula I)
| conj (x y : Formula I)

variable {I J K L : Type}

namespace Formula

def value (x : I → Bool) : Formula I → Bool
  | .var i => x i
  | .const b => b
  | .neg u => !(u.value x)
  | .conj u v => u.value x && v.value x

def work : Formula I → ℕ
  | .var _ => 0
  | .const _ => 1
  | .neg u => u.work + 1
  | .conj u v => u.work + v.work + 2

def count (t : Formula I) := Nat.card {x : I → Bool // t.value x = true}

def clause : List (I × Bool) → Formula I
  | [] => .const false
  | (i,b)::s => .neg (.conj (if b then .neg (.var i) else .var i) (.neg (clause s)))

def cnf : List (List (I × Bool)) → Formula I
  | [] => .const true
  | c::s => .conj (clause c) (cnf s)

theorem clause_ok (x : I → Bool) (c : List (I × Bool)) :
    (clause c).value x = true ↔ ∃ l ∈ c, x l.1 = l.2 := by
  induction c with
  | nil => simp [clause,value]
  | cons t c ih =>
    rcases t with ⟨i,b⟩
    cases b <;> cases e : x i <;> simp [clause,value,e,ih]

theorem cnf_ok (x : I → Bool) (s : List (List (I × Bool))) :
    (cnf s).value x = true ↔ ∀ c ∈ s, ∃ l ∈ c, x l.1 = l.2 := by
  induction s <;> simp [cnf,value,clause_ok, *]

theorem work_cnf (s : List (List (I × Bool))) :
    (cnf s).work ≤ 1 + 3*s.length + 5*s.flatten.length := by
  have cost (c : List (I × Bool)) : (clause c).work ≤ 1 + 5*c.length := by
    induction c with
    | nil => simp [clause,work]
    | cons t c ih =>
      rcases t with ⟨i,_|_⟩ <;> simp [clause,work] <;> omega
  induction s with
  | nil => simp [cnf,work]
  | cons c s ih => have := cost c; simp only [cnf, work, List.length_cons, List.flatten_cons, List.length_append]; omega

end Formula

namespace Network

abbrev Val (N : Network I) := {x : I → Bool // N.Sat x}

def complexity (N : Network I) := Nat.card I + N.gates.card + N.pins.card

def nextValue (op : Bool ⊕ (I × I)) (x : I → Bool) : Bool :=
  match op with
  | .inl b => b
  | .inr (u,v) => !(x u && x v)

def step (N : Network I) (op : Bool ⊕ (I × I)) : Network (Option I) where
  gates := (N.gates.image fun e => (some e.1,some e.2.1,some e.2.2)) ∪
    match op with
    | .inl _ => ∅
    | .inr (u,v) => {(some u,some v,none)}
  pins := (N.pins.image fun q => (some q.1,q.2)) ∪
    match op with
    | .inl b => {(none,b)}
    | .inr _ => ∅

theorem sat_step (N : Network I) (op : Bool ⊕ (I × I)) (x : Option I → Bool) :
    (N.step op).Sat x ↔ N.Sat (x ∘ some) ∧ x none = nextValue op (x ∘ some) := by
  rcases op with b|⟨u,v⟩ <;>
    simp only [Sat,step,nextValue,Finset.forall_mem_union,Finset.forall_mem_image,
      Finset.mem_singleton, forall_eq, Function.comp_apply, Finset.notMem_empty, false_implies,
      implies_true, and_true] <;> tauto

theorem step_cost [Finite I] (N : Network I) (op : Bool ⊕ (I × I)) :
    (N.step op).complexity ≤ N.complexity + 2 := by
  let _ := Fintype.ofFinite I
  have g := Finset.card_image_le (s := N.gates)
    (f := fun e => (some e.1,some e.2.1,some e.2.2))
  have p := Finset.card_image_le (s := N.pins) (f := fun e => (some e.1,e.2))
  unfold complexity step
  dsimp only
  refine le_trans (Nat.add_le_add (Nat.add_le_add_left
    (Finset.card_union_le _ _) _) (Finset.card_union_le _ _)) ?_
  rcases op with b|⟨u,v⟩ <;> simp [Nat.card_eq_fintype_card] <;> omega

def stepEquiv (N : Network I) (op : Bool ⊕ (I × I)) :
    (N.step op).Val ≃ N.Val where
  toFun x := ⟨x.val ∘ some,((sat_step N op _).mp x.property).1⟩
  invFun x := ⟨fun i => Option.elim i (nextValue op x.val) x.val,
    (sat_step N op _).mpr ⟨x.property,rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    cases i
    · exact ((sat_step N op _).mp x.property).2.symm
    · rfl
  right_inv _ := rfl

def force (N : Network I) (i : I) : Network I :=
  ⟨N.gates,insert (i,true) N.pins⟩

theorem sat_force (N : Network I) (i : I) (x : I → Bool) :
    (N.force i).Sat x ↔ N.Sat x ∧ x i = true := by
  simp [force,Sat,and_assoc,and_comm]

end Network

namespace Formula
open Network

/-- The recursive compiler exposes both the map of old wires and a unique extension. -/
structure Compilation (N : Network J) (ρ : I → J) (t : Formula I) where
  W : Type
  fin : Finite W
  net : Network W
  old : J → W
  out : W
  back : net.Val ≃ N.Val
  keep : ∀ (x : net.Val) j, x.val (old j) = (back x).val j
  correct : ∀ x : net.Val, x.val out = t.value ((back x).val ∘ ρ)
  bound : net.complexity ≤ N.complexity + 2*t.work

def addNeg {ρ : I → J} {N : Network J} {t : Formula I}
    (A : Compilation N ρ t) : Compilation N ρ (.neg t) := by
    let _ := A.fin
    let op := Sum.inr (α := Bool) (A.out,A.out)
    let E := A.net.stepEquiv op
    refine ⟨_,inferInstance,A.net.step op,some ∘ A.old,none,E.trans A.back,
      fun x j => A.keep (E x) j,?_,?_⟩
    · intro x
      have e : x.val none = !((E x).val A.out && (E x).val A.out) :=
        ((A.net.sat_step op _).mp x.property).2
      rw [e,Bool.and_self,A.correct]
      rfl
    · have := A.net.step_cost op
      have := A.bound
      rw [work]
      omega

def addAnd {ρ : I → J} {N : Network J} {t s : Formula I}
    (A : Compilation N ρ t) (B : Compilation A.net (A.old ∘ ρ) s) :
    Compilation N ρ (.conj t s) := by
    let _ := A.fin
    let _ := B.fin
    let op := Sum.inr (α := Bool) (B.old A.out,B.out)
    let op' : Bool ⊕ (Option B.W × Option B.W) := .inr (none,none)
    let E := B.net.stepEquiv op
    let F := (B.net.step op).stepEquiv op'
    refine ⟨_,inferInstance,(B.net.step op).step op',some ∘ some ∘ B.old ∘ A.old,none,
      ((F.trans E).trans B.back).trans A.back,?_,?_,?_⟩
    · intro x j
      exact (B.keep (E (F x)) (A.old j)).trans (A.keep _ j)
    · intro x
      have last : x.val none = !((F x).val none && (F x).val none) :=
        (((B.net.step op).sat_step op' _).mp x.property).2
      have mid : (F x).val none = !((E (F x)).val (B.old A.out) && (E (F x)).val B.out) :=
        ((B.net.sat_step op _).mp (F x).property).2
      rw [last,Bool.and_self,mid,Bool.not_not,B.keep,A.correct,B.correct]
      have r : (B.back (E (F x))).val ∘ (A.old ∘ ρ) =
          (A.back (B.back (E (F x)))).val ∘ ρ := funext (fun i => A.keep _ _)
      rw [r]
      rfl
    · have e1 := A.bound
      have e2 := B.bound
      have e3 := B.net.step_cost op
      have e4 := (B.net.step op).step_cost op'
      rw [work]
      omega

def compile : (t : Formula I) → {J : Type} → [Finite J] →
    (N : Network J) → (ρ : I → J) → Compilation N ρ t
  | .var i, _, _, N, ρ =>
    ⟨_,inferInstance,N,id,ρ i,Equiv.refl _,fun _ _ => rfl,fun _ => rfl,by simp [work]⟩
  | .const b, _, _, N, _ =>
    ⟨_,inferInstance,N.step (.inl b),some,none,N.stepEquiv (.inl b),fun _ _ => rfl,
      fun x => ((N.sat_step (.inl b) _).mp x.property).2,by simpa [work] using N.step_cost (.inl b)⟩
  | .neg t, _, _, N, ρ => addNeg (compile t N ρ)
  | .conj t s, _, _, N, ρ =>
    let A := compile t N ρ
    let _ := A.fin
    addAnd A (compile s A.net (A.old ∘ ρ))

def empty (I : Type) : Network I := ⟨∅,∅⟩

def start [Finite I] (t : Formula I) := compile t (empty I) id

def output [Finite I] (t : Formula I) := t.start.net.force t.start.out

theorem output_count [Finite I] (t : Formula I) :
    t.output.count = t.count := by
  let A := t.start
  have h : ∀ x : A.net.Val, x.val A.out = true ↔
      t.value (A.back x).val = true := fun x => by rw [A.correct]; rfl
  have a : (A.net.force A.out).Val ≃ {x : A.net.Val // x.val A.out = true} :=
    (Equiv.subtypeEquivRight (A.net.sat_force A.out)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter A.net.Sat (fun x => x A.out = true)).symm
  have b : {x : A.net.Val // x.val A.out = true} ≃
      {x : (empty I).Val // t.value x.val = true} := Equiv.subtypeEquiv A.back h
  have e : {x : (empty I).Val // t.value x.val = true} ≃
      {x : I → Bool // t.value x = true} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (empty I).Sat
      (fun x => t.value x = true)).trans (Equiv.subtypeEquivRight fun _ => by simp [empty,Sat])
  exact Nat.card_congr (a.trans (b.trans e))

theorem output_cost [Finite I] (t : Formula I) :
    t.output.complexity ≤ Nat.card I + 2*t.work + 1 := by
  let A := t.start
  have h := A.bound
  have h' := Finset.card_insert_le (A.out,true) A.net.pins
  change (A.net.force A.out).complexity ≤ _
  simp only [force,complexity,empty, Finset.card_empty] at h ⊢
  omega

end Formula
end GroupMaps
end
