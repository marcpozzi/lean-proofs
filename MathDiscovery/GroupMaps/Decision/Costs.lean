module
public import MathDiscovery.GroupMaps.Decision.SATResult
public import MathDiscovery.GroupMaps.Decision.EpiPresentation
public import Mathlib.GroupTheory.FreeGroup.Reduce

/-! Explicit clause translation, relator lengths and size certificates. -/
@[expose] public section
noncomputable section
namespace GroupMaps.Decision

namespace Epi

/-- The same words in the extended alphabet have no larger reduced length. -/
theorem padding_size {n : ℕ} (R : Set (FreeGroup (Fin n))) (hR : R.Finite) (k : ℕ) :
    Nat.card (Fin n ⊕ Fin k) = n + k ∧ (enlarged R k).Finite ∧
      (enlarged R k).ncard ≤ R.ncard ∧
      ∀ w ∈ enlarged R k, ∃ v ∈ R, w.norm ≤ v.norm := by
  refine ⟨by simp, enlarged_finite hR k, Set.ncard_image_le hR, ?_⟩
  rintro _ ⟨v,hv,rfl⟩
  refine ⟨v,hv,?_⟩
  nth_rw 1 [← FreeGroup.mk_toWord (x := v)]
  rw [FreeGroup.map.mk]
  exact FreeGroup.norm_mk_le.trans (List.length_map _).le

end Epi

namespace SAT
open scoped commutatorElement

variable {I A G : Type} [DecidableEq I] [Group A] [Group G] [Fintype G]

/-- Literals are pairs of a variable and the value making it true. -/
abbrev CNF (I : Type) := List (List (I × Bool))

def Holds (Φ : CNF I) : Prop :=
  ∃ t : I → Bool, ∀ c ∈ Φ, ∃ l ∈ c, t l.1 = l.2

def forbidden (c : List (I × Bool)) : Row I :=
  (c.map fun w => (w.1, !w.2)).toFinset

def clauses (Φ : CNF I) : Set (Row I) := {s | ∃ c ∈ Φ, s = forbidden c}

theorem width (Φ : CNF I) (hw : ∀ c ∈ Φ, c.length ≤ 3) :
    ∀ s ∈ clauses Φ, s.card ≤ 3 := by
  rintro _ ⟨c,hc,rfl⟩
  exact (List.toFinset_card_le _).trans (by rw [List.length_map]; exact hw c hc)

theorem holds_iff (Φ : CNF I) : Holds Φ ↔ Satisfiable (clauses Φ) := by
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨t,?_⟩
    rintro _ ⟨c,hc,rfl⟩ hag
    obtain ⟨⟨i,b⟩,hl,he⟩ := ht c hc
    have h' : t i = !b := hag (i,!b) (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨(i,b),hl,rfl⟩))
    change t i = b at he
    cases b <;> simp_all
  · rintro ⟨t,ht⟩
    refine ⟨t,fun c hc => ?_⟩
    by_contra! h
    apply ht (forbidden c) ⟨c,hc,rfl⟩
    intro w hw
    obtain ⟨⟨i,b⟩,hl,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    have ne : t i ≠ b := h (i,b) hl
    change t i = !b
    cases b <;> simp_all

/-- Testing consistency needs only the two possible entries at each variable. -/
theorem consistent_iff (s : Row I) :
    ok s ↔ ∀ i : I, (i,false) ∈ s → (i,true) ∉ s := by
  constructor
  · rintro ⟨t,ht⟩ i h₀ h₁
    exact Bool.false_ne_true ((ht (i,false) h₀).symm.trans (ht (i,true) h₁))
  · intro h
    refine ⟨fun i => decide ((i,true) ∈ s), ?_⟩
    rintro ⟨i,b⟩ hb
    cases b
    · simpa using h i hb
    · simpa using hb

/-- In a perfect label group every row lands in the derived group of
the presented group, even before passing to a finite target. -/
theorem source_perfect (A : Type) [Group A] [Group.IsPerfect A]
    (d : ℕ) (C : Set (Row I)) : Group.IsPerfect (P A d C) := by
  obtain ⟨f,hf,he⟩ := readout (MonoidHom.id (P A d C))
  apply Group.isPerfect_def.mpr
  apply top_le_iff.mp
  rw [← generate A d C, Subgroup.closure_le]
  rintro _ ⟨s,hs,a,rfl⟩
  let r : A →* P A d C := MonoidHom.mk' (f s) (hf.mul s hs)
  have h : r.range ≤ commutator (P A d C) := by
    calc
      r.range = ⁅r.range, r.range⁆ :=
        (Subgroup.isPerfect_iff.mp (Group.IsPerfect.range r)).symm
      _ ≤ _ := Subgroup.commutator_mono le_top le_top
  exact h (MonoidHom.mem_range.mpr ⟨a,(he s hs a).symm⟩)

private theorem norm_com {X : Type} [DecidableEq X] {x y : FreeGroup X}
    (hx : x.norm = 1) (hy : y.norm = 1) : (⁅x,y⁆).norm ≤ 4 := by
  rw [commutatorElement_def]
  exact (FreeGroup.norm_mul_le _ _).trans ((Nat.add_le_add
    ((FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add (FreeGroup.norm_mul_le _ _) le_rfl))
    le_rfl).trans (by simp [hx,hy]))

/-- Every relator of the actual presentation has at most twelve signed letters. -/
theorem relator_length [DecidableEq A] {d : ℕ} {C : Set (Row I)}
    (w : FreeGroup (Letter I A d)) (hw : w ∈ relators A d C) :
    w.norm ≤ 12 := by
  change Rel A d C w at hw
  cases hw with
  | mul s hs a b =>
    rw [div_eq_mul_inv]
    refine (FreeGroup.norm_mul_le _ _).trans ?_
    rw [FreeGroup.norm_inv_eq]
    exact (Nat.add_le_add le_rfl (FreeGroup.norm_mul_le _ _)).trans (by simp [symbol])
  | bad | kill => exact (norm_com rfl rfl).trans (by decide)
  | same =>
    rw [div_eq_mul_inv]
    refine (FreeGroup.norm_mul_le _ _).trans ?_
    rw [FreeGroup.norm_inv_eq]
    exact (Nat.add_le_add (norm_com rfl rfl) (norm_com rfl rfl)).trans (by decide)
  | split =>
    rw [div_eq_mul_inv]
    refine (FreeGroup.norm_mul_le _ _).trans ?_
    rw [FreeGroup.norm_inv_eq]
    exact Nat.add_le_add (norm_com rfl rfl) ((FreeGroup.norm_mul_le _ _).trans
      (Nat.add_le_add (norm_com rfl rfl) (norm_com rfl rfl)))

/-- Simultaneous alphabet, relator count and reduced-word length bounds. -/
def SizeBound (A : Type) [Group A] [DecidableEq A] (d : ℕ) (C : Set (Row I)) : Prop :=
  let n := Nat.card I
  let w := (n * 2 + 1) ^ d
  let k := Nat.card A
  Finite (Letter I A d) ∧ Nat.card (Letter I A d) ≤ w*k ∧
  (relators A d C).Finite ∧
  (relators A d C).ncard ≤ w*(k*k) + (w*(w*(k*k)) +
    (w*(w*(w*(w*(k*k)))) + w*(n*(k*k)))) ∧
  ∀ r ∈ relators A d C, r.norm ≤ 12

theorem size_bound (A : Type) [Group A] [DecidableEq A] [Finite A] [Finite I]
    (d : ℕ) (C : Set (Row I)) : SizeBound A d C := by
  obtain ⟨fin,bound⟩ := relators_bounded A d C
  exact ⟨inferInstance, letter_card_le I A d, fin, bound, relator_length⟩

/-- Both d = 2g+3 and the logarithmic cutoff work. -/
theorem epi_reduction [Finite I] [DecidableEq G] {d : ℕ} (hd : compact G ≤ d)
    (hn : ∃ a b : G, a*b ≠ b*a) (Φ : CNF I) (hw : ∀ c ∈ Φ, c.length ≤ 3) :
    SizeBound G d (clauses Φ) ∧
    (Holds Φ ↔ ∃ f : P G d (clauses Φ) →* G, Function.Surjective f) :=
  ⟨size_bound G d _, (holds_iff Φ).trans (epi_iff hd hn (width Φ hw))⟩

/-- A single perfect label subgroup works for every input formula. -/
theorem nontrivial_reduction (G : Type) [Group G] [Fintype G] [DecidableEq G]
    {d : ℕ} (hd : compact G ≤ d) (hn : ¬Group.IsSolvable G) :
    ∃ K : Subgroup G, K ≠ ⊥ ∧ Group.IsPerfect ↥K ∧
      ∀ (I : Type) [DecidableEq I] [Finite I] (Φ : CNF I), (∀ c ∈ Φ, c.length ≤ 3) →
        SizeBound ↥K d (clauses Φ) ∧ Group.IsPerfect (P ↥K d (clauses Φ)) ∧
        (Holds Φ ↔ ∃ f : P ↥K d (clauses Φ) →* G, f ≠ 1) := by
  obtain ⟨K,hk,hp,h⟩ := nonsolvable_reduction G hd hn
  let _ : Group.IsPerfect ↥K := hp
  refine ⟨K,hk,hp,?_⟩
  intro I _ _ Φ hw
  exact ⟨size_bound ↥K d _, source_perfect ↥K d _,
    (holds_iff Φ).trans (h I (clauses Φ) (width Φ hw)).2⟩

end SAT
end GroupMaps.Decision
end
