module
public import MathDiscovery.GroupMaps.Decision.Costs

/-! Quantifier order in the agreement lemma and the canonical choice of
label group for the nontrivial-map reduction. -/
@[expose] public section
namespace GroupMaps.Decision.SAT
open Subgroup

variable {I A G : Type} [Group A] [Group G] [DecidableEq I]

/-- For each satisfying formula the source retracts onto the empty row.
Postcomposition therefore realizes any specified image, with no enlargement. -/
theorem prescribed_image {C : Set (Row I)} (d : ℕ) (h : A →* G) (hs : Satisfiable C) :
    ∃ φ : P A d C →* G, φ.range = h.range ∧
      ∀ a, φ (gen A d C ∅ (by simp) a) = h a := by
  obtain ⟨f,hf,he⟩ := yes d (MonoidHom.id A) hs
  obtain ⟨π,hπ⟩ := present hf
  have step (a : A) : π (gen A d C ∅ (by simp) a) = a := (hπ _ _ _).trans (he a)
  refine ⟨h.comp π, ?_,fun a => congrArg h (step a)⟩
  apply SetLike.ext
  intro x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨π z,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨gen A d C ∅ (by simp) a,congrArg h (step a)⟩

/-- Pick the stabilized derived term before seeing any formula.
The depth can be fixed later at either bound in the paper. -/
theorem stable_term (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (hn : ¬Group.IsSolvable G) :
    ∃ n : ℕ, let K := Subgroup.derivedSeries G n
    K ≠ ⊥ ∧ Subgroup.derivedSeries G (n+1) = K ∧ Group.IsPerfect ↥K ∧
    ∀ d : ℕ, compact G ≤ d →
    ∀ (I : Type) [DecidableEq I] [Finite I] (Φ : CNF I), (∀ c ∈ Φ, c.length ≤ 3) →
      SizeBound ↥K d (clauses Φ) ∧ Group.IsPerfect (P ↥K d (clauses Φ)) ∧
      (Holds Φ ↔ ∃ f : P ↥K d (clauses Φ) →* G, f ≠ 1) := by
  obtain ⟨_,⟨n,rfl⟩,minimal⟩ :=
    (Set.toFinite (Set.range (Subgroup.derivedSeries G))).exists_minimal ⟨_,0,rfl⟩
  have hk : Subgroup.derivedSeries G n ≠ ⊥ := fun h => hn ⟨⟨n,h⟩⟩
  have le : Subgroup.derivedSeries G (n+1) ≤ Subgroup.derivedSeries G n :=
    commutator_le_self (Subgroup.derivedSeries G n)
  have eq := le.antisymm (minimal ⟨n+1,rfl⟩ le)
  have hp : Group.IsPerfect ↥(Subgroup.derivedSeries G n) := Subgroup.isPerfect_iff.mpr eq
  refine ⟨n,hk,eq,hp,?_⟩
  intro d hd I _ _ Φ hw
  exact ⟨size_bound _ d _,source_perfect _ d _,
    (holds_iff Φ).trans (nontrivial_iff hd _ hk (width Φ hw))⟩

end GroupMaps.Decision.SAT
