module
public import MathDiscovery.GroupMaps.Decision.EpiGroups
public import Mathlib.GroupTheory.PresentedGroup

@[expose] public section
/-!
# One-query counting identity for presentations

The new presentation uses the disjoint union of the old generating set with
k extra formal generators and only the old relators. The numerical conclusion
is unconditional. No computational complexity model is encoded in these files.
-/
noncomputable section
namespace GroupMaps.Decision.Epi

variable {n : ℕ}

/-- A presentation with no relators presents the free group. -/
def noRelations (k : ℕ) :
    PresentedGroup (∅ : Set (FreeGroup (Fin k))) ≃* FreeGroup (Fin k) := by
  let f : PresentedGroup (∅ : Set (FreeGroup (Fin k))) →* FreeGroup (Fin k) :=
    PresentedGroup.toGroup (f := FreeGroup.of) (by simp)
  have hf (i : Fin k) : f (PresentedGroup.of i) = FreeGroup.of i :=
    PresentedGroup.toGroup.of _
  refine MonoidHom.toMulEquiv f (PresentedGroup.mk _) ?_ ?_
  · apply PresentedGroup.ext
    intro i
    rw [MonoidHom.comp_apply, hf]
    rfl
  · apply FreeGroup.ext_hom
    intro i
    exact hf i

/-- Embed the old relators in the larger alphabet without adding any. -/
def enlarged (R : Set (FreeGroup (Fin n))) (k : ℕ) :
    Set (FreeGroup (Fin n ⊕ Fin k)) :=
  FreeGroup.map Sum.inl '' R

theorem enlarged_finite {R : Set (FreeGroup (Fin n))} (h : R.Finite) (k : ℕ) :
    (enlarged R k).Finite :=
  h.image _

def presentationEquiv (R : Set (FreeGroup (Fin n))) (k : ℕ) :
    PresentedGroup (enlarged R k) ≃* Padded (PresentedGroup R) k := by
  have e := (PresentedGroup.coprodPresentations R (∅ : Set (FreeGroup (Fin k)))).trans
    (MulEquiv.coprodCongr (MulEquiv.refl _) (noRelations k))
  rw [Set.image_empty, Set.union_empty] at e
  exact e

variable (G : Type) [Group G]

/-- Changing the source along an isomorphism preserves the set of surjections. -/
def surjCongr {A B : Type} [Group A] [Group B] (e : A ≃* B) :
    Surjections A G ≃ Surjections B G where
  toFun f := ⟨f.val.comp e.symm.toMonoidHom, f.property.comp e.symm.surjective⟩
  invFun f := ⟨f.val.comp e.toMonoidHom, f.property.comp e.surjective⟩
  left_inv f := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro a
    change f.val (e.symm (e a)) = f.val a
    rw [e.symm_apply_apply]
  right_inv f := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro b
    change f.val (e (e.symm b)) = f.val b
    rw [e.apply_symm_apply]

/-- For any relations on n generators, even an infinite set of relators,
recover the old Hom count from the Epi count on the enlarged presentation. -/
theorem presentation_recovery [Finite G] (R : Set (FreeGroup (Fin n))) :
    let k := padding (Nat.card G) n
    (Nat.card (Surjections (PresentedGroup (enlarged R k)) G) + Nat.card G^k - 1) /
      Nat.card G^k = Nat.card (PresentedGroup R →* G) := by
  dsimp only
  rw [Nat.card_congr (surjCongr G (presentationEquiv R _))]
  exact hom_from_epi G (PresentedGroup.closure_range_of R)

end GroupMaps.Decision.Epi
end
