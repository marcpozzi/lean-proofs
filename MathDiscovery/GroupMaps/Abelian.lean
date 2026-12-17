import MathDiscovery.GroupMaps.Filter
import MathDiscovery.GroupMaps.Decision.Solvable
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
Exact map counts for finite abelian targets. The image-subgroup recursion
itself holds for any finite target, with no commutativity hypothesis.
-/
noncomputable section
namespace GroupMaps
namespace Abelian
open Decision

variable {P G : Type} [Group P]

section Images
variable [Group G]

/-- Corestricting a map to its specified image is reversible. -/
def imageFiber (P : Type) [Group P] (K : Subgroup G) :
    {f : P →* G // f.range = K} ≃ Maps P K true where
  toFun f := ⟨f.val.codRestrict K (fun x =>
    (le_of_eq f.property : f.val.range ≤ K) (show f.val x ∈ f.val.range from ⟨x,rfl⟩)), by
      intro _ y
      have h : y.val ∈ f.val.range := (le_of_eq f.property.symm : K ≤ f.val.range) y.property
      obtain ⟨x,hx⟩ := h
      exact ⟨x,Subtype.ext hx⟩⟩
  invFun f := ⟨K.subtype.comp f.val, by
    apply SetLike.ext
    intro y
    constructor
    · rintro ⟨x,rfl⟩
      exact (f.val x).property
    · intro hy
      obtain ⟨x,hx⟩ := f.property rfl ⟨y,hy⟩
      exact ⟨x,congrArg Subtype.val hx⟩⟩
  left_inv _ := Subtype.ext (MonoidHom.ext fun _ => rfl)
  right_inv _ := Subtype.ext (MonoidHom.ext fun _ => Subtype.ext rfl)

/-- Partition the full Hom set by image, counting each subgroup separately. -/
def homImages (P G : Type) [Group P] [Group G] :
    (P →* G) ≃ Σ K : Subgroup G, Maps P K true :=
  (Equiv.sigmaFiberEquiv (fun f : P →* G => f.range)).symm.trans
    (Equiv.sigmaCongrRight (imageFiber P))

private def epiTop (P G : Type) [Group P] [Group G] :
    Maps P (⊤ : Subgroup G) true ≃ Maps P G true where
  toFun f := ⟨(Subgroup.topEquiv (G := G)).toMonoidHom.comp f.val,
    fun h => (Subgroup.topEquiv (G := G)).surjective.comp (f.property h)⟩
  invFun f := ⟨(Subgroup.topEquiv (G := G)).symm.toMonoidHom.comp f.val,
    fun h => (Subgroup.topEquiv (G := G)).symm.surjective.comp (f.property h)⟩
  left_inv _ := Subtype.ext (MonoidHom.ext fun _ => Subtype.ext rfl)
  right_inv _ := Subtype.ext (MonoidHom.ext fun _ => rfl)

open scoped Classical in
/-- Recover onto counts by subtracting the contributions of proper subgroups.
    Finiteness of the source is unnecessary. -/
theorem epi_subtract (P G : Type) [Group P] [Group.FG P] [Group G] [Finite G] :
    let _ : Finite (Subgroup G) := Finite.of_injective
      (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
    let _ := Fintype.ofFinite (Subgroup G)
    Nat.card (Maps P G true) =
      Nat.card (Maps P G false) -
        ∑ K ∈ (Finset.univ : Finset (Subgroup G)).erase ⊤, Nat.card (Maps P K true) := by
  intro hfin htype
  let _ : ∀ K : Subgroup G, Finite (P →* K) := fun _ => homFinite
  rw [allMaps, Nat.card_congr (homImages P G), Nat.card_sigma,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (⊤ : Subgroup G)),
    Nat.add_sub_cancel, Nat.card_congr (epiTop P G)]

end Images

variable {I : Type} [DecidableEq I] [Fintype I]

/-- Every solution vector, including zero, gives exactly one homomorphism.
    The modulus need not be prime. -/
def cyclicKernel (R : Set (FreeGroup I)) (q : ℕ) :
    (PresentedGroup R →* Multiplicative (ZMod q)) ≃
      {v : I → ZMod q // (exponentMatrix R q).mulVec v = 0} where
  toFun f := ⟨fun i => (f (PresentedGroup.of i)).toAdd, by
    let v (i : I) := (f (PresentedGroup.of i)).toAdd
    have hl : FreeGroup.lift (fun i => Multiplicative.ofAdd (v i)) =
        f.comp (PresentedGroup.mk R) := by
      apply FreeGroup.ext_hom
      intro i
      rw [FreeGroup.lift_apply_of]
      rfl
    funext r
    change (∑ i, (exponent r.val i : ZMod q) * v i) = 0
    rw [← eval_eq_sum, hl, MonoidHom.comp_apply, PresentedGroup.one_of_mem r.property,
      map_one]
    rfl⟩
  invFun v := PresentedGroup.toGroup (f := fun i => Multiplicative.ofAdd (v.val i)) (by
    intro w hw
    apply Multiplicative.toAdd.injective
    rw [eval_eq_sum]
    exact congrFun v.property ⟨w,hw⟩)
  left_inv f := by
    apply PresentedGroup.ext
    intro i
    rw [PresentedGroup.toGroup.of]
    rfl
  right_inv v := by
    apply Subtype.ext
    funext i
    simp only [PresentedGroup.toGroup.of]
    rfl

/-- Maps to the product correspond to independent maps to each factor. -/
def homProduct (P : Type) [Group P] {J : Type} (X : J → Type) [∀ i, Group (X i)] :
    (P →* (∀ i, X i)) ≃ (∀ i, P →* X i) where
  toFun f i := ⟨⟨fun x => f x i, congrFun f.map_one i⟩,
    fun x y => congrFun (f.map_mul x y) i⟩
  invFun := MonoidHom.pi
  left_inv _ := MonoidHom.ext fun _ => rfl
  right_inv _ := funext fun _ => MonoidHom.ext fun _ => rfl

/-- Split the target into cyclic factors once, uniformly over presentations. -/
theorem hom_product_kernels (G : Type) [CommGroup G] [Finite G] :
    ∃ (J : Type) (_ : Fintype J) (q : J → ℕ), (∀ j, 1 < q j) ∧
      Nonempty (G ≃* ((j : J) → Multiplicative (ZMod (q j)))) ∧
      ∀ (I : Type) [DecidableEq I] [Fintype I] (R : Set (FreeGroup I)),
        Nat.card (Maps (PresentedGroup R) G false) =
          ∏ j, Nat.card {v : I → ZMod (q j) // (exponentMatrix R (q j)).mulVec v = 0} := by
  obtain ⟨J, inst, q, hq, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  refine ⟨J, inst, q, hq, ⟨e⟩, ?_⟩
  intro I _ _ R
  let E := ((MulEquiv.monoidHomCongrRight (M := PresentedGroup R) e).toEquiv.trans
      (homProduct _ _)).trans (Equiv.piCongrRight fun j => cyclicKernel R (q j))
  rw [allMaps, Nat.card_congr E, Nat.card_pi]

end Abelian
end GroupMaps
