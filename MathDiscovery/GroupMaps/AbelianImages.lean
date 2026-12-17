import MathDiscovery.GroupMaps.AbelianSmith

/-!
Closed formula for exact surjection counts. We use the same finite
inclusion-exclusion lemma as for pinning, this time excluding maps whose
images lie in a proper subgroup. The number of terms depends only on G.
-/
noncomputable section
namespace GroupMaps.Abelian
open scoped Classical

section Images
variable {P G : Type} [Group P] [Group G]

def proper (G : Type) [Group G] [Finite G] : Finset (Subgroup G) := by
  let _ : Finite (Subgroup G) := Finite.of_injective
    (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
  let _ := Fintype.ofFinite (Subgroup G)
  exact Finset.univ.erase ⊤

@[simp] theorem mem_proper [Finite G] (K : Subgroup G) :
    K ∈ proper G ↔ K ≠ ⊤ := by
  simp [proper]

private theorem onto_iff [Finite G] (f : P →* G) :
    Accept true f ↔ ∀ K ∈ proper G, ¬ f.range ≤ K := by
  constructor
  · intro ha K hK h
    rw [MonoidHom.range_eq_top.mpr (ha rfl)] at h
    exact (mem_proper K).mp hK (top_unique h)
  · intro h _
    apply MonoidHom.range_eq_top.mp
    by_contra hne
    exact h f.range ((mem_proper _).mpr hne) le_rfl

private def intersectionEquiv (P : Type) [Group P] (S : Finset (Subgroup G)) :
    {f : P →* G // ∀ K ∈ S, f.range ≤ K} ≃ (P →* ↥(S.inf id)) where
  toFun f := f.val.codRestrict (S.inf id) (fun x =>
    (Finset.le_inf (f := id) f.property : f.val.range ≤ S.inf id)
      (show f.val x ∈ f.val.range from ⟨x,rfl⟩))
  invFun f := ⟨(S.inf id).subtype.comp f, by
    intro K hK x hx
    obtain ⟨y,rfl⟩ := hx
    exact (Finset.inf_le (f := id) hK : S.inf id ≤ K) (f y).property⟩
  left_inv _ := Subtype.ext (MonoidHom.ext fun _ => rfl)
  right_inv _ := MonoidHom.ext fun _ => Subtype.ext rfl

/-- The empty family contributes all maps. Each proper image is canceled. -/
theorem epi_intersections (P G : Type) [Group P] [Group.FG P] [Group G] [Finite G] :
    (Nat.card (Maps P G true) : ℤ) =
      ∑ S ∈ (proper G).powerset, (-1 : ℤ) ^ S.card *
        (Nat.card (Maps P ↥(S.inf id) false) : ℤ) := by
  let _ : Finite (P →* G) := homFinite
  have e : Maps P G true ≃ {f : P →* G // ∀ K ∈ proper G, ¬ f.range ≤ K} :=
    Equiv.subtypeEquivRight onto_iff
  rw [Nat.card_congr e,
    ← signed_count (proper G) (fun K (f : P →* G) => f.range ≤ K)]
  apply Finset.sum_congr rfl
  intro S _
  rw [Nat.card_congr (intersectionEquiv P S), allMaps]

end Images

/-- A finite cyclic decomposition contains the isomorphism, independent
    of the presentation and of the requested modulus. -/
structure CyclicFactors (G : Type) [CommGroup G] where
  J : Type
  finite : Fintype J
  q : J → ℕ
  positive : ∀ j, 0 < q j
  iso : G ≃* ((j : J) → Multiplicative (ZMod (q j)))

def finiteFactors (G : Type) [CommGroup G] [Finite G] : CyclicFactors G :=
  Classical.choice (by
    obtain ⟨J,inst,q,hq,⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
    exact ⟨⟨J,inst,q,fun j => Nat.zero_lt_of_lt (hq j),e⟩⟩)

variable {I G : Type} [CommGroup G] [DecidableEq I] [Fintype I]
    {R : Set (FreeGroup I)} {n : ℕ}

def CyclicFactors.value (F : CyclicFactors G) (d : I → ℤ) : ℕ :=
  let _ := F.finite
  ∏ j, ∏ i, (F.q j).gcd (d i).natAbs

theorem CyclicFactors.count (F : CyclicFactors G)
    (s : Module.Basis.SmithNormalForm (rows R) I n) :
    Nat.card (Maps (PresentedGroup R) G false) = F.value (padded s) := by
  let _ := F.finite
  let E := ((MulEquiv.monoidHomCongrRight (M := PresentedGroup R) F.iso).toEquiv.trans
      (homProduct _ _)).trans (Equiv.piCongrRight fun j => cyclicKernel R (F.q j))
  rw [allMaps, Nat.card_congr E, Nat.card_pi]
  exact Finset.prod_congr rfl fun j _ => smith_kernel_count s _ (F.positive j)

/-- All subgroups use the same zero-padded integer diagonal. -/
theorem epi_smith (G : Type) [CommGroup G] [Finite G]
    (s : Module.Basis.SmithNormalForm (rows R) I n) :
    (Nat.card (Maps (PresentedGroup R) G true) : ℤ) =
      ∑ S ∈ (proper G).powerset, (-1 : ℤ) ^ S.card *
        ((finiteFactors ↥(S.inf id)).value (padded s) : ℤ) := by
  let _ : Group.FG (PresentedGroup R) :=
    Group.fg_iff.mpr ⟨_,PresentedGroup.closure_range_of R,Set.finite_range _⟩
  rw [epi_intersections]
  apply Finset.sum_congr rfl
  intro S _
  rw [(finiteFactors ↥(S.inf id)).count s]

end GroupMaps.Abelian
