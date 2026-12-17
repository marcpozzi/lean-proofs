import MathDiscovery.GroupMaps.Abelian
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.StdBasis

/-!
Smith reduction of the integer relator lattice. The same diagonal works
simultaneously for every cyclic target. A zero coefficient contributes the
full cyclic order, including the free summands in a rectangular presentation.
-/
noncomputable section
namespace GroupMaps.Abelian
open Decision

/-- A single diagonal entry contributes the gcd with the cyclic order. -/
theorem cyclic_scalar_count (q : ℕ) (hq : 0 < q) (d : ℤ) :
    Nat.card {x : ZMod q // d • x = 0} = q.gcd d.natAbs := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let f := AddMonoidHom.mulRight (d.natAbs : ZMod q)
  have hf (x : ZMod q) : f x = x * d.natAbs := rfl
  have hker : ∀ x : ZMod q, d • x = 0 ↔ x ∈ f.ker := by
    intro x
    rw [AddMonoidHom.mem_ker, hf, mul_comm, zsmul_eq_mul]
    rcases d.natAbs_eq with e | e
    · have h : (d : ZMod q) = (d.natAbs : ZMod q) := by
        simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod q)) e
      rw [h]
    · have h : (d : ZMod q) = -(d.natAbs : ZMod q) := by
        simpa only [Int.cast_neg, Int.cast_natCast] using
          congrArg (fun z : ℤ => (z : ZMod q)) e
      rw [h, neg_mul, neg_eq_zero]
  have hr : f.range = AddSubgroup.zmultiples (d.natAbs : ZMod q) := by
    apply SetLike.ext
    intro y
    rw [AddSubgroup.mem_zmultiples_iff, AddMonoidHom.mem_range]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨(x.val : ℤ), by rw [zsmul_eq_mul, Int.cast_natCast,
        ZMod.natCast_zmod_val, hf]⟩
    · rintro ⟨k,rfl⟩
      exact ⟨(k : ZMod q), by rw [hf, zsmul_eq_mul]⟩
  have hk := AddSubgroup.card_ker_mul_card_range f
  rw [hr, Nat.card_zmultiples, ZMod.addOrderOf_coe _ hq.ne',
    Nat.card_eq_fintype_card (α := ZMod q), ZMod.card] at hk
  rw [Nat.card_congr (Equiv.subtypeEquivRight hker)]
  apply Nat.eq_of_mul_eq_mul_right
    (Nat.div_pos (Nat.gcd_le_left d.natAbs hq) (Nat.gcd_pos_of_pos_left d.natAbs hq))
  exact hk.trans (Nat.mul_div_cancel' (Nat.gcd_dvd_left q d.natAbs)).symm

variable {I : Type} [DecidableEq I] [Fintype I]

/-- The integer span of all rows of the relator exponent matrix. -/
def rows (R : Set (FreeGroup I)) : Submodule ℤ (I → ℤ) :=
  Submodule.span ℤ (exponent '' R)

/-- The integer linear functional defined by a potential tuple of images. -/
def dual (q : ℕ) : (I → ZMod q) ≃ₗ[ℤ] ((I → ℤ) →ₗ[ℤ] ZMod q) :=
  (Pi.basisFun ℤ I).constr ℤ

theorem rows_iff (R : Set (FreeGroup I)) (q : ℕ) (v : I → ZMod q) :
    (exponentMatrix R q).mulVec v = 0 ↔ rows R ≤ LinearMap.ker (dual q v) := by
  have he (r : FreeGroup I) : dual q v (exponent r) =
      ∑ i, (exponent r i : ZMod q) * v i := by
    simp [dual, Module.Basis.constr_apply_fintype, Pi.basisFun_equivFun, zsmul_eq_mul]
  rw [rows, Submodule.span_le]
  constructor
  · rintro hv _ ⟨r,hr,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [he]
    exact congrFun hv ⟨r,hr⟩
  · intro hv
    funext r
    change (∑ i, (exponent r.val i : ZMod q) * v i) = 0
    rw [← he]
    exact LinearMap.mem_ker.mp (hv ⟨r.val,r.property,rfl⟩)

variable {R : Set (FreeGroup I)} {n : ℕ}

/-- Zero-pad the Smith diagonal at every unused basis index. -/
def padded (s : Module.Basis.SmithNormalForm (rows R) I n) : I → ℤ :=
  Function.extend s.f s.a (fun _ => 0)

omit [Fintype I] in
theorem smith_iff (s : Module.Basis.SmithNormalForm (rows R) I n)
    (q : ℕ) (f : (I → ℤ) →ₗ[ℤ] ZMod q) :
    rows R ≤ LinearMap.ker f ↔ ∀ i, padded s i • f (s.bM i) = 0 := by
  constructor
  · intro hf i
    by_cases hi : ∃ j, s.f j = i
    · obtain ⟨j,rfl⟩ := hi
      have h := LinearMap.mem_ker.mp (hf (s.bN j).property)
      rw [s.snf, map_smul] at h
      rw [padded, s.f.injective.extend_apply]
      exact h
    · rw [padded, Function.extend_apply' _ _ _ hi, zero_smul]
  · intro h
    have hzero : f.comp (rows R).subtype = 0 := by
      apply s.bN.ext
      intro j
      have he := h (s.f j)
      rw [padded, s.f.injective.extend_apply] at he
      change f (s.bN j : I → ℤ) = 0
      rw [s.snf, map_smul]
      exact he
    intro x hx
    exact LinearMap.mem_ker.mpr (DFunLike.congr_fun hzero (⟨x,hx⟩ : rows R))

/-- Coordinate change from a modular kernel to independent cyclic equations. -/
def smithEquiv (s : Module.Basis.SmithNormalForm (rows R) I n) (q : ℕ) :
    {v : I → ZMod q // (exponentMatrix R q).mulVec v = 0} ≃
    ((i : I) → {x : ZMod q // padded s i • x = 0}) := by
  let e := (dual q (I := I)).trans (s.bM.constr ℤ).symm
  refine (Equiv.subtypeEquiv (q := fun v => ∀ i, padded s i • v i = 0)
    e.toEquiv ?_).trans (Equiv.subtypePiEquivPi
      (β := fun _ : I => ZMod q) (p := fun i x => padded s i • x = 0))
  intro v
  rw [rows_iff, smith_iff s q]
  rfl

theorem smith_kernel_count (s : Module.Basis.SmithNormalForm (rows R) I n)
    (q : ℕ) (hq : 0 < q) :
    Nat.card {v : I → ZMod q // (exponentMatrix R q).mulVec v = 0} =
      ∏ i, q.gcd (padded s i).natAbs := by
  rw [Nat.card_congr (smithEquiv s q), Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  exact cyclic_scalar_count q hq _

/-- The target's cyclic factors are fixed before choosing a presentation.
    Every Smith form of its relator lattice gives the same Hom count. -/
theorem hom_smith (G : Type) [CommGroup G] [Finite G] :
    ∃ (J : Type) (_ : Fintype J) (q : J → ℕ), (∀ j, 1 < q j) ∧
      Nonempty (G ≃* ((j : J) → Multiplicative (ZMod (q j)))) ∧
      ∀ (I : Type) [DecidableEq I] [Fintype I] (R : Set (FreeGroup I)),
        (∃ n, Nonempty (Module.Basis.SmithNormalForm (rows R) I n)) ∧
        ∀ n (s : Module.Basis.SmithNormalForm (rows R) I n),
          Nat.card (Maps (PresentedGroup R) G false) =
            ∏ j, ∏ i, (q j).gcd (padded s i).natAbs := by
  obtain ⟨J, inst, q, hq, e, count⟩ := hom_product_kernels G
  refine ⟨J,inst,q,hq,e,?_⟩
  intro I _ _ R
  obtain ⟨k,diag⟩ := (rows R).smithNormalForm (Pi.basisFun ℤ I)
  refine ⟨⟨k,⟨diag⟩⟩, ?_⟩
  intro n s
  rw [count]
  exact Finset.prod_congr rfl fun j _ => smith_kernel_count s _ (Nat.zero_lt_of_lt (hq j))

end GroupMaps.Abelian
