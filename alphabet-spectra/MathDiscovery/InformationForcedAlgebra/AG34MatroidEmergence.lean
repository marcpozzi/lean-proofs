import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Field.Basic
import Mathlib.GroupTheory.Perm.Basic
import MathDiscovery.StorageCodeRigidity

/-!
# Exact Dual Matroid Emergence on the Non-Orthogonality Graph of `AG(3, 4)`

This module constructs the canonical `64`-vertex, `47`-regular simple undirected
non-orthogonality graph `ag34Graph` on `AG(3, 4) = {v ∈ 𝔽₄⁴ : v₀ + v₁ + v₂ + v₃ = 1}`
(adjacency `u ~ v ↔ u ≠ v ∧ ∑ k, u_k v_k ≠ 0`) and proves, using ONLY the standard
Lean 4 axioms `{propext, Classical.choice, Quot.sound}` (zero `sorry`, zero `native_decide`):

1. **Universal Nonlinear Ceiling (`ag34_card_le_pow_60`):**
   Every (possibly nonlinear) recoverable code `C ⊆ (AG34Pt → S)` on `ag34Graph` over any
   finite alphabet `S` satisfies `|C| ≤ |S|^60`.
2. **Exact `𝔽₄^d` Attainment (`ag34_pow4_attainment`):**
   For every `d : ℕ`, there is an explicit recoverable code on `ag34Graph` over `Fin d → GF4`
   of exact size `(4^d)^60`.
3. **Standalone Petersen Polymatroid Theorem (`petersen_polymatroid_pair_eq_two`):**
   Via an exact denominator-4, 17-inequality `S₅`-averaged submodular certificate on the 15
   Kneser edges of `Fin 5`, any polymatroid on `Fin 15` with stars `= 3`, 4-lines `= 2`,
   and 5 induced 3-matchings `≤ 2` has every pair equal to `2`.
4. **Exact Dual Matroid Emergence on `AG(3, 4)` (`ag34_polymatroid_noncoplanar_eq_four`,
   `ag34_polymatroid_affPlane_eq_three`):**
   Using orthogonal transvections (`transv_isAut`), a single 1-step forced-line closure witness
   for nucleus lines, the Petersen certificate on `H e3 \ {O}`, and 320-line zero-cost closure,
   the normalized dual polymatroid of ANY optimal nonlinear code (`|C| = |S|^60`, `|S| ≥ 2`)
   equals `3` on every affine plane and `4` on every non-coplanar 4-tuple of `AG(3, 4)`.
5. **Exact `PG(2, 4)*` Contraction (`ag34_optimal_code_extracts_pg24`):**
   Conditioning on `42` coordinates outside `p₀ ∪ Q` extracts an exact 21-coordinate
   almost-affine code `C' ⊆ (PG24Pt → S)` of size `|S|^18` satisfying `PG24CodeSpec C'`.
-/

namespace InformationForcedAlgebra
namespace PureGraphF4Rigidity

open Finset BigOperators
open MathDiscovery.InformationGeometryCore
open MathDiscovery.CausalPolymatroidZigZag
open MathDiscovery.StorageCodeRigidity

/-! ## Section 1: Concrete 4-Element Finite Field `GF4` -/

/-- Explicit 4-element field `𝔽₄ = {0, 1, ω, ω²}` with `ω² + ω + 1 = 0`. -/
inductive GF4 : Type
  | z0 | z1 | w | w2
  deriving DecidableEq, Repr

namespace GF4

def toFin4 : GF4 → Fin 4
  | z0 => 0
  | z1 => 1
  | w  => 2
  | w2 => 3

def ofFin4 : Fin 4 → GF4
  | ⟨0, _⟩ => z0
  | ⟨1, _⟩ => z1
  | ⟨2, _⟩ => w
  | ⟨3, _⟩ => w2

def equivFin4 : GF4 ≃ Fin 4 where
  toFun := toFin4
  invFun := ofFin4
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

instance : Fintype GF4 := Fintype.ofEquiv (Fin 4) equivFin4.symm

lemma card_eq : Fintype.card GF4 = 4 := by
  rw [Fintype.card_congr equivFin4, Fintype.card_fin]

def add : GF4 → GF4 → GF4
  | z0, y  => y
  | x,  z0 => x
  | z1, z1 => z0
  | z1, w  => w2
  | z1, w2 => w
  | w,  z1 => w2
  | w,  w  => z0
  | w,  w2 => z1
  | w2, z1 => w
  | w2, w  => z1
  | w2, w2 => z0

def mul : GF4 → GF4 → GF4
  | z0, _  => z0
  | _,  z0 => z0
  | z1, y  => y
  | x,  z1 => x
  | w,  w  => w2
  | w,  w2 => z1
  | w2, w  => z1
  | w2, w2 => w

def inv : GF4 → GF4
  | z0 => z0
  | z1 => z1
  | w  => w2
  | w2 => w

instance : Zero GF4 := ⟨z0⟩
instance : One GF4 := ⟨z1⟩
instance : Add GF4 := ⟨add⟩
instance : Neg GF4 := ⟨id⟩
instance : Sub GF4 := ⟨add⟩
instance : Mul GF4 := ⟨mul⟩
instance : Inv GF4 := ⟨inv⟩

lemma zero_def : (0 : GF4) = z0 := rfl
lemma one_def : (1 : GF4) = z1 := rfl
lemma neg_def (x : GF4) : -x = x := rfl
lemma sub_def (x y : GF4) : x - y = add x y := rfl
lemma add_def (x y : GF4) : x + y = add x y := rfl
lemma mul_def (x y : GF4) : x * y = mul x y := rfl
lemma inv_def (x : GF4) : x⁻¹ = inv x := rfl

lemma add_self (x : GF4) : x + x = 0 := by cases x <;> rfl
lemma w_sq_add_w_add_one : w * w + w + 1 = 0 := rfl

instance : CommRing GF4 where
  add := add
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero := z0
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := nsmulRec
  neg := id
  zsmul := zsmulRec
  neg_add_cancel a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  sub := add
  sub_eq_add_neg a b := by cases a <;> cases b <;> rfl
  mul := mul
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one := z1
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

instance : Field GF4 where
  exists_pair_ne := ⟨z0, z1, by decide⟩
  inv := inv
  mul_inv_cancel a ha := by cases a <;> (try exact absurd rfl ha) <;> rfl
  inv_zero := rfl
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

lemma add_sq (x y : GF4) : (x + y) * (x + y) = x * x + y * y := by
  cases x <;> cases y <;> rfl

lemma cube_eq_one {x : GF4} (hx : x ≠ 0) : x * x * x = 1 := by
  cases x <;> (try exact absurd rfl hx) <;> rfl

end GF4

/-! ## Section 2: `AG(3, 4)` Non-Orthogonality Graph, Upper Bound, and `𝔽₄^d` Attainment -/

/-- Points of `AG(3, 4)` represented as triples `(a, b, c) ∈ 𝔽₄³`, embedded into `𝔽₄⁴`
via `(a, b, c) ↦ (a, b, c, 1 + a + b + c)` on the hyperplane `∑ x_k = 1`. -/
abbrev AG34Pt := GF4 × GF4 × GF4

/-- Vector addition and scalar multiplication on `AG34Pt = 𝔽₄³`. -/
def vadd (u v : AG34Pt) : AG34Pt := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
def vsmul (t : GF4) (u : AG34Pt) : AG34Pt := (t * u.1, t * u.2.1, t * u.2.2)

/-- Coordinate embedding `AG(3, 4) ↪ 𝔽₄⁴` onto `{v ∈ 𝔽₄⁴ : v₀ + v₁ + v₂ + v₃ = 1}`. -/
def emb (v : AG34Pt) : Fin 4 → GF4
  | ⟨0, _⟩ => v.1
  | ⟨1, _⟩ => v.2.1
  | ⟨2, _⟩ => v.2.2
  | ⟨3, _⟩ => 1 + v.1 + v.2.1 + v.2.2

/-- Symmetric dot product on `AG(3, 4) ↪ 𝔽₄⁴`. -/
def dot (u v : AG34Pt) : GF4 :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2 +
    (1 + u.1 + u.2.1 + u.2.2) * (1 + v.1 + v.2.1 + v.2.2)

lemma dot_eq_sum (u v : AG34Pt) : dot u v = ∑ k : Fin 4, emb u k * emb v k := by
  rw [Fin.sum_univ_four]
  simp only [dot, emb]

lemma dot_comm (u v : AG34Pt) : dot u v = dot v u := by
  simp only [dot]; ring

lemma dot_self (u : AG34Pt) : dot u u = 1 := by
  rcases u with ⟨a, b, c⟩
  simp only [dot]
  cases a <;> cases b <;> cases c <;> rfl

lemma card_AG34Pt : Fintype.card AG34Pt = 64 := by
  simp [AG34Pt, GF4.card_eq]

/-- The canonical 64-vertex, 47-regular simple undirected non-orthogonality graph on `AG(3, 4)`:
`u ~ v ↔ u ≠ v ∧ u · v ≠ 0`. -/
def ag34Graph : SimpleGraph AG34Pt where
  Adj u v := u ≠ v ∧ dot u v ≠ 0
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [dot_comm]; exact h.2⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

instance : DecidableRel ag34Graph.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ dot u v ≠ 0))

/-- Standard recoverability predicate for a (possibly nonlinear) storage / guessing code
`C ⊆ (V → S)` on a simple graph `G`. -/
def IsRecoverableCode {V S : Type*} (G : SimpleGraph V) (C : Finset (V → S)) : Prop :=
  ∀ v : V, ∀ c₁ ∈ C, ∀ c₂ ∈ C, (∀ u : V, G.Adj u v → c₁ u = c₂ u) → c₁ v = c₂ v

/-- The 4 standard basis points of `AG(3, 4)`: `(1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1)`. -/
def stdBasisSet : Finset AG34Pt :=
  {(1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 0, 0)}

lemma stdBasisSet_card : stdBasisSet.card = 4 := by decide

lemma stdBasisSet_indep : ∀ u ∈ stdBasisSet, ∀ v ∈ stdBasisSet, ¬ ag34Graph.Adj u v := by
  decide

/-- **Universal Nonlinear Upper Bound:** For EVERY finite alphabet `S` and EVERY (possibly
nonlinear) recoverable code `C ⊆ (AG34Pt → S)` on `ag34Graph`, `|C| ≤ |S|^60`. -/
theorem ag34_card_le_pow_60 {S : Type*} [Fintype S] [DecidableEq S]
    (C : Finset (AG34Pt → S)) (hrec : IsRecoverableCode ag34Graph C) :
    C.card ≤ (Fintype.card S) ^ 60 := by
  let F : Finset AG34Pt := Finset.univ \ stdBasisSet
  have hF_card : F.card = 60 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      card_AG34Pt, stdBasisSet_card]
  have hinj : Set.InjOn (fun (c : AG34Pt → S) (x : F) => c x.1) (C : Set (AG34Pt → S)) := by
    intro c₁ hc₁ c₂ hc₂ heq
    have hF_eq : ∀ u ∈ F, c₁ u = c₂ u := fun u hu => congrFun heq ⟨u, hu⟩
    funext v
    by_cases hv : v ∈ stdBasisSet
    · refine hrec v c₁ hc₁ c₂ hc₂ (fun u huv => hF_eq u ?_)
      simp only [F, Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro hu
      exact stdBasisSet_indep u hu v hv huv
    · exact hF_eq v (by simp [F, hv])
  calc C.card
      = (C.image (fun (c : AG34Pt → S) (x : F) => c x.1)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (F → S) := Finset.card_le_univ _
    _ = (Fintype.card S) ^ F.card := by simp
    _ = (Fintype.card S) ^ 60 := by rw [hF_card]

/-- Explicit `𝔽₄^d`-linear encoder on `ag34Graph` parametrized by the 60 non-basis coordinates. -/
def ag34LinearEncode (d : ℕ) (free : ({x : AG34Pt // x ∉ stdBasisSet}) → (Fin d → GF4)) :
    AG34Pt → (Fin d → GF4) :=
  fun v j =>
    if hv0 : v = (1, 0, 0) then ∑ x : {x : AG34Pt // x ∉ stdBasisSet}, emb x.1 0 * free x j
    else if hv1 : v = (0, 1, 0) then ∑ x : {x : AG34Pt // x ∉ stdBasisSet}, emb x.1 1 * free x j
    else if hv2 : v = (0, 0, 1) then ∑ x : {x : AG34Pt // x ∉ stdBasisSet}, emb x.1 2 * free x j
    else if hv3 : v = (0, 0, 0) then ∑ x : {x : AG34Pt // x ∉ stdBasisSet}, emb x.1 3 * free x j
    else free ⟨v, by
      simp only [stdBasisSet, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hv0, hv1, hv2, hv3⟩⟩ j

lemma ag34LinearEncode_free (d : ℕ)
    (free : ({x : AG34Pt // x ∉ stdBasisSet}) → (Fin d → GF4))
    (x : {x : AG34Pt // x ∉ stdBasisSet}) :
    ag34LinearEncode d free x.1 = free x := by
  have hx := x.2
  simp only [stdBasisSet, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  rcases hx with ⟨h0, h1, h2, h3⟩
  funext j
  simp only [ag34LinearEncode, h0, h1, h2, h3, ↓reduceDIte]

lemma ag34LinearEncode_inj (d : ℕ) : Function.Injective (ag34LinearEncode d) := by
  intro f₁ f₂ heq
  funext x
  rw [← ag34LinearEncode_free d f₁ x, ← ag34LinearEncode_free d f₂ x, heq]

lemma ag34LinearEncode_parity (d : ℕ)
    (free : ({x : AG34Pt // x ∉ stdBasisSet}) → (Fin d → GF4))
    (k : Fin 4) (j : Fin d) :
    ∑ v : AG34Pt, emb v k * ag34LinearEncode d free v j = 0 := by
  have hsplit : ∑ v : AG34Pt, emb v k * ag34LinearEncode d free v j =
      (∑ v ∈ stdBasisSet, emb v k * ag34LinearEncode d free v j) +
      (∑ v ∈ Finset.univ \ stdBasisSet, emb v k * ag34LinearEncode d free v j) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    congr 1
    ext v; simp
  rw [hsplit]
  have hfree_sum :
      (∑ v ∈ Finset.univ \ stdBasisSet, emb v k * ag34LinearEncode d free v j) =
      ∑ x : {x : AG34Pt // x ∉ stdBasisSet}, emb x.1 k * free x j := by
    rw [← Finset.sum_attach (Finset.univ \ stdBasisSet)]
    refine Finset.sum_equiv
      (Equiv.subtypeEquivRight (fun v => by simp))
      (fun _ => by simp) (fun v _ => ?_)
    have hv : v.1 ∉ stdBasisSet := (Finset.mem_sdiff.mp v.2).2
    have hEq := congrFun (ag34LinearEncode_free d free ⟨v.1, hv⟩) j
    exact congrArg (emb v.1 k * ·) hEq
  have hstd : (∑ v ∈ stdBasisSet, emb v k * ag34LinearEncode d free v j) =
      ∑ x : {x : AG34Pt // x ∉ stdBasisSet}, emb x.1 k * free x j := by
    have hsum_std : ∀ g : AG34Pt → GF4,
        (∑ v ∈ stdBasisSet, g v) = g (1, 0, 0) + g (0, 1, 0) + g (0, 0, 1) + g (0, 0, 0) := by
      intro g
      have hne : (1, 0, 0) ∉ ({(0, 1, 0), (0, 0, 1), (0, 0, 0)} : Finset AG34Pt) ∧
          (0, 1, 0) ∉ ({(0, 0, 1), (0, 0, 0)} : Finset AG34Pt) ∧
          (0, 0, 1) ∉ ({(0, 0, 0)} : Finset AG34Pt) := by decide
      simp only [stdBasisSet, Finset.sum_insert hne.1, Finset.sum_insert hne.2.1,
        Finset.sum_insert hne.2.2, Finset.sum_singleton, add_assoc]
    rw [hsum_std]
    have hne10 : (0, 1, 0) ≠ ((1, 0, 0) : AG34Pt) := by decide
    have hne20 : (0, 0, 1) ≠ ((1, 0, 0) : AG34Pt) := by decide
    have hne21 : (0, 0, 1) ≠ ((0, 1, 0) : AG34Pt) := by decide
    have hne30 : (0, 0, 0) ≠ ((1, 0, 0) : AG34Pt) := by decide
    have hne31 : (0, 0, 0) ≠ ((0, 1, 0) : AG34Pt) := by decide
    have hne32 : (0, 0, 0) ≠ ((0, 0, 1) : AG34Pt) := by decide
    match k with
    | ⟨0, _⟩ =>
      have h0 : emb (1, 0, 0) ⟨0, by decide⟩ = 1 := rfl
      have h1 : emb (0, 1, 0) ⟨0, by decide⟩ = 0 := rfl
      have h2 : emb (0, 0, 1) ⟨0, by decide⟩ = 0 := rfl
      have h3 : emb (0, 0, 0) ⟨0, by decide⟩ = 0 := rfl
      rw [h0, h1, h2, h3, one_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]
      simp only [ag34LinearEncode, ↓reduceDIte]
      rfl
    | ⟨1, _⟩ =>
      have h0 : emb (1, 0, 0) ⟨1, by decide⟩ = 0 := rfl
      have h1 : emb (0, 1, 0) ⟨1, by decide⟩ = 1 := rfl
      have h2 : emb (0, 0, 1) ⟨1, by decide⟩ = 0 := rfl
      have h3 : emb (0, 0, 0) ⟨1, by decide⟩ = 0 := rfl
      rw [h0, h1, h2, h3, zero_mul, one_mul, zero_mul, zero_mul, zero_add, add_zero, add_zero]
      simp only [ag34LinearEncode, hne10, ↓reduceDIte]
      rfl
    | ⟨2, _⟩ =>
      have h0 : emb (1, 0, 0) ⟨2, by decide⟩ = 0 := rfl
      have h1 : emb (0, 1, 0) ⟨2, by decide⟩ = 0 := rfl
      have h2 : emb (0, 0, 1) ⟨2, by decide⟩ = 1 := rfl
      have h3 : emb (0, 0, 0) ⟨2, by decide⟩ = 0 := rfl
      rw [h0, h1, h2, h3, zero_mul, zero_mul, one_mul, zero_mul, zero_add, zero_add, add_zero]
      simp only [ag34LinearEncode, hne20, hne21, ↓reduceDIte]
      rfl
    | ⟨3, _⟩ =>
      have h0 : emb (1, 0, 0) ⟨3, by decide⟩ = 0 := rfl
      have h1 : emb (0, 1, 0) ⟨3, by decide⟩ = 0 := rfl
      have h2 : emb (0, 0, 1) ⟨3, by decide⟩ = 0 := rfl
      have h3 : emb (0, 0, 0) ⟨3, by decide⟩ = 1 := rfl
      rw [h0, h1, h2, h3, zero_mul, zero_mul, zero_mul, one_mul, zero_add, zero_add, zero_add]
      simp only [ag34LinearEncode, hne30, hne31, hne32, ↓reduceDIte]
      rfl
  rw [hstd, hfree_sum]
  exact GF4.add_self _

/-- Explicit `𝔽₄^d`-linear recoverable code on `ag34Graph`. -/
def ag34LinearCode (d : ℕ) : Finset (AG34Pt → (Fin d → GF4)) :=
  Finset.univ.image (ag34LinearEncode d)

lemma ag34LinearCode_recoverable (d : ℕ) :
    IsRecoverableCode ag34Graph (ag34LinearCode d) := by
  intro v c₁ hc₁ c₂ hc₂ hnbr
  rcases Finset.mem_image.mp hc₁ with ⟨f₁, _, rfl⟩
  rcases Finset.mem_image.mp hc₂ with ⟨f₂, _, rfl⟩
  have hrec_eq : ∀ (f : ({x : AG34Pt // x ∉ stdBasisSet}) → (Fin d → GF4)) (j : Fin d),
      ag34LinearEncode d f v j =
        ∑ u ∈ Finset.univ.filter (fun u => ag34Graph.Adj u v),
          dot u v * ag34LinearEncode d f u j := by
    intro f j
    have hzero : ∑ u : AG34Pt, dot u v * ag34LinearEncode d f u j = 0 := by
      simp_rw [dot_eq_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun k _ => ?_)
      have hcomm : ∀ u : AG34Pt, emb u k * emb v k * ag34LinearEncode d f u j =
          emb v k * (emb u k * ag34LinearEncode d f u j) := fun u => by ring
      simp_rw [hcomm, ← Finset.mul_sum, ag34LinearEncode_parity d f k j, mul_zero]
    have hsplit : ∑ u : AG34Pt, dot u v * ag34LinearEncode d f u j =
        dot v v * ag34LinearEncode d f v j +
        ∑ u ∈ Finset.univ.erase v, dot u v * ag34LinearEncode d f u j :=
      (Finset.add_sum_erase Finset.univ (fun u => dot u v * ag34LinearEncode d f u j)
        (Finset.mem_univ v)).symm
    rw [hsplit, dot_self, one_mul] at hzero
    have hfilt : ∑ u ∈ Finset.univ.erase v, dot u v * ag34LinearEncode d f u j =
        ∑ u ∈ Finset.univ.filter (fun u => ag34Graph.Adj u v),
          dot u v * ag34LinearEncode d f u j := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro u hu
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hu).2.1, Finset.mem_univ u⟩
      · intro u hu hnot
        have hne : u ≠ v := (Finset.mem_erase.mp hu).1
        have hdot0 : dot u v = 0 := by
          by_contra hnz
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne, hnz⟩)
        rw [hdot0, zero_mul]
    rw [hfilt] at hzero
    have hadd := congrArg (fun z => ag34LinearEncode d f v j + z) hzero
    rw [← add_assoc, GF4.add_self, zero_add, add_zero] at hadd
    exact hadd.symm
  funext j
  rw [hrec_eq f₁ j, hrec_eq f₂ j]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  rw [hnbr u (Finset.mem_filter.mp hu).2]

lemma ag34LinearCode_card (d : ℕ) :
    (ag34LinearCode d).card = (Fintype.card (Fin d → GF4)) ^ 60 := by
  rw [ag34LinearCode, Finset.card_image_of_injective _ (ag34LinearEncode_inj d), Finset.card_univ]
  have hsub : Fintype.card {x : AG34Pt // x ∉ stdBasisSet} = 60 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, card_AG34Pt, stdBasisSet_card]
  rw [Fintype.card_fun, hsub]

/-- **Exact `𝔽₄^d` Attainment:** For every `d : ℕ`, there is a recoverable code on `ag34Graph`
over an alphabet of size `4^d` attaining the exact ceiling `(4^d)^60`. -/
theorem ag34_pow4_attainment (d : ℕ) :
    ∃ C : Finset (AG34Pt → (Fin d → GF4)),
      IsRecoverableCode ag34Graph C ∧
      C.card = (Fintype.card (Fin d → GF4)) ^ 60 :=
  ⟨ag34LinearCode d, ag34LinearCode_recoverable d, ag34LinearCode_card d⟩

/-! ## Section 3: Orthogonal Transvections and Transitivity on `AG(3, 4)` -/

/-- Isotropic vectors `u ∈ 𝔽₄⁴` with `u₀ + u₁ + u₂ + u₃ = 0` (so `u · u = 0`),
represented by `(u₀, u₁, u₂)` with `u₃ = u₀ + u₁ + u₂`. -/
abbrev IsoVec := GF4 × GF4 × GF4

def isoEmb (u : IsoVec) : Fin 4 → GF4
  | ⟨0, _⟩ => u.1
  | ⟨1, _⟩ => u.2.1
  | ⟨2, _⟩ => u.2.2
  | ⟨3, _⟩ => u.1 + u.2.1 + u.2.2

def isoDot (u : IsoVec) (x : AG34Pt) : GF4 :=
  u.1 * x.1 + u.2.1 * x.2.1 + u.2.2 * x.2.2 +
    (u.1 + u.2.1 + u.2.2) * (1 + x.1 + x.2.1 + x.2.2)

/-- Orthogonal transvection `T_u(x) = x + (u · x) u` on `AG(3, 4)`. -/
def transvFun (u : IsoVec) (x : AG34Pt) : AG34Pt :=
  let d := isoDot u x
  (x.1 + d * u.1, x.2.1 + d * u.2.1, x.2.2 + d * u.2.2)

lemma isoDot_self (u : IsoVec) :
    u.1 * u.1 + u.2.1 * u.2.1 + u.2.2 * u.2.2 +
      (u.1 + u.2.1 + u.2.2) * (u.1 + u.2.1 + u.2.2) = 0 := by
  rcases u with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> rfl

lemma emb_transvFun (u : IsoVec) (x : AG34Pt) (k : Fin 4) :
    emb (transvFun u x) k = emb x k + isoDot u x * isoEmb u k := by
  fin_cases k
  · rfl
  · rfl
  · rfl
  · simp only [emb, transvFun, isoEmb]
    set d := isoDot u x
    rcases x with ⟨x0, x1, x2⟩
    rcases u with ⟨u0, u1, u2⟩
    ring

lemma isoDot_transvFun (u : IsoVec) (x : AG34Pt) :
    isoDot u (transvFun u x) = isoDot u x := by
  have h : isoDot u (transvFun u x) = ∑ k : Fin 4, isoEmb u k * emb (transvFun u x) k := by
    rw [Fin.sum_univ_four]; simp only [isoDot, isoEmb, emb, transvFun]
  have hx : isoDot u x = ∑ k : Fin 4, isoEmb u k * emb x k := by
    rw [Fin.sum_univ_four]; simp only [isoDot, isoEmb, emb]
  rw [h, hx]
  have hsum : ∑ k : Fin 4, isoEmb u k * emb (transvFun u x) k =
      (∑ k : Fin 4, isoEmb u k * emb x k) +
        isoDot u x * (∑ k : Fin 4, isoEmb u k * isoEmb u k) := by
    simp_rw [emb_transvFun, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro k _; ring
  rw [hsum]
  have h0 : ∑ k : Fin 4, isoEmb u k * isoEmb u k = 0 := by
    rw [Fin.sum_univ_four]; exact isoDot_self u
  rw [h0, mul_zero, add_zero]

lemma transvFun_invol (u : IsoVec) (x : AG34Pt) : transvFun u (transvFun u x) = x := by
  have hd := isoDot_transvFun u x
  rcases x with ⟨x0, x1, x2⟩
  simp only [transvFun] at hd ⊢
  rw [hd]
  ext <;> dsimp only
  · rw [add_assoc, GF4.add_self, add_zero]
  · rw [add_assoc, GF4.add_self, add_zero]
  · rw [add_assoc, GF4.add_self, add_zero]

/-- `transv u` as an involutive permutation of `AG(3, 4)`. -/
def transv (u : IsoVec) : Equiv.Perm AG34Pt where
  toFun := transvFun u
  invFun := transvFun u
  left_inv := transvFun_invol u
  right_inv := transvFun_invol u

lemma dot_transv (u : IsoVec) (x y : AG34Pt) : dot (transv u x) (transv u y) = dot x y := by
  rw [dot_eq_sum, dot_eq_sum]
  have h1 : ∀ k : Fin 4, emb (transv u x) k * emb (transv u y) k =
      emb x k * emb y k +
      isoDot u x * (isoEmb u k * emb y k) +
      isoDot u y * (isoEmb u k * emb x k) +
      (isoDot u x * isoDot u y) * (isoEmb u k * isoEmb u k) := by
    intro k; change emb (transvFun u x) k * emb (transvFun u y) k = _
    rw [emb_transvFun, emb_transvFun]; ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdx : ∑ k : Fin 4, isoEmb u k * emb x k = isoDot u x := by
    rw [Fin.sum_univ_four]; simp only [isoDot, isoEmb, emb]
  have hdy : ∑ k : Fin 4, isoEmb u k * emb y k = isoDot u y := by
    rw [Fin.sum_univ_four]; simp only [isoDot, isoEmb, emb]
  have h0 : ∑ k : Fin 4, isoEmb u k * isoEmb u k = 0 := by
    rw [Fin.sum_univ_four]; exact isoDot_self u
  rw [hdx, hdy, h0, mul_zero, add_zero]
  have hmul : isoDot u x * isoDot u y = isoDot u y * isoDot u x := mul_comm _ _
  rw [add_assoc, ← hmul, GF4.add_self, add_zero]

lemma transv_adj (u : IsoVec) (x y : AG34Pt) :
    ag34Graph.Adj (transv u x) (transv u y) ↔ ag34Graph.Adj x y := by
  simp only [ag34Graph, dot_transv, (transv u).injective.ne_iff]

/-- Explicit 2-transvection formula mapping `e₃ = (0, 0, 0)` to any `v : AG34Pt`. -/
def reachE3 (v : AG34Pt) : IsoVec × IsoVec :=
  let s := v.1 + v.2.1 + v.2.2
  if s ≠ 0 then
    ((s * v.1, s * v.2.1, s * v.2.2), (0, 0, 0))
  else if v = (0, 0, 0) then
    ((0, 0, 0), (0, 0, 0))
  else
    let u2 : IsoVec :=
      if (transvFun (1, 0, 0) v).1 + (transvFun (1, 0, 0) v).2.1 + (transvFun (1, 0, 0) v).2.2 ≠ 0
      then (1, 0, 0)
      else if (transvFun (0, 1, 0) v).1 + (transvFun (0, 1, 0) v).2.1 + (transvFun (0, 1, 0) v).2.2 ≠ 0
      then (0, 1, 0)
      else (0, 0, 1)
    let vp := transvFun u2 v
    let sp := vp.1 + vp.2.1 + vp.2.2
    ((sp * vp.1, sp * vp.2.1, sp * vp.2.2), u2)

lemma reachE3_spec (v : AG34Pt) :
    transv (reachE3 v).2 (transv (reachE3 v).1 (0, 0, 0)) = v := by
  rcases v with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> rfl

/-- Graph automorphism mapping `(0, 0, 0)` to `v`. -/
def autFromE3 (v : AG34Pt) : Equiv.Perm AG34Pt :=
  (transv (reachE3 v).1).trans (transv (reachE3 v).2)

lemma autFromE3_apply_zero (v : AG34Pt) : autFromE3 v (0, 0, 0) = v :=
  reachE3_spec v

lemma autFromE3_dot (v x y : AG34Pt) : dot (autFromE3 v x) (autFromE3 v y) = dot x y := by
  simp only [autFromE3, Equiv.trans_apply, dot_transv]

lemma autFromE3_adj (v x y : AG34Pt) :
    ag34Graph.Adj (autFromE3 v x) (autFromE3 v y) ↔ ag34Graph.Adj x y := by
  simp only [ag34Graph, autFromE3_dot, (autFromE3 v).injective.ne_iff]

/-! ## Section 4: Standalone Petersen Polymatroid Theorem (17-Inequality `S₅` Certificate) -/

/-- The 15 edges of the Petersen graph `KG(5, 2)` encoded as ordered pairs of disjoint ordered pairs
in `Fin 5`: `((a, b), (c, d))` with `a < b`, `c < d`, `a < c`, and `{a,b} ∩ {c,d} = ∅`. -/
def kneserTuple : Fin 15 → (Fin 5 × Fin 5) × (Fin 5 × Fin 5)
  | ⟨0, _⟩  => ((0, 1), (2, 3))
  | ⟨1, _⟩  => ((0, 1), (2, 4))
  | ⟨2, _⟩  => ((0, 1), (3, 4))
  | ⟨3, _⟩  => ((0, 2), (1, 3))
  | ⟨4, _⟩  => ((0, 2), (1, 4))
  | ⟨5, _⟩  => ((0, 2), (3, 4))
  | ⟨6, _⟩  => ((0, 3), (1, 2))
  | ⟨7, _⟩  => ((0, 3), (1, 4))
  | ⟨8, _⟩  => ((0, 3), (2, 4))
  | ⟨9, _⟩  => ((0, 4), (1, 2))
  | ⟨10, _⟩ => ((0, 4), (1, 3))
  | ⟨11, _⟩ => ((0, 4), (2, 3))
  | ⟨12, _⟩ => ((1, 2), (3, 4))
  | ⟨13, _⟩ => ((1, 3), (2, 4))
  | ⟨14, _⟩ => ((1, 4), (2, 3))

/-- Canonical lookup from 4 vertices `(a, b, c, d)` of `Fin 5` to the Kneser edge `{{a,b},{c,d}}`. -/
def kneserLookup (a b c d : Fin 5) : Fin 15 :=
  let p1 : Fin 5 × Fin 5 := if a ≤ b then (a, b) else (b, a)
  let p2 : Fin 5 × Fin 5 := if c ≤ d then (c, d) else (d, c)
  let q : (Fin 5 × Fin 5) × (Fin 5 × Fin 5) :=
    if p1.1 < p2.1 ∨ (p1.1 = p2.1 ∧ p1.2 ≤ p2.2) then (p1, p2) else (p2, p1)
  match q with
  | ((0, 1), (2, 3)) => 0
  | ((0, 1), (2, 4)) => 1
  | ((0, 1), (3, 4)) => 2
  | ((0, 2), (1, 3)) => 3
  | ((0, 2), (1, 4)) => 4
  | ((0, 2), (3, 4)) => 5
  | ((0, 3), (1, 2)) => 6
  | ((0, 3), (1, 4)) => 7
  | ((0, 3), (2, 4)) => 8
  | ((0, 4), (1, 2)) => 9
  | ((0, 4), (1, 3)) => 10
  | ((0, 4), (2, 3)) => 11
  | ((1, 2), (3, 4)) => 12
  | ((1, 3), (2, 4)) => 13
  | ((1, 4), (2, 3)) => 14
  | _ => 0

/-- The unordered pair-of-pairs set `{{a, b}, {c, d}}` represented by `i : Fin 15`. -/
def kneserSet (i : Fin 15) : Finset (Finset (Fin 5)) :=
  let t := kneserTuple i
  {{t.1.1, t.1.2}, {t.2.1, t.2.2}}

lemma kneserSet_injective : Function.Injective kneserSet := by decide

lemma kneserSet_lookup (a b c d : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    kneserSet (kneserLookup a b c d) = {{a, b}, {c, d}} := by
  revert a b c d hab hac had hbc hbd hcd
  decide

lemma kneserTuple_disj (i : Fin 15) :
    let t := kneserTuple i
    t.1.1 ≠ t.1.2 ∧ t.1.1 ≠ t.2.1 ∧ t.1.1 ≠ t.2.2 ∧
    t.1.2 ≠ t.2.1 ∧ t.1.2 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  fin_cases i <;> decide

/-- `S₅` action on the 15 Kneser edges of `Fin 5`. -/
def kneserActFun (σ : Equiv.Perm (Fin 5)) (i : Fin 15) : Fin 15 :=
  let t := kneserTuple i
  kneserLookup (σ t.1.1) (σ t.1.2) (σ t.2.1) (σ t.2.2)

lemma kneserSet_act (σ : Equiv.Perm (Fin 5)) (i : Fin 15) :
    kneserSet (kneserActFun σ i) = (kneserSet i).image (Finset.image σ) := by
  rcases kneserTuple_disj i with ⟨h1, h2, h3, h4, h5, h6⟩
  have hL := kneserSet_lookup (σ (kneserTuple i).1.1) (σ (kneserTuple i).1.2)
    (σ (kneserTuple i).2.1) (σ (kneserTuple i).2.2)
    (σ.injective.ne h1) (σ.injective.ne h2) (σ.injective.ne h3)
    (σ.injective.ne h4) (σ.injective.ne h5) (σ.injective.ne h6)
  rw [kneserActFun, hL]
  simp only [kneserSet, Finset.image_insert, Finset.image_singleton]

lemma kneserActFun_mul (τ σ : Equiv.Perm (Fin 5)) (i : Fin 15) :
    kneserActFun (τ * σ) i = kneserActFun τ (kneserActFun σ i) := by
  apply kneserSet_injective
  rw [kneserSet_act, kneserSet_act, kneserSet_act, Finset.image_image]
  refine Finset.image_congr (fun s _ => ?_)
  simp [Finset.image_image]

lemma kneserActFun_one (i : Fin 15) : kneserActFun 1 i = i := by
  apply kneserSet_injective
  rw [kneserSet_act]
  have h1 : (Finset.image (1 : Equiv.Perm (Fin 5))) = id := by
    funext s; ext x; simp
  rw [h1, Finset.image_id]

/-- `S₅` action as a permutation of `Fin 15`. -/
def kneserAct (σ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 15) where
  toFun := kneserActFun σ
  invFun := kneserActFun σ⁻¹
  left_inv i := by rw [← kneserActFun_mul, inv_mul_cancel, kneserActFun_one]
  right_inv i := by rw [← kneserActFun_mul, mul_inv_cancel, kneserActFun_one]

lemma kneserSet_kneserAct (σ : Equiv.Perm (Fin 5)) (i : Fin 15) :
    kneserSet (kneserAct σ i) = (kneserSet i).image (Finset.image σ) :=
  kneserSet_act σ i

/-- Computable inverse lookup for a bijection `f : Fin 5 → Fin 5`. -/
def inv5 (f : Fin 5 → Fin 5) (y : Fin 5) : Fin 5 :=
  if f 0 = y then 0
  else if f 1 = y then 1
  else if f 2 = y then 2
  else if f 3 = y then 3
  else 4

/-- Computable constructor for a concrete `Equiv.Perm (Fin 5)` from 5 images. -/
def mkPerm5 (f : Fin 5 → Fin 5)
    (hinv : (∀ x : Fin 5, inv5 f (f x) = x) ∧ (∀ y : Fin 5, f (inv5 f y) = y)) :
    Equiv.Perm (Fin 5) where
  toFun := f
  invFun := inv5 f
  left_inv := hinv.1
  right_inv := hinv.2

/-- The `S₅`-summed polymatroid `hBar(A) = ∑_{σ ∈ S₅} h(σ(A))` on `Fin 15`. -/
def petersenSum (h : Finset (Fin 15) → ℝ) (A : Finset (Fin 15)) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 5), h (A.image (kneserAct σ))

lemma petersenSum_isPolymatroid {h : Finset (Fin 15) → ℝ} (hh : IsPolymatroid h) :
    IsPolymatroid (petersenSum h) where
  empty_eq := by
    simp only [petersenSum, Finset.image_empty, hh.empty_eq, Finset.sum_const_zero]
  mono {A B} hAB := by
    refine Finset.sum_le_sum (fun σ _ => hh.mono (Finset.image_subset_image hAB))
  submod A B := by
    simp only [petersenSum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun σ _ => ?_)
    have hu : (A ∪ B).image (kneserAct σ) = A.image (kneserAct σ) ∪ B.image (kneserAct σ) :=
      Finset.image_union _ _
    have hi : (A ∩ B).image (kneserAct σ) = A.image (kneserAct σ) ∩ B.image (kneserAct σ) :=
      Finset.image_inter _ _ (kneserAct σ).injective
    rw [hu, hi]
    exact hh.submod _ _

lemma petersenSum_image_eq (h : Finset (Fin 15) → ℝ) (σ : Equiv.Perm (Fin 5))
    (A : Finset (Fin 15)) :
    petersenSum h (A.image (kneserAct σ)) = petersenSum h A := by
  unfold petersenSum
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ (fun τ => ?_)
  congr 1
  rw [Finset.image_image]
  refine Finset.image_congr (fun i _ => ?_)
  exact (kneserActFun_mul τ σ i).symm

private lemma petersen_cert_algebra
    {N v0 v1 v2 v3 v4 v5 v6 v8 v10 v11 v15 v17 v19 v20 v21 v29 v33 v35 v36 v83 v84 : ℝ}
    (hH_empty : v0 = 0) (hH_star : v3 = 3 * N) (hH_line : v83 = 2 * N) (hH_match : v19 ≤ 2 * N)
    (s1 : v0 + v2 ≤ v1 + v1)
    (s2 : v1 + v3 ≤ v2 + v2)
    (s3 : v1 + v6 ≤ v4 + v5)
    (s4 : v1 + v20 ≤ v5 + v5)
    (s5 : v2 + v11 ≤ v6 + v10)
    (s6 : v2 + v29 ≤ v6 + v10)
    (s7 : v4 + v21 ≤ v19 + v20)
    (s8 : v6 + v36 ≤ v21 + v33)
    (s9 : v6 + v17 ≤ v11 + v15)
    (s10 : v10 + v84 ≤ v29 + v83)
    (s11 : v20 + v35 ≤ v29 + v33)
    (m1 : v3 ≤ v8) (m2 : v8 ≤ v17) (m3 : v8 ≤ v35)
    (m4 : v10 ≤ v83) (m5 : v15 ≤ v36) (m6 : v33 ≤ v84) :
    2 * N ≤ v5 := by
  have hc1 : 4 * (v0 + v2) + 5 * (v1 + v3) + 2 * (v1 + v6) + 1 * (v1 + v20) ≤
      4 * (v1 + v1) + 5 * (v2 + v2) + 2 * (v4 + v5) + 1 * (v5 + v5) := by linarith [s1, s2, s3, s4]
  have hc2 : 2 * (v2 + v11) + 4 * (v2 + v29) + 2 * (v4 + v21) + 2 * (v6 + v36) ≤
      2 * (v6 + v10) + 4 * (v6 + v10) + 2 * (v19 + v20) + 2 * (v21 + v33) := by linarith [s5, s6, s7, s8]
  have hc3 : 2 * (v6 + v17) + 3 * (v10 + v84) + 1 * (v20 + v35) ≤
      2 * (v11 + v15) + 3 * (v29 + v83) + 1 * (v29 + v33) := by linarith [s9, s10, s11]
  have hc4 : 3 * v3 + 2 * v8 + 1 * v8 + 3 * v10 + 2 * v15 + 3 * v33 ≤
      3 * v8 + 2 * v17 + 1 * v35 + 3 * v83 + 2 * v36 + 3 * v84 := by linarith [m1, m2, m3, m4, m5, m6]
  have hc12 : 4 * v0 + 8 * v1 + 10 * v2 + 5 * v3 + 2 * v4 + 4 * v6 + 2 * v11 + 4 * v29 + 1 * v20 + 2 * v21 + 2 * v36 ≤
      8 * v1 + 10 * v2 + 2 * v4 + 4 * v5 + 6 * v6 + 6 * v10 + 2 * v19 + 2 * v20 + 2 * v21 + 2 * v33 := by
    linarith [hc1, hc2]
  have hc34 : 3 * v3 + 2 * v6 + 3 * v8 + 6 * v10 + 2 * v15 + 2 * v17 + 1 * v20 + 3 * v33 + 1 * v35 + 3 * v84 ≤
      3 * v8 + 2 * v11 + 2 * v15 + 2 * v17 + 4 * v29 + 1 * v33 + 1 * v35 + 2 * v36 + 6 * v83 + 3 * v84 := by
    linarith [hc3, hc4]
  linarith [hc12, hc34, hH_empty, hH_star, hH_line, hH_match]

private lemma sum_eq_const_of_le {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℝ) (c : ℝ)
    (hle : ∀ x, f x ≤ c)
    (hge : c * (Fintype.card α : ℝ) ≤ ∑ x, f x) :
    ∀ x, f x = c := by
  intro x
  by_contra hne
  have hlt : f x < c := lt_of_le_of_ne (hle x) hne
  have h1 : ∑ y ∈ Finset.univ.erase x, f y ≤ ∑ _y ∈ Finset.univ.erase x, c :=
    Finset.sum_le_sum (fun y _ => hle y)
  have h2 : f x + ∑ y ∈ Finset.univ.erase x, f y = ∑ y, f y :=
    Finset.add_sum_erase Finset.univ f (Finset.mem_univ x)
  have h3 : c + ∑ _y ∈ Finset.univ.erase x, c = ∑ _y : α, c :=
    Finset.add_sum_erase Finset.univ (fun _ => c) (Finset.mem_univ x)
  have h4 : ∑ _y : α, c = c * (Fintype.card α : ℝ) := by simp [mul_comm]
  linarith

/-- **Standalone Petersen Polymatroid Theorem:**
Any polymatroid `h : Finset (Fin 15) → ℝ` with `h(star) = 3`, `h(line4) = 2`,
`h(matching3) ≤ 2`, and `h(pair) ≤ 2` on all `S₅`-orbits of stars, 4-lines, 3-matchings,
and distance-2 pairs satisfies `h({a, b}) = 2` on EVERY distance-2 pair `{a, b}`! -/
theorem petersen_polymatroid_dist2_eq_two
    (h : Finset (Fin 15) → ℝ) (hh : IsPolymatroid h)
    (hstar : ∀ σ : Equiv.Perm (Fin 5), h (({0, 1, 2} : Finset (Fin 15)).image (kneserAct σ)) = 3)
    (hline : ∀ σ : Equiv.Perm (Fin 5), h (({2, 5, 6, 9} : Finset (Fin 15)).image (kneserAct σ)) = 2)
    (hmatch : ∀ σ : Equiv.Perm (Fin 5), h (({0, 3, 6} : Finset (Fin 15)).image (kneserAct σ)) ≤ 2)
    (hpair_le : ∀ σ : Equiv.Perm (Fin 5), h (({1, 3} : Finset (Fin 15)).image (kneserAct σ)) ≤ 2) :
    ∀ σ : Equiv.Perm (Fin 5), h (({1, 3} : Finset (Fin 15)).image (kneserAct σ)) = 2 := by
  let H := petersenSum h
  have hH : IsPolymatroid H := petersenSum_isPolymatroid hh
  let N : ℝ := (Fintype.card (Equiv.Perm (Fin 5)) : ℝ)
  have hH_empty : H ∅ = 0 := hH.empty_eq
  have hH_star : H {0, 1, 2} = 3 * N := by
    simp only [H, petersenSum, hstar, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
    ring
  have hH_line : H {2, 5, 6, 9} = 2 * N := by
    simp only [H, petersenSum, hline, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
    ring
  have hH_match : H {0, 3, 6} ≤ 2 * N := by
    calc H {0, 3, 6}
        = ∑ σ : Equiv.Perm (Fin 5), h (({0, 3, 6} : Finset (Fin 15)).image (kneserAct σ)) := rfl
      _ ≤ ∑ _σ : Equiv.Perm (Fin 5), (2 : ℝ) := Finset.sum_le_sum (fun σ _ => hmatch σ)
      _ = 2 * N := by simp [N, mul_comm]
  -- Helper: elemental submodularity `H A + H (insert i (insert j A)) ≤ H (insert i A) + H (insert j A)`
  have sub_el : ∀ (A : Finset (Fin 15)) (i j : Fin 15), i ∉ A → j ∉ A → i ≠ j →
      H A + H (insert i (insert j A)) ≤ H (insert i A) + H (insert j A) := by
    intro A i j hi hj hij
    have hu : insert i A ∪ insert j A = insert i (insert j A) := by
      ext x; simp [or_left_comm]
    have hint : insert i A ∩ insert j A = A := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hxj | hx2⟩
        · exact absurd hxj hij
        · exact hx2
        · exact hx
        · exact hx
      · intro hx; exact ⟨Or.inr hx, Or.inr hx⟩
    have hs := hH.submod (insert i A) (insert j A)
    rw [hu, hint] at hs
    linarith
  -- Concrete S_5 permutations used in the 17-inequality certificate:
  let p_01243 := mkPerm5 ![0, 1, 2, 4, 3] (by decide)
  let p_01324 := mkPerm5 ![0, 1, 3, 2, 4] (by decide)
  let p_02134 := mkPerm5 ![0, 2, 1, 3, 4] (by decide)
  let p_10243 := mkPerm5 ![1, 0, 2, 4, 3] (by decide)
  let p_20134 := mkPerm5 ![2, 0, 1, 3, 4] (by decide)
  let p_02314 := mkPerm5 ![0, 2, 3, 1, 4] (by decide)
  let p_10324 := mkPerm5 ![1, 0, 3, 2, 4] (by decide)
  let p_20314 := mkPerm5 ![2, 0, 3, 1, 4] (by decide)
  let p_10234 := mkPerm5 ![1, 0, 2, 3, 4] (by decide)
  have oeq : ∀ (A B : Finset (Fin 15)) (σ : Equiv.Perm (Fin 5)),
      A.image (kneserAct σ) = B → H A = H B := fun A B σ hAB => by
    dsimp only [H]; rw [← hAB, petersenSum_image_eq]
  -- 21 orbit representatives:
  -- 0:[], 1:[0], 2:[0,1], 3:[0,1,2], 4:[0,3], 5:[1,3], 6:[0,1,3], 8:[0,1,2,3],
  -- 10:[2,3,4], 11:[0,2,3,4], 15:[0,2,3,5], 17:[0,1,2,3,5], 19:[0,3,6], 20:[1,3,6],
  -- 21:[0,1,3,6], 29:[2,3,4,6], 33:[0,2,5,6], 35:[0,1,2,5,6], 36:[0,2,3,5,6],
  -- 83:[2,5,6,9], 84:[0,2,5,6,9]
  -- 11 elemental submodularity inequalities:
  have s1 : H ∅ + H {0, 1} ≤ H {0} + H {0} := by
    have h1 := sub_el ∅ 0 1 (by decide) (by decide) (by decide)
    have e1 : H {1} = H {0} := oeq {1} {0} p_01243 (by decide)
    have e2 : ({0, 1} : Finset (Fin 15)) = insert 0 (insert 1 ∅) := by decide
    have e3 : ({0} : Finset (Fin 15)) = insert 0 ∅ := by decide
    have e4 : ({1} : Finset (Fin 15)) = insert 1 ∅ := by decide
    rw [← e2, ← e3, ← e4, e1] at h1; exact h1
  have s2 : H {0} + H {0, 1, 2} ≤ H {0, 1} + H {0, 1} := by
    have h1 := sub_el {0} 1 2 (by decide) (by decide) (by decide)
    have e1 : H (insert 2 {0}) = H {0, 1} := oeq (insert 2 {0}) {0, 1} p_01324 (by decide)
    have e2 : insert 1 (insert 2 ({0} : Finset (Fin 15))) = {0, 1, 2} := by decide
    have e3 : insert 1 ({0} : Finset (Fin 15)) = {0, 1} := by decide
    rw [e1, e2, e3] at h1; exact h1
  have s3 : H {0} + H {0, 1, 3} ≤ H {0, 3} + H {1, 3} := by
    have h1 := sub_el {0} 3 4 (by decide) (by decide) (by decide)
    have e1 : H (insert 4 {0}) = H {1, 3} := oeq (insert 4 {0}) {1, 3} p_01243 (by decide)
    have e2 : H (insert 3 (insert 4 {0})) = H {0, 1, 3} :=
      oeq (insert 3 (insert 4 {0})) {0, 1, 3} p_02134 (by decide)
    have e3 : insert 3 ({0} : Finset (Fin 15)) = {0, 3} := by decide
    rw [e1, e2, e3] at h1; exact h1
  have s4 : H {0} + H {1, 3, 6} ≤ H {1, 3} + H {1, 3} := by
    have h1 := sub_el {0} 4 9 (by decide) (by decide) (by decide)
    have e1 : H (insert 4 {0}) = H {1, 3} := oeq (insert 4 {0}) {1, 3} p_01243 (by decide)
    have e2 : H (insert 9 {0}) = H {1, 3} := oeq (insert 9 {0}) {1, 3} p_10243 (by decide)
    have e3 : H (insert 4 (insert 9 {0})) = H {1, 3, 6} :=
      oeq (insert 4 (insert 9 {0})) {1, 3, 6} p_01243 (by decide)
    rw [e1, e2, e3] at h1; exact h1
  have s5 : H {0, 1} + H {0, 2, 3, 4} ≤ H {0, 1, 3} + H {2, 3, 4} := by
    have h1 := sub_el {0, 1} 3 5 (by decide) (by decide) (by decide)
    have e1 : insert 3 ({0, 1} : Finset (Fin 15)) = {0, 1, 3} := by decide
    have e2 : H (insert 5 {0, 1}) = H {2, 3, 4} := oeq (insert 5 {0, 1}) {2, 3, 4} p_02134 (by decide)
    have e3 : H (insert 3 (insert 5 {0, 1})) = H {0, 2, 3, 4} :=
      oeq (insert 3 (insert 5 {0, 1})) {0, 2, 3, 4} p_02134 (by decide)
    rw [e1, e2, e3] at h1; exact h1
  have s6 : H {0, 1} + H {2, 3, 4, 6} ≤ H {0, 1, 3} + H {2, 3, 4} := by
    have h1 := sub_el {0, 1} 3 12 (by decide) (by decide) (by decide)
    have e1 : insert 3 ({0, 1} : Finset (Fin 15)) = {0, 1, 3} := by decide
    have e2 : H (insert 12 {0, 1}) = H {2, 3, 4} := oeq (insert 12 {0, 1}) {2, 3, 4} p_20134 (by decide)
    have e3 : H (insert 3 (insert 12 {0, 1})) = H {2, 3, 4, 6} :=
      oeq (insert 3 (insert 12 {0, 1})) {2, 3, 4, 6} p_20134 (by decide)
    rw [e1, e2, e3] at h1; exact h1
  have s7 : H {0, 3} + H {0, 1, 3, 6} ≤ H {0, 3, 6} + H {1, 3, 6} := by
    have h1 := sub_el {0, 3} 6 7 (by decide) (by decide) (by decide)
    have e1 : insert 6 ({0, 3} : Finset (Fin 15)) = {0, 3, 6} := by decide
    have e2 : H (insert 7 {0, 3}) = H {1, 3, 6} := oeq (insert 7 {0, 3}) {1, 3, 6} p_02314 (by decide)
    have e3 : H (insert 6 (insert 7 {0, 3})) = H {0, 1, 3, 6} :=
      oeq (insert 6 (insert 7 {0, 3})) {0, 1, 3, 6} p_02314 (by decide)
    rw [e1, e2, e3] at h1; exact h1
  have s8 : H {0, 1, 3} + H {0, 2, 3, 5, 6} ≤ H {0, 1, 3, 6} + H {0, 2, 5, 6} := by
    have h1 := sub_el {0, 1, 3} 6 8 (by decide) (by decide) (by decide)
    have e1 : insert 6 ({0, 1, 3} : Finset (Fin 15)) = {0, 1, 3, 6} := by decide
    have e2 : H (insert 8 {0, 1, 3}) = H {0, 2, 5, 6} :=
      oeq (insert 8 {0, 1, 3}) {0, 2, 5, 6} p_01324 (by decide)
    have e3 : H (insert 6 (insert 8 {0, 1, 3})) = H {0, 2, 3, 5, 6} :=
      oeq (insert 6 (insert 8 {0, 1, 3})) {0, 2, 3, 5, 6} p_01324 (by decide)
    rw [e1, e2, e3] at h1; exact h1
  have s9 : H {0, 1, 3} + H {0, 1, 2, 3, 5} ≤ H {0, 2, 3, 4} + H {0, 2, 3, 5} := by
    have h1 := sub_el {0, 1, 3} 10 13 (by decide) (by decide) (by decide)
    have e1 : H (insert 10 {0, 1, 3}) = H {0, 2, 3, 4} :=
      oeq (insert 10 {0, 1, 3}) {0, 2, 3, 4} p_10324 (by decide)
    have e2 : H (insert 13 {0, 1, 3}) = H {0, 2, 3, 5} :=
      oeq (insert 13 {0, 1, 3}) {0, 2, 3, 5} p_10324 (by decide)
    have e3 : H (insert 10 (insert 13 {0, 1, 3})) = H {0, 1, 2, 3, 5} :=
      oeq (insert 10 (insert 13 {0, 1, 3})) {0, 1, 2, 3, 5} p_20314 (by decide)
    rw [e1, e2, e3] at h1; exact h1
  have s10 : H {2, 3, 4} + H {0, 2, 5, 6, 9} ≤ H {2, 3, 4, 6} + H {2, 5, 6, 9} := by
    have h1 := sub_el {2, 3, 4} 6 12 (by decide) (by decide) (by decide)
    have e1 : insert 6 ({2, 3, 4} : Finset (Fin 15)) = {2, 3, 4, 6} := by decide
    have e2 : H (insert 12 {2, 3, 4}) = H {2, 5, 6, 9} :=
      oeq (insert 12 {2, 3, 4}) {2, 5, 6, 9} p_10234 (by decide)
    have e3 : H (insert 6 (insert 12 {2, 3, 4})) = H {0, 2, 5, 6, 9} :=
      oeq (insert 6 (insert 12 {2, 3, 4})) {0, 2, 5, 6, 9} p_20134 (by decide)
    rw [e1, e2, e3] at h1; exact h1
  have s11 : H {1, 3, 6} + H {0, 1, 2, 5, 6} ≤ H {2, 3, 4, 6} + H {0, 2, 5, 6} := by
    have h1 := sub_el {1, 3, 6} 7 8 (by decide) (by decide) (by decide)
    have e1 : H (insert 7 {1, 3, 6}) = H {2, 3, 4, 6} :=
      oeq (insert 7 {1, 3, 6}) {2, 3, 4, 6} p_01324 (by decide)
    have e2 : H (insert 8 {1, 3, 6}) = H {0, 2, 5, 6} :=
      oeq (insert 8 {1, 3, 6}) {0, 2, 5, 6} p_02314 (by decide)
    have e3 : H (insert 7 (insert 8 {1, 3, 6})) = H {0, 1, 2, 5, 6} :=
      oeq (insert 7 (insert 8 {1, 3, 6})) {0, 1, 2, 5, 6} p_02314 (by decide)
    rw [e1, e2, e3] at h1; exact h1
  -- 6 monotonicity inequalities:
  have m1 : H {0, 1, 2} ≤ H {0, 1, 2, 3} := hH.mono (by decide)
  have m2 : H {0, 1, 2, 3} ≤ H {0, 1, 2, 3, 5} := hH.mono (by decide)
  have m3 : H {0, 1, 2, 3} ≤ H {0, 1, 2, 5, 6} := by
    have h1 : H {0, 1, 2, 3} ≤ H (insert 8 {0, 1, 2, 3}) := hH.mono (by decide)
    have e1 : H (insert 8 {0, 1, 2, 3}) = H {0, 1, 2, 5, 6} :=
      oeq (insert 8 {0, 1, 2, 3}) {0, 1, 2, 5, 6} p_01324 (by decide)
    rw [e1] at h1; exact h1
  have m4 : H {2, 3, 4} ≤ H {2, 5, 6, 9} := by
    have h1 : H {2, 3, 4} ≤ H (insert 12 {2, 3, 4}) := hH.mono (by decide)
    have e1 : H (insert 12 {2, 3, 4}) = H {2, 5, 6, 9} :=
      oeq (insert 12 {2, 3, 4}) {2, 5, 6, 9} p_10234 (by decide)
    rw [e1] at h1; exact h1
  have m5 : H {0, 2, 3, 5} ≤ H {0, 2, 3, 5, 6} := hH.mono (by decide)
  have m6 : H {0, 2, 5, 6} ≤ H {0, 2, 5, 6, 9} := hH.mono (by decide)
  -- Exact denominator-4 linear combination yields `2 * N ≤ H {1, 3}`:
  have hge : 2 * N ≤ H {1, 3} :=
    petersen_cert_algebra hH_empty hH_star hH_line hH_match
      s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 m2 m3 m4 m5 m6
  -- Since every summand `h (σ({1, 3})) ≤ 2` and their sum is ≥ `2 * N`, every summand equals `2`!
  exact sum_eq_const_of_le
    (fun σ => h (({1, 3} : Finset (Fin 15)).image (kneserAct σ))) 2 hpair_le hge

/-! ## Section 5: Exact Dual Matroid Emergence on `AG(3, 4)` -/

/-- A normalized dual polymatroid on `AG(3, 4)` induced by an optimal code on `ag34Graph`. -/
structure IsAG34DualPoly (h : Finset AG34Pt → ℝ) : Prop where
  poly : IsPolymatroid h
  univ_eq : h Finset.univ = 4
  marg : ∀ (v : AG34Pt) (A : Finset AG34Pt), v ∉ A →
    (∀ u ∈ A, ¬ ag34Graph.Adj u v) → h (insert v A) - h A = 1

lemma IsAG34DualPoly.pullback {h : Finset AG34Pt → ℝ} (hh : IsAG34DualPoly h)
    (φ : Equiv.Perm AG34Pt) (hφ : ∀ x y, ag34Graph.Adj (φ x) (φ y) ↔ ag34Graph.Adj x y) :
    IsAG34DualPoly (fun A => h (A.image φ)) where
  poly :=
    { empty_eq := by simp [hh.poly.empty_eq]
      mono := fun hAB => hh.poly.mono (Finset.image_subset_image hAB)
      submod := fun A B => by
        rw [Finset.image_union, Finset.image_inter _ _ φ.injective]
        exact hh.poly.submod _ _ }
  univ_eq := by
    have : (Finset.univ : Finset AG34Pt).image φ = Finset.univ := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨φ.symm x, φ.apply_symm_apply x⟩
    rw [this, hh.univ_eq]
  marg v A hv hno := by
    rw [Finset.image_insert]
    refine hh.marg (φ v) (A.image φ) ?_ ?_
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨u, hu, heq⟩
      exact hv (φ.injective heq ▸ hu)
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      rw [hφ]; exact hno u hu

lemma IsAG34DualPoly.singleton_eq_one {h : Finset AG34Pt → ℝ} (hh : IsAG34DualPoly h)
    (v : AG34Pt) : h {v} = 1 := by
  have h1 := hh.marg v ∅ (by simp) (by simp)
  rw [hh.poly.empty_eq, sub_zero] at h1
  simpa using h1

lemma IsAG34DualPoly.le_card {h : Finset AG34Pt → ℝ} (hh : IsAG34DualPoly h)
    (A : Finset AG34Pt) : h A ≤ A.card := by
  induction A using Finset.induction with
  | empty => simp [hh.poly.empty_eq]
  | @insert a s ha ih =>
    have hsub := hh.poly.submod {a} s
    have hu : {a} ∪ s = insert a s := by ext x; simp
    have hi : {a} ∩ s = ∅ := by ext x; simp; intro h; subst h; exact ha
    rw [hu, hi, hh.poly.empty_eq, hh.singleton_eq_one a] at hsub
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    linarith

lemma IsAG34DualPoly.le_four {h : Finset AG34Pt → ℝ} (hh : IsAG34DualPoly h)
    (A : Finset AG34Pt) : h A ≤ 4 := by
  calc h A ≤ h Finset.univ := hh.poly.mono (Finset.subset_univ A)
    _ = 4 := hh.univ_eq

lemma IsAG34DualPoly.indep_eq_card {h : Finset AG34Pt → ℝ} (hh : IsAG34DualPoly h)
    (I : Finset AG34Pt) (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ ag34Graph.Adj u v) :
    h I = I.card := by
  induction I using Finset.induction with
  | empty => simp [hh.poly.empty_eq]
  | @insert a s ha ih =>
    have hs : ∀ u ∈ s, ∀ v ∈ s, ¬ ag34Graph.Adj u v := fun u hu v hv =>
      hind u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
    have hstep := hh.marg a s ha (fun u hu => hind u (Finset.mem_insert_of_mem hu) a (Finset.mem_insert_self a s))
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    linarith [ih hs]

/-- The orthogonal hyperplane `H_v = {u ∈ AG(3, 4) : u ≠ v ∧ u · v = 0}` (`16` points). -/
def hyp (v : AG34Pt) : Finset AG34Pt :=
  Finset.univ.filter (fun u => u ≠ v ∧ dot u v = 0)

lemma hyp_image_aut (φ : Equiv.Perm AG34Pt) (hφ : ∀ x y, dot (φ x) (φ y) = dot x y)
    (v : AG34Pt) : (hyp v).image φ = hyp (φ v) := by
  ext y
  simp only [Finset.mem_image, hyp, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, ⟨hne, hd⟩, rfl⟩
    exact ⟨φ.injective.ne hne, by rw [hφ, hd]⟩
  · rintro ⟨hne, hd⟩
    refine ⟨φ.symm y, ⟨fun heq => hne (by rw [← φ.apply_symm_apply y, heq]), ?_⟩,
      φ.apply_symm_apply y⟩
    rw [← hφ, φ.apply_symm_apply]; exact hd

lemma IsAG34DualPoly.hyp_e3_eq_three {h : Finset AG34Pt → ℝ} (hh : IsAG34DualPoly h) :
    h (hyp (0, 0, 0)) = 3 := by
  have hnot : (0, 0, 0) ∉ hyp (0, 0, 0) := by simp [hyp]
  have hno : ∀ u ∈ hyp (0, 0, 0), ¬ ag34Graph.Adj u (0, 0, 0) := by
    intro u hu hadj
    exact hadj.2 (Finset.mem_filter.mp hu).2.2
  have hstep := hh.marg (0, 0, 0) (hyp (0, 0, 0)) hnot hno
  have hle : h (hyp (0, 0, 0)) ≤ 3 := by linarith [hh.le_four (insert (0, 0, 0) (hyp (0, 0, 0)))]
  let T : Finset AG34Pt := {(1, 0, 0), (0, 1, 0), (0, 0, 1)}
  have hT_sub : T ⊆ hyp (0, 0, 0) := by decide
  have hT_ind : ∀ u ∈ T, ∀ v ∈ T, ¬ ag34Graph.Adj u v := by decide
  have hT_card : T.card = 3 := by decide
  have hge : 3 ≤ h (hyp (0, 0, 0)) := by
    have h1 := hh.indep_eq_card T hT_ind
    rw [hT_card] at h1
    have h2 := hh.poly.mono hT_sub
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    linarith
  linarith

/-- Every one of the 64 orthogonal hyperplanes `H_v` has `h(H_v) = 3`. -/
lemma IsAG34DualPoly.hyp_eq_three {h : Finset AG34Pt → ℝ} (hh : IsAG34DualPoly h)
    (v : AG34Pt) : h (hyp v) = 3 := by
  let φ := autFromE3 v
  have hh' : IsAG34DualPoly (fun A => h (A.image φ)) := hh.pullback φ (autFromE3_adj v)
  have him : (hyp (0, 0, 0)).image φ = hyp v := by
    rw [hyp_image_aut φ (autFromE3_dot v), autFromE3_apply_zero]
  have h3 := hh'.hyp_e3_eq_three
  rwa [him] at h3

/-- If `u ≠ v`, `dot u v = 0`, and `hyp u ∩ hyp v` contains an orthogonal pair `{c, d}`,
then `h (hyp u ∩ hyp v) = 2`. -/
lemma IsAG34DualPoly.forced_inter_eq_two {h : Finset AG34Pt → ℝ} (hh : IsAG34DualPoly h)
    {u v c d : AG34Pt} (huv : u ≠ v) (hduv : dot u v = 0)
    (hc : c ∈ hyp u ∩ hyp v) (hd : d ∈ hyp u ∩ hyp v) (hcd : c ≠ d) (hdcd : dot c d = 0) :
    h (hyp u ∩ hyp v) = 2 := by
  let B : Finset AG34Pt := {u, v, c, d}
  have hcu : c ≠ u := (Finset.mem_filter.mp (Finset.mem_inter.mp hc).1).2.1
  have hcv : c ≠ v := (Finset.mem_filter.mp (Finset.mem_inter.mp hc).2).2.1
  have hdu : d ≠ u := (Finset.mem_filter.mp (Finset.mem_inter.mp hd).1).2.1
  have hdv : d ≠ v := (Finset.mem_filter.mp (Finset.mem_inter.mp hd).2).2.1
  have hdcu : dot c u = 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hc).1).2.2
  have hdcv : dot c v = 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hc).2).2.2
  have hddu : dot d u = 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hd).1).2.2
  have hddv : dot d v = 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hd).2).2.2
  have hB_card : B.card = 4 := by
    simp only [B]
    rw [Finset.card_insert_of_notMem (by simp [huv, hcu.symm, hdu.symm]),
      Finset.card_insert_of_notMem (by simp [hcv.symm, hdv.symm]),
      Finset.card_pair hcd]
  have hB_ind : ∀ x ∈ B, ∀ y ∈ B, ¬ ag34Graph.Adj x y := by
    intro x hx y hy hadj
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx hy
    have hduv' : dot v u = 0 := by rw [dot_comm]; exact hduv
    have hdcu' : dot u c = 0 := by rw [dot_comm]; exact hdcu
    have hdcv' : dot v c = 0 := by rw [dot_comm]; exact hdcv
    have hddu' : dot u d = 0 := by rw [dot_comm]; exact hddu
    have hddv' : dot v d = 0 := by rw [dot_comm]; exact hddv
    have hdcd' : dot d c = 0 := by rw [dot_comm]; exact hdcd
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact hadj.1 rfl
    · exact hadj.2 hduv
    · exact hadj.2 hdcu'
    · exact hadj.2 hddu'
    · exact hadj.2 hduv'
    · exact hadj.1 rfl
    · exact hadj.2 hdcv'
    · exact hadj.2 hddv'
    · exact hadj.2 hdcu
    · exact hadj.2 hdcv
    · exact hadj.1 rfl
    · exact hadj.2 hdcd
    · exact hadj.2 hddu
    · exact hadj.2 hddv
    · exact hadj.2 hdcd'
    · exact hadj.1 rfl
  have hB_sub : B ⊆ hyp u ∪ hyp v := by
    intro x hx
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hduv⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, dot_comm _ _ ▸ hduv⟩)
    · exact Finset.mem_union_left _ (Finset.mem_inter.mp hc).1
    · exact Finset.mem_union_left _ (Finset.mem_inter.mp hd).1
  have hU_eq : h (hyp u ∪ hyp v) = 4 := by
    have h1 := hh.indep_eq_card B hB_ind
    rw [hB_card] at h1
    have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    linarith [hh.poly.mono hB_sub, hh.le_four (hyp u ∪ hyp v)]
  have hsub := hh.poly.submod (hyp u) (hyp v)
  rw [hh.hyp_eq_three u, hh.hyp_eq_three v, hU_eq] at hsub
  have hcd_eq : h ({c, d} : Finset AG34Pt) = 2 := by
    have h1 := hh.indep_eq_card {c, d} (by
      intro x hx y hy hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hadj.1 rfl
      · exact hadj.2 hdcd
      · exact hadj.2 (dot_comm _ _ ▸ hdcd)
      · exact hadj.1 rfl)
    rw [Finset.card_pair hcd] at h1
    simpa using h1
  have hcd_sub : ({c, d} : Finset AG34Pt) ⊆ hyp u ∩ hyp v := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  linarith [hh.poly.mono hcd_sub]

/-- **One-Step Nucleus-Line Bound (`L_nucl0`):**
On `L_nucl0 = H (0,0,0) ∩ H (1,1,0)`, adjoining the single forced line
`L_wit = H (0,1,w) ∩ H (w,w,1)` at zero cost reaches an orthonormal 4-basis, forcing `h L_nucl0 ≤ 2`! -/
lemma IsAG34DualPoly.nucl0_le_two {h : Finset AG34Pt → ℝ} (hh : IsAG34DualPoly h) :
    h (hyp (0, 0, 0) ∩ hyp (1, 1, 0)) ≤ 2 := by
  let a0 : AG34Pt := (0, 1, GF4.w)
  let b0 : AG34Pt := (GF4.w, GF4.w, 1)
  let pA : AG34Pt := (0, GF4.w2, 1)
  let pB : AG34Pt := (GF4.w2, 1, GF4.w2)
  let Lwit : Finset AG34Pt := hyp a0 ∩ hyp b0
  have hLwit : h Lwit = 2 := by
    refine hh.forced_inter_eq_two (u := a0) (v := b0) (c := pA) (d := pB)
      (by decide) (by decide) ?_ ?_ (by decide) (by decide)
    · simp only [Finset.mem_inter, hyp, Finset.mem_filter, Finset.mem_univ, true_and]; decide
    · simp only [Finset.mem_inter, hyp, Finset.mem_filter, Finset.mem_univ, true_and]; decide
  let U0 : Finset AG34Pt := hyp (0, 0, 0) ∪ hyp (1, 1, 0)
  have hpApB_sub : ({pA, pB} : Finset AG34Pt) ⊆ U0 ∩ Lwit := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;>
      simp only [U0, Lwit, Finset.mem_inter, Finset.mem_union, hyp, Finset.mem_filter,
        Finset.mem_univ, true_and] <;> decide
  have hpApB_eq : h ({pA, pB} : Finset AG34Pt) = 2 := by
    have h1 := hh.indep_eq_card {pA, pB} (by
      intro x hx y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide)
    have h2 : ({pA, pB} : Finset AG34Pt).card = 2 := by decide
    rw [h2] at h1
    have h2r : ((2 : ℕ) : ℝ) = 2 := by norm_num
    linarith
  have hsm1 := hh.poly.submod U0 Lwit
  have hmono_inter : 2 ≤ h (U0 ∩ Lwit) := by linarith [hh.poly.mono hpApB_sub]
  let Bwit : Finset AG34Pt := {(0, 1, 1), (1, 0, GF4.w), (1, GF4.w2, 1), (1, GF4.w2, GF4.w2)}
  have hBwit_sub : Bwit ⊆ U0 ∪ Lwit := by
    intro x hx
    simp only [Bwit, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp only [U0, Lwit, Finset.mem_inter, Finset.mem_union, hyp, Finset.mem_filter,
        Finset.mem_univ, true_and] <;> decide
  have hBwit_ind : ∀ x ∈ Bwit, ∀ y ∈ Bwit, ¬ ag34Graph.Adj x y := by
    intro x hx y hy
    simp only [Bwit, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> decide
  have hBwit_card : Bwit.card = 4 := by decide
  have hBwit_eq : h Bwit = 4 := by
    have h1 := hh.indep_eq_card Bwit hBwit_ind
    rw [hBwit_card] at h1
    have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    linarith
  have hU0_ge : 4 ≤ h U0 := by
    have h1 := hh.poly.mono hBwit_sub
    linarith
  have hsm2 := hh.poly.submod (hyp (0, 0, 0)) (hyp (1, 1, 0))
  rw [hh.hyp_eq_three (0, 0, 0), hh.hyp_eq_three (1, 1, 0)] at hsm2
  linarith

/-- Explicit isomorphism `Fin 15 ↪ H (0,0,0) \ {(1,1,1)}` from Kneser edges of `Fin 5`. -/
def petersenToAG34 : Fin 15 → AG34Pt
  | ⟨0, _⟩  => (0, 0, 1)
  | ⟨1, _⟩  => (GF4.w, GF4.w2, 0)
  | ⟨2, _⟩  => (GF4.w2, GF4.w, 0)
  | ⟨3, _⟩  => (GF4.w, GF4.w, 1)
  | ⟨4, _⟩  => (0, GF4.w, GF4.w2)
  | ⟨5, _⟩  => (GF4.w2, 1, GF4.w2)
  | ⟨6, _⟩  => (GF4.w2, GF4.w2, 1)
  | ⟨7, _⟩  => (0, GF4.w2, GF4.w)
  | ⟨8, _⟩  => (GF4.w, 1, GF4.w)
  | ⟨9, _⟩  => (GF4.w2, 0, GF4.w)
  | ⟨10, _⟩ => (GF4.w, 0, GF4.w2)
  | ⟨11, _⟩ => (0, 1, 0)
  | ⟨12, _⟩ => (1, GF4.w, GF4.w)
  | ⟨13, _⟩ => (1, GF4.w2, GF4.w2)
  | ⟨14, _⟩ => (1, 0, 0)

lemma petersenToAG34_injective : Function.Injective petersenToAG34 := by decide

/-- All 5 nucleus lines inside `H (0,0,0)` have `h L ≤ 2`. -/
lemma IsAG34DualPoly.nucl_in_He3_le_two {h : Finset AG34Pt → ℝ} (hh : IsAG34DualPoly h) :
    ∀ u ∈ ({(0, 0, 0), (0, 1, 1), (0, GF4.w2, GF4.w2), (0, GF4.w, GF4.w), (1, 0, 1)} : Finset IsoVec),
      h ((hyp (0, 0, 0) ∩ hyp (1, 1, 0)).image (transv u)) ≤ 2 := by
  intro u _
  have hh' : IsAG34DualPoly (fun A => h (A.image (transv u))) :=
    hh.pullback (transv u) (transv_adj u)
  exact hh'.nucl0_le_two

/-- Explicit orthogonal pair inside `H (0,0,0) ∩ H (petersenToAG34 e)` for each `e : Fin 15`. -/
def petersenLineOrthPair : Fin 15 → AG34Pt × AG34Pt
  | ⟨0, _⟩  => ((GF4.w, GF4.w2, 0), (GF4.w2, GF4.w, 0))
  | ⟨1, _⟩  => ((0, 0, 1), (GF4.w2, GF4.w, 0))
  | ⟨2, _⟩  => ((0, 0, 1), (GF4.w, GF4.w2, 0))
  | ⟨3, _⟩  => ((0, GF4.w, GF4.w2), (GF4.w2, 1, GF4.w2))
  | ⟨4, _⟩  => ((GF4.w, GF4.w, 1), (GF4.w2, 1, GF4.w2))
  | ⟨5, _⟩  => ((GF4.w2, GF4.w, 0), (1, GF4.w, GF4.w))
  | ⟨6, _⟩  => ((0, GF4.w2, GF4.w), (GF4.w, 1, GF4.w))
  | ⟨7, _⟩  => ((0, GF4.w, GF4.w2), (1, 0, 0))
  | ⟨8, _⟩  => ((GF4.w, GF4.w2, 0), (1, GF4.w2, GF4.w2))
  | ⟨9, _⟩  => ((GF4.w2, GF4.w2, 1), (1, GF4.w, GF4.w))
  | ⟨10, _⟩ => ((GF4.w, GF4.w, 1), (1, GF4.w2, GF4.w2))
  | ⟨11, _⟩ => ((0, 0, 1), (1, 0, 0))
  | ⟨12, _⟩ => ((GF4.w2, GF4.w, 0), (GF4.w2, 1, GF4.w2))
  | ⟨13, _⟩ => ((GF4.w, GF4.w2, 0), (GF4.w, 1, GF4.w))
  | ⟨14, _⟩ => ((0, 0, 1), (0, 1, 0))

/-- Explicit inverse map `H (0,0,0) \ {(1,1,1)} → Option (Fin 15)` of `petersenToAG34`. -/
def ag34ToPetersen : AG34Pt → Option (Fin 15)
  | (GF4.z0, GF4.z0, GF4.z1) => some 0
  | (GF4.w,  GF4.w2, GF4.z0) => some 1
  | (GF4.w2, GF4.w,  GF4.z0) => some 2
  | (GF4.w,  GF4.w,  GF4.z1) => some 3
  | (GF4.z0, GF4.w,  GF4.w2) => some 4
  | (GF4.w2, GF4.z1, GF4.w2) => some 5
  | (GF4.w2, GF4.w2, GF4.z1) => some 6
  | (GF4.z0, GF4.w2, GF4.w)  => some 7
  | (GF4.w,  GF4.z1, GF4.w)  => some 8
  | (GF4.w2, GF4.z0, GF4.w)  => some 9
  | (GF4.w,  GF4.z0, GF4.w2) => some 10
  | (GF4.z0, GF4.z1, GF4.z0) => some 11
  | (GF4.z1, GF4.w,  GF4.w)  => some 12
  | (GF4.z1, GF4.w2, GF4.w2) => some 13
  | (GF4.z1, GF4.z0, GF4.z0) => some 14
  | _                        => none

lemma ag34ToPetersen_some_iff (x : AG34Pt) :
    (x ∈ hyp (0, 0, 0) ∧ x ≠ (1, 1, 1)) ↔ ∃ i : Fin 15, petersenToAG34 i = x := by
  constructor
  · intro ⟨hx, hxO⟩
    have hx' : x ≠ (0, 0, 0) ∧ dot x (0, 0, 0) = 0 := (Finset.mem_filter.mp hx).2
    rcases x with ⟨a, b, c⟩
    cases a <;> cases b <;> cases c
    all_goals first
      | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩
      | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩ | exact ⟨8, rfl⟩ | exact ⟨9, rfl⟩
      | exact ⟨10, rfl⟩ | exact ⟨11, rfl⟩ | exact ⟨12, rfl⟩ | exact ⟨13, rfl⟩ | exact ⟨14, rfl⟩
      | exact absurd rfl hxO
      | exact absurd rfl hx'.1
      | exact absurd hx'.2 (by decide)
  · rintro ⟨i, rfl⟩
    fin_cases i <;>
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, by decide⟩, by decide⟩

lemma petersenToAG34_dot_zero_iff (i j : Fin 15) :
    dot (petersenToAG34 i) (petersenToAG34 j) = 0 ↔
      (i ≠ j ∧ ¬ Disjoint (kneserSet i) (kneserSet j)) := by
  revert i j; decide

/-- Missing vertex in `Fin 5` of a Kneser edge `i : Fin 15`. -/
def kneserMissing (i : Fin 15) : Fin 5 :=
  let t := kneserTuple i
  if 0 ∉ ({t.1.1, t.1.2, t.2.1, t.2.2} : Finset (Fin 5)) then 0
  else if 1 ∉ ({t.1.1, t.1.2, t.2.1, t.2.2} : Finset (Fin 5)) then 1
  else if 2 ∉ ({t.1.1, t.1.2, t.2.1, t.2.2} : Finset (Fin 5)) then 2
  else if 3 ∉ ({t.1.1, t.1.2, t.2.1, t.2.2} : Finset (Fin 5)) then 3
  else 4

/-- Explicit `S₅` permutation mapping `{1, 3}` (for distance-2 pairs) or `{0, 3}` (for same-missing pairs)
to any disjoint pair `{i, j}` of Kneser edges! -/
def pairOrbitMap (i j : Fin 15) : Fin 5 → Fin 5 :=
  let mi := kneserMissing i
  let mj := kneserMissing j
  let ti := kneserTuple i
  if mi = mj then
    -- Same missing element: `i = {{a, b}, {c, d}}`, `j` pairs `a` with `c` or `d`.
    let a := ti.1.1; let b := ti.1.2; let c := ti.2.1; let d := ti.2.2
    if ({a, c} : Finset (Fin 5)) ∈ kneserSet j then ![a, b, c, d, mi]
    else ![a, b, d, c, mi]
  else
    -- Distinct missing elements `mi ≠ mj`: extract pair `{x, mj}` in `i` and other pair `{y, z}` in `i`.
    let (x, y, z) : Fin 5 × Fin 5 × Fin 5 :=
      if ti.1.1 = mj then (ti.1.2, ti.2.1, ti.2.2)
      else if ti.1.2 = mj then (ti.1.1, ti.2.1, ti.2.2)
      else if ti.2.1 = mj then (ti.2.2, ti.1.1, ti.1.2)
      else (ti.2.1, ti.1.1, ti.1.2)
    -- In `j`, `mi` is paired with either `y` or `z`. Put `z'` paired with `mi` at slot 1, `y'` at slot 0.
    if ({z, mi} : Finset (Fin 5)) ∈ kneserSet j then ![y, z, x, mi, mj]
    else ![z, y, x, mi, mj]

lemma pairOrbitMap_inv_same (i j : Fin 15) (hij : i ≠ j)
    (hdisj : Disjoint (kneserSet i) (kneserSet j)) (hm : kneserMissing i = kneserMissing j) :
    (∀ x : Fin 5, inv5 (pairOrbitMap i j) (pairOrbitMap i j x) = x) ∧
    (∀ y : Fin 5, pairOrbitMap i j (inv5 (pairOrbitMap i j) y) = y) := by
  revert i j hij hdisj hm; decide

lemma pairOrbitMap_spec_same (i j : Fin 15) (hij : i ≠ j)
    (hdisj : Disjoint (kneserSet i) (kneserSet j)) (hm : kneserMissing i = kneserMissing j) :
    kneserActFun (mkPerm5 (pairOrbitMap i j) (pairOrbitMap_inv_same i j hij hdisj hm)) 0 = i ∧
    kneserActFun (mkPerm5 (pairOrbitMap i j) (pairOrbitMap_inv_same i j hij hdisj hm)) 3 = j := by
  revert i j hij hdisj hm; decide

lemma pairOrbitMap_inv_diff (i j : Fin 15) (hij : i ≠ j)
    (hdisj : Disjoint (kneserSet i) (kneserSet j)) (hm : kneserMissing i ≠ kneserMissing j) :
    (∀ x : Fin 5, inv5 (pairOrbitMap i j) (pairOrbitMap i j x) = x) ∧
    (∀ y : Fin 5, pairOrbitMap i j (inv5 (pairOrbitMap i j) y) = y) := by
  revert i j hij hdisj hm; decide

lemma pairOrbitMap_spec_diff (i j : Fin 15) (hij : i ≠ j)
    (hdisj : Disjoint (kneserSet i) (kneserSet j)) (hm : kneserMissing i ≠ kneserMissing j) :
    kneserActFun (mkPerm5 (pairOrbitMap i j) (pairOrbitMap_inv_diff i j hij hdisj hm)) 1 = i ∧
    kneserActFun (mkPerm5 (pairOrbitMap i j) (pairOrbitMap_inv_diff i j hij hdisj hm)) 3 = j := by
  revert i j hij hdisj hm; decide

private lemma kneserAct_pair_image (τ : Equiv.Perm (Fin 5)) (a b i j : Fin 15)
    (ha : kneserActFun τ a = i) (hb : kneserActFun τ b = j) :
    ({a, b} : Finset (Fin 15)).image (kneserAct τ) = {i, j} := by
  have hk : ∀ x, kneserAct τ x = kneserActFun τ x := fun _ => rfl
  simp only [Finset.image_insert, Finset.image_singleton, hk, ha, hb]

/-- Every pair `{x, y}` of distinct points in `H (0, 0, 0) \ {(1, 1, 1)}` has `h {x, y} = 2`. -/
lemma IsAG34DualPoly.pair_in_He3_eq_two {h : Finset AG34Pt → ℝ} (hh : IsAG34DualPoly h) :
    ∀ x ∈ hyp (0, 0, 0), ∀ y ∈ hyp (0, 0, 0),
      x ≠ (1, 1, 1) → y ≠ (1, 1, 1) → x ≠ y → h {x, y} = 2 := by
  let hp : Finset (Fin 15) → ℝ := fun A => h (A.image petersenToAG34)
  have hhp : IsPolymatroid hp :=
    { empty_eq := by simp [hp, hh.poly.empty_eq]
      mono := fun hAB => hh.poly.mono (Finset.image_subset_image hAB)
      submod := fun A B => by
        dsimp only [hp]
        rw [Finset.image_union, Finset.image_inter _ _ petersenToAG34_injective]
        exact hh.poly.submod _ _ }
  have hhp_le_card : ∀ A : Finset (Fin 15), hp A ≤ A.card := fun A => by
    calc hp A ≤ (A.image petersenToAG34).card := hh.le_card _
      _ ≤ A.card := by exact_mod_cast Finset.card_image_le
  have hstar_all : ∀ (a b : Fin 5), a < b →
      hp (Finset.univ.filter (fun i : Fin 15 => ({a, b} : Finset (Fin 5)) ∈ kneserSet i)) = 3 := by
    intro a b hab
    let S := Finset.univ.filter (fun i : Fin 15 => ({a, b} : Finset (Fin 5)) ∈ kneserSet i)
    have hcard : (S.image petersenToAG34).card = 3 := by
      rw [Finset.card_image_of_injective _ petersenToAG34_injective]
      dsimp only [S]; revert a b hab; decide
    have hind : ∀ u ∈ S.image petersenToAG34, ∀ v ∈ S.image petersenToAG34, ¬ ag34Graph.Adj u v := by
      intro u hu v hv
      rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
      have hnd : ¬ Disjoint (kneserSet i) (kneserSet j) :=
        Finset.not_disjoint_iff.mpr ⟨{a, b}, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩
      intro hadj
      have hij : i ≠ j := fun heq => hadj.1 (congrArg petersenToAG34 heq)
      exact hadj.2 ((petersenToAG34_dot_zero_iff i j).mpr ⟨hij, hnd⟩)
    have h1 := hh.indep_eq_card _ hind
    rw [hcard] at h1
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    dsimp only [hp]; linarith
  have hstar : ∀ σ : Equiv.Perm (Fin 5),
      hp (({0, 1, 2} : Finset (Fin 15)).image (kneserAct σ)) = 3 := by
    intro σ
    have h012 : ({0, 1, 2} : Finset (Fin 15)) =
        Finset.univ.filter (fun i : Fin 15 => ({(0 : Fin 5), 1} : Finset (Fin 5)) ∈ kneserSet i) := by
      decide
    let a := if σ 0 < σ 1 then σ 0 else σ 1
    let b := if σ 0 < σ 1 then σ 1 else σ 0
    have hab : a < b := by
      dsimp only [a, b]
      have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      split_ifs with hlt
      · exact hlt
      · exact lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    have hpair_eq : ({a, b} : Finset (Fin 5)) = ({(0 : Fin 5), 1} : Finset (Fin 5)).image σ := by
      dsimp only [a, b]; split_ifs <;> ext x <;> simp [or_comm]
    have him : (({0, 1, 2} : Finset (Fin 15)).image (kneserAct σ)) =
        Finset.univ.filter (fun j : Fin 15 => ({a, b} : Finset (Fin 5)) ∈ kneserSet j) := by
      ext j
      simp only [h012, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [kneserSet_kneserAct, hpair_eq]
        exact Finset.mem_image_of_mem _ hi
      · intro hj
        refine ⟨(kneserAct σ).symm j, ?_, (kneserAct σ).apply_symm_apply j⟩
        have hj' : ({a, b} : Finset (Fin 5)) ∈ kneserSet (kneserAct σ ((kneserAct σ).symm j)) := by
          simpa using hj
        rw [kneserSet_kneserAct, hpair_eq] at hj'
        rcases Finset.mem_image.mp hj' with ⟨s, hs, hs_eq⟩
        have : s = {0, 1} := Finset.image_injective σ.injective hs_eq
        rwa [← this]
    rw [him]
    exact hstar_all a b hab
  have hline_all : ∀ e : Fin 15,
      hp (Finset.univ.filter (fun i : Fin 15 => i ≠ e ∧ ¬ Disjoint (kneserSet i) (kneserSet e))) = 2 := by
    intro e
    have hL_eq : (Finset.univ.filter (fun i : Fin 15 => i ≠ e ∧ ¬ Disjoint (kneserSet i) (kneserSet e))).image
        petersenToAG34 = hyp (0, 0, 0) ∩ hyp (petersenToAG34 e) := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        rcases (Finset.mem_filter.mp hi).2 with ⟨hie, hnd⟩
        have hi_He3 : petersenToAG34 i ∈ hyp (0, 0, 0) :=
          ((ag34ToPetersen_some_iff _).mpr ⟨i, rfl⟩).1
        have hdot0 : dot (petersenToAG34 i) (petersenToAG34 e) = 0 :=
          (petersenToAG34_dot_zero_iff i e).mpr ⟨hie, hnd⟩
        exact Finset.mem_inter.mpr ⟨hi_He3,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, petersenToAG34_injective.ne hie, hdot0⟩⟩
      · intro hx
        rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
        have hxO : x ≠ (1, 1, 1) := by
          intro hEq; subst hEq
          have hdot0 : dot (1, 1, 1) (petersenToAG34 e) = 0 := (Finset.mem_filter.mp hx2).2.2
          have hnz : ∀ e : Fin 15, dot (1, 1, 1) (petersenToAG34 e) ≠ 0 := by decide
          exact hnz e hdot0
        rcases (ag34ToPetersen_some_iff x).mp ⟨hx1, hxO⟩ with ⟨i, rfl⟩
        have hdot0 : dot (petersenToAG34 i) (petersenToAG34 e) = 0 := (Finset.mem_filter.mp hx2).2.2
        have hcond := (petersenToAG34_dot_zero_iff i e).mp hdot0
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩, rfl⟩
    let cd := petersenLineOrthPair e
    have h1 : (0, 0, 0) ≠ petersenToAG34 e :=
      (show ∀ e : Fin 15, (0, 0, 0) ≠ petersenToAG34 e by decide) e
    have h2 : dot (0, 0, 0) (petersenToAG34 e) = 0 :=
      (show ∀ e : Fin 15, dot (0, 0, 0) (petersenToAG34 e) = 0 by decide) e
    have h3 : cd.1 ∈ hyp (0, 0, 0) ∩ hyp (petersenToAG34 e) := by
      simp only [Finset.mem_inter, hyp, Finset.mem_filter, Finset.mem_univ, true_and, cd]
      exact (show ∀ e : Fin 15, ((petersenLineOrthPair e).1 ≠ (0, 0, 0) ∧
          dot (petersenLineOrthPair e).1 (0, 0, 0) = 0) ∧
          ((petersenLineOrthPair e).1 ≠ petersenToAG34 e ∧
          dot (petersenLineOrthPair e).1 (petersenToAG34 e) = 0) by decide) e
    have h4 : cd.2 ∈ hyp (0, 0, 0) ∩ hyp (petersenToAG34 e) := by
      simp only [Finset.mem_inter, hyp, Finset.mem_filter, Finset.mem_univ, true_and, cd]
      exact (show ∀ e : Fin 15, ((petersenLineOrthPair e).2 ≠ (0, 0, 0) ∧
          dot (petersenLineOrthPair e).2 (0, 0, 0) = 0) ∧
          ((petersenLineOrthPair e).2 ≠ petersenToAG34 e ∧
          dot (petersenLineOrthPair e).2 (petersenToAG34 e) = 0) by decide) e
    have h5 : cd.1 ≠ cd.2 :=
      (show ∀ e : Fin 15, (petersenLineOrthPair e).1 ≠ (petersenLineOrthPair e).2 by decide) e
    have h6 : dot cd.1 cd.2 = 0 :=
      (show ∀ e : Fin 15, dot (petersenLineOrthPair e).1 (petersenLineOrthPair e).2 = 0 by decide) e
    dsimp only [hp]; rw [hL_eq]
    exact hh.forced_inter_eq_two h1 h2 h3 h4 h5 h6
  have hline : ∀ σ : Equiv.Perm (Fin 5),
      hp (({2, 5, 6, 9} : Finset (Fin 15)).image (kneserAct σ)) = 2 := by
    intro σ
    have hL0 : ({2, 5, 6, 9} : Finset (Fin 15)) =
        Finset.univ.filter (fun i : Fin 15 => i ≠ 12 ∧ ¬ Disjoint (kneserSet i) (kneserSet 12)) := by
      decide
    have him : (({2, 5, 6, 9} : Finset (Fin 15)).image (kneserAct σ)) =
        Finset.univ.filter (fun j : Fin 15 =>
          j ≠ kneserAct σ 12 ∧ ¬ Disjoint (kneserSet j) (kneserSet (kneserAct σ 12))) := by
      ext j
      simp only [hL0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      have hdisj : ∀ i : Fin 15,
          Disjoint (kneserSet (kneserAct σ i)) (kneserSet (kneserAct σ 12)) ↔
          Disjoint (kneserSet i) (kneserSet 12) := fun i => by
        rw [kneserSet_kneserAct, kneserSet_kneserAct]
        constructor
        · intro hd
          rw [Finset.disjoint_left] at hd ⊢
          intro s hs1 hs2
          exact hd (Finset.mem_image_of_mem _ hs1) (Finset.mem_image_of_mem _ hs2)
        · intro hd
          rw [Finset.disjoint_left] at hd ⊢
          intro t ht1 ht2
          rcases Finset.mem_image.mp ht1 with ⟨s1, hs1, rfl⟩
          rcases Finset.mem_image.mp ht2 with ⟨s2, hs2, heq⟩
          have : s2 = s1 := Finset.image_injective σ.injective heq
          exact hd hs1 (this ▸ hs2)
      constructor
      · rintro ⟨i, ⟨hne, hnd⟩, rfl⟩
        exact ⟨(kneserAct σ).injective.ne hne, by rwa [hdisj]⟩
      · rintro ⟨hne, hnd⟩
        refine ⟨(kneserAct σ).symm j, ⟨?_, ?_⟩, (kneserAct σ).apply_symm_apply j⟩
        · intro heq; exact hne (by rw [← (kneserAct σ).apply_symm_apply j, heq])
        · rw [← hdisj, (kneserAct σ).apply_symm_apply]; exact hnd
    rw [him]
    exact hline_all (kneserAct σ 12)
  have hmatch_all : ∀ m : Fin 5,
      hp (Finset.univ.filter (fun i : Fin 15 => ∀ s ∈ kneserSet i, m ∉ s)) ≤ 2 := by
    intro m
    have hsub_mem : ∀ (u : IsoVec) (S : Finset (Fin 15)),
        (∀ i ∈ S, transv u (petersenToAG34 i) ∈ hyp (0, 0, 0) ∩ hyp (1, 1, 0)) →
        S.image petersenToAG34 ⊆ (hyp (0, 0, 0) ∩ hyp (1, 1, 0)).image (transv u) := by
      intro u S hS x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact Finset.mem_image.mpr ⟨transv u (petersenToAG34 i), hS i hi, transvFun_invol u _⟩
    fin_cases m
    · refine le_trans (hh.poly.mono (hsub_mem (1, 0, 1) _ ?_)) (hh.nucl_in_He3_le_two (1, 0, 1) (by decide))
      intro i hi; simp only [Finset.mem_inter, hyp, Finset.mem_filter, Finset.mem_univ, true_and]
      revert i hi; decide
    · refine le_trans (hh.poly.mono (hsub_mem (0, 1, 1) _ ?_)) (hh.nucl_in_He3_le_two (0, 1, 1) (by decide))
      intro i hi; simp only [Finset.mem_inter, hyp, Finset.mem_filter, Finset.mem_univ, true_and]
      revert i hi; decide
    · refine le_trans (hh.poly.mono (hsub_mem (0, GF4.w, GF4.w) _ ?_))
        (hh.nucl_in_He3_le_two (0, GF4.w, GF4.w) (by decide))
      intro i hi; simp only [Finset.mem_inter, hyp, Finset.mem_filter, Finset.mem_univ, true_and]
      revert i hi; decide
    · refine le_trans (hh.poly.mono (hsub_mem (0, GF4.w2, GF4.w2) _ ?_))
        (hh.nucl_in_He3_le_two (0, GF4.w2, GF4.w2) (by decide))
      intro i hi; simp only [Finset.mem_inter, hyp, Finset.mem_filter, Finset.mem_univ, true_and]
      revert i hi; decide
    · refine le_trans (hh.poly.mono (hsub_mem (0, 0, 0) _ ?_)) (hh.nucl_in_He3_le_two (0, 0, 0) (by decide))
      intro i hi; simp only [Finset.mem_inter, hyp, Finset.mem_filter, Finset.mem_univ, true_and]
      revert i hi; decide
  have hmatch : ∀ σ : Equiv.Perm (Fin 5),
      hp (({0, 3, 6} : Finset (Fin 15)).image (kneserAct σ)) ≤ 2 := by
    intro σ
    have hM0 : ({0, 3, 6} : Finset (Fin 15)) =
        Finset.univ.filter (fun i : Fin 15 => ∀ s ∈ kneserSet i, (4 : Fin 5) ∉ s) := by decide
    have him : (({0, 3, 6} : Finset (Fin 15)).image (kneserAct σ)) =
        Finset.univ.filter (fun j : Fin 15 => ∀ s ∈ kneserSet j, σ 4 ∉ s) := by
      ext j
      simp only [hM0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩ s hs
        rw [kneserSet_kneserAct] at hs
        rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨x, hx, hxe⟩
        exact hi t ht (σ.injective hxe ▸ hx)
      · intro hj
        refine ⟨(kneserAct σ).symm j, ?_, (kneserAct σ).apply_symm_apply j⟩
        intro t ht h4t
        have hs : t.image σ ∈ kneserSet j := by
          rw [← (kneserAct σ).apply_symm_apply j, kneserSet_kneserAct]
          exact Finset.mem_image_of_mem _ ht
        exact hj (t.image σ) hs (Finset.mem_image_of_mem _ h4t)
    rw [him]
    exact hmatch_all (σ 4)
  have hpair_le : ∀ σ : Equiv.Perm (Fin 5),
      hp (({1, 3} : Finset (Fin 15)).image (kneserAct σ)) ≤ 2 := by
    intro σ
    have h1 := hhp_le_card (({1, 3} : Finset (Fin 15)).image (kneserAct σ))
    have h2 : (({1, 3} : Finset (Fin 15)).image (kneserAct σ)).card ≤ 2 :=
      le_trans Finset.card_image_le (by decide)
    have h3 : ((({1, 3} : Finset (Fin 15)).image (kneserAct σ)).card : ℝ) ≤ 2 := by exact_mod_cast h2
    linarith
  have hdist2 := petersen_polymatroid_dist2_eq_two hp hhp hstar hline hmatch hpair_le
  -- Now prove `hp {i, j} = 2` for ALL distinct `i ≠ j` in `Fin 15`!
  -- First, any orthogonal pair (`¬ Disjoint (kneserSet i) (kneserSet j)`) has `hp {i, j} = 2`:
  have horth_pair : ∀ i j : Fin 15, i ≠ j → ¬ Disjoint (kneserSet i) (kneserSet j) →
      hp {i, j} = 2 := by
    intro i j hij hnd
    have hdot : dot (petersenToAG34 i) (petersenToAG34 j) = 0 :=
      (petersenToAG34_dot_zero_iff i j).mpr ⟨hij, hnd⟩
    have hne : petersenToAG34 i ≠ petersenToAG34 j := petersenToAG34_injective.ne hij
    have h1 := hh.indep_eq_card {petersenToAG34 i, petersenToAG34 j} (by
      intro u hu v hv hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact hadj.1 rfl
      · exact hadj.2 hdot
      · exact hadj.2 (dot_comm _ _ ▸ hdot)
      · exact hadj.1 rfl)
    rw [Finset.card_pair hne] at h1
    have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    have him : ({i, j} : Finset (Fin 15)).image petersenToAG34 = {petersenToAG34 i, petersenToAG34 j} := by
      simp
    dsimp only [hp]; rw [him]; linarith
  -- Second, any distance-2 pair (`Disjoint` and `kneserMissing i ≠ kneserMissing j`) has `hp {i, j} = 2`:
  have hdiff_pair : ∀ i j : Fin 15, i ≠ j → Disjoint (kneserSet i) (kneserSet j) →
      kneserMissing i ≠ kneserMissing j → hp {i, j} = 2 := by
    intro i j hij hdisj hm
    have hsp := pairOrbitMap_spec_diff i j hij hdisj hm
    rw [← kneserAct_pair_image _ 1 3 i j hsp.1 hsp.2]
    exact hdist2 _
  -- Third, any same-missing pair (`kneserMissing i = kneserMissing j`) is `σ({0, 3})`,
  -- proved via the 2-step zero-cost 4-line closure `{0, 3, 1} → ∪ L_2 → ∪ L_5 ⊇ {0, 1, 2}`!
  have hsame_pair : ∀ σ : Equiv.Perm (Fin 5),
      hp (({0, 3} : Finset (Fin 15)).image (kneserAct σ)) = 2 := by
    intro σ
    let f := kneserAct σ
    let S0 : Finset (Fin 15) := ({0, 3, 1} : Finset (Fin 15)).image f
    let L2 : Finset (Fin 15) := ({0, 1, 5, 12} : Finset (Fin 15)).image f
    let L5 : Finset (Fin 15) := ({2, 3, 4, 12} : Finset (Fin 15)).image f
    -- Both `L2` and `L5` are `S₅`-images of `{2, 5, 6, 9}` (so `hp L2 = 2`, `hp L5 = 2`):
    have hL2 : hp L2 = 2 := by
      let τ2 := mkPerm5 ![2, 0, 1, 4, 3] (by decide)
      have h2eq : ({2, 5, 6, 9} : Finset (Fin 15)).image (kneserAct τ2) = {0, 1, 5, 12} := by decide
      have him : L2 = ({2, 5, 6, 9} : Finset (Fin 15)).image (kneserAct (σ * τ2)) := by
        dsimp only [L2, f]; rw [← h2eq, Finset.image_image]
        refine Finset.image_congr (fun a _ => ?_)
        exact (kneserActFun_mul σ τ2 a).symm
      rw [him]; exact hline (σ * τ2)
    have hL5 : hp L5 = 2 := by
      let τ5 := mkPerm5 ![1, 0, 2, 3, 4] (by decide)
      have h5eq : ({2, 5, 6, 9} : Finset (Fin 15)).image (kneserAct τ5) = {2, 3, 4, 12} := by decide
      have him : L5 = ({2, 5, 6, 9} : Finset (Fin 15)).image (kneserAct (σ * τ5)) := by
        dsimp only [L5, f]; rw [← h5eq, Finset.image_image]
        refine Finset.image_congr (fun a _ => ?_)
        exact (kneserActFun_mul σ τ5 a).symm
      rw [him]; exact hline (σ * τ5)
    -- Step 1: `{f 0, f 1} ⊆ S0 ∩ L2` has `hp = 2` (orthogonal pair!), so `hp (S0 ∪ L2) ≤ hp S0`:
    have hf01 : hp {f 0, f 1} = 2 := by
      refine horth_pair (f 0) (f 1) (f.injective.ne (by decide)) ?_
      rw [kneserSet_kneserAct, kneserSet_kneserAct]
      exact Finset.not_disjoint_iff.mpr ⟨({(0 : Fin 5), 1} : Finset (Fin 5)).image σ,
        Finset.mem_image_of_mem _ (by decide), Finset.mem_image_of_mem _ (by decide)⟩
    have hf01_sub : ({f 0, f 1} : Finset (Fin 15)) ⊆ S0 ∩ L2 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem f (by decide), Finset.mem_image_of_mem f (by decide)⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem f (by decide), Finset.mem_image_of_mem f (by decide)⟩
    have hstep1 : hp (S0 ∪ L2) ≤ hp S0 := by
      have hs := hhp.submod S0 L2
      have hm := hhp.mono hf01_sub
      linarith
    -- Step 2: `{f 3, f 12} ⊆ (S0 ∪ L2) ∩ L5` has `hp = 2` (distance-2 pair!), so `hp ((S0 ∪ L2) ∪ L5) ≤ hp (S0 ∪ L2)`:
    have hf312 : hp {f 3, f 12} = 2 := by
      let τ3 := mkPerm5 ![1, 2, 3, 0, 4] (by decide)
      have h3eq : ({1, 3} : Finset (Fin 15)).image (kneserAct τ3) = {3, 12} := by decide
      have him : ({f 3, f 12} : Finset (Fin 15)) = ({1, 3} : Finset (Fin 15)).image (kneserAct (σ * τ3)) := by
        have h1 : ({f 3, f 12} : Finset (Fin 15)) = ({3, 12} : Finset (Fin 15)).image f := by simp
        rw [h1, ← h3eq, Finset.image_image]
        refine Finset.image_congr (fun a _ => ?_)
        exact (kneserActFun_mul σ τ3 a).symm
      rw [him]; exact hdist2 (σ * τ3)
    have hf312_sub : ({f 3, f 12} : Finset (Fin 15)) ⊆ (S0 ∪ L2) ∩ L5 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem f (by decide)),
          Finset.mem_image_of_mem f (by decide)⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem f (by decide)),
          Finset.mem_image_of_mem f (by decide)⟩
    have hstep2 : hp ((S0 ∪ L2) ∪ L5) ≤ hp (S0 ∪ L2) := by
      have hs := hhp.submod (S0 ∪ L2) L5
      have hm := hhp.mono hf312_sub
      linarith
    -- `{f 0, f 1, f 2} ⊆ (S0 ∪ L2) ∪ L5` is a star (`hp = 3`)!
    have hstar_sub : (({0, 1, 2} : Finset (Fin 15)).image f) ⊆ (S0 ∪ L2) ∪ L5 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem f (by decide)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem f (by decide)))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem f (by decide))
    have hS0_le : hp S0 ≤ hp (({0, 3} : Finset (Fin 15)).image f) + 1 := by
      have hu : ({0, 3} : Finset (Fin 15)).image f ∪ {f 1} = S0 := by
        ext x; simp [S0, or_comm]
      have hs := hhp.submod (({0, 3} : Finset (Fin 15)).image f) {f 1}
      have hf1_le : hp {f 1} ≤ 1 := by
        have h1 := hhp_le_card {f 1}; simp at h1; exact h1
      have hnn : 0 ≤ hp (({0, 3} : Finset (Fin 15)).image f ∩ {f 1}) := hhp.nonneg _
      rw [hu] at hs; linarith
    have hle2 : hp (({0, 3} : Finset (Fin 15)).image f) ≤ 2 := by
      have h1 := hhp_le_card (({0, 3} : Finset (Fin 15)).image f)
      have h2 : (({0, 3} : Finset (Fin 15)).image f).card ≤ 2 :=
        le_trans Finset.card_image_le (by decide)
      have h3 : ((({0, 3} : Finset (Fin 15)).image f).card : ℝ) ≤ 2 := by exact_mod_cast h2
      linarith
    have h3 : 3 ≤ hp ((S0 ∪ L2) ∪ L5) := by
      rw [← hstar σ]; exact hhp.mono hstar_sub
    linarith
  -- Combine all 3 cases for ANY `i ≠ j` in `Fin 15`:
  have hpair_all : ∀ i j : Fin 15, i ≠ j → hp {i, j} = 2 := by
    intro i j hij
    by_cases hdisj : Disjoint (kneserSet i) (kneserSet j)
    · by_cases hm : kneserMissing i = kneserMissing j
      · have hsp := pairOrbitMap_spec_same i j hij hdisj hm
        rw [← kneserAct_pair_image _ 0 3 i j hsp.1 hsp.2]
        exact hsame_pair _
      · exact hdiff_pair i j hij hdisj hm
    · exact horth_pair i j hij hdisj
  intro x hx y hy hxO hyO hxy
  rcases (ag34ToPetersen_some_iff x).mp ⟨hx, hxO⟩ with ⟨i, rfl⟩
  rcases (ag34ToPetersen_some_iff y).mp ⟨hy, hyO⟩ with ⟨j, rfl⟩
  have hij : i ≠ j := fun heq => hxy (congrArg petersenToAG34 heq)
  have him : ({i, j} : Finset (Fin 15)).image petersenToAG34 = {petersenToAG34 i, petersenToAG34 j} := by
    simp
  have h2 := hpair_all i j hij
  dsimp only [hp] at h2
  rwa [him] at h2

/-! ### Section 5b: Affine Geometry of `AG(3, 4)` and 320-Line Zero-Cost Closure -/

lemma GF4.two_eq_zero : (2 : GF4) = 0 := rfl

lemma GF4.neg_eq (x : GF4) : -x = x := by cases x <;> rfl

lemma GF4.sub_eq_add (x y : GF4) : x - y = x + y := by cases x <;> cases y <;> rfl

lemma card_GF4 : Fintype.card GF4 = 4 := by decide

/-- The missing direction predicate: `d = c • (1, 1, 1)` (includes `d = 0`). -/
def IsMissingDir (d : AG34Pt) : Prop := d.1 = d.2.1 ∧ d.2.1 = d.2.2

instance : DecidablePred IsMissingDir := fun d =>
  inferInstanceAs (Decidable (d.1 = d.2.1 ∧ d.2.1 = d.2.2))

/-- The affine line `{p + t • d : t ∈ GF4}` in `AG(3, 4)`. -/
def affLine (p d : AG34Pt) : Finset AG34Pt :=
  Finset.univ.image (fun t : GF4 => vadd p (vsmul t d))

/-- The affine plane `{p + α • d₁ + β • d₂ : α, β ∈ GF4}` in `AG(3, 4)`. -/
def affPlane (p d₁ d₂ : AG34Pt) : Finset AG34Pt :=
  (Finset.univ ×ˢ Finset.univ).image (fun ab : GF4 × GF4 =>
    vadd p (vadd (vsmul ab.1 d₁) (vsmul ab.2 d₂)))

/-- Standard 3D dot product on `GF4³`. -/
def dot3 (u v : AG34Pt) : GF4 := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Standard 3D cross product on `GF4³` (in char 2, signs are `+`). -/
def cross3 (u v : AG34Pt) : AG34Pt :=
  (u.2.1 * v.2.2 + u.2.2 * v.2.1,
   u.2.2 * v.1 + u.1 * v.2.2,
   u.1 * v.2.1 + u.2.1 * v.1)

/-- 3×3 determinant `det(u, v, w) = (u × v) · w` on `GF4³`. -/
def det3 (u v w : AG34Pt) : GF4 := dot3 (cross3 u v) w

lemma vadd_comm (x y : AG34Pt) : vadd x y = vadd y x := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨d, e, f⟩
  simp only [vadd, add_comm]

lemma vadd_assoc (x y z : AG34Pt) : vadd (vadd x y) z = vadd x (vadd y z) := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨d, e, f⟩; rcases z with ⟨g, h, i⟩
  simp only [vadd, add_assoc]

lemma vadd_self (x : AG34Pt) : vadd x x = (0, 0, 0) := by
  rcases x with ⟨a, b, c⟩
  simp only [vadd, GF4.add_self]

lemma vadd_zero (x : AG34Pt) : vadd x (0, 0, 0) = x := by
  rcases x with ⟨a, b, c⟩; simp only [vadd, add_zero]

lemma zero_vadd (x : AG34Pt) : vadd (0, 0, 0) x = x := by
  rcases x with ⟨a, b, c⟩; simp only [vadd, zero_add]

lemma vadd_eq_zero_iff (x y : AG34Pt) : vadd x y = (0, 0, 0) ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (vadd x) h
    rw [← vadd_assoc, vadd_self, zero_vadd, vadd_zero] at h1
    exact h1.symm
  · rintro rfl; exact vadd_self x

lemma vsmul_zero (t : GF4) : vsmul t (0, 0, 0) = (0, 0, 0) := by
  simp only [vsmul, mul_zero]

lemma zero_vsmul (x : AG34Pt) : vsmul 0 x = (0, 0, 0) := by
  rcases x with ⟨a, b, c⟩; simp only [vsmul, zero_mul]

lemma one_vsmul (x : AG34Pt) : vsmul 1 x = x := by
  rcases x with ⟨a, b, c⟩; simp only [vsmul, one_mul]

lemma vsmul_vadd (t : GF4) (x y : AG34Pt) : vsmul t (vadd x y) = vadd (vsmul t x) (vsmul t y) := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨d, e, f⟩
  simp only [vsmul, vadd, mul_add]

lemma add_vsmul (s t : GF4) (x : AG34Pt) : vsmul (s + t) x = vadd (vsmul s x) (vsmul t x) := by
  rcases x with ⟨a, b, c⟩
  simp only [vsmul, vadd, add_mul]

lemma vsmul_vsmul (s t : GF4) (x : AG34Pt) : vsmul s (vsmul t x) = vsmul (s * t) x := by
  rcases x with ⟨a, b, c⟩
  simp only [vsmul, mul_assoc]

lemma isMissingDir_iff (d : AG34Pt) : IsMissingDir d ↔ ∃ c : GF4, d = (c, c, c) := by
  rcases d with ⟨a, b, c⟩
  simp only [IsMissingDir]
  constructor
  · rintro ⟨rfl, rfl⟩; exact ⟨a, rfl⟩
  · rintro ⟨k, h⟩; cases h; exact ⟨rfl, rfl⟩

lemma isMissingDir_vsmul {t : GF4} (ht : t ≠ 0) (d : AG34Pt) :
    IsMissingDir (vsmul t d) ↔ IsMissingDir d := by
  rcases d with ⟨a, b, c⟩
  simp only [IsMissingDir, vsmul, mul_right_inj' ht]

lemma isMissingDir_not_zero {d : AG34Pt} (h : ¬ IsMissingDir d) : d ≠ (0, 0, 0) := by
  rintro rfl; exact h ⟨rfl, rfl⟩

lemma dot3_vadd_right (u x y : AG34Pt) : dot3 u (vadd x y) = dot3 u x + dot3 u y := by
  rcases u with ⟨u0, u1, u2⟩; rcases x with ⟨x0, x1, x2⟩; rcases y with ⟨y0, y1, y2⟩
  simp only [dot3, vadd]; ring

lemma dot3_vsmul_right (u : AG34Pt) (t : GF4) (x : AG34Pt) :
    dot3 u (vsmul t x) = t * dot3 u x := by
  rcases u with ⟨u0, u1, u2⟩; rcases x with ⟨x0, x1, x2⟩
  simp only [dot3, vsmul]; ring

lemma dot3_cross3_left (u v : AG34Pt) : dot3 (cross3 u v) u = 0 := by
  rcases u with ⟨u0, u1, u2⟩; rcases v with ⟨v0, v1, v2⟩
  simp only [dot3, cross3]
  have h1 : (u1 * v2 + u2 * v1) * u0 + (u2 * v0 + u0 * v2) * u1 + (u0 * v1 + u1 * v0) * u2 =
      (2 : GF4) * (u0 * u1 * v2 + u0 * u2 * v1 + u1 * u2 * v0) := by ring
  rw [h1, GF4.two_eq_zero, zero_mul]

lemma dot3_cross3_right (u v : AG34Pt) : dot3 (cross3 u v) v = 0 := by
  rcases u with ⟨u0, u1, u2⟩; rcases v with ⟨v0, v1, v2⟩
  simp only [dot3, cross3]
  have h1 : (u1 * v2 + u2 * v1) * v0 + (u2 * v0 + u0 * v2) * v1 + (u0 * v1 + u1 * v0) * v2 =
      (2 : GF4) * (u0 * v1 * v2 + u1 * v0 * v2 + u2 * v0 * v1) := by ring
  rw [h1, GF4.two_eq_zero, zero_mul]

lemma det3_cyclic1 (u v w : AG34Pt) : dot3 (cross3 v w) u = det3 u v w := by
  rcases u with ⟨u0, u1, u2⟩; rcases v with ⟨v0, v1, v2⟩; rcases w with ⟨w0, w1, w3⟩
  simp only [det3, dot3, cross3]; ring

lemma det3_cyclic2 (u v w : AG34Pt) : dot3 (cross3 w u) v = det3 u v w := by
  rcases u with ⟨u0, u1, u2⟩; rcases v with ⟨v0, v1, v2⟩; rcases w with ⟨w0, w1, w3⟩
  simp only [det3, dot3, cross3]; ring

lemma cramer_alpha (d₁ d₂ d₃ : AG34Pt) (α β γ : GF4) :
    dot3 (cross3 d₂ d₃) (vadd (vsmul α d₁) (vadd (vsmul β d₂) (vsmul γ d₃))) =
      α * det3 d₁ d₂ d₃ := by
  rw [dot3_vadd_right, dot3_vadd_right, dot3_vsmul_right, dot3_vsmul_right, dot3_vsmul_right,
    dot3_cross3_left, dot3_cross3_right, mul_zero, mul_zero, add_zero, add_zero, det3_cyclic1]

lemma cramer_beta (d₁ d₂ d₃ : AG34Pt) (α β γ : GF4) :
    dot3 (cross3 d₃ d₁) (vadd (vsmul α d₁) (vadd (vsmul β d₂) (vsmul γ d₃))) =
      β * det3 d₁ d₂ d₃ := by
  rw [dot3_vadd_right, dot3_vadd_right, dot3_vsmul_right, dot3_vsmul_right, dot3_vsmul_right,
    dot3_cross3_right, dot3_cross3_left, mul_zero, mul_zero, zero_add, add_zero, det3_cyclic2]

lemma cramer_gamma (d₁ d₂ d₃ : AG34Pt) (α β γ : GF4) :
    dot3 (cross3 d₁ d₂) (vadd (vsmul α d₁) (vadd (vsmul β d₂) (vsmul γ d₃))) =
      γ * det3 d₁ d₂ d₃ := by
  rw [dot3_vadd_right, dot3_vadd_right, dot3_vsmul_right, dot3_vsmul_right, dot3_vsmul_right,
    dot3_cross3_left, dot3_cross3_right, mul_zero, mul_zero, zero_add, zero_add]; rfl

lemma lin_indep_of_cross3_ne_zero {d₁ d₂ : AG34Pt} (hc : cross3 d₁ d₂ ≠ (0, 0, 0))
    {α β : GF4} (h : vadd (vsmul α d₁) (vsmul β d₂) = (0, 0, 0)) : α = 0 ∧ β = 0 := by
  have h1 : α * d₁.1 + β * d₂.1 = 0 := congrArg Prod.fst h
  have h2 : α * d₁.2.1 + β * d₂.2.1 = 0 := congrArg (fun p => p.2.1) h
  have h3 : α * d₁.2.2 + β * d₂.2.2 = 0 := congrArg (fun p => p.2.2) h
  have hc0 : α * (cross3 d₁ d₂).1 = 0 := by
    have heq : α * (d₁.2.1 * d₂.2.2 + d₁.2.2 * d₂.2.1) =
        d₂.2.2 * (α * d₁.2.1 + β * d₂.2.1) + d₂.2.1 * (α * d₁.2.2 + β * d₂.2.2) -
        (2 : GF4) * (β * d₂.2.1 * d₂.2.2) := by ring
    change α * (d₁.2.1 * d₂.2.2 + d₁.2.2 * d₂.2.1) = 0
    rw [heq, h2, h3, GF4.two_eq_zero]; ring
  have hc1 : α * (cross3 d₁ d₂).2.1 = 0 := by
    have heq : α * (d₁.2.2 * d₂.1 + d₁.1 * d₂.2.2) =
        d₂.1 * (α * d₁.2.2 + β * d₂.2.2) + d₂.2.2 * (α * d₁.1 + β * d₂.1) -
        (2 : GF4) * (β * d₂.1 * d₂.2.2) := by ring
    change α * (d₁.2.2 * d₂.1 + d₁.1 * d₂.2.2) = 0
    rw [heq, h3, h1, GF4.two_eq_zero]; ring
  have hc2 : α * (cross3 d₁ d₂).2.2 = 0 := by
    have heq : α * (d₁.1 * d₂.2.1 + d₁.2.1 * d₂.1) =
        d₂.2.1 * (α * d₁.1 + β * d₂.1) + d₂.1 * (α * d₁.2.1 + β * d₂.2.1) -
        (2 : GF4) * (β * d₂.1 * d₂.2.1) := by ring
    change α * (d₁.1 * d₂.2.1 + d₁.2.1 * d₂.1) = 0
    rw [heq, h1, h2, GF4.two_eq_zero]; ring
  have ha : α = 0 := by
    by_contra hα
    apply hc
    ext
    · exact (mul_eq_zero.mp hc0).resolve_left hα
    · exact (mul_eq_zero.mp hc1).resolve_left hα
    · exact (mul_eq_zero.mp hc2).resolve_left hα
  subst ha
  rw [zero_vsmul, zero_vadd] at h
  have hb : β = 0 := by
    by_contra hβ
    have hd2 : d₂ = (0, 0, 0) := by
      ext
      · exact (mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left hβ
      · exact (mul_eq_zero.mp (congrArg (fun p => p.2.1) h)).resolve_left hβ
      · exact (mul_eq_zero.mp (congrArg (fun p => p.2.2) h)).resolve_left hβ
    subst hd2
    apply hc; simp [cross3]
  exact ⟨rfl, hb⟩

/-- Linear part of `transvFun u` acting on displacement vectors in `GF4³`. -/
def isoDot0 (u : IsoVec) (d : AG34Pt) : GF4 :=
  u.1 * d.1 + u.2.1 * d.2.1 + u.2.2 * d.2.2 + (u.1 + u.2.1 + u.2.2) * (d.1 + d.2.1 + d.2.2)

def isoTransv (u : IsoVec) (d : AG34Pt) : AG34Pt :=
  let c := isoDot0 u d
  (d.1 + c * u.1, d.2.1 + c * u.2.1, d.2.2 + c * u.2.2)

lemma isoDot_vadd_vsmul (u : IsoVec) (p d : AG34Pt) (t : GF4) :
    isoDot u (vadd p (vsmul t d)) = isoDot u p + t * isoDot0 u d := by
  rcases u with ⟨u0, u1, u2⟩; rcases p with ⟨p0, p1, p2⟩; rcases d with ⟨d0, d1, d2⟩
  simp only [isoDot, isoDot0, vadd, vsmul]; ring

lemma transvFun_vadd_vsmul (u : IsoVec) (p d : AG34Pt) (t : GF4) :
    transvFun u (vadd p (vsmul t d)) = vadd (transvFun u p) (vsmul t (isoTransv u d)) := by
  rcases u with ⟨u0, u1, u2⟩; rcases p with ⟨p0, p1, p2⟩; rcases d with ⟨d0, d1, d2⟩
  simp only [transvFun, isoTransv, vadd, vsmul]
  have hd : isoDot (u0, u1, u2) (p0 + t * d0, p1 + t * d1, p2 + t * d2) =
      isoDot (u0, u1, u2) (p0, p1, p2) + t * isoDot0 (u0, u1, u2) (d0, d1, d2) :=
    isoDot_vadd_vsmul (u0, u1, u2) (p0, p1, p2) (d0, d1, d2) t
  rw [hd]
  ext <;> dsimp only <;> ring

lemma isoDot0_missing (u : IsoVec) (c : GF4) : isoDot0 u (c, c, c) = 0 := by
  rcases u with ⟨u0, u1, u2⟩
  simp only [isoDot0]
  have h1 : u0 * c + u1 * c + u2 * c + (u0 + u1 + u2) * (c + c + c) =
      (2 : GF4) * (2 * (u0 + u1 + u2) * c) := by ring
  rw [h1, GF4.two_eq_zero, zero_mul]

lemma transvFun_vadd_missing (u : IsoVec) (x : AG34Pt) (c : GF4) :
    transvFun u (vadd x (c, c, c)) = vadd (transvFun u x) (c, c, c) := by
  have h := transvFun_vadd_vsmul u x (c, c, c) 1
  rw [one_vsmul, one_vsmul] at h
  have hi : isoTransv u (c, c, c) = (c, c, c) := by
    simp only [isoTransv, isoDot0_missing, zero_mul, add_zero]
  rwa [hi] at h

lemma isoTransv_invol (u : IsoVec) (d : AG34Pt) : isoTransv u (isoTransv u d) = d := by
  have h1 := transvFun_invol u (vadd (0, 0, 0) (vsmul 1 d))
  rw [transvFun_vadd_vsmul, transvFun_vadd_vsmul, transvFun_invol, one_vsmul, one_vsmul, zero_vadd] at h1
  have h2 := congrArg (vadd (0, 0, 0)) h1
  rw [zero_vadd, zero_vadd] at h2
  exact h2

lemma transvFun_vadd (u : IsoVec) (x y : AG34Pt) :
    vadd (transvFun u x) (transvFun u y) = isoTransv u (vadd x y) := by
  have h := transvFun_vadd_vsmul u y (vadd x y) 1
  rw [one_vsmul, one_vsmul] at h
  have hxy : vadd y (vadd x y) = x := by
    rw [vadd_comm x y, ← vadd_assoc, vadd_self, zero_vadd]
  rw [hxy] at h
  have h2 := congrArg (vadd (transvFun u y)) h
  rw [← vadd_assoc, vadd_self, zero_vadd, vadd_comm (transvFun u y)] at h2
  exact h2

lemma isoTransv_missing_iff (u : IsoVec) (d : AG34Pt) :
    IsMissingDir (isoTransv u d) ↔ IsMissingDir d := by
  constructor
  · intro h
    rcases (isMissingDir_iff _).mp h with ⟨c, hc⟩
    have hinv := congrArg (isoTransv u) hc
    rw [isoTransv_invol] at hinv
    have hfix : isoTransv u (c, c, c) = (c, c, c) := by
      simp only [isoTransv, isoDot0_missing, zero_mul, add_zero]
    rw [hfix] at hinv
    exact (isMissingDir_iff d).mpr ⟨c, hinv⟩
  · intro h
    rcases (isMissingDir_iff d).mp h with ⟨c, rfl⟩
    have hfix : isoTransv u (c, c, c) = (c, c, c) := by
      simp only [isoTransv, isoDot0_missing, zero_mul, add_zero]
    rw [hfix]; exact ⟨rfl, rfl⟩

lemma autFromE3_vadd_missing (v x : AG34Pt) (c : GF4) :
    autFromE3 v (vadd x (c, c, c)) = vadd (autFromE3 v x) (c, c, c) := by
  simp only [autFromE3, Equiv.trans_apply]
  change transvFun _ (transvFun _ (vadd x (c, c, c))) = vadd (transvFun _ (transvFun _ x)) (c, c, c)
  rw [transvFun_vadd_missing, transvFun_vadd_missing]

lemma autFromE3_symm_vadd_missing (v x : AG34Pt) (c : GF4) :
    (autFromE3 v).symm (vadd x (c, c, c)) = vadd ((autFromE3 v).symm x) (c, c, c) := by
  apply (autFromE3 v).injective
  rw [autFromE3_vadd_missing, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma autFromE3_missing_iff (v x y : AG34Pt) :
    IsMissingDir (vadd (autFromE3 v x) (autFromE3 v y)) ↔ IsMissingDir (vadd x y) := by
  simp only [autFromE3, Equiv.trans_apply]
  change IsMissingDir (vadd (transvFun _ (transvFun _ x)) (transvFun _ (transvFun _ y))) ↔ _
  rw [transvFun_vadd, transvFun_vadd, isoTransv_missing_iff, isoTransv_missing_iff]

lemma autFromE3_symm_missing_iff (v x y : AG34Pt) :
    IsMissingDir (vadd ((autFromE3 v).symm x) ((autFromE3 v).symm y)) ↔ IsMissingDir (vadd x y) := by
  have h := autFromE3_missing_iff v ((autFromE3 v).symm x) ((autFromE3 v).symm y)
  simp only [Equiv.apply_symm_apply] at h
  exact h.symm

lemma transv_image_affLine (u : IsoVec) (p d : AG34Pt) :
    (affLine p d).image (transv u) = affLine (transv u p) (isoTransv u d) := by
  ext x
  simp only [Finset.mem_image, affLine, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, (transvFun_vadd_vsmul u p d t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨vadd p (vsmul t d), ⟨t, rfl⟩, transvFun_vadd_vsmul u p d t⟩

/-- Explicit hyperplane witness `w ∈ hyp (0,0,0) ∩ hyp y` avoiding both `(1,1,1)` and `y + (1,1,1)`
for every non-missing `y : AG34Pt`. -/
def witnessForZero (y : AG34Pt) : AG34Pt :=
  let cands : List GF4 := [0, 1, GF4.w, GF4.w2]
  let mkPt (t : GF4) : AG34Pt :=
    if y.1 ≠ y.2.2 then
      let w0 := (y.2.2 + t * (y.2.1 + y.2.2)) * (y.1 + y.2.2)⁻¹
      (w0, t, 1 + w0 + t)
    else
      let w1 := y.2.2 * (y.2.1 + y.2.2)⁻¹
      (t, w1, 1 + t + w1)
  match cands.find? (fun t =>
      let w := mkPt t
      decide (w ≠ (1, 1, 1) ∧ w ≠ vadd y (1, 1, 1))) with
  | some t => mkPt t
  | none => (0, 0, 1)

lemma witnessForZero_spec (y : AG34Pt) (hnm : ¬ IsMissingDir y) :
    let w := witnessForZero y
    dot w (0, 0, 0) = 0 ∧ dot w y = 0 ∧ (0, 0, 0) ≠ vadd w (1, 1, 1) ∧ y ≠ vadd w (1, 1, 1) := by
  revert y hnm; decide

/-- Every non-missing pair `{x, y}` in `AG(3, 4)` has `h {x, y} = 2`. -/
lemma IsAG34DualPoly.nonmissing_pair_eq_two {h : Finset AG34Pt → ℝ} (hh : IsAG34DualPoly h)
    {x y : AG34Pt} (hnm : ¬ IsMissingDir (vadd x y)) : h {x, y} = 2 := by
  let φ := autFromE3 x
  let h1 : Finset AG34Pt → ℝ := fun A => h (A.image φ)
  have hh1 : IsAG34DualPoly h1 := hh.pullback φ (autFromE3_adj x)
  let y' := φ.symm y
  have hnm' : ¬ IsMissingDir y' := by
    have h0 : φ.symm x = (0, 0, 0) := by
      apply φ.injective; rw [Equiv.apply_symm_apply, autFromE3_apply_zero]
    have h1' := (autFromE3_symm_missing_iff x x y).mpr
    rw [h0, zero_vadd] at h1'
    exact fun hm => hnm ((autFromE3_symm_missing_iff x x y).mp (by rwa [h0, zero_vadd]))
  obtain ⟨hw0, hwy, hne0, hney⟩ := witnessForZero_spec y' hnm'
  let w := witnessForZero y'
  let ψ := autFromE3 w
  let h2 : Finset AG34Pt → ℝ := fun A => h1 (A.image ψ)
  have hh2 : IsAG34DualPoly h2 := hh1.pullback ψ (autFromE3_adj w)
  let a := ψ.symm (0, 0, 0)
  let b := ψ.symm y'
  have ha_hyp : a ∈ hyp (0, 0, 0) := by
    simp only [hyp, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdot : dot a (0, 0, 0) = 0 := by
      rw [← autFromE3_dot w a (0, 0, 0), Equiv.apply_symm_apply, autFromE3_apply_zero, dot_comm]
      exact hw0
    refine ⟨?_, hdot⟩
    intro heq; rw [heq, dot_self] at hdot; exact absurd hdot (by decide)
  have hb_hyp : b ∈ hyp (0, 0, 0) := by
    simp only [hyp, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdot : dot b (0, 0, 0) = 0 := by
      rw [← autFromE3_dot w b (0, 0, 0), Equiv.apply_symm_apply, autFromE3_apply_zero, dot_comm]
      exact hwy
    refine ⟨?_, hdot⟩
    intro heq; rw [heq, dot_self] at hdot; exact absurd hdot (by decide)
  have haO : a ≠ (1, 1, 1) := by
    intro heq
    apply hne0
    have h1' := congrArg ψ heq
    rw [Equiv.apply_symm_apply] at h1'
    have h2' : ψ (1, 1, 1) = vadd w (1, 1, 1) := by
      have := autFromE3_vadd_missing w (0, 0, 0) 1
      rwa [zero_vadd, autFromE3_apply_zero] at this
    exact h1'.trans h2'
  have hbO : b ≠ (1, 1, 1) := by
    intro heq
    apply hney
    have h1' := congrArg ψ heq
    rw [Equiv.apply_symm_apply] at h1'
    have h2' : ψ (1, 1, 1) = vadd w (1, 1, 1) := by
      have := autFromE3_vadd_missing w (0, 0, 0) 1
      rwa [zero_vadd, autFromE3_apply_zero] at this
    exact h1'.trans h2'
  have hab : a ≠ b := by
    intro heq
    have h0y : (0, 0, 0) = y' := ψ.symm.injective heq
    exact hnm' (h0y ▸ ⟨rfl, rfl⟩)
  have h2eq : h2 {a, b} = 2 := hh2.pair_in_He3_eq_two a ha_hyp b hb_hyp haO hbO hab
  have him : ({a, b} : Finset AG34Pt).image ψ = {(0, 0, 0), y'} := by
    simp [a, b]
  have him2 : ({(0, 0, 0), y'} : Finset AG34Pt).image φ = {x, y} := by
    simp [y', φ, autFromE3_apply_zero]
  dsimp only [h2, h1] at h2eq
  rwa [him, him2] at h2eq

/-- Transvection witnessing each of the 5 nucleus-line directions inside `hyp (0, 0, 0)`. -/
def nuclTransv (e : AG34Pt) : IsoVec :=
  if e.1 = 0 then (1, 0, 1)
  else if e.2.1 = 0 then (0, 1, 1)
  else if e.2.2 = 0 then (0, 0, 0)
  else if e.2.1 = GF4.w * e.1 then (0, GF4.w, GF4.w)
  else (0, GF4.w2, GF4.w2)

lemma nuclTransv_mem (e : AG34Pt) :
    nuclTransv e ∈ ({(0, 0, 0), (0, 1, 1), (0, GF4.w2, GF4.w2), (0, GF4.w, GF4.w), (1, 0, 1)} :
      Finset IsoVec) := by
  revert e; decide

lemma nuclTransv_covers (e : AG34Pt) (hne : e ≠ (0, 0, 0)) (hsum : e.1 + e.2.1 + e.2.2 = 0) :
    ∀ t : GF4, transv (nuclTransv e) (vadd (1, 1, 1) (vsmul t e)) ∈ hyp (0, 0, 0) ∩ hyp (1, 1, 0) := by
  intro t
  simp only [Finset.mem_inter, hyp, Finset.mem_filter, Finset.mem_univ, true_and]
  revert e hne hsum t; decide

/-- Every affine line inside `hyp (0, 0, 0)` (all 20 of them: 15 forced + 5 nucleus) has `h L ≤ 2`. -/
lemma IsAG34DualPoly.affLine_in_He3_le_two {h : Finset AG34Pt → ℝ} (hh : IsAG34DualPoly h)
    {q e : AG34Pt} (hq : q ∈ hyp (0, 0, 0)) (hne : e ≠ (0, 0, 0))
    (hsum : e.1 + e.2.1 + e.2.2 = 0) :
    h (affLine q e) ≤ 2 := by
  have hq_sum : q.1 + q.2.1 + q.2.2 = 1 := by
    have hdot := (Finset.mem_filter.mp hq).2.2
    simp only [dot, mul_zero, zero_add, add_zero, mul_one] at hdot
    have h1 : q.1 + q.2.1 + q.2.2 = (1 + q.1 + q.2.1 + q.2.2) + 1 - (2 : GF4) := by ring
    rw [h1, hdot, GF4.two_eq_zero]; ring
  by_cases hO : (1, 1, 1) ∈ affLine q e
  · -- Nucleus line case: `affLine q e = affLine (1, 1, 1) e`
    have hL_eq : affLine q e = affLine (1, 1, 1) e := by
      rcases Finset.mem_image.mp hO with ⟨t0, _, ht0⟩
      ext x
      simp only [affLine, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨t0 + t, ?_⟩
        rw [← ht0, vadd_assoc, ← add_vsmul, ← add_assoc, GF4.add_self, zero_add]
      · rintro ⟨t, rfl⟩
        refine ⟨t0 + t, ?_⟩
        rw [← ht0, vadd_assoc, ← add_vsmul]
    rw [hL_eq]
    have hsub : affLine (1, 1, 1) e ⊆
        (hyp (0, 0, 0) ∩ hyp (1, 1, 0)).image (transv (nuclTransv e)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
      exact Finset.mem_image.mpr
        ⟨transv (nuclTransv e) (vadd (1, 1, 1) (vsmul t e)),
         nuclTransv_covers e hne hsum t, transvFun_invol _ _⟩
    exact le_trans (hh.poly.mono hsub) (hh.nucl_in_He3_le_two (nuclTransv e) (nuclTransv_mem e))
  · -- Forced line case: construct `v = s⁻¹ • (q × e) ∈ hyp (0,0,0) \ {(1,1,1)}`
    let c := cross3 q e
    let s := c.1 + c.2.1 + c.2.2
    have hs : s ≠ 0 := by
      intro hs0
      apply hO
      have hq1 : q.1 = 1 + q.2.1 + q.2.2 := by
        have h1 : q.1 = (q.1 + q.2.1 + q.2.2) + q.2.1 + q.2.2 - (2 : GF4) * (q.2.1 + q.2.2) := by ring
        rw [h1, hq_sum, GF4.two_eq_zero]; ring
      have he1 : e.1 = e.2.1 + e.2.2 := by
        have h1 : e.1 = (e.1 + e.2.1 + e.2.2) + e.2.1 + e.2.2 - (2 : GF4) * (e.2.1 + e.2.2) := by ring
        rw [h1, hsum, GF4.two_eq_zero]; ring
      have hcross_zero : cross3 (vadd q (1, 1, 1)) e = (0, 0, 0) := by
        have hsum_c : (cross3 (vadd q (1, 1, 1)) e).1 = s := by
          simp only [cross3, vadd, s, c, hq1, he1]
          have h1 : (q.2.1 + 1) * e.2.2 + (q.2.2 + 1) * e.2.1 =
              (q.2.1 * e.2.2 + q.2.2 * e.2.1) +
              (q.2.2 * (e.2.1 + e.2.2) + (1 + q.2.1 + q.2.2) * e.2.2) +
              ((1 + q.2.1 + q.2.2) * e.2.1 + q.2.1 * (e.2.1 + e.2.2)) -
              (2 : GF4) * (q.2.1 * e.2.2 + q.2.2 * e.2.1 + q.2.2 * e.2.2 + q.2.1 * e.2.1) := by ring
          rw [h1, GF4.two_eq_zero]; ring
        have hsum_c2 : (cross3 (vadd q (1, 1, 1)) e).2.1 = s := by
          simp only [cross3, vadd, s, c, hq1, he1]
          have h1 : (q.2.2 + 1) * (e.2.1 + e.2.2) + (1 + q.2.1 + q.2.2 + 1) * e.2.2 =
              (q.2.1 * e.2.2 + q.2.2 * e.2.1) +
              (q.2.2 * (e.2.1 + e.2.2) + (1 + q.2.1 + q.2.2) * e.2.2) +
              ((1 + q.2.1 + q.2.2) * e.2.1 + q.2.1 * (e.2.1 + e.2.2)) +
              (2 : GF4) * (e.2.2 - q.2.1 * e.2.2 - q.2.2 * e.2.1 - q.2.1 * e.2.1) := by ring
          rw [h1, GF4.two_eq_zero]; ring
        have hsum_c3 : (cross3 (vadd q (1, 1, 1)) e).2.2 = s := by
          simp only [cross3, vadd, s, c, hq1, he1]
          have h1 : (1 + q.2.1 + q.2.2 + 1) * e.2.1 + (q.2.1 + 1) * (e.2.1 + e.2.2) =
              (q.2.1 * e.2.2 + q.2.2 * e.2.1) +
              (q.2.2 * (e.2.1 + e.2.2) + (1 + q.2.1 + q.2.2) * e.2.2) +
              ((1 + q.2.1 + q.2.2) * e.2.1 + q.2.1 * (e.2.1 + e.2.2)) +
              (2 : GF4) * (e.2.1 - q.2.1 * e.2.2 - q.2.2 * e.2.1 - q.2.2 * e.2.2) := by ring
          rw [h1, GF4.two_eq_zero]; ring
        ext <;> simp only [hsum_c, hsum_c2, hsum_c3, hs0]
      -- Since `e ≠ 0` and `cross3 (q + (1,1,1)) e = 0`, `q + (1,1,1) = t • e` for some `t`!
      have hprop : ∃ t : GF4, vadd q (1, 1, 1) = vsmul t e := by
        set d := vadd q (1, 1, 1)
        have hc1 : d.2.1 * e.2.2 + d.2.2 * e.2.1 = 0 := congrArg Prod.fst hcross_zero
        have hc2 : d.2.2 * e.1 + d.1 * e.2.2 = 0 := congrArg (fun p => p.2.1) hcross_zero
        have hc3 : d.1 * e.2.1 + d.2.1 * e.1 = 0 := congrArg (fun p => p.2.2) hcross_zero
        by_cases he0 : e.1 ≠ 0
        · refine ⟨d.1 * e.1⁻¹, ?_⟩
          ext
          · simp [vsmul, mul_assoc, inv_mul_cancel₀ he0]
          · simp only [vsmul]
            have h1 := congrArg (· * e.1⁻¹) hc3
            rw [add_mul, mul_assoc d.2.1, mul_inv_cancel₀ he0, mul_one, zero_mul] at h1
            have h2 := congrArg (d.2.1 + ·) h1
            rw [add_comm (d.1 * e.2.1 * e.1⁻¹), ← add_assoc, GF4.add_self, zero_add, add_zero] at h2
            rw [← h2]; ring
          · simp only [vsmul]
            have h1 := congrArg (· * e.1⁻¹) hc2
            rw [add_mul, mul_assoc d.2.2, mul_inv_cancel₀ he0, mul_one, zero_mul] at h1
            have h2 := congrArg (d.2.2 + ·) h1
            rw [← add_assoc, GF4.add_self, zero_add, add_zero] at h2
            rw [← h2]; ring
        · push Not at he0
          by_cases he1' : e.2.1 ≠ 0
          · refine ⟨d.2.1 * e.2.1⁻¹, ?_⟩
            ext
            · simp only [vsmul, he0, mul_zero]
              rw [he0, mul_zero, add_zero] at hc3
              exact (mul_eq_zero.mp hc3).resolve_right he1'
            · simp [vsmul, mul_assoc, inv_mul_cancel₀ he1']
            · simp only [vsmul]
              have h1 := congrArg (· * e.2.1⁻¹) hc1
              rw [add_mul, mul_assoc d.2.2, mul_inv_cancel₀ he1', mul_one, zero_mul] at h1
              have h2 := congrArg (d.2.2 + ·) h1
              rw [add_comm (d.2.1 * e.2.2 * e.2.1⁻¹), ← add_assoc, GF4.add_self, zero_add, add_zero] at h2
              rw [← h2]; ring
          · push Not at he1'
            have he2 : e.2.2 ≠ 0 := by
              intro he2; apply hne; ext <;> assumption
            refine ⟨d.2.2 * e.2.2⁻¹, ?_⟩
            ext
            · simp only [vsmul, he0, mul_zero]
              rw [he0, mul_zero, zero_add] at hc2
              exact (mul_eq_zero.mp hc2).resolve_right he2
            · simp only [vsmul, he1', mul_zero]
              rw [he1', mul_zero, add_zero] at hc1
              exact (mul_eq_zero.mp hc1).resolve_right he2
            · simp [vsmul, mul_assoc, inv_mul_cancel₀ he2]
      rcases hprop with ⟨t, ht⟩
      refine Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ?_⟩
      rw [← ht, ← vadd_assoc, vadd_self, zero_vadd]
    let v : AG34Pt := vsmul s⁻¹ c
    have hv_sum : v.1 + v.2.1 + v.2.2 = 1 := by
      simp only [v, vsmul]
      rw [← mul_add, ← mul_add]
      exact inv_mul_cancel₀ hs
    have hv3 : 1 + v.1 + v.2.1 + v.2.2 = 0 := by
      have h1 : 1 + v.1 + v.2.1 + v.2.2 = 1 + (v.1 + v.2.1 + v.2.2) := by ring
      rw [h1, hv_sum, GF4.add_self]
    have hv_hyp : v ∈ hyp (0, 0, 0) := by
      simp only [hyp, Finset.mem_filter, Finset.mem_univ, true_and]
      have hdot : dot v (0, 0, 0) = 0 := by
        simp only [dot, mul_zero, zero_add, add_zero, mul_one]
        exact hv3
      exact ⟨fun h => by rw [h, dot_self] at hdot; exact absurd hdot (by decide), hdot⟩
    have hv_dot_q : dot v q = 0 := by
      simp only [dot, hv3, zero_mul, add_zero]
      change dot3 v q = 0
      simp only [v, dot3, vsmul]
      have h1 : s⁻¹ * c.1 * q.1 + s⁻¹ * c.2.1 * q.2.1 + s⁻¹ * c.2.2 * q.2.2 = s⁻¹ * dot3 c q := by
        simp only [dot3]; ring
      rw [h1, dot3_cross3_left, mul_zero]
    have hv_dot_e : dot3 v e = 0 := by
      simp only [v, dot3, vsmul]
      have h1 : s⁻¹ * c.1 * e.1 + s⁻¹ * c.2.1 * e.2.1 + s⁻¹ * c.2.2 * e.2.2 = s⁻¹ * dot3 c e := by
        simp only [dot3]; ring
      rw [h1, dot3_cross3_right, mul_zero]
    have hvO : v ≠ (1, 1, 1) := by
      intro heq; rw [heq] at hv_dot_q
      have h1 : dot (1, 1, 1) q = 1 := by
        simp only [dot, one_mul]
        have h2 : (1 : GF4) + 1 + 1 + 1 = 0 := rfl
        rw [h2, zero_mul, add_zero]; exact hq_sum
      rw [h1] at hv_dot_q; exact absurd hv_dot_q (by decide)
    rcases (ag34ToPetersen_some_iff v).mp ⟨hv_hyp, hvO⟩ with ⟨k, hk⟩
    have hL_sub : affLine q e ⊆ hyp (0, 0, 0) ∩ hyp (petersenToAG34 k) := by
      rw [hk]
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
      have hx_sum : (vadd q (vsmul t e)).1 + (vadd q (vsmul t e)).2.1 + (vadd q (vsmul t e)).2.2 = 1 := by
        simp only [vadd, vsmul]
        have h1 : (q.1 + t * e.1) + (q.2.1 + t * e.2.1) + (q.2.2 + t * e.2.2) =
            (q.1 + q.2.1 + q.2.2) + t * (e.1 + e.2.1 + e.2.2) := by ring
        rw [h1, hq_sum, hsum, mul_zero, add_zero]
      have hx_dot0 : dot (vadd q (vsmul t e)) (0, 0, 0) = 0 := by
        simp only [dot, mul_zero, zero_add, add_zero, mul_one]
        have h1 : 1 + (vadd q (vsmul t e)).1 + (vadd q (vsmul t e)).2.1 + (vadd q (vsmul t e)).2.2 =
            1 + ((vadd q (vsmul t e)).1 + (vadd q (vsmul t e)).2.1 + (vadd q (vsmul t e)).2.2) := by ring
        rw [h1, hx_sum, GF4.add_self]
      have hx_dotv : dot (vadd q (vsmul t e)) v = 0 := by
        rw [dot_comm]
        simp only [dot, hv3, zero_mul, add_zero]
        change dot3 v (vadd q (vsmul t e)) = 0
        rw [dot3_vadd_right, dot3_vsmul_right, hv_dot_e, mul_zero, add_zero]
        have hq3 : dot v q = dot3 v q := by
          simp only [dot, dot3, hv3, zero_mul, add_zero]
        rwa [← hq3]
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => by rw [h, dot_self] at hx_dot0; exact absurd hx_dot0 (by decide), hx_dot0⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => by rw [h, dot_self] at hx_dotv; exact absurd hx_dotv (by decide), hx_dotv⟩
    let cd := petersenLineOrthPair k
    have hforced : h (hyp (0, 0, 0) ∩ hyp (petersenToAG34 k)) = 2 := by
      refine hh.forced_inter_eq_two
        ((show ∀ e : Fin 15, (0, 0, 0) ≠ petersenToAG34 e by decide) k)
        ((show ∀ e : Fin 15, dot (0, 0, 0) (petersenToAG34 e) = 0 by decide) k) ?_ ?_
        ((show ∀ e : Fin 15, (petersenLineOrthPair e).1 ≠ (petersenLineOrthPair e).2 by decide) k)
        ((show ∀ e : Fin 15, dot (petersenLineOrthPair e).1 (petersenLineOrthPair e).2 = 0 by decide) k)
      · simp only [Finset.mem_inter, hyp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (show ∀ e : Fin 15, ((petersenLineOrthPair e).1 ≠ (0, 0, 0) ∧
            dot (petersenLineOrthPair e).1 (0, 0, 0) = 0) ∧
            ((petersenLineOrthPair e).1 ≠ petersenToAG34 e ∧
            dot (petersenLineOrthPair e).1 (petersenToAG34 e) = 0) by decide) k
      · simp only [Finset.mem_inter, hyp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (show ∀ e : Fin 15, ((petersenLineOrthPair e).2 ≠ (0, 0, 0) ∧
            dot (petersenLineOrthPair e).2 (0, 0, 0) = 0) ∧
            ((petersenLineOrthPair e).2 ≠ petersenToAG34 e ∧
            dot (petersenLineOrthPair e).2 (petersenToAG34 e) = 0) by decide) k
    exact le_trans (hh.poly.mono hL_sub) (le_of_eq hforced)

/-- Every non-missing affine line `affLine p d` (`¬ IsMissingDir d`) has `h (affLine p d) = 2`. -/
lemma IsAG34DualPoly.nonmissing_line_eq_two {h : Finset AG34Pt → ℝ} (hh : IsAG34DualPoly h)
    {p d : AG34Pt} (hnm : ¬ IsMissingDir d) : h (affLine p d) = 2 := by
  have hge : 2 ≤ h (affLine p d) := by
    have hsub : ({p, vadd p d} : Finset AG34Pt) ⊆ affLine p d := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by rw [zero_vsmul, vadd_zero]⟩
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by rw [one_vsmul]⟩
    have hpair : h {p, vadd p d} = 2 := by
      refine hh.nonmissing_pair_eq_two ?_
      rwa [← vadd_assoc, vadd_self, zero_vadd]
    linarith [hh.poly.mono hsub]
  have hle : h (affLine p d) ≤ 2 := by
    -- Transport `p` to `(0, 0, 0)` via `φ := autFromE3 p`:
    let φ := autFromE3 p
    let h1 : Finset AG34Pt → ℝ := fun A => h (A.image φ)
    have hh1 : IsAG34DualPoly h1 := hh.pullback φ (autFromE3_adj p)
    let d1 := isoTransv (reachE3 p).1 (isoTransv (reachE3 p).2 d)
    have hnm1 : ¬ IsMissingDir d1 := by
      simpa only [d1, isoTransv_missing_iff] using hnm
    have him1 : (affLine (0, 0, 0) d1).image φ = affLine p d := by
      simp only [φ, autFromE3, Equiv.coe_trans, ← Finset.image_image]
      rw [transv_image_affLine, transv_image_affLine]
      have h0 : transv (reachE3 p).2 (transv (reachE3 p).1 (0, 0, 0)) = p := reachE3_spec p
      have hd : isoTransv (reachE3 p).2 (isoTransv (reachE3 p).1 d1) = d := by
        dsimp only [d1]; rw [isoTransv_invol, isoTransv_invol]
      rw [h0, hd]
    -- Find `w` orthogonal to both `(0, 0, 0)` and `d1`, hence to the entire line `affLine (0, 0, 0) d1`:
    obtain ⟨hw0, hwd1, _, _⟩ := witnessForZero_spec d1 hnm1
    let w := witnessForZero d1
    let ψ := autFromE3 w
    let h2 : Finset AG34Pt → ℝ := fun A => h1 (A.image ψ)
    have hh2 : IsAG34DualPoly h2 := hh1.pullback ψ (autFromE3_adj w)
    let q2 := ψ.symm (0, 0, 0)
    let e2 := isoTransv (reachE3 w).1 (isoTransv (reachE3 w).2 d1)
    have him2 : (affLine q2 e2).image ψ = affLine (0, 0, 0) d1 := by
      simp only [ψ, autFromE3, Equiv.coe_trans, ← Finset.image_image]
      rw [transv_image_affLine, transv_image_affLine]
      have hq : transv (reachE3 w).2 (transv (reachE3 w).1 q2) = (0, 0, 0) :=
        ψ.apply_symm_apply (0, 0, 0)
      have he : isoTransv (reachE3 w).2 (isoTransv (reachE3 w).1 e2) = d1 := by
        dsimp only [e2]; rw [isoTransv_invol, isoTransv_invol]
      rw [hq, he]
    have hq2_hyp : q2 ∈ hyp (0, 0, 0) := by
      simp only [hyp, Finset.mem_filter, Finset.mem_univ, true_and]
      have hdot : dot q2 (0, 0, 0) = 0 := by
        rw [← autFromE3_dot w q2 (0, 0, 0), Equiv.apply_symm_apply, autFromE3_apply_zero, dot_comm]
        exact hw0
      exact ⟨fun h => by rw [h, dot_self] at hdot; exact absurd hdot (by decide), hdot⟩
    have he2_ne : e2 ≠ (0, 0, 0) :=
      isMissingDir_not_zero (by simpa only [e2, isoTransv_missing_iff] using hnm1)
    have hq2e2_hyp : vadd q2 e2 ∈ hyp (0, 0, 0) := by
      have hmem : vadd q2 e2 ∈ affLine q2 e2 :=
        Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by rw [one_vsmul]⟩
      have him_pt : ψ (vadd q2 e2) = d1 := by
        have h1' : ψ (vadd q2 e2) = vadd (ψ q2) d1 := by
          rw [← one_vsmul e2]
          simp only [ψ, autFromE3, Equiv.trans_apply]
          change transvFun _ (transvFun _ (vadd q2 (vsmul 1 e2))) = _
          rw [transvFun_vadd_vsmul, transvFun_vadd_vsmul, one_vsmul]
          have : isoTransv (reachE3 w).2 (isoTransv (reachE3 w).1 e2) = d1 := by
            dsimp only [e2]; rw [isoTransv_invol, isoTransv_invol]
          rw [this]; rfl
        rw [h1', Equiv.apply_symm_apply, zero_vadd]
      have hdot : dot (vadd q2 e2) (0, 0, 0) = 0 := by
        rw [← autFromE3_dot w (vadd q2 e2) (0, 0, 0), him_pt, autFromE3_apply_zero, dot_comm]
        exact hwd1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => by rw [h, dot_self] at hdot; exact absurd hdot (by decide), hdot⟩
    have he2_sum : e2.1 + e2.2.1 + e2.2.2 = 0 := by
      have hq_s : 1 + q2.1 + q2.2.1 + q2.2.2 = 0 := by
        have hdot := (Finset.mem_filter.mp hq2_hyp).2.2
        simp only [dot, mul_zero, zero_add, add_zero, mul_one] at hdot; exact hdot
      have hqe_s : 1 + (q2.1 + e2.1) + (q2.2.1 + e2.2.1) + (q2.2.2 + e2.2.2) = 0 := by
        have hdot := (Finset.mem_filter.mp hq2e2_hyp).2.2
        simp only [dot, vadd, mul_zero, zero_add, add_zero, mul_one] at hdot; exact hdot
      have hdiff : e2.1 + e2.2.1 + e2.2.2 =
          (1 + (q2.1 + e2.1) + (q2.2.1 + e2.2.1) + (q2.2.2 + e2.2.2)) -
          (1 + q2.1 + q2.2.1 + q2.2.2) := by ring
      rw [hdiff, hqe_s, hq_s, sub_self]
    have h2le := hh2.affLine_in_He3_le_two hq2_hyp he2_ne he2_sum
    dsimp only [h2, h1] at h2le
    rwa [him2, him1] at h2le
  linarith

/-- Submodular closure induction: if adjoining every point `q ∈ T` individually to `S`
costs zero (`h (insert q S) ≤ h S`), then `h (S ∪ T) ≤ h S`. -/
lemma polymatroid_union_le_of_insert_le {α : Type*} [DecidableEq α]
    {h : Finset α → ℝ} (hh : IsPolymatroid h) (S T : Finset α)
    (hstep : ∀ q ∈ T, h (insert q S) ≤ h S) : h (S ∪ T) ≤ h S := by
  induction T using Finset.induction with
  | empty => simp
  | @insert q T' hq ih =>
    have h1 : h (S ∪ T') ≤ h S := ih (fun x hx => hstep x (Finset.mem_insert_of_mem hx))
    have h2 : h (insert q S) ≤ h S := hstep q (Finset.mem_insert_self q T')
    have hu : (S ∪ T') ∪ insert q S = S ∪ insert q T' := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hi : S ⊆ (S ∪ T') ∩ insert q S := by
      intro x hx; exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx, Finset.mem_insert_of_mem hx⟩
    have hs := hh.submod (S ∪ T') (insert q S)
    have hm := hh.mono hi
    rw [hu] at hs
    linarith

/-- Zero-cost closure along a non-missing line hitting `S` in two distinct points `u, v`. -/
lemma IsAG34DualPoly.zero_cost_nonmissing_line {h : Finset AG34Pt → ℝ} (hh : IsAG34DualPoly h)
    {S : Finset AG34Pt} {u v q : AG34Pt}
    (hu : u ∈ S) (hv : v ∈ S) (hnm : ¬ IsMissingDir (vadd u v))
    (hq : q ∈ affLine u (vadd u v)) : h (insert q S) ≤ h S := by
  let L := affLine u (vadd u v)
  have hL : h L = 2 := hh.nonmissing_line_eq_two hnm
  have huv_sub : ({u, v} : Finset AG34Pt) ⊆ S ∩ L := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hu,
        Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by rw [zero_vsmul, vadd_zero]⟩⟩
    · exact Finset.mem_inter.mpr ⟨hv,
        Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by rw [one_vsmul, ← vadd_assoc, vadd_self, zero_vadd]⟩⟩
  have huv_eq : h {u, v} = 2 := hh.nonmissing_pair_eq_two hnm
  have hs := hh.poly.submod S L
  have hm1 := hh.poly.mono huv_sub
  have hq_sub : insert q S ⊆ S ∪ L := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact Finset.mem_union_right _ hq
    · exact Finset.mem_union_left _ hxS
  have hm2 := hh.poly.mono hq_sub
  linarith

/-- Helper: if both spanning directions `d₁, d₂` are non-missing and linearly independent,
then `affPlane a d₁ d₂` closes at zero cost from `{a, a + d₁, a + d₂}`. -/
private lemma IsAG34DualPoly.affPlane_h_le_of_nonmissing_dirs
    {h : Finset AG34Pt → ℝ} (hh : IsAG34DualPoly h)
    {a d₁ d₂ : AG34Pt} (hc : cross3 d₁ d₂ ≠ (0, 0, 0))
    (hnm1 : ¬ IsMissingDir d₁) (hnm2 : ¬ IsMissingDir d₂) :
    h (affPlane a d₁ d₂) ≤ h {a, vadd a d₁, vadd a d₂} := by
  let S0 : Finset AG34Pt := {a, vadd a d₁, vadd a d₂}
  let L1 := affLine a d₁
  let L2 := affLine a d₂
  let S2 : Finset AG34Pt := S0 ∪ L1 ∪ L2
  have hS1 : h (S0 ∪ L1) ≤ h S0 := by
    refine polymatroid_union_le_of_insert_le hh.poly S0 L1 (fun q hq => ?_)
    have hnm' : ¬ IsMissingDir (vadd a (vadd a d₁)) := by
      rwa [← vadd_assoc, vadd_self, zero_vadd]
    have hq' : q ∈ affLine a (vadd a (vadd a d₁)) := by
      rwa [← vadd_assoc, vadd_self, zero_vadd]
    exact hh.zero_cost_nonmissing_line (by simp [S0]) (by simp [S0]) hnm' hq'
  have hS2 : h S2 ≤ h S0 := by
    have hstep : h ((S0 ∪ L1) ∪ L2) ≤ h (S0 ∪ L1) := by
      refine polymatroid_union_le_of_insert_le hh.poly (S0 ∪ L1) L2 (fun q hq => ?_)
      have hnm' : ¬ IsMissingDir (vadd a (vadd a d₂)) := by
        rwa [← vadd_assoc, vadd_self, zero_vadd]
      have hq' : q ∈ affLine a (vadd a (vadd a d₂)) := by
        rwa [← vadd_assoc, vadd_self, zero_vadd]
      exact hh.zero_cost_nonmissing_line
        (Finset.mem_union_left _ (by simp [S0]))
        (Finset.mem_union_left _ (by simp [S0])) hnm' hq'
    exact le_trans hstep hS1
  have hP_step : ∀ q ∈ affPlane a d₁ d₂, h (insert q S2) ≤ h S2 := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨t, s⟩, _, rfl⟩
    by_cases hs : s = 0
    · subst hs
      have hmem : vadd a (vadd (vsmul t d₁) (vsmul 0 d₂)) ∈ S2 := by
        rw [zero_vsmul, vadd_zero]
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))
      rw [Finset.insert_eq_of_mem hmem]
    · by_cases ht : t = 0
      · subst ht
        have hmem : vadd a (vadd (vsmul 0 d₁) (vsmul s d₂)) ∈ S2 := by
          rw [zero_vsmul, zero_vadd]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩)
        rw [Finset.insert_eq_of_mem hmem]
      · -- Both `t ≠ 0` and `s ≠ 0`: pick two distinct `t₁, t₂ ∈ GF4 \ {0, t}`!
        have hex2 : ∃ t₁ t₂ : GF4, t₁ ≠ 0 ∧ t₁ ≠ t ∧ t₂ ≠ 0 ∧ t₂ ≠ t ∧ t₁ ≠ t₂ :=
          (show ∀ x : GF4, x ≠ 0 → ∃ t₁ t₂ : GF4, t₁ ≠ 0 ∧ t₁ ≠ x ∧ t₂ ≠ 0 ∧ t₂ ≠ x ∧ t₁ ≠ t₂ by decide) t ht
        rcases hex2 with ⟨t₁, t₂, ht1_0, ht1_t, ht2_0, ht2_t, ht12⟩
        let lam (x : GF4) : GF4 := 1 + t * x⁻¹
        let sfun (x : GF4) : GF4 := s * (lam x)⁻¹
        have hlam_nz : ∀ x : GF4, x ≠ 0 → x ≠ t → lam x ≠ 0 := by
          intro x hx0 hxt h0
          have h1 : t * x⁻¹ = 1 := by
            have := congrArg (1 + ·) h0
            rwa [← add_assoc, GF4.add_self, zero_add, add_zero] at this
          have h2 := congrArg (· * x) h1
          rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one, one_mul] at h2
          exact hxt h2.symm
        let u (x : GF4) : AG34Pt := vadd a (vsmul x d₁)
        let v (x : GF4) : AG34Pt := vadd a (vsmul (sfun x) d₂)
        -- The two directions `v(t₁) - u(t₁)` and `v(t₂) - u(t₂)` cannot BOTH be missing!
        have hgood : ¬ IsMissingDir (vadd (u t₁) (v t₁)) ∨ ¬ IsMissingDir (vadd (u t₂) (v t₂)) := by
          by_contra hboth
          push Not at hboth
          rcases (isMissingDir_iff _).mp hboth.1 with ⟨c₁, hc₁⟩
          rcases (isMissingDir_iff _).mp hboth.2 with ⟨c₂, hc₂⟩
          have hd_eq : ∀ x : GF4, vadd (u x) (v x) = vadd (vsmul x d₁) (vsmul (sfun x) d₂) := by
            intro x; simp only [u, v]
            rw [vadd_comm a (vsmul x d₁), vadd_assoc, ← vadd_assoc a a, vadd_self, zero_vadd]
          rw [hd_eq t₁] at hc₁
          rw [hd_eq t₂] at hc₂
          have hc1_nz : c₁ ≠ 0 := by
            intro hc10; subst hc10
            exact ht1_0 (lin_indep_of_cross3_ne_zero hc hc₁).1
          have hcomb : vadd (vsmul (t₂ + c₂ * c₁⁻¹ * t₁) d₁)
              (vsmul (sfun t₂ + c₂ * c₁⁻¹ * sfun t₁) d₂) = (0, 0, 0) := by
            have h1 := congrArg (vsmul (c₂ * c₁⁻¹)) hc₁
            rw [vsmul_vadd, vsmul_vsmul, vsmul_vsmul] at h1
            have h2 : vsmul (c₂ * c₁⁻¹) (c₁, c₁, c₁) = (c₂, c₂, c₂) := by
              simp only [vsmul, mul_assoc, inv_mul_cancel₀ hc1_nz, mul_one]
            rw [h2] at h1
            have h3 := congrArg (vadd (vadd (vsmul t₂ d₁) (vsmul (sfun t₂) d₂))) h1
            rw [hc₂, vadd_self, ← hc₂] at h3
            have h4 : vadd (vadd (vsmul t₂ d₁) (vsmul (sfun t₂) d₂))
                (vadd (vsmul (c₂ * c₁⁻¹ * t₁) d₁) (vsmul (c₂ * c₁⁻¹ * sfun t₁) d₂)) =
                vadd (vsmul (t₂ + c₂ * c₁⁻¹ * t₁) d₁) (vsmul (sfun t₂ + c₂ * c₁⁻¹ * sfun t₁) d₂) := by
              rw [add_vsmul, add_vsmul]
              rcases vsmul t₂ d₁ with ⟨a1, b1, c1⟩
              rcases vsmul (sfun t₂) d₂ with ⟨a2, b2, c2⟩
              rcases vsmul (c₂ * c₁⁻¹ * t₁) d₁ with ⟨a3, b3, c3⟩
              rcases vsmul (c₂ * c₁⁻¹ * sfun t₁) d₂ with ⟨a4, b4, c4⟩
              simp only [vadd]; ext <;> dsimp only <;> ring
            rw [← h4]; exact h3
          obtain ⟨hα0, hβ0⟩ := lin_indep_of_cross3_ne_zero hc hcomb
          -- `t₂ = k * t₁` and `sfun t₂ = k * sfun t₁` forces `t₁ / sfun t₁ = t₂ / sfun t₂`, hence `t₁ = t₂`!
          have hk1 : t₂ = c₂ * c₁⁻¹ * t₁ := by
            have := congrArg (t₂ + ·) hα0
            rw [← add_assoc, GF4.add_self, zero_add, add_zero] at this
            exact this.symm
          have hk2 : sfun t₂ = c₂ * c₁⁻¹ * sfun t₁ := by
            have := congrArg (sfun t₂ + ·) hβ0
            rw [← add_assoc, GF4.add_self, zero_add, add_zero] at this
            exact this.symm
          have hratio : t₂ * sfun t₁ = t₁ * sfun t₂ := by
            calc t₂ * sfun t₁ = (c₂ * c₁⁻¹ * t₁) * sfun t₁ := by rw [hk1]
              _ = t₁ * (c₂ * c₁⁻¹ * sfun t₁) := by ring
              _ = t₁ * sfun t₂ := by rw [hk2]
          have hl1 := hlam_nz t₁ ht1_0 ht1_t
          have hl2 := hlam_nz t₂ ht2_0 ht2_t
          have hmul : t₂ * (s * (lam t₁)⁻¹) * (lam t₁ * lam t₂) =
              t₁ * (s * (lam t₂)⁻¹) * (lam t₁ * lam t₂) :=
            congrArg (· * (lam t₁ * lam t₂)) hratio
          have hL : t₂ * (s * (lam t₁)⁻¹) * (lam t₁ * lam t₂) = s * (t₂ * lam t₂) := by
            have : (lam t₁)⁻¹ * lam t₁ = 1 := inv_mul_cancel₀ hl1
            calc t₂ * (s * (lam t₁)⁻¹) * (lam t₁ * lam t₂)
                = s * (t₂ * ((lam t₁)⁻¹ * lam t₁) * lam t₂) := by ring
              _ = s * (t₂ * lam t₂) := by rw [this, mul_one]
          have hR : t₁ * (s * (lam t₂)⁻¹) * (lam t₁ * lam t₂) = s * (t₁ * lam t₁) := by
            have : (lam t₂)⁻¹ * lam t₂ = 1 := inv_mul_cancel₀ hl2
            calc t₁ * (s * (lam t₂)⁻¹) * (lam t₁ * lam t₂)
                = s * (t₁ * ((lam t₂)⁻¹ * lam t₂) * lam t₁) := by ring
              _ = s * (t₁ * lam t₁) := by rw [this, mul_one]
          rw [hL, hR] at hmul
          have heq_tl : t₂ * lam t₂ = t₁ * lam t₁ := mul_left_cancel₀ hs hmul
          have htl : ∀ x : GF4, x ≠ 0 → x * lam x = x + t := fun x hx0 => by
            simp only [lam, mul_add, mul_one]
            rw [mul_comm t x⁻¹, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
          rw [htl t₂ ht2_0, htl t₁ ht1_0] at heq_tl
          have ht_eq : t₂ = t₁ := by
            have := congrArg (· + t) heq_tl
            rwa [add_assoc, GF4.add_self, add_zero, add_assoc, GF4.add_self, add_zero] at this
          exact ht12 ht_eq.symm
        have huse : ∀ x : GF4, x ≠ 0 → x ≠ t → ¬ IsMissingDir (vadd (u x) (v x)) →
            h (insert (vadd a (vadd (vsmul t d₁) (vsmul s d₂))) S2) ≤ h S2 := by
          intro x hx0 hxt hnm_uv
          have hu_mem : u x ∈ S2 :=
            Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩))
          have hv_mem : v x ∈ S2 :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨sfun x, Finset.mem_univ _, rfl⟩)
          have hq_line : vadd a (vadd (vsmul t d₁) (vsmul s d₂)) ∈ affLine (u x) (vadd (u x) (v x)) := by
            refine Finset.mem_image.mpr ⟨lam x, Finset.mem_univ _, ?_⟩
            have hduv : vadd (u x) (v x) = vadd (vsmul x d₁) (vsmul (sfun x) d₂) := by
              simp only [u, v]
              rw [vadd_comm a (vsmul x d₁), vadd_assoc, ← vadd_assoc a a, vadd_self, zero_vadd]
            rw [hduv, vsmul_vadd, vsmul_vsmul, vsmul_vsmul]
            have h1 : lam x * x = x + t := by
              simp only [lam, add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hx0, mul_one, add_comm]
            have h2 : lam x * sfun x = s := by
              simp only [sfun]
              rw [mul_comm s, ← mul_assoc, mul_inv_cancel₀ (hlam_nz x hx0 hxt), one_mul]
            rw [h1, h2]
            simp only [u]
            rw [vadd_assoc, ← vadd_assoc (vsmul x d₁), ← add_vsmul, ← add_assoc, GF4.add_self, zero_add]
          exact hh.zero_cost_nonmissing_line hu_mem hv_mem hnm_uv hq_line
        rcases hgood with hg1 | hg2
        · exact huse t₁ ht1_0 ht1_t hg1
        · exact huse t₂ ht2_0 ht2_t hg2
  have hU : h (S2 ∪ affPlane a d₁ d₂) ≤ h S2 :=
    polymatroid_union_le_of_insert_le hh.poly S2 (affPlane a d₁ d₂) hP_step
  have hsub : affPlane a d₁ d₂ ⊆ S2 ∪ affPlane a d₁ d₂ := Finset.subset_union_right
  exact le_trans (hh.poly.mono hsub) (le_trans hU hS2)

/-- Every affine plane `affPlane a d₁ d₂` (`cross3 d₁ d₂ ≠ 0`) closes from 3 points,
so `h (affPlane a d₁ d₂) ≤ h {a, a + d₁, a + d₂} ≤ 3`. -/
lemma IsAG34DualPoly.affPlane_h_le_triple {h : Finset AG34Pt → ℝ} (hh : IsAG34DualPoly h)
    {a d₁ d₂ : AG34Pt} (hc : cross3 d₁ d₂ ≠ (0, 0, 0)) :
    h (affPlane a d₁ d₂) ≤ h {a, vadd a d₁, vadd a d₂} := by
  by_cases hm1 : IsMissingDir d₁
  · -- `d₁` is missing, so `d₂` and `d₁ + d₂` are BOTH non-missing!
    have hnm2 : ¬ IsMissingDir d₂ := by
      intro hm2
      rcases (isMissingDir_iff d₁).mp hm1 with ⟨c₁, rfl⟩
      rcases (isMissingDir_iff d₂).mp hm2 with ⟨c₂, rfl⟩
      apply hc; simp only [cross3]; ext <;> dsimp only <;> rw [mul_comm c₁ c₂, GF4.add_self]
    have hnm12 : ¬ IsMissingDir (vadd d₁ d₂) := by
      intro hm12
      rcases (isMissingDir_iff d₁).mp hm1 with ⟨c₁, rfl⟩
      rcases (isMissingDir_iff _).mp hm12 with ⟨c₃, hc₃⟩
      apply hnm2
      have h2 := congrArg (vadd (c₁, c₁, c₁)) hc₃
      rw [← vadd_assoc, vadd_self, zero_vadd] at h2
      rw [h2]; exact ⟨rfl, rfl⟩
    have hc' : cross3 (vadd d₁ d₂) d₂ ≠ (0, 0, 0) := by
      have heq : cross3 (vadd d₁ d₂) d₂ = cross3 d₁ d₂ := by
        rcases d₁ with ⟨a1, b1, c1⟩; rcases d₂ with ⟨a2, b2, c2⟩
        simp only [cross3, vadd]
        ext <;> dsimp only
        · have h1 : (b1 + b2) * c2 + (c1 + c2) * b2 = b1 * c2 + c1 * b2 + (2 : GF4) * (b2 * c2) := by ring
          rw [h1, GF4.two_eq_zero, zero_mul, add_zero]
        · have h1 : (c1 + c2) * a2 + (a1 + a2) * c2 = c1 * a2 + a1 * c2 + (2 : GF4) * (a2 * c2) := by ring
          rw [h1, GF4.two_eq_zero, zero_mul, add_zero]
        · have h1 : (a1 + a2) * b2 + (b1 + b2) * a2 = a1 * b2 + b1 * a2 + (2 : GF4) * (a2 * b2) := by ring
          rw [h1, GF4.two_eq_zero, zero_mul, add_zero]
      rwa [heq]
    have hP_eq : affPlane a d₁ d₂ = affPlane (vadd a d₂) (vadd d₁ d₂) d₂ := by
      ext x; simp only [affPlane, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_self, true_and]
      constructor
      · rintro ⟨⟨α, β⟩, rfl⟩
        refine ⟨(α, α + β + 1), ?_⟩
        rw [vsmul_vadd, add_vsmul, add_vsmul, one_vsmul]
        rcases a with ⟨a0, a1, a2⟩; rcases d₁ with ⟨x0, x1, x2⟩; rcases d₂ with ⟨y0, y1, y2⟩
        simp only [vadd, vsmul]
        ext <;> dsimp only
        · have h1 : a0 + y0 + (α * x0 + α * y0 + (α * y0 + β * y0 + y0)) =
              a0 + (α * x0 + β * y0) + (2 : GF4) * (y0 + α * y0) := by ring
          rw [h1, GF4.two_eq_zero, zero_mul, add_zero]
        · have h1 : a1 + y1 + (α * x1 + α * y1 + (α * y1 + β * y1 + y1)) =
              a1 + (α * x1 + β * y1) + (2 : GF4) * (y1 + α * y1) := by ring
          rw [h1, GF4.two_eq_zero, zero_mul, add_zero]
        · have h1 : a2 + y2 + (α * x2 + α * y2 + (α * y2 + β * y2 + y2)) =
              a2 + (α * x2 + β * y2) + (2 : GF4) * (y2 + α * y2) := by ring
          rw [h1, GF4.two_eq_zero, zero_mul, add_zero]
      · rintro ⟨⟨α, β⟩, rfl⟩
        refine ⟨(α, α + β + 1), ?_⟩
        rw [vsmul_vadd, add_vsmul, add_vsmul, one_vsmul]
        rcases a with ⟨a0, a1, a2⟩; rcases d₁ with ⟨x0, x1, x2⟩; rcases d₂ with ⟨y0, y1, y2⟩
        simp only [vadd, vsmul]
        ext <;> dsimp only
        · have h1 : a0 + (α * x0 + (α * y0 + β * y0 + y0)) =
              a0 + y0 + (α * x0 + α * y0 + β * y0) := by ring
          rw [h1]
        · have h1 : a1 + (α * x1 + (α * y1 + β * y1 + y1)) =
              a1 + y1 + (α * x1 + α * y1 + β * y1) := by ring
          rw [h1]
        · have h1 : a2 + (α * x2 + (α * y2 + β * y2 + y2)) =
              a2 + y2 + (α * x2 + α * y2 + β * y2) := by ring
          rw [h1]
    have hT_eq : ({vadd a d₂, vadd (vadd a d₂) (vadd d₁ d₂), vadd (vadd a d₂) d₂} : Finset AG34Pt) =
        {a, vadd a d₁, vadd a d₂} := by
      have h1 : vadd (vadd a d₂) (vadd d₁ d₂) = vadd a d₁ := by
        rw [vadd_comm d₁ d₂, ← vadd_assoc, vadd_assoc a d₂ d₂, vadd_self, vadd_zero]
      have h2 : vadd (vadd a d₂) d₂ = a := by rw [vadd_assoc, vadd_self, vadd_zero]
      rw [h1, h2]; ext x; simp [or_comm, or_assoc]
    rw [hP_eq, ← hT_eq]
    exact hh.affPlane_h_le_of_nonmissing_dirs hc' hnm12 hnm2
  · by_cases hm2 : IsMissingDir d₂
    · -- `d₂` is missing, so `d₁` and `d₁ + d₂` are BOTH non-missing!
      have hnm12 : ¬ IsMissingDir (vadd d₁ d₂) := by
        intro hm12
        rcases (isMissingDir_iff d₂).mp hm2 with ⟨c₂, rfl⟩
        rcases (isMissingDir_iff _).mp hm12 with ⟨c₃, hc₃⟩
        apply hm1
        have h2 := congrArg (vadd · (c₂, c₂, c₂)) hc₃
        rw [vadd_assoc, vadd_self, vadd_zero] at h2
        rw [h2]; exact ⟨rfl, rfl⟩
      have hc' : cross3 d₁ (vadd d₁ d₂) ≠ (0, 0, 0) := by
        have heq : cross3 d₁ (vadd d₁ d₂) = cross3 d₁ d₂ := by
          rcases d₁ with ⟨a1, b1, c1⟩; rcases d₂ with ⟨a2, b2, c2⟩
          simp only [cross3, vadd]
          ext <;> dsimp only
          · have h1 : b1 * (c1 + c2) + c1 * (b1 + b2) = b1 * c2 + c1 * b2 + (2 : GF4) * (b1 * c1) := by ring
            rw [h1, GF4.two_eq_zero, zero_mul, add_zero]
          · have h1 : c1 * (a1 + a2) + a1 * (c1 + c2) = c1 * a2 + a1 * c2 + (2 : GF4) * (a1 * c1) := by ring
            rw [h1, GF4.two_eq_zero, zero_mul, add_zero]
          · have h1 : a1 * (b1 + b2) + b1 * (a1 + a2) = a1 * b2 + b1 * a2 + (2 : GF4) * (a1 * b1) := by ring
            rw [h1, GF4.two_eq_zero, zero_mul, add_zero]
        rwa [heq]
      have hP_eq : affPlane a d₁ d₂ = affPlane (vadd a d₁) d₁ (vadd d₁ d₂) := by
        ext x; simp only [affPlane, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_self, true_and]
        constructor
        · rintro ⟨⟨α, β⟩, rfl⟩
          refine ⟨(α + β + 1, β), ?_⟩
          rw [vsmul_vadd, add_vsmul, add_vsmul, one_vsmul]
          rcases a with ⟨a0, a1, a2⟩; rcases d₁ with ⟨x0, x1, x2⟩; rcases d₂ with ⟨y0, y1, y2⟩
          simp only [vadd, vsmul]
          ext <;> dsimp only
          · have h1 : a0 + x0 + (α * x0 + β * x0 + x0 + (β * x0 + β * y0)) =
                a0 + (α * x0 + β * y0) + (2 : GF4) * (x0 + β * x0) := by ring
            rw [h1, GF4.two_eq_zero, zero_mul, add_zero]
          · have h1 : a1 + x1 + (α * x1 + β * x1 + x1 + (β * x1 + β * y1)) =
                a1 + (α * x1 + β * y1) + (2 : GF4) * (x1 + β * x1) := by ring
            rw [h1, GF4.two_eq_zero, zero_mul, add_zero]
          · have h1 : a2 + x2 + (α * x2 + β * x2 + x2 + (β * x2 + β * y2)) =
                a2 + (α * x2 + β * y2) + (2 : GF4) * (x2 + β * x2) := by ring
            rw [h1, GF4.two_eq_zero, zero_mul, add_zero]
        · rintro ⟨⟨α, β⟩, rfl⟩
          refine ⟨(α + β + 1, β), ?_⟩
          rw [vsmul_vadd, add_vsmul, add_vsmul, one_vsmul]
          rcases a with ⟨a0, a1, a2⟩; rcases d₁ with ⟨x0, x1, x2⟩; rcases d₂ with ⟨y0, y1, y2⟩
          simp only [vadd, vsmul]
          ext <;> dsimp only
          · have h1 : a0 + (α * x0 + β * x0 + x0 + β * y0) =
                a0 + x0 + (α * x0 + (β * x0 + β * y0)) := by ring
            rw [h1]
          · have h1 : a1 + (α * x1 + β * x1 + x1 + β * y1) =
                a1 + x1 + (α * x1 + (β * x1 + β * y1)) := by ring
            rw [h1]
          · have h1 : a2 + (α * x2 + β * x2 + x2 + β * y2) =
                a2 + x2 + (α * x2 + (β * x2 + β * y2)) := by ring
            rw [h1]
      have hT_eq : ({vadd a d₁, vadd (vadd a d₁) d₁, vadd (vadd a d₁) (vadd d₁ d₂)} : Finset AG34Pt) =
          {a, vadd a d₁, vadd a d₂} := by
        have h1 : vadd (vadd a d₁) d₁ = a := by rw [vadd_assoc, vadd_self, vadd_zero]
        have h2 : vadd (vadd a d₁) (vadd d₁ d₂) = vadd a d₂ := by
          rw [← vadd_assoc, vadd_assoc a d₁ d₁, vadd_self, vadd_zero]
        rw [h1, h2]; ext x; simp [or_left_comm]
      rw [hP_eq, ← hT_eq]
      exact hh.affPlane_h_le_of_nonmissing_dirs hc' hm1 hnm12
    · exact hh.affPlane_h_le_of_nonmissing_dirs hc hm1 hm2

/-- **Exact Dual Matroid Rank on Non-Coplanar 4-Sets:**
Every 4 non-coplanar points `{a, b, c, d}` in `AG(3, 4)` (`det3 (b-a) (c-a) (d-a) ≠ 0`)
close to all of `AG(3, 4)` at zero cost, forcing `h {a, b, c, d} = 4`! -/
theorem IsAG34DualPoly.noncoplanar_h_eq_four {h : Finset AG34Pt → ℝ} (hh : IsAG34DualPoly h)
    {a b c d : AG34Pt} (hdet : det3 (vadd b a) (vadd c a) (vadd d a) ≠ 0) :
    h {a, b, c, d} = 4 := by
  let d₁ := vadd b a
  let d₂ := vadd c a
  let d₃ := vadd d a
  have hdet' : det3 d₁ d₂ d₃ ≠ 0 := hdet
  have hc12 : cross3 d₁ d₂ ≠ (0, 0, 0) := by
    intro h0; apply hdet'; simp only [det3, h0, dot3, zero_mul, add_zero]
  let P := affPlane a d₁ d₂
  -- Coordinate function `(α, β, γ)` relative to affine frame `(a; d₁, d₂, d₃)`:
  let coord (x : AG34Pt) : GF4 × GF4 × GF4 :=
    let y := vadd x a
    let detInv := (det3 d₁ d₂ d₃)⁻¹
    (dot3 (cross3 d₂ d₃) y * detInv,
     dot3 (cross3 d₃ d₁) y * detInv,
     dot3 (cross3 d₁ d₂) y * detInv)
  let mkPt (α β γ : GF4) : AG34Pt :=
    vadd a (vadd (vsmul α d₁) (vadd (vsmul β d₂) (vsmul γ d₃)))
  have hcoord_mk : ∀ α β γ : GF4, coord (mkPt α β γ) = (α, β, γ) := by
    intro α β γ
    have hy : vadd (mkPt α β γ) a = vadd (vsmul α d₁) (vadd (vsmul β d₂) (vsmul γ d₃)) := by
      simp only [mkPt]; rw [vadd_comm a, vadd_assoc, vadd_self, vadd_zero]
    simp only [coord, hy, cramer_alpha, cramer_beta, cramer_gamma, mul_assoc,
      mul_inv_cancel₀ hdet', mul_one]
  have hmk_surj : ∀ x : AG34Pt, ∃ α β γ : GF4, mkPt α β γ = x := by
    have hinj : Function.Injective (fun t : GF4 × GF4 × GF4 => mkPt t.1 t.2.1 t.2.2) := by
      intro t1 t2 heq
      have := congrArg coord heq
      rwa [hcoord_mk, hcoord_mk] at this
    have hbij : Function.Bijective (fun t : GF4 × GF4 × GF4 => mkPt t.1 t.2.1 t.2.2) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩
    intro x
    rcases hbij.2 x with ⟨⟨α, β, γ⟩, rfl⟩
    exact ⟨α, β, γ, rfl⟩
  have hmk_coord : ∀ x : AG34Pt, mkPt (coord x).1 (coord x).2.1 (coord x).2.2 = x := by
    intro x
    rcases hmk_surj x with ⟨α, β, γ, rfl⟩
    rw [hcoord_mk]
  have hgamma_vadd : ∀ x y : AG34Pt,
      dot3 (cross3 d₁ d₂) (vadd x y) = ((coord x).2.2 + (coord y).2.2) * det3 d₁ d₂ d₃ := by
    intro x y
    have hxy : vadd x y = vadd (vadd x a) (vadd y a) := by
      rw [vadd_comm y a, ← vadd_assoc, vadd_assoc x a a, vadd_self, vadd_zero]
    rw [hxy, dot3_vadd_right]
    simp only [coord, add_mul, mul_assoc, inv_mul_cancel₀ hdet', mul_one]
  have hmem_P_iff : ∀ x : AG34Pt, x ∈ P ↔ (coord x).2.2 = 0 := by
    intro x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨⟨α, β⟩, _, rfl⟩
      have heq : vadd a (vadd (vsmul α d₁) (vsmul β d₂)) = mkPt α β 0 := by
        simp only [mkPt, zero_vsmul, vadd_zero]
      rw [heq, hcoord_mk]
    · intro hg0
      have hx := hmk_coord x
      rw [hg0] at hx
      simp only [mkPt, zero_vsmul, vadd_zero] at hx
      exact Finset.mem_image.mpr ⟨((coord x).1, (coord x).2.1), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hx⟩
  -- Step 0: `h (insert d P) ≤ h {a, b, c, d}` via `affPlane_h_le_triple`:
  have hS1_le : h (insert d P) ≤ h {a, b, c, d} := by
    have hP_le := hh.affPlane_h_le_triple (a := a) hc12
    have hba : vadd a d₁ = b := by simp only [d₁]; rw [vadd_comm b a, ← vadd_assoc, vadd_self, zero_vadd]
    have hca : vadd a d₂ = c := by simp only [d₂]; rw [vadd_comm c a, ← vadd_assoc, vadd_self, zero_vadd]
    rw [hba, hca] at hP_le
    have hs := hh.poly.submod P {a, b, c, d}
    have hu : P ∪ {a, b, c, d} = insert d P := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      have haP : a ∈ P := (hmem_P_iff a).mpr (by
        have : a = mkPt 0 0 0 := by simp [mkPt, zero_vsmul, vadd_zero]
        rw [this, hcoord_mk])
      have hbP : b ∈ P := (hmem_P_iff b).mpr (by
        have : b = mkPt 1 0 0 := by simp [mkPt, one_vsmul, zero_vsmul, vadd_zero, hba]
        rw [this, hcoord_mk])
      have hcP : c ∈ P := (hmem_P_iff c).mpr (by
        have : c = mkPt 0 1 0 := by simp [mkPt, one_vsmul, zero_vsmul, zero_vadd, vadd_zero, hca]
        rw [this, hcoord_mk])
      constructor
      · rintro (hx | rfl | rfl | rfl | rfl)
        · exact Or.inr hx
        · exact Or.inr haP
        · exact Or.inr hbP
        · exact Or.inr hcP
        · exact Or.inl rfl
      · rintro (rfl | hx)
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · exact Or.inl hx
    have hi : ({a, b, c} : Finset AG34Pt) ⊆ P ∩ {a, b, c, d} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      have haP : a ∈ P := (hmem_P_iff a).mpr (by
        have : a = mkPt 0 0 0 := by simp [mkPt, zero_vsmul, vadd_zero]
        rw [this, hcoord_mk])
      have hbP : b ∈ P := (hmem_P_iff b).mpr (by
        have : b = mkPt 1 0 0 := by simp [mkPt, one_vsmul, zero_vsmul, vadd_zero, hba]
        rw [this, hcoord_mk])
      have hcP : c ∈ P := (hmem_P_iff c).mpr (by
        have : c = mkPt 0 1 0 := by simp [mkPt, one_vsmul, zero_vsmul, zero_vadd, vadd_zero, hca]
        rw [this, hcoord_mk])
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_inter.mpr ⟨haP, by simp⟩
      · exact Finset.mem_inter.mpr ⟨hbP, by simp⟩
      · exact Finset.mem_inter.mpr ⟨hcP, by simp⟩
    have hm := hh.poly.mono hi
    rw [hu] at hs
    linarith
  have hd_coord : coord d = (0, 0, 1) := by
    have : d = mkPt 0 0 1 := by
      simp only [mkPt, d₃, zero_vsmul, one_vsmul, zero_vadd]
      rw [vadd_comm d a, ← vadd_assoc, vadd_self, zero_vadd]
    rw [this, hcoord_mk]
  -- Round 1: Close `R1 := insert d P ∪ {x | γ(x) ∈ {w, w2} ∧ ¬ IsMissingDir (x + d)}` at zero cost!
  let S1 := insert d P
  let T1 := Finset.univ.filter (fun x : AG34Pt =>
    ((coord x).2.2 = GF4.w ∨ (coord x).2.2 = GF4.w2) ∧ ¬ IsMissingDir (vadd x d))
  let R1 := S1 ∪ T1
  have hR1_le : h R1 ≤ h S1 := by
    refine polymatroid_union_le_of_insert_le hh.poly S1 T1 (fun x hx => ?_)
    rcases (Finset.mem_filter.mp hx).2 with ⟨hγ, hnm_xd⟩
    let γ := (coord x).2.2
    have h1γ : 1 + γ ≠ 0 := by
      dsimp only [γ]
      rcases hγ with h | h <;> rw [h] <;> decide
    let u := vadd d (vsmul (1 + γ)⁻¹ (vadd x d))
    have hu_P : u ∈ P := by
      rw [hmem_P_iff]
      have hdot_u : dot3 (cross3 d₁ d₂) (vadd u a) = 0 := by
        have hua : vadd u a = vadd d₃ (vsmul (1 + γ)⁻¹ (vadd x d)) := by
          simp only [u, d₃]
          rw [vadd_assoc, vadd_comm (vsmul (1 + γ)⁻¹ (vadd x d)) a, ← vadd_assoc]
        rw [hua, dot3_vadd_right, dot3_vsmul_right, hgamma_vadd x d, hd_coord]
        change det3 d₁ d₂ d₃ + (1 + γ)⁻¹ * ((γ + 1) * det3 d₁ d₂ d₃) = 0
        rw [add_comm γ 1, ← mul_assoc, inv_mul_cancel₀ h1γ, one_mul, GF4.add_self]
      simp only [coord, hdot_u, zero_mul]
    have hdu : vadd d u = vsmul (1 + γ)⁻¹ (vadd x d) := by
      simp only [u]; rw [← vadd_assoc, vadd_self, zero_vadd]
    have hnm_du : ¬ IsMissingDir (vadd d u) := by
      rw [hdu, isMissingDir_vsmul (inv_ne_zero h1γ)]; exact hnm_xd
    have hx_line : x ∈ affLine d (vadd d u) := by
      refine Finset.mem_image.mpr ⟨1 + γ, Finset.mem_univ _, ?_⟩
      rw [hdu, vsmul_vsmul, mul_inv_cancel₀ h1γ, one_vsmul]
      rw [vadd_comm x d, ← vadd_assoc, vadd_self, zero_vadd]
    exact hh.zero_cost_nonmissing_line (Finset.mem_insert_self d P)
      (Finset.mem_insert_of_mem hu_P) hnm_du hx_line
  -- Helper: on any fixed `γ ≠ 0` slice, at most 1 point in `P` makes an affine bijection miss-directed!
  have hbad_card_le_one : ∀ (f : AG34Pt → AG34Pt),
      Function.Injective f →
      (∃ k : GF4, k ≠ 0 ∧ ∀ u ∈ P, dot3 (cross3 d₁ d₂) (f u) = k) →
      (P.filter (fun u => IsMissingDir (f u))).card ≤ 1 := by
    intro f hf_inj ⟨k, hk0, hfk⟩
    refine Finset.card_le_one.mpr (fun u₁ hu₁ u₂ hu₂ => ?_)
    have hu1P := (Finset.mem_filter.mp hu₁).1
    have hu2P := (Finset.mem_filter.mp hu₂).1
    rcases (isMissingDir_iff _).mp (Finset.mem_filter.mp hu₁).2 with ⟨c₁, hc₁⟩
    rcases (isMissingDir_iff _).mp (Finset.mem_filter.mp hu₂).2 with ⟨c₂, hc₂⟩
    have heq_dot : dot3 (cross3 d₁ d₂) (c₁, c₁, c₁) = dot3 (cross3 d₁ d₂) (c₂, c₂, c₂) := by
      rw [← hc₁, ← hc₂, hfk u₁ hu1P, hfk u₂ hu2P]
    have hdot_c : ∀ t : GF4, dot3 (cross3 d₁ d₂) (t, t, t) = t * dot3 (cross3 d₁ d₂) (1, 1, 1) := by
      intro t; simp only [dot3]; ring
    rw [hdot_c c₁, hdot_c c₂] at heq_dot
    have h111_nz : dot3 (cross3 d₁ d₂) (1, 1, 1) ≠ 0 := by
      intro h0
      have := hfk u₁ hu1P
      rw [hc₁, hdot_c c₁, h0, mul_zero] at this
      exact hk0 this.symm
    have hc12 : c₁ = c₂ := mul_right_cancel₀ h111_nz heq_dot
    subst hc12
    exact hf_inj (hc₁.trans hc₂.symm)
  have hP_card : P.card = 16 := by
    dsimp only [P, affPlane]
    rw [Finset.card_image_of_injective]
    · simp [card_GF4]
    · intro ⟨α₁, β₁⟩ ⟨α₂, β₂⟩ heq
      have h1 := congrArg coord heq
      dsimp only at h1
      have hmk1 : vadd a (vadd (vsmul α₁ d₁) (vsmul β₁ d₂)) = mkPt α₁ β₁ 0 := by
        simp [mkPt, zero_vsmul, vadd_zero]
      have hmk2 : vadd a (vadd (vsmul α₂ d₁) (vsmul β₂ d₂)) = mkPt α₂ β₂ 0 := by
        simp [mkPt, zero_vsmul, vadd_zero]
      rw [hmk1, hmk2, hcoord_mk, hcoord_mk] at h1
      cases h1; rfl
  -- Round 2: Close EVERY `y ∈ Finset.univ` from `R1` at zero cost!
  have hR2_step : ∀ y ∈ (Finset.univ : Finset AG34Pt), h (insert y R1) ≤ h R1 := by
    intro y _
    let γ := (coord y).2.2
    by_cases hγ0 : γ = 0
    · have hyP : y ∈ P := (hmem_P_iff y).mpr hγ0
      rw [Finset.insert_eq_of_mem (Finset.mem_union_left _ (Finset.mem_insert_of_mem hyP))]
    · -- Pick `γ' ∈ {w, w2}` with `γ' ≠ γ`:
      let γ' : GF4 := if γ = GF4.w then GF4.w2 else GF4.w
      have hγ'_in : γ' = GF4.w ∨ γ' = GF4.w2 := by
        dsimp only [γ']; split_ifs <;> simp
      have hγ'_ne : γ' ≠ γ := by
        dsimp only [γ']
        split_ifs with h
        · rw [h]; decide
        · exact Ne.symm h
      let lam := γ' * γ⁻¹
      have h1lam : 1 + lam ≠ 0 := by
        intro h0
        have h1 : lam = 1 := by
          have := congrArg (1 + ·) h0
          rwa [← add_assoc, GF4.add_self, zero_add, add_zero] at this
        have h2 := congrArg (· * γ) h1
        simp only [lam, mul_assoc, inv_mul_cancel₀ hγ0, mul_one, one_mul] at h2
        exact hγ'_ne h2
      let f1 : AG34Pt → AG34Pt := fun u => vadd y u
      let vfun : AG34Pt → AG34Pt := fun u => vadd u (vsmul lam (vadd y u))
      let f2 : AG34Pt → AG34Pt := fun u => vadd (vfun u) d
      have hf1_inj : Function.Injective f1 := by
        intro u₁ u₂ heq
        have := congrArg (vadd y) heq
        rwa [← vadd_assoc, vadd_self, zero_vadd, ← vadd_assoc, vadd_self, zero_vadd] at this
      have hv_eq : ∀ u : AG34Pt, vfun u = vadd (vsmul (1 + lam) u) (vsmul lam y) := by
        intro u; simp only [vfun]
        rw [vsmul_vadd, add_vsmul, one_vsmul, vadd_comm (vsmul lam y), vadd_assoc]
      have hf2_inj : Function.Injective f2 := by
        intro u₁ u₂ heq
        have h1 := congrArg (vadd · d) heq
        simp only [f2, vadd_assoc, vadd_self, vadd_zero] at h1
        rw [hv_eq, hv_eq] at h1
        have h2 := congrArg (vadd · (vsmul lam y)) h1
        simp only [vadd_assoc, vadd_self, vadd_zero] at h2
        have h3 := congrArg (vsmul (1 + lam)⁻¹) h2
        rwa [vsmul_vsmul, vsmul_vsmul, inv_mul_cancel₀ h1lam, one_vsmul, one_vsmul] at h3
      have hbad1 : (P.filter (fun u => IsMissingDir (f1 u))).card ≤ 1 := by
        refine hbad_card_le_one f1 hf1_inj ⟨γ * det3 d₁ d₂ d₃, mul_ne_zero hγ0 hdet', ?_⟩
        intro u hu
        rw [hgamma_vadd y u, (hmem_P_iff u).mp hu, add_zero]
      have hv_gamma : ∀ u ∈ P, (coord (vfun u)).2.2 = γ' := by
        intro u hu
        have hu0 : (coord u).2.2 = 0 := (hmem_P_iff u).mp hu
        have hdot : dot3 (cross3 d₁ d₂) (vadd (vfun u) a) = γ' * det3 d₁ d₂ d₃ := by
          have h1 : vadd (vfun u) a = vadd (vadd u a) (vsmul lam (vadd y u)) := by
            simp only [vfun]
            rw [vadd_assoc, vadd_comm (vsmul lam (vadd y u)) a, ← vadd_assoc]
          rw [h1, dot3_vadd_right, dot3_vsmul_right, hgamma_vadd y u, hu0, add_zero]
          have hu_dot : dot3 (cross3 d₁ d₂) (vadd u a) = 0 := by
            have := congrArg (· * det3 d₁ d₂ d₃) hu0
            simp only [coord, mul_assoc, inv_mul_cancel₀ hdet', mul_one, zero_mul] at this
            exact this
          rw [hu_dot, zero_add]
          simp only [lam]; rw [← mul_assoc, mul_assoc γ', inv_mul_cancel₀ hγ0, mul_one]
        simp only [coord, hdot, mul_assoc, mul_inv_cancel₀ hdet', mul_one]
      have hbad2 : (P.filter (fun u => IsMissingDir (f2 u))).card ≤ 1 := by
        have hγ'1 : γ' + 1 ≠ 0 := by
          rcases hγ'_in with h | h <;> rw [h] <;> decide
        refine hbad_card_le_one f2 hf2_inj ⟨(γ' + 1) * det3 d₁ d₂ d₃, mul_ne_zero hγ'1 hdet', ?_⟩
        intro u hu
        rw [hgamma_vadd (vfun u) d, hv_gamma u hu, hd_coord]
      let bad := P.filter (fun u => IsMissingDir (f1 u)) ∪ P.filter (fun u => IsMissingDir (f2 u))
      have hbad_lt : bad.card < P.card := by
        dsimp only [bad]
        have hle := Finset.card_union_le (P.filter (fun u => IsMissingDir (f1 u)))
          (P.filter (fun u => IsMissingDir (f2 u)))
        omega
      have hgood_nonempty : (P \ bad).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : P ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        omega
      rcases hgood_nonempty with ⟨u, hu_mem⟩
      have huP : u ∈ P := (Finset.mem_sdiff.mp hu_mem).1
      have hu_nbad : u ∉ bad := (Finset.mem_sdiff.mp hu_mem).2
      have hnm1 : ¬ IsMissingDir (vadd y u) := fun hm =>
        hu_nbad (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huP, hm⟩))
      have hnm2 : ¬ IsMissingDir (vadd (vfun u) d) := fun hm =>
        hu_nbad (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huP, hm⟩))
      have hu_R1 : u ∈ R1 := Finset.mem_union_left _ (Finset.mem_insert_of_mem huP)
      have hv_R1 : vfun u ∈ R1 := Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [hv_gamma u huP]; exact hγ'_in, hnm2⟩)
      have hlam_nz : lam ≠ 0 := by
        apply mul_ne_zero _ (inv_ne_zero hγ0)
        rcases hγ'_in with h | h <;> rw [h] <;> decide
      have huv_eq : vadd u (vfun u) = vsmul lam (vadd y u) := by
        simp only [vfun]; rw [← vadd_assoc, vadd_self, zero_vadd]
      have hnm_uv : ¬ IsMissingDir (vadd u (vfun u)) := by
        rw [huv_eq, isMissingDir_vsmul hlam_nz]; exact hnm1
      have hy_line : y ∈ affLine u (vadd u (vfun u)) := by
        refine Finset.mem_image.mpr ⟨lam⁻¹, Finset.mem_univ _, ?_⟩
        rw [huv_eq, vsmul_vsmul, inv_mul_cancel₀ hlam_nz, one_vsmul]
        rw [vadd_comm y u, ← vadd_assoc, vadd_self, zero_vadd]
      exact hh.zero_cost_nonmissing_line hu_R1 hv_R1 hnm_uv hy_line
  have hU_le : h (R1 ∪ Finset.univ) ≤ h R1 := polymatroid_union_le_of_insert_le hh.poly R1 Finset.univ hR2_step
  have hU_eq : R1 ∪ Finset.univ = Finset.univ := by ext x; simp
  rw [hU_eq, hh.univ_eq] at hU_le
  have hle4 : h {a, b, c, d} ≤ 4 := hh.le_four _
  linarith

/-- **Exact Dual Matroid Rank on Affine Planes:**
Every affine plane `affPlane a d₁ d₂` (`cross3 d₁ d₂ ≠ 0`) has `h (affPlane a d₁ d₂) = 3`! -/
theorem IsAG34DualPoly.affPlane_h_eq_three {h : Finset AG34Pt → ℝ} (hh : IsAG34DualPoly h)
    {a d₁ d₂ : AG34Pt} (hc : cross3 d₁ d₂ ≠ (0, 0, 0)) :
    h (affPlane a d₁ d₂) = 3 := by
  have hle3 : h (affPlane a d₁ d₂) ≤ 3 := by
    have h1 := hh.affPlane_h_le_triple (a := a) hc
    have h2 := hh.le_card {a, vadd a d₁, vadd a d₂}
    have h3 : ({a, vadd a d₁, vadd a d₂} : Finset AG34Pt).card ≤ 3 := by
      refine le_trans (Finset.card_insert_le _ _) ?_
      refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
      simp
    have h4 : (({a, vadd a d₁, vadd a d₂} : Finset AG34Pt).card : ℝ) ≤ 3 := by exact_mod_cast h3
    linarith
  -- Pick ANY point `d` outside `affPlane a d₁ d₂` (i.e. `dot3 (cross3 d₁ d₂) (d - a) ≠ 0`):
  have hex_d : ∃ d₃ : AG34Pt, det3 d₁ d₂ d₃ ≠ 0 := by
    by_cases h0 : (cross3 d₁ d₂).1 ≠ 0
    · exact ⟨(1, 0, 0), by simp [det3, dot3, h0]⟩
    · push Not at h0
      by_cases h1 : (cross3 d₁ d₂).2.1 ≠ 0
      · exact ⟨(0, 1, 0), by simp [det3, dot3, h1]⟩
      · push Not at h1
        have h2 : (cross3 d₁ d₂).2.2 ≠ 0 := by
          intro h2; apply hc; ext <;> assumption
        exact ⟨(0, 0, 1), by simp [det3, dot3, h2]⟩
  rcases hex_d with ⟨d₃, hd₃⟩
  let d := vadd a d₃
  have hdet : det3 (vadd (vadd a d₁) a) (vadd (vadd a d₂) a) (vadd d a) ≠ 0 := by
    have h1 : vadd (vadd a d₁) a = d₁ := by rw [vadd_comm a d₁, vadd_assoc, vadd_self, vadd_zero]
    have h2 : vadd (vadd a d₂) a = d₂ := by rw [vadd_comm a d₂, vadd_assoc, vadd_self, vadd_zero]
    have h3 : vadd d a = d₃ := by simp only [d]; rw [vadd_comm a d₃, vadd_assoc, vadd_self, vadd_zero]
    rwa [h1, h2, h3]
  have h4 := hh.noncoplanar_h_eq_four hdet
  have hsub : ({a, vadd a d₁, vadd a d₂, d} : Finset AG34Pt) ⊆ affPlane a d₁ d₂ ∪ {d} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by simp [zero_vsmul, vadd_zero]⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(1, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by simp [one_vsmul, zero_vsmul, vadd_zero]⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(0, 1), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by simp [one_vsmul, zero_vsmul, zero_vadd]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self d)
  have hm := hh.poly.mono hsub
  have hs := hh.poly.submod (affPlane a d₁ d₂) {d}
  have hnn := hh.poly.nonneg (affPlane a d₁ d₂ ∩ {d})
  have hd1 := hh.singleton_eq_one d
  linarith

/-! ## Section 6: Entropy-to-Combinatorics Helpers for Uniform Codes -/

/-- Under a uniform distribution on a nonempty finite set `Ω`, if `H(f, g) = H(f)`,
then `f` functionally determines `g` on EVERY pair `ω₁, ω₂ ∈ Ω`. -/
lemma uniformFinDist_det_of_H_eq
    {Ω α β : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f : Ω → α) (g : Ω → β)
    (hH : (uniformFinDist Ω).H (fun ω => (f ω, g ω)) = (uniformFinDist Ω).H f) :
    ∀ ω₁ ω₂ : Ω, f ω₁ = f ω₂ → g ω₁ = g ω₂ := by
  let P := uniformFinDist Ω
  have hgf : P.H (fun ω => (g ω, f ω)) = P.H f := by
    rw [P.H_pair_swap, hH]
  have hggf : P.H (fun ω => (g ω, (g ω, f ω))) = P.H (fun ω => (g ω, f ω)) := by
    have h := P.H_comp_injective (fun ω => (g ω, f ω)) (fun p => (p.1, p))
      (fun p₁ p₂ hp => (Prod.mk.inj hp).2)
    simpa [Function.comp_def] using h
  have hcmi0 : P.CMI g g f = 0 := by
    simp only [FinDist.CMI, FinDist.H_cond, hggf, hgf, sub_self]
  have hcond := (P.CMI_eq_zero_iff g g f).mp hcmi0
  intro ω₁ ω₂ hf
  have hp_pos : ∀ ω : Ω, 0 < P.p ω := fun _ => by
    simp only [P, uniformFinDist]
    exact one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have h1 : 0 < P.prob (fun ω => (g ω, f ω)) (g ω₁, f ω₁) :=
    (P.prob_pos_iff _ _).mpr ⟨ω₁, rfl, hp_pos ω₁⟩
  have h2 : 0 < P.prob (fun ω => (g ω, f ω)) (g ω₂, f ω₁) :=
    (P.prob_pos_iff _ _).mpr ⟨ω₂, by simp [hf], hp_pos ω₂⟩
  have hprod : 0 < P.prob (fun ω => (g ω, (g ω, f ω))) (g ω₁, g ω₂, f ω₁) * P.prob f (f ω₁) := by
    rw [hcond (g ω₁) (g ω₂) (f ω₁)]
    exact mul_pos h1 h2
  have hpos_j : 0 < P.prob (fun ω => (g ω, (g ω, f ω))) (g ω₁, g ω₂, f ω₁) := by
    by_contra hle
    have h0 : P.prob (fun ω => (g ω, (g ω, f ω))) (g ω₁, g ω₂, f ω₁) = 0 :=
      le_antisymm (not_lt.mp hle) (P.prob_nonneg _ _)
    rw [h0, zero_mul] at hprod
    exact lt_irrefl 0 hprod
  rcases (P.prob_pos_iff _ _).mp hpos_j with ⟨ω, hω, _⟩
  have he1 : g ω = g ω₁ := (Prod.mk.inj hω).1
  have he2 : g ω = g ω₂ := (Prod.mk.inj (Prod.mk.inj hω).2).1
  exact he1.symm.trans he2

/-- Under a uniform distribution on `Ω`, if `H(f) = log |α|`, then every fiber
`{ω : Ω | f ω = a}` has exact cardinality `|Ω| / |α|` (stated as `card(fiber) * |α| = |Ω|`). -/
lemma uniformFinDist_fiber_card_of_H_eq_log_card
    {Ω α : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    [Fintype α] [DecidableEq α] [Nonempty α]
    (f : Ω → α)
    (hH : (uniformFinDist Ω).H f = Real.log (Fintype.card α : ℝ)) :
    ∀ a : α, (Finset.univ.filter (fun ω : Ω => f ω = a)).card * Fintype.card α = Fintype.card Ω := by
  let P := uniformFinDist Ω
  let p : α → ℝ := fun a => (P.map f).p a
  let q : α → ℝ := fun _ => (1 : ℝ) / (Fintype.card α : ℝ)
  have hcardα_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq_pos : ∀ a : α, 0 < q a := fun _ => one_div_pos.mpr hcardα_pos
  have hp_sum : ∑ a : α, p a = 1 := (P.map f).sum_one
  have hq_sum : ∑ a : α, q a = 1 := by
    simp only [q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcardα_pos.ne']
  have hkl_eq : ∑ a : α, FinDist.klTerm (p a) (q a) = 0 := by
    have hterm : ∀ a : α, FinDist.klTerm (p a) (q a) =
        -Real.negMulLog (p a) + p a * Real.log (Fintype.card α : ℝ) := by
      intro a
      by_cases hpa : p a ≤ 0
      · have hp0 : p a = 0 := le_antisymm hpa ((P.map f).nonneg a)
        simp [FinDist.klTerm, hp0, Real.negMulLog_zero]
      · push Not at hpa
        simp only [FinDist.klTerm, not_le.mpr hpa, ↓reduceIte, Real.negMulLog, q]
        have hdiv : p a / (1 / (Fintype.card α : ℝ)) = p a * (Fintype.card α : ℝ) := by
          field_simp [hcardα_pos.ne']
        rw [hdiv, Real.log_mul hpa.ne' hcardα_pos.ne']
        ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul, Finset.sum_neg_distrib]
    change -P.H f + Real.log (Fintype.card α : ℝ) = 0
    linarith
  have hpeq := (FinDist.kl_nonneg_and_eq_zero_iff p q (fun a => (P.map f).nonneg a)
    (fun a => (hq_pos a).le) (hp_sum.trans hq_sum.symm) (fun a _ => hq_pos a)).2.mp hkl_eq
  intro a
  have hpa : p a = (Finset.univ.filter (fun ω : Ω => f ω = a)).card / (Fintype.card Ω : ℝ) := by
    simp only [p, P, FinDist.map, uniformFinDist]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have heq_r : ((Finset.univ.filter (fun ω : Ω => f ω = a)).card : ℝ) / (Fintype.card Ω : ℝ) =
      1 / (Fintype.card α : ℝ) := hpa.symm.trans (hpeq a)
  have hcardΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul_r : ((Finset.univ.filter (fun ω : Ω => f ω = a)).card : ℝ) * (Fintype.card α : ℝ) =
      (Fintype.card Ω : ℝ) := by
    field_simp [hcardΩ_pos.ne', hcardα_pos.ne'] at heq_r
    linarith
  exact_mod_cast hmul_r

/-! ## Section 7: Contraction at `(0, 0, 0)` and Extraction of `PG(2, 4)*` Code -/

/-- Canonical projective representatives of the 21 points of `PG(2, 4)` inside `AG34Pt = GF4³`
(first nonzero coordinate equal to `1`). -/
def isPG24Rep (v : AG34Pt) : Bool :=
  (v.1 == 1) || (v.1 == 0 && v.2.1 == 1) || (v.1 == 0 && v.2.1 == 0 && v.2.2 == 1)

/-- The 21 points of the projective plane `PG(2, 4)`. -/
abbrev PG24Pt := {v : AG34Pt // isPG24Rep v = true}

lemma card_PG24Pt : Fintype.card PG24Pt = 21 := by decide

/-- Collinearity of three points in `PG(2, 4)`: `det3 a b c = 0`. -/
def PG24Collinear (a b c : PG24Pt) : Prop := det3 a.1 b.1 c.1 = 0

instance (a b c : PG24Pt) : Decidable (PG24Collinear a b c) :=
  inferInstanceAs (Decidable (det3 a.1 b.1 c.1 = 0))

/-- The projective line through two points `a, b` in `PG(2, 4)`. -/
def pg24Line (a b : PG24Pt) : Finset PG24Pt :=
  Finset.univ.filter (fun p => det3 a.1 b.1 p.1 = 0)

lemma pg24_cross3_ne_zero {a b : PG24Pt} (hab : a ≠ b) : cross3 a.1 b.1 ≠ (0, 0, 0) := by
  intro hc
  apply hab; apply Subtype.ext
  have hc1 : a.1.2.1 * b.1.2.2 + a.1.2.2 * b.1.2.1 = 0 := congrArg Prod.fst hc
  have hc2 : a.1.2.2 * b.1.1 + a.1.1 * b.1.2.2 = 0 := congrArg (fun p => p.2.1) hc
  have hc3 : a.1.1 * b.1.2.1 + a.1.2.1 * b.1.1 = 0 := congrArg (fun p => p.2.2) hc
  have ha := a.2
  have hb := b.2
  simp only [isPG24Rep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ha hb
  rcases ha with (ha1 | ⟨ha1, ha2⟩) | ⟨⟨ha1, ha2⟩, ha3⟩ <;>
    rcases hb with (hb1 | ⟨hb1, hb2⟩) | ⟨⟨hb1, hb2⟩, hb3⟩
  · -- both have first coord 1
    rw [ha1, hb1, one_mul, mul_one] at hc2 hc3
    have h2 : a.1.2.1 = b.1.2.1 := by
      have := congrArg (· + a.1.2.1) hc3
      rw [add_assoc, GF4.add_self, add_zero, zero_add] at this
      exact this.symm
    have h3 : a.1.2.2 = b.1.2.2 := by
      have := congrArg (a.1.2.2 + ·) hc2
      rw [← add_assoc, GF4.add_self, zero_add, add_zero] at this
      exact this.symm
    ext <;> simp only [ha1, hb1, h2, h3]
  · rw [ha1, hb1, hb2, one_mul, mul_zero, add_zero] at hc3; exact absurd hc3 (by decide)
  · rw [ha1, hb1, hb3, one_mul, mul_zero, zero_add] at hc2; exact absurd hc2 (by decide)
  · rw [ha1, ha2, hb1, one_mul, zero_mul, zero_add] at hc3; exact absurd hc3 (by decide)
  · rw [ha2, hb2, one_mul, mul_one] at hc1
    have h3 : a.1.2.2 = b.1.2.2 := by
      have := congrArg (· + a.1.2.2) hc1
      rw [add_assoc, GF4.add_self, add_zero, zero_add] at this
      exact this.symm
    ext <;> simp only [ha1, hb1, ha2, hb2, h3]
  · rw [ha2, hb2, hb3, one_mul, mul_zero, add_zero] at hc1; exact absurd hc1 (by decide)
  · rw [ha1, ha3, hb1, one_mul, zero_mul, add_zero] at hc2; exact absurd hc2 (by decide)
  · rw [ha2, ha3, hb2, one_mul, zero_mul, zero_add] at hc1; exact absurd hc1 (by decide)
  · ext <;> simp only [ha1, hb1, ha2, hb2, ha3, hb3]

lemma pg24_mem_affPlane_iff {a b : PG24Pt} (hab : a ≠ b) (p : PG24Pt) :
    p.1 ∈ affPlane (0, 0, 0) a.1 b.1 ↔ p ∈ pg24Line a b := by
  have hc := pg24_cross3_ne_zero hab
  constructor
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨⟨α, β⟩, _, heq⟩
    simp only [pg24Line, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← heq, zero_vadd]
    change dot3 (cross3 a.1 b.1) (vadd (vsmul α a.1) (vsmul β b.1)) = 0
    rw [dot3_vadd_right, dot3_vsmul_right, dot3_vsmul_right,
      dot3_cross3_left, dot3_cross3_right, mul_zero, mul_zero, add_zero]
  · intro hp
    have hdet0 : det3 a.1 b.1 p.1 = 0 := (Finset.mem_filter.mp hp).2
    -- `affPlane (0,0,0) a.1 b.1` and `{x | det3 a.1 b.1 x = 0}` are both 16-element sets with `⊆`:
    let P := affPlane (0, 0, 0) a.1 b.1
    let Z := Finset.univ.filter (fun x : AG34Pt => det3 a.1 b.1 x = 0)
    have hsub : P ⊆ Z := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨α, β⟩, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [zero_vadd]
      change dot3 (cross3 a.1 b.1) (vadd (vsmul α a.1) (vsmul β b.1)) = 0
      rw [dot3_vadd_right, dot3_vsmul_right, dot3_vsmul_right,
        dot3_cross3_left, dot3_cross3_right, mul_zero, mul_zero, add_zero]
    have hP_card : P.card = 16 := by
      dsimp only [P, affPlane]
      rw [Finset.card_image_of_injective]
      · simp [card_GF4]
      · intro ⟨α₁, β₁⟩ ⟨α₂, β₂⟩ heq
        dsimp only at heq
        rw [zero_vadd, zero_vadd] at heq
        have hdiff : vadd (vsmul (α₁ + α₂) a.1) (vsmul (β₁ + β₂) b.1) = (0, 0, 0) := by
          have h1 := congrArg (vadd (vadd (vsmul α₂ a.1) (vsmul β₂ b.1))) heq
          rw [vadd_self] at h1
          have h2 : vadd (vadd (vsmul α₂ a.1) (vsmul β₂ b.1))
              (vadd (vsmul α₁ a.1) (vsmul β₁ b.1)) =
              vadd (vsmul (α₁ + α₂) a.1) (vsmul (β₁ + β₂) b.1) := by
            rw [add_vsmul, add_vsmul]
            rcases vsmul α₁ a.1 with ⟨x1, y1, u1⟩
            rcases vsmul β₁ b.1 with ⟨x2, y2, u2⟩
            rcases vsmul α₂ a.1 with ⟨x3, y3, u3⟩
            rcases vsmul β₂ b.1 with ⟨x4, y4, u4⟩
            simp only [vadd]; ext <;> dsimp only <;> ring
          rwa [← h2]
        obtain ⟨hα, hβ⟩ := lin_indep_of_cross3_ne_zero hc hdiff
        have hα' : α₁ = α₂ := by
          have := congrArg (· + α₂) hα
          rwa [add_assoc, GF4.add_self, add_zero, zero_add] at this
        have hβ' : β₁ = β₂ := by
          have := congrArg (· + β₂) hβ
          rwa [add_assoc, GF4.add_self, add_zero, zero_add] at this
        rw [hα', hβ']
    have hZ_card : Z.card = 16 := by
      -- Normal `n := cross3 a.1 b.1 ≠ 0` gives a bijection between `Z` and `GF4 × GF4`!
      let n := cross3 a.1 b.1
      have hcard_norm : ∀ u : AG34Pt, u ≠ (0, 0, 0) →
          (Finset.univ.filter (fun x : AG34Pt => dot3 u x = 0)).card = 16 := by
        intro u hu
        by_cases hu0 : u.1 ≠ 0
        · let e : GF4 × GF4 → AG34Pt := fun p => ((u.2.1 * p.1 + u.2.2 * p.2) * u.1⁻¹, p.1, p.2)
          have him : (Finset.univ : Finset (GF4 × GF4)).image e =
              Finset.univ.filter (fun x : AG34Pt => dot3 u x = 0) := by
            ext ⟨x0, x1, x2⟩
            rw [Finset.mem_image, Finset.mem_filter]
            simp only [Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨p1, p2⟩, heq⟩
              rw [← heq]
              simp only [e, dot3]
              have h1 : u.1 * ((u.2.1 * p1 + u.2.2 * p2) * u.1⁻¹) = u.2.1 * p1 + u.2.2 * p2 := by
                rw [mul_comm (u.2.1 * p1 + u.2.2 * p2), ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
              rw [h1, add_assoc, GF4.add_self]
            · intro hdot
              dsimp only [dot3] at hdot
              have hx0 : (u.2.1 * x1 + u.2.2 * x2) * u.1⁻¹ = x0 := by
                have h1 : u.2.1 * x1 + u.2.2 * x2 = u.1 * x0 := by
                  have hadd := congrArg (u.1 * x0 + ·) hdot
                  have h2 : u.1 * x0 + (u.1 * x0 + u.2.1 * x1 + u.2.2 * x2) =
                      u.2.1 * x1 + u.2.2 * x2 + (2 : GF4) * (u.1 * x0) := by ring
                  rw [h2, GF4.two_eq_zero, zero_mul, add_zero, add_zero] at hadd
                  exact hadd
                rw [h1, mul_comm u.1 x0, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
              exact ⟨(x1, x2), by simp only [e, hx0]⟩
          rw [← him, Finset.card_image_of_injective]
          · simp [card_GF4]
          · intro ⟨a1, a2⟩ ⟨b1, b2⟩ heq
            exact Prod.ext (congrArg (fun p : AG34Pt => p.2.1) heq) (congrArg (fun p : AG34Pt => p.2.2) heq)
        · push Not at hu0
          by_cases hu1 : u.2.1 ≠ 0
          · let e : GF4 × GF4 → AG34Pt := fun p => (p.1, (u.2.2 * p.2) * u.2.1⁻¹, p.2)
            have him : (Finset.univ : Finset (GF4 × GF4)).image e =
                Finset.univ.filter (fun x : AG34Pt => dot3 u x = 0) := by
              ext ⟨x0, x1, x2⟩
              rw [Finset.mem_image, Finset.mem_filter]
              simp only [Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨p1, p2⟩, heq⟩
                rw [← heq]
                simp only [e, dot3, hu0, zero_mul, zero_add]
                have h1 : u.2.1 * (u.2.2 * p2 * u.2.1⁻¹) = u.2.2 * p2 := by
                  rw [mul_comm (u.2.2 * p2), ← mul_assoc, mul_inv_cancel₀ hu1, one_mul]
                rw [h1, GF4.add_self]
              · intro hdot
                simp only [dot3, hu0, zero_mul, zero_add] at hdot
                have hx1 : u.2.2 * x2 * u.2.1⁻¹ = x1 := by
                  have h1 : u.2.2 * x2 = u.2.1 * x1 := by
                    have hadd := congrArg (u.2.1 * x1 + ·) hdot
                    rw [← add_assoc, GF4.add_self, zero_add, add_zero] at hadd
                    exact hadd
                  rw [h1, mul_comm u.2.1 x1, mul_assoc, mul_inv_cancel₀ hu1, mul_one]
                exact ⟨(x0, x2), by simp only [e, hx1]⟩
            rw [← him, Finset.card_image_of_injective]
            · simp [card_GF4]
            · intro ⟨a1, a2⟩ ⟨b1, b2⟩ heq
              exact Prod.ext (congrArg (fun p : AG34Pt => p.1) heq) (congrArg (fun p : AG34Pt => p.2.2) heq)
          · push Not at hu1
            have hu2 : u.2.2 ≠ 0 := fun hu2 => hu (by ext <;> assumption)
            let e : GF4 × GF4 → AG34Pt := fun p => (p.1, p.2, 0)
            have him : (Finset.univ : Finset (GF4 × GF4)).image e =
                Finset.univ.filter (fun x : AG34Pt => dot3 u x = 0) := by
              ext ⟨x0, x1, x2⟩
              rw [Finset.mem_image, Finset.mem_filter]
              simp only [Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨p1, p2⟩, heq⟩
                rw [← heq]; simp [e, dot3, hu0, hu1]
              · intro hdot
                simp only [dot3, hu0, hu1, zero_mul, zero_add] at hdot
                have hx2 : x2 = 0 := (mul_eq_zero.mp hdot).resolve_left hu2
                exact ⟨(x0, x1), by subst hx2; rfl⟩
            rw [← him, Finset.card_image_of_injective]
            · simp [card_GF4]
            · intro ⟨a1, a2⟩ ⟨b1, b2⟩ heq
              exact Prod.ext (congrArg (fun p : AG34Pt => p.1) heq) (congrArg (fun p : AG34Pt => p.2.1) heq)
      exact hcard_norm n hc
    have hPZ : P = Z := Finset.eq_of_subset_of_card_le hsub (by omega)
    change p.1 ∈ P
    rw [hPZ]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdet0⟩

/-- Exact specification of a `PG(2, 4)*` almost-affine code extracted from an optimal
recoverable code on `ag34Graph`. -/
structure PG24CodeSpec {S : Type*} [Fintype S] [DecidableEq S]
    (C' : Finset (PG24Pt → S)) : Prop where
  card_eq : C'.card = (Fintype.card S) ^ 18
  noncollinear_bijective :
    ∀ a b c : PG24Pt, ¬ PG24Collinear a b c →
      Function.Bijective
        (fun x : {y // y ∈ C'} =>
          fun p : {q : PG24Pt // q ∉ ({a, b, c} : Finset PG24Pt)} => x.1 p.1)
  line_recovery :
    ∀ a b v : PG24Pt, a ≠ b → v ∉ pg24Line a b →
      ∀ x₁ ∈ C', ∀ x₂ ∈ C',
        (∀ p : PG24Pt, p ∉ insert v (pg24Line a b) → x₁ p = x₂ p) → x₁ v = x₂ v

/-- The 21-point cross-section of `PG(2, 4)` inside `AG(3, 4)` (disjoint from `(0, 0, 0)`). -/
def pg24Section : Finset AG34Pt := Finset.univ.image (fun p : PG24Pt => p.1)

/-- The 42 frozen coordinates outside `{(0, 0, 0)} ∪ pg24Section`. -/
def frozenSet : Finset AG34Pt := Finset.univ \ insert (0, 0, 0) pg24Section

lemma zero_notMem_pg24Section : ((0, 0, 0) : AG34Pt) ∉ pg24Section := by decide

lemma pg24Section_card : pg24Section.card = 21 := by
  rw [pg24Section, Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, card_PG24Pt]

lemma frozenSet_card : frozenSet.card = 42 := by
  rw [frozenSet, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_AG34Pt,
    Finset.card_insert_of_notMem zero_notMem_pg24Section, pg24Section_card]

/-- **Main Bridge Theorem of Module 1 (`AG34MatroidEmergence`):**
Every optimal (possibly nonlinear) recoverable code `C` on `ag34Graph` (`|C| = |S|^60`, `|S| ≥ 2`)
contracts at `(0, 0, 0)` to an exact `PG(2, 4)*` code `C' ⊆ (PG24Pt → S)` satisfying `PG24CodeSpec C'`. -/
theorem ag34_optimal_code_extracts_pg24
    {S : Type*} [Fintype S] [DecidableEq S]
    (hS : 2 ≤ Fintype.card S)
    (C : Finset (AG34Pt → S))
    (hrec : IsRecoverableCode ag34Graph C)
    (hcard : C.card = (Fintype.card S) ^ 60) :
    ∃ C' : Finset (PG24Pt → S), PG24CodeSpec C' := by
  classical
  have hS_pos : 0 < Fintype.card S := by omega
  have : Nonempty S := Fintype.card_pos_iff.mp hS_pos
  have hC_pos : 0 < C.card := by rw [hcard]; exact pow_pos hS_pos 60
  have hC_ne : C.Nonempty := Finset.card_pos.mp hC_pos
  have : Nonempty {c // c ∈ C} := ⟨⟨hC_ne.choose, hC_ne.choose_spec⟩⟩
  let logS : ℝ := Real.log (Fintype.card S : ℝ)
  have hlogS_pos : 0 < logS := by
    apply Real.log_pos
    exact_mod_cast (show 1 < Fintype.card S by omega)
  let P : FinDist {c // c ∈ C} := uniformFinDist {c // c ∈ C}
  let X : ∀ _ : AG34Pt, {c // c ∈ C} → S := fun v c => c.1 v
  -- Normalize `dualCodePolymatroid C` by `log |S|` to obtain an `IsAG34DualPoly`:
  obtain ⟨hf_poly, hf_univ, hf_marg⟩ := dualCodePolymatroid_spec ag34Graph.Adj (fun v => ag34Graph.loopless.irrefl v) C hrec
  let h : Finset AG34Pt → ℝ := fun A => dualCodePolymatroid C A / logS
  have hC_log : Real.log (C.card : ℝ) = 60 * logS := by
    rw [hcard, Nat.cast_pow, Real.log_pow]
    change ((60 : ℕ) : ℝ) * logS = 60 * logS
    norm_num
  have hh : IsAG34DualPoly h :=
    { poly :=
        { empty_eq := by simp [h, hf_poly.empty_eq]
          mono := fun hAB => div_le_div_of_nonneg_right (hf_poly.mono hAB) hlogS_pos.le
          submod := fun A B => by
            dsimp only [h]
            rw [← add_div, ← add_div]
            exact div_le_div_of_nonneg_right (hf_poly.submod A B) hlogS_pos.le }
      univ_eq := by
        dsimp only [h]
        rw [hf_univ, card_AG34Pt, hC_log]
        have h64 : ((64 : ℕ) : ℝ) = 64 := by norm_num
        rw [h64]; field_simp [hlogS_pos.ne']; ring
      marg := fun v A hv hno => by
        dsimp only [h]
        rw [← sub_div, hf_marg v A hv hno, div_self hlogS_pos.ne'] }
  -- Express `P.H (restrictX X (univ \ A))` directly in terms of `h A`:
  have hP_univ : P.H (restrictX X Finset.univ) = 60 * logS := by
    have hinj : Function.Injective (restrictX X (Finset.univ : Finset AG34Pt)) := by
      intro c₁ c₂ heq
      apply Subtype.ext; funext v
      exact congrFun heq ⟨v, Finset.mem_univ v⟩
    have h1 : P.H (restrictX X Finset.univ) = P.H id := by
      have := P.H_comp_injective id (restrictX X Finset.univ) hinj
      simpa [Function.comp_def] using this
    have h2 : P.H id = P.ent := by
      simp only [FinDist.H, FinDist.ent, FinDist.map, id_eq]
      refine Finset.sum_congr rfl fun ω _ => by simp
    rw [h1, h2, ent_uniformFinDist, Fintype.card_coe, hC_log]
  have hH_compl : ∀ A : Finset AG34Pt,
      P.H (restrictX X (Finset.univ \ A)) = (60 - (A.card : ℝ) + h A) * logS := by
    intro A
    have hdef : h A * logS = dualCodePolymatroid C A := div_mul_cancel₀ _ hlogS_pos.ne'
    dsimp only [dualCodePolymatroid] at hdef
    change h A * logS = (A.card : ℝ) * logS + P.H (restrictX X (Finset.univ \ A)) - P.H (restrictX X Finset.univ) at hdef
    rw [hP_univ] at hdef
    linarith
  -- Step 1: `h (insert (0,0,0) pg24Section) = 4`, so every fiber of `frozenSet` has size `|S|^18`!
  have hK_eq : h (insert (0, 0, 0) pg24Section) = 4 := by
    have h4 : h {(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)} = 4 :=
      hh.noncoplanar_h_eq_four (by decide)
    have hsub : ({(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)} : Finset AG34Pt) ⊆
        insert (0, 0, 0) pg24Section := by decide
    have hge := hh.poly.mono hsub
    have hle := hh.le_four (insert (0, 0, 0) pg24Section)
    linarith
  have hH_frozen : P.H (restrictX X frozenSet) = Real.log (Fintype.card (∀ _ : frozenSet, S) : ℝ) := by
    have h1 := hH_compl (insert (0, 0, 0) pg24Section)
    have hKc : (insert (0, 0, 0) pg24Section).card = 22 := by
      rw [Finset.card_insert_of_notMem zero_notMem_pg24Section, pg24Section_card]
    rw [hK_eq, hKc] at h1
    have h22 : ((22 : ℕ) : ℝ) = 22 := by norm_num
    rw [h22] at h1
    have hcard_f : (Fintype.card (∀ _ : frozenSet, S) : ℝ) = (Fintype.card S : ℝ) ^ 42 := by
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe, frozenSet_card]
      push_cast; rfl
    rw [hcard_f, Real.log_pow]
    have h42 : ((42 : ℕ) : ℝ) = 42 := by norm_num
    rw [h42]
    change P.H (restrictX X frozenSet) = _ at h1
    change P.H (restrictX X frozenSet) = 42 * logS
    linarith
  -- Pick a constant frozen assignment `y0 : frozenSet → S`:
  let s0 : S := Classical.arbitrary S
  let y0 : (∀ _ : frozenSet, S) := fun _ => s0
  let Cf : Finset (AG34Pt → S) := C.filter (fun c => ∀ v ∈ frozenSet, c v = s0)
  have hCf_card : Cf.card = (Fintype.card S) ^ 18 := by
    have hfib := uniformFinDist_fiber_card_of_H_eq_log_card (restrictX X frozenSet) hH_frozen y0
    have hcard_fib : (Finset.univ.filter (fun ω : {c // c ∈ C} => restrictX X frozenSet ω = y0)).card = Cf.card := by
      refine Finset.card_bij (fun ω _ => ω.1) ?_ ?_ ?_
      · intro ω hω
        have hEq := (Finset.mem_filter.mp hω).2
        refine Finset.mem_filter.mpr ⟨ω.2, fun v hv => ?_⟩
        exact congrFun hEq ⟨v, hv⟩
      · intro ω₁ _ ω₂ _ hEq; exact Subtype.ext hEq
      · intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hcC, hcy⟩
        refine ⟨⟨c, hcC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        funext ⟨v, hv⟩; exact hcy v hv
    rw [hcard_fib, Fintype.card_coe, hcard] at hfib
    have hcard_f : Fintype.card (∀ _ : frozenSet, S) = (Fintype.card S) ^ 42 := by
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe, frozenSet_card]
    rw [hcard_f] at hfib
    have hpow : (Fintype.card S) ^ 60 = (Fintype.card S) ^ 18 * (Fintype.card S) ^ 42 := by
      rw [← pow_add]
    rw [hpow] at hfib
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hS_pos 42) hfib
  -- Project `Cf` onto `PG24Pt → S`:
  let proj : (AG34Pt → S) → (PG24Pt → S) := fun c p => c p.1
  let C' : Finset (PG24Pt → S) := Cf.image proj
  have hproj_inj : Set.InjOn proj Cf := by
    intro c₁ hc₁ c₂ hc₂ hEq
    rcases Finset.mem_filter.mp hc₁ with ⟨hc₁C, hf₁⟩
    rcases Finset.mem_filter.mp hc₂ with ⟨hc₂C, hf₂⟩
    have hag_ne0 : ∀ v : AG34Pt, v ≠ (0, 0, 0) → c₁ v = c₂ v := by
      intro v hv0
      by_cases hsec : v ∈ pg24Section
      · rcases Finset.mem_image.mp hsec with ⟨p, _, rfl⟩
        exact congrFun hEq p
      · have hfr : v ∈ frozenSet := by
          simp only [frozenSet, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, not_or]
          exact ⟨hv0, hsec⟩
        rw [hf₁ v hfr, hf₂ v hfr]
    funext v
    by_cases hv0 : v = (0, 0, 0)
    · subst hv0
      exact hrec (0, 0, 0) c₁ hc₁C c₂ hc₂C (fun u hadj => hag_ne0 u hadj.1)
    · exact hag_ne0 v hv0
  have hC'_card : C'.card = (Fintype.card S) ^ 18 := by
    rw [Finset.card_image_of_injOn hproj_inj, hCf_card]
  refine ⟨C', ⟨hC'_card, ?_, ?_⟩⟩
  · -- Non-collinear triple `{a, b, c}`: `univ \ {a, b, c}` bijects `C'` onto `S^{18}`!
    intro a b c hnc
    let A4 : Finset AG34Pt := {(0, 0, 0), a.1, b.1, c.1}
    have hdet4 : det3 (vadd a.1 (0, 0, 0)) (vadd b.1 (0, 0, 0)) (vadd c.1 (0, 0, 0)) ≠ 0 := by
      rwa [vadd_zero, vadd_zero, vadd_zero]
    have hA4 : h A4 = 4 := hh.noncoplanar_h_eq_four hdet4
    have hA4_card : A4.card = 4 := by
      have ha0 : a.1 ≠ (0, 0, 0) := fun h => by
        apply hnc; simp only [PG24Collinear, h, det3, cross3, dot3, zero_mul, add_zero]
      have hb0 : b.1 ≠ (0, 0, 0) := fun h => by
        apply hnc; simp [PG24Collinear, h, det3, cross3, dot3]
      have hc0 : c.1 ≠ (0, 0, 0) := fun h => by
        apply hnc; simp [PG24Collinear, h, det3, cross3, dot3]
      have hab : a.1 ≠ b.1 := fun h => by
        apply hnc; simp only [PG24Collinear, h, det3, cross3, dot3]
        have : ∀ x : GF4, x * x + x * x = 0 := fun x => GF4.add_self _
        have h1 : b.1.2.1 * b.1.2.2 + b.1.2.2 * b.1.2.1 = 0 := by rw [mul_comm b.1.2.2, GF4.add_self]
        have h2 : b.1.2.2 * b.1.1 + b.1.1 * b.1.2.2 = 0 := by rw [mul_comm b.1.1, GF4.add_self]
        have h3 : b.1.1 * b.1.2.1 + b.1.2.1 * b.1.1 = 0 := by rw [mul_comm b.1.2.1, GF4.add_self]
        rw [h1, h2, h3]; simp
      have hac : a.1 ≠ c.1 := fun h => by
        apply hnc; simp only [PG24Collinear, h, det3]; exact dot3_cross3_left c.1 b.1
      have hbc : b.1 ≠ c.1 := fun h => by
        apply hnc; simp only [PG24Collinear, h, det3]; exact dot3_cross3_right a.1 c.1
      simp only [A4, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
        Finset.card_singleton, not_or, ha0.symm, hb0.symm, hc0.symm, hab, hac, hbc, not_false_eq_true,
        and_self]
    have hH_A4 : P.H (restrictX X (Finset.univ \ A4)) =
        ((Finset.univ \ A4).card : ℝ) * logS := by
      have h1 := hH_compl A4
      have hc60 : (Finset.univ \ A4).card = 60 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_AG34Pt, hA4_card]
      rw [hA4, hA4_card] at h1
      rw [hc60]
      have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
      have h60 : ((60 : ℕ) : ℝ) = 60 := by norm_num
      rw [h4] at h1; rw [h60]; linarith
    have hsurj_A4 := restrictX_surjective_of_H_eq_card_mul_log P X (Finset.univ \ A4) hH_A4
    -- Restriction of `C'` to `univ \ {a, b, c}` is surjective onto a type of equal cardinality `|S|^18`, hence bijective!
    have hsurj' : Function.Surjective
        (fun x : {y // y ∈ C'} =>
          fun p : {q : PG24Pt // q ∉ ({a, b, c} : Finset PG24Pt)} => x.1 p.1) := by
      intro g
      -- Extend `g` by `s0` on `frozenSet` to a full assignment on `univ \ A4`!
      let full : (∀ _ : (Finset.univ \ A4 : Finset AG34Pt), S) := fun ⟨v, hv⟩ =>
        if hv_sec : v ∈ pg24Section then
          let p : PG24Pt := ⟨v, by
            rcases Finset.mem_image.mp hv_sec with ⟨q, _, rfl⟩; exact q.2⟩
          if hp_not : p ∉ ({a, b, c} : Finset PG24Pt) then g ⟨p, hp_not⟩ else s0
        else s0
      rcases hsurj_A4 full with ⟨⟨c0, hc0C⟩, hEq⟩
      have hc0_Cf : c0 ∈ Cf := by
        refine Finset.mem_filter.mpr ⟨hc0C, fun v hv_fr => ?_⟩
        have hv_n0 : v ≠ (0, 0, 0) := by
          have := (Finset.mem_sdiff.mp hv_fr).2
          simp only [Finset.mem_insert, not_or] at this; exact this.1
        have hv_nsec : v ∉ pg24Section := by
          have := (Finset.mem_sdiff.mp hv_fr).2
          simp only [Finset.mem_insert, not_or] at this; exact this.2
        have hv_nA4 : v ∈ Finset.univ \ A4 := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩
          simp only [A4, Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨hv_n0, ?_, ?_, ?_⟩
          · rintro rfl; exact hv_nsec (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
          · rintro rfl; exact hv_nsec (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)
          · rintro rfl; exact hv_nsec (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)
        have hval := congrFun hEq ⟨v, hv_nA4⟩
        simpa only [restrictX, X, full, hv_nsec, ↓reduceDIte] using hval
      refine ⟨⟨proj c0, Finset.mem_image.mpr ⟨c0, hc0_Cf, rfl⟩⟩, ?_⟩
      funext ⟨p, hp⟩
      have hp_sec : p.1 ∈ pg24Section := Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
      have hp_nA4 : p.1 ∈ Finset.univ \ A4 := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [A4, Finset.mem_insert, Finset.mem_singleton, not_or]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        refine ⟨?_, fun h => hp.1 (Subtype.ext h), fun h => hp.2.1 (Subtype.ext h),
          fun h => hp.2.2 (Subtype.ext h)⟩
        intro h; exact zero_notMem_pg24Section (h ▸ hp_sec)
      have hval := congrFun hEq ⟨p.1, hp_nA4⟩
      simp only [restrictX, X, full, hp_sec, ↓reduceDIte, Subtype.eta, hp] at hval
      exact hval
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj', ?_⟩
    rw [Fintype.card_coe, hC'_card, Fintype.card_fun]
    have hcard_abc : ({a, b, c} : Finset PG24Pt).card = 3 := by
      have hab : a ≠ b := fun h => by
        subst h; apply hnc; simp only [PG24Collinear, det3, cross3, dot3]
        have h1 : a.1.2.1 * a.1.2.2 + a.1.2.2 * a.1.2.1 = 0 := by rw [mul_comm a.1.2.2, GF4.add_self]
        have h2 : a.1.2.2 * a.1.1 + a.1.1 * a.1.2.2 = 0 := by rw [mul_comm a.1.1, GF4.add_self]
        have h3 : a.1.1 * a.1.2.1 + a.1.2.1 * a.1.1 = 0 := by rw [mul_comm a.1.2.1, GF4.add_self]
        rw [h1, h2, h3]; simp
      have hac : a ≠ c := fun h => by
        subst h; apply hnc; exact dot3_cross3_left a.1 b.1
      have hbc : b ≠ c := fun h => by
        subst h; apply hnc; exact dot3_cross3_right a.1 b.1
      simp only [Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
        Finset.card_singleton, not_or, hab, hac, hbc, not_false_eq_true, and_self]
    have hsub_card : Fintype.card {q : PG24Pt // q ∉ ({a, b, c} : Finset PG24Pt)} = 18 := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, card_PG24Pt, hcard_abc]
    rw [hsub_card]
  · -- Line recovery: `h(P_L) = 3` and `h(insert v.1 P_L) = 4` force `univ \ insert v L` to determine `v`!
    intro a b v hab hv x₁ hx₁ x₂ hx₂ hag
    let P_L : Finset AG34Pt := affPlane (0, 0, 0) a.1 b.1
    have hc_ab : cross3 a.1 b.1 ≠ (0, 0, 0) := pg24_cross3_ne_zero hab
    have hP_L_eq : h P_L = 3 := hh.affPlane_h_eq_three hc_ab
    have hv_not_PL : v.1 ∉ P_L := fun hm => hv ((pg24_mem_affPlane_iff hab v).mp hm)
    have hdet_v : det3 (vadd a.1 (0, 0, 0)) (vadd b.1 (0, 0, 0)) (vadd v.1 (0, 0, 0)) ≠ 0 := by
      rw [vadd_zero, vadd_zero, vadd_zero]
      intro h0; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    have hvPL_eq : h (insert v.1 P_L) = 4 := by
      have h4 := hh.noncoplanar_h_eq_four hdet_v
      have hsub : ({(0, 0, 0), a.1, b.1, v.1} : Finset AG34Pt) ⊆ insert v.1 P_L := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by simp [zero_vsmul, vadd_zero]⟩)
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨(1, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              by simp [one_vsmul, zero_vsmul, vadd_zero, zero_vadd]⟩)
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨(0, 1), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              by simp [one_vsmul, zero_vsmul, zero_vadd]⟩)
        · exact Finset.mem_insert_self v.1 P_L
      linarith [hh.poly.mono hsub, hh.le_four (insert v.1 P_L)]
    -- Compute `P.H` on `U := univ \ insert v.1 P_L` and `insert v.1 U = univ \ P_L`:
    let U : Finset AG34Pt := Finset.univ \ insert v.1 P_L
    have hHU_eq : P.H (restrictX X (Finset.univ \ P_L)) = P.H (restrictX X U) := by
      have h1 := hH_compl P_L
      have h2 := hH_compl (insert v.1 P_L)
      rw [hP_L_eq] at h1
      rw [hvPL_eq, Finset.card_insert_of_notMem hv_not_PL, Nat.cast_add, Nat.cast_one] at h2
      linarith
    have hH_pair : P.H (fun ω : {c // c ∈ C} => (restrictX X U ω, X v.1 ω)) =
        P.H (restrictX X U) := by
      have hcomp : P.H (fun ω : {c // c ∈ C} => (restrictX X U ω, X v.1 ω)) =
          P.H (restrictX X (Finset.univ \ P_L)) := by
        let e : ((∀ _ : U, S) × S) → (∀ _ : (Finset.univ \ P_L : Finset AG34Pt), S) := fun ⟨f, s⟩ ⟨u, hu⟩ =>
          if huv : u = v.1 then s
          else f ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
            simp only [Finset.mem_insert, not_or]; exact ⟨huv, (Finset.mem_sdiff.mp hu).2⟩⟩⟩
        have he_inj : Function.Injective e := by
          intro ⟨f₁, s₁⟩ ⟨f₂, s₂⟩ hEq
          have hs : s₁ = s₂ := by
            have hv_mem : v.1 ∈ Finset.univ \ P_L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_not_PL⟩
            have hval := congrFun hEq ⟨v.1, hv_mem⟩
            simp only [e, ↓reduceDIte] at hval
            exact hval
          have hf : f₁ = f₂ := by
            funext ⟨u, hu⟩
            have hu_nPL : u ∉ P_L := fun hm => (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert_of_mem hm)
            have hu_nv : u ≠ v.1 := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ Finset.mem_insert_self _ _)
            have hval := congrFun hEq ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_nPL⟩⟩
            simp only [e, hu_nv, ↓reduceDIte] at hval
            exact hval
          rw [hf, hs]
        have hcomp_eq : e ∘ (fun ω : {c // c ∈ C} => (restrictX X U ω, X v.1 ω)) =
            restrictX X (Finset.univ \ P_L) := by
          funext ω ⟨u, hu⟩
          simp only [Function.comp_apply, e, restrictX, X]
          split_ifs with huv
          · rw [huv]
          · rfl
        rw [← hcomp_eq, P.H_comp_injective _ e he_inj]
      rw [hcomp, hHU_eq]
    have hdet_U := uniformFinDist_det_of_H_eq (restrictX X U) (X v.1) hH_pair
    rcases Finset.mem_image.mp hx₁ with ⟨c₁, hc₁Cf, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨c₂, hc₂Cf, rfl⟩
    rcases Finset.mem_filter.mp hc₁Cf with ⟨hc₁C, hf₁⟩
    rcases Finset.mem_filter.mp hc₂Cf with ⟨hc₂C, hf₂⟩
    refine hdet_U ⟨c₁, hc₁C⟩ ⟨c₂, hc₂C⟩ ?_
    funext ⟨u, hu⟩
    simp only [restrictX, X]
    by_cases hsec : u ∈ pg24Section
    · rcases Finset.mem_image.mp hsec with ⟨p, _, rfl⟩
      have hp_not : p ∉ insert v (pg24Line a b) := by
        intro hmem
        have hu_not := (Finset.mem_sdiff.mp hu).2
        rcases Finset.mem_insert.mp hmem with rfl | hpL
        · exact hu_not (Finset.mem_insert_self _ _)
        · exact hu_not (Finset.mem_insert_of_mem ((pg24_mem_affPlane_iff hab p).mpr hpL))
      exact hag p hp_not
    · have hu_ne0 : u ≠ (0, 0, 0) := by
        intro h0; subst h0
        apply (Finset.mem_sdiff.mp hu).2
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by simp [zero_vsmul, vadd_zero]⟩)
      have hu_fr : u ∈ frozenSet := by
        simp only [frozenSet, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, not_or]
        exact ⟨hu_ne0, hsec⟩
      rw [hf₁ u hu_fr, hf₂ u hu_fr]

end PureGraphF4Rigidity
end InformationForcedAlgebra
