import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.ZMod.Basic
import MathDiscovery.InformationForcedAlgebra.PureGraphF4Rigidity

/-!
# Universal Infinite-Family Pure-Graph Finite-Field Forcing (`AG(3, 𝔽_{2^r})`)
# and the Sharp `q = 3` 24-Cell Obstruction Boundary

This module upgrades the single-field `𝔽₄` pure-graph rigidity theorem (`CAND-3913`) to an
**entire infinite tower** of unlabeled simple undirected regular graphs
`ag3Graph K = Orthᶜ(AG(3, K))` over **every** finite field `K` of characteristic `2` with
`4 ≤ |K|` (i.e., every binary finite field `𝔽_{2^r}` for `r ≥ 2`), with a completely
**closed-form, zero-LP, zero-computation** polymatroid-to-matroid emergence proof for all
`|K| ≥ 8` (glued to `|K| = 4` via `GF4 ≃+* K`), AND establishes the exact sharp boundary
at `q = 3` via the 24-cell (`F₄` root system) obstruction.

All results compile using ONLY the standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}`
(zero `sorry`, zero `admit`, zero `native_decide`).

## Main Results
1. `ag3Graph_card_and_regular`: For every finite field `K` of char `2` (`q = |K|`),
   `ag3Graph K` has `q^3` vertices and is `(q^3 - q^2 - 1)`-regular.
2. `ag3Graph_card_le_and_attainment`: Universal nonlinear ceiling `|C| ≤ |S|^{q^3 - 4}` and
   exact linear attainment `(q^d)^{q^3 - 4}` over `Fin d → K` for all `d : ℕ`.
3. `ag3Graph_optimal_code_forces_field_action`: For every finite field `K` of char `2` with
   `4 ≤ |K|` and bare finite nonempty alphabet `S`, every optimal nonlinear recoverable code
   `C` on `ag3Graph K` (`|C| = |S|^{q^3 - 4}`) canonically forces an exponent-2 `AddCommGroup S`
   together with a multiplicative group action `α : Kˣ →* Equiv.Perm S` (fixing `0`,
   fixed-point-free on `S \ {0}`, and faithful whenever `2 ≤ |S|`)
   satisfying the Frobenius-complement affine identity `α u x = x + α t x` whenever `u = 1 + t`.
4. `ag3Graph_optimal_code_exists_iff_pow`: Exact characterization — an optimal nonlinear
   recoverable code of size `|S|^{q^3 - 4}` on `ag3Graph K` exists **if and only if**
   `∃ d : ℕ, Fintype.card S = (Fintype.card K) ^ d`.
5. `universal_binary_graph_arbitrary_period_oscillation`: For **every** integer `r ≥ 2`,
   there exists a simple undirected `(8^r - 4^r - 1)`-regular graph `G` on `8^r` vertices
   (witnessed by `ag3Graph (GaloisField 2 r)`, whose universal ceiling `|C| ≤ |S|^{8^r - 4}` is
   proved in Theorem 2) such that a recoverable code of size `(2^k)^(8^r - 4)` over `Fin (2^k)`
   exists **if and only if** `r ∣ k`.
6. `pg33_noniso_24cell_obstruction`: The odd-characteristic `q = 3` analogue
   `pg33NonIsoGraph = Orthᶜ(PG(3, ZMod 3)_noniso)` (24 vertices, 14-regular) satisfies the
   universal ceiling `|C| ≤ |S|^20`, yet via an exact isomorphism to the 24-cell (`F₄` root
   system) non-orthogonality graph in `ℤ^4`, attains `|C| = m^20` over `ZMod m` for **every**
   odd positive integer `m` (including every odd prime `p = 3, 5, 7, 11, …`), proving `q = 3`
   fails finite-field rigidity and `q ≥ 4` is sharp.
-/

namespace InformationForcedAlgebra
namespace UniversalBinaryGraphFields

open Finset BigOperators
open MathDiscovery.InformationGeometryCore
open MathDiscovery.CausalPolymatroidZigZag
open MathDiscovery.StorageCodeRigidity
open InformationForcedAlgebra.PureGraphF4Rigidity (IsRecoverableCode polymatroid_union_le_of_insert_le
  uniformFinDist_det_of_H_eq uniformFinDist_fiber_card_of_H_eq_log_card)

/-! ## Section 1: Characteristic-2 Helpers, `AG(3, K)`, `ag3Graph K`, Ceiling & Attainment -/

section Char2Basic

variable {K : Type*} [Field K] [CharP K 2]

lemma char2_two_eq_zero : (2 : K) = 0 := CharP.cast_eq_zero K 2

lemma char2_four_eq_zero : (4 : K) = 0 := by
  rw [show (4 : K) = 2 * 2 by norm_num, char2_two_eq_zero, zero_mul]

lemma char2_eq_of_sub {a b c : K} (h : a - b = (2 : K) * c) : a = b := by
  rw [char2_two_eq_zero, zero_mul] at h
  exact sub_eq_zero.mp h

lemma char2_add_self (x : K) : x + x = 0 := by
  rw [← two_mul, char2_two_eq_zero, zero_mul]

lemma char2_neg_eq (x : K) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (char2_add_self x)

lemma char2_sub_eq_add (x y : K) : x - y = x + y := by
  rw [sub_eq_add_neg, char2_neg_eq]

lemma char2_add_cancel_left (x y : K) : x + (x + y) = y := by
  rw [← add_assoc, char2_add_self, zero_add]

lemma char2_add_cancel_right (x y : K) : x + y + y = x := by
  rw [add_assoc, char2_add_self, add_zero]

lemma char2_add_eq_zero_iff (x y : K) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have := congrArg (· + y) h
    rwa [add_assoc, char2_add_self, add_zero, zero_add] at this
  · rintro rfl; exact char2_add_self x

lemma char2_add_sq (x y : K) : (x + y) * (x + y) = x * x + y * y := by
  have h : (x + y) * (x + y) = x * x + y * y + (2 : K) * (x * y) := by ring
  rw [h, char2_two_eq_zero, zero_mul, add_zero]

end Char2Basic

/-- Points of `AG(3, K)` parameterized as `K × K × K`, embedded in `K⁴` via
`emb (x, y, z) = (x, y, z, 1 + x + y + z)`. -/
abbrev AG3Pt (K : Type*) := K × K × K

section AG3Geometry

variable {K : Type*} [Field K] [CharP K 2]

/-- Vector addition in `K³`. -/
def vadd (u v : AG3Pt K) : AG3Pt K :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

/-- Scalar multiplication in `K³`. -/
def vsmul (c : K) (u : AG3Pt K) : AG3Pt K :=
  (c * u.1, c * u.2.1, c * u.2.2)

/-- Fourth coordinate `1 + x + y + z` of `emb (x, y, z)` in the affine hyperplane `∑ vᵢ = 1`. -/
def coord4 (u : AG3Pt K) : K := 1 + u.1 + u.2.1 + u.2.2

/-- Bilinear dot product of `emb u` and `emb v` in `K⁴`. -/
def dot4 (u v : AG3Pt K) : K :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2 + coord4 u * coord4 v

/-- Standard 3D dot product in `K³`. -/
def dot3 (u v : AG3Pt K) : K :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- 3D cross product in `K³` (characteristic 2). -/
def cross3 (u v : AG3Pt K) : AG3Pt K :=
  (u.2.1 * v.2.2 + u.2.2 * v.2.1,
   u.2.2 * v.1 + u.1 * v.2.2,
   u.1 * v.2.1 + u.2.1 * v.1)

/-- 3D determinant `det3 u v w = dot3 u (cross3 v w)`. -/
def det3 (u v w : AG3Pt K) : K := dot3 u (cross3 v w)

/-- Direction sum `x + y + z` of a difference vector in `K³`. -/
def dirSum (d : AG3Pt K) : K := d.1 + d.2.1 + d.2.2

/-- The nucleus partner `nuc w := w + (1, 1, 1)` (whose `emb` is `emb w + (1, 1, 1, 1)`). -/
def nuc (w : AG3Pt K) : AG3Pt K := (w.1 + 1, w.2.1 + 1, w.2.2 + 1)

/-- Missing (isotropic-111) direction in `AG(3, K)`: `d = (c, c, c)` (including `0`). -/
def IsMissingDir (d : AG3Pt K) : Prop := d.1 = d.2.1 ∧ d.2.1 = d.2.2

instance instDecidablePredIsMissingDir [DecidableEq K] : DecidablePred (IsMissingDir (K := K)) :=
  fun d => inferInstanceAs (Decidable (d.1 = d.2.1 ∧ d.2.1 = d.2.2))

lemma isMissingDir_iff (d : AG3Pt K) : IsMissingDir d ↔ ∃ c : K, d = (c, c, c) := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨d.1, by rcases d with ⟨a, b, c⟩; dsimp only at h1 h2; rw [h1, h2]⟩
  · rintro ⟨c, rfl⟩; exact ⟨rfl, rfl⟩

lemma isMissingDir_not_zero {d : AG3Pt K} (h : ¬ IsMissingDir d) : d ≠ (0, 0, 0) := by
  rintro rfl; exact h ⟨rfl, rfl⟩

lemma isMissingDir_vsmul {c : K} (hc : c ≠ 0) (d : AG3Pt K) :
    IsMissingDir (vsmul c d) ↔ IsMissingDir d := by
  simp only [IsMissingDir, vsmul]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨mul_left_cancel₀ hc h1, mul_left_cancel₀ hc h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1], by rw [h2]⟩

lemma vadd_comm (u v : AG3Pt K) : vadd u v = vadd v u := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  simp only [vadd, add_comm]

lemma vadd_assoc (u v w : AG3Pt K) : vadd (vadd u v) w = vadd u (vadd v w) := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩; rcases w with ⟨w1, w2, w3⟩
  simp only [vadd, add_assoc]

lemma vadd_self (u : AG3Pt K) : vadd u u = (0, 0, 0) := by
  rcases u with ⟨u1, u2, u3⟩
  simp only [vadd, char2_add_self]

lemma vadd_zero (u : AG3Pt K) : vadd u (0, 0, 0) = u := by
  rcases u with ⟨u1, u2, u3⟩; simp [vadd]

lemma zero_vadd (u : AG3Pt K) : vadd (0, 0, 0) u = u := by
  rcases u with ⟨u1, u2, u3⟩; simp [vadd]

lemma zero_vsmul (u : AG3Pt K) : vsmul (0 : K) u = (0, 0, 0) := by
  rcases u with ⟨u1, u2, u3⟩; simp [vsmul]

lemma one_vsmul (u : AG3Pt K) : vsmul (1 : K) u = u := by
  rcases u with ⟨u1, u2, u3⟩; simp [vsmul]

lemma vsmul_vsmul (a b : K) (u : AG3Pt K) : vsmul a (vsmul b u) = vsmul (a * b) u := by
  rcases u with ⟨u1, u2, u3⟩; simp only [vsmul, mul_assoc]

lemma vsmul_vadd (a : K) (u v : AG3Pt K) :
    vsmul a (vadd u v) = vadd (vsmul a u) (vsmul a v) := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩; simp only [vsmul, vadd, mul_add]

lemma add_vsmul (a b : K) (u : AG3Pt K) :
    vsmul (a + b) u = vadd (vsmul a u) (vsmul b u) := by
  rcases u with ⟨u1, u2, u3⟩; simp only [vsmul, vadd, add_mul]

lemma vadd_eq_zero_iff (u v : AG3Pt K) : vadd u v = (0, 0, 0) ↔ u = v := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  simp only [vadd, Prod.mk.injEq, char2_add_eq_zero_iff]

lemma coord4_vadd (u v : AG3Pt K) : coord4 (vadd u v) = coord4 u + coord4 v + 1 := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  simp only [coord4, vadd]
  exact char2_eq_of_sub (c := -1) (by ring)

lemma coord4_affComb (c : K) (u v : AG3Pt K) :
    coord4 (vadd (vsmul c u) (vsmul (1 + c) v)) = c * coord4 u + (1 + c) * coord4 v := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  simp only [coord4, vadd, vsmul]
  exact char2_eq_of_sub (c := -c) (by ring)

omit [CharP K 2] in
lemma coord4_affLine (p d : AG3Pt K) (t : K) :
    coord4 (vadd p (vsmul t d)) = coord4 p + t * dirSum d := by
  rcases p with ⟨p1, p2, p3⟩; rcases d with ⟨d1, d2, d3⟩
  simp only [coord4, vadd, vsmul, dirSum]; ring

lemma coord4_nuc (w : AG3Pt K) : coord4 (nuc w) = coord4 w + 1 := by
  rcases w with ⟨w1, w2, w3⟩
  simp only [coord4, nuc]
  exact char2_eq_of_sub (c := 1) (by ring)

omit [CharP K 2] in
lemma dot4_comm (u v : AG3Pt K) : dot4 u v = dot4 v u := by
  simp only [dot4, mul_comm]

lemma dot4_self (u : AG3Pt K) : dot4 u u = 1 := by
  rcases u with ⟨x, y, z⟩
  simp only [dot4, coord4]
  exact char2_eq_of_sub (c := x * x + y * y + z * z + x + y + z + x * y + x * z + y * z) (by ring)

lemma dot4_affComb_left (c : K) (u v w : AG3Pt K) :
    dot4 (vadd (vsmul c u) (vsmul (1 + c) v)) w = c * dot4 u w + (1 + c) * dot4 v w := by
  unfold dot4
  rw [coord4_affComb]
  simp only [vadd, vsmul]; ring

lemma dot4_affComb_right (c : K) (w u v : AG3Pt K) :
    dot4 w (vadd (vsmul c u) (vsmul (1 + c) v)) = c * dot4 w u + (1 + c) * dot4 w v := by
  rw [dot4_comm, dot4_affComb_left, dot4_comm u w, dot4_comm v w]

omit [CharP K 2] in
lemma dot4_affLine_right (w p d : AG3Pt K) (t : K) :
    dot4 w (vadd p (vsmul t d)) = dot4 w p + t * (dot3 w d + coord4 w * dirSum d) := by
  unfold dot4
  rw [coord4_affLine]
  simp only [dot3, vadd, vsmul]; ring

lemma dot4_nuc_right (u w : AG3Pt K) : dot4 u (nuc w) = dot4 u w + 1 := by
  rcases u with ⟨u1, u2, u3⟩; rcases w with ⟨w1, w2, w3⟩
  simp only [dot4, nuc, coord4]
  exact char2_eq_of_sub (c := 1 + 2 * (u1 + u2 + u3) + (w1 + w2 + w3) +
    (u1 + u2 + u3) * (w1 + w2 + w3) - (u1 + u2 + u3) * (w1 + w2 + w3) - (w1 + w2 + w3)) (by ring)

lemma dot4_nuc_left (w u : AG3Pt K) : dot4 (nuc w) u = dot4 w u + 1 := by
  rw [dot4_comm, dot4_nuc_right, dot4_comm]

lemma dot4_nuc_self (w : AG3Pt K) : dot4 w (nuc w) = 0 := by
  rw [dot4_nuc_right, dot4_self, char2_add_self]

lemma nuc_ne_self (w : AG3Pt K) : nuc w ≠ w := by
  intro h
  have h0 := dot4_nuc_self w
  rw [h, dot4_self] at h0
  exact one_ne_zero h0

lemma nuc_invol (w : AG3Pt K) : nuc (nuc w) = w := by
  rcases w with ⟨w1, w2, w3⟩
  simp only [nuc, add_assoc, char2_add_self, add_zero]

lemma dot4_sum3 (a b c w : AG3Pt K) :
    dot4 (vadd a (vadd b c)) w = dot4 a w + dot4 b w + dot4 c w := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  rcases c with ⟨c1, c2, c3⟩; rcases w with ⟨w1, w2, w3⟩
  simp only [dot4, vadd, coord4]
  exact char2_eq_of_sub (c := -(1 + w1 + w2 + w3)) (by ring)

lemma dot3_vadd_right (u v w : AG3Pt K) : dot3 u (vadd v w) = dot3 u v + dot3 u w := by
  simp only [dot3, vadd]; ring

lemma dot3_vsmul_right (u : AG3Pt K) (c : K) (v : AG3Pt K) :
    dot3 u (vsmul c v) = c * dot3 u v := by
  simp only [dot3, vsmul]; ring

lemma dot3_cross3_left (u v : AG3Pt K) : dot3 u (cross3 u v) = 0 := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  simp only [dot3, cross3]
  have h : u1 * (u2 * v3 + u3 * v2) + u2 * (u3 * v1 + u1 * v3) + u3 * (u1 * v2 + u2 * v1) =
      (2 : K) * (u1 * u2 * v3 + u1 * u3 * v2 + u2 * u3 * v1) := by ring
  rw [h, char2_two_eq_zero, zero_mul]

lemma dot3_cross3_right (u v : AG3Pt K) : dot3 v (cross3 u v) = 0 := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  simp only [dot3, cross3]
  have h : v1 * (u2 * v3 + u3 * v2) + v2 * (u3 * v1 + u1 * v3) + v3 * (u1 * v2 + u2 * v1) =
      (2 : K) * (u2 * v1 * v3 + u3 * v1 * v2 + u1 * v2 * v3) := by ring
  rw [h, char2_two_eq_zero, zero_mul]

lemma det3_cyc (a b c : AG3Pt K) : det3 a b c = det3 b c a := by
  simp only [det3, dot3, cross3]; ring

lemma cramer_alpha (d₁ d₂ d₃ : AG3Pt K) (α β γ : K) :
    dot3 (cross3 d₂ d₃) (vadd (vsmul α d₁) (vadd (vsmul β d₂) (vsmul γ d₃))) = α * det3 d₁ d₂ d₃ := by
  simp only [dot3_vadd_right, dot3_vsmul_right]
  have h2 : dot3 (cross3 d₂ d₃) d₂ = 0 := by
    simpa [dot3, mul_comm] using dot3_cross3_left d₂ d₃
  have h3 : dot3 (cross3 d₂ d₃) d₃ = 0 := by
    simpa [dot3, mul_comm] using dot3_cross3_right d₂ d₃
  rw [h2, h3, mul_zero, mul_zero, add_zero, add_zero]
  simp only [det3, dot3, mul_comm]

lemma cramer_beta (d₁ d₂ d₃ : AG3Pt K) (α β γ : K) :
    dot3 (cross3 d₃ d₁) (vadd (vsmul α d₁) (vadd (vsmul β d₂) (vsmul γ d₃))) = β * det3 d₁ d₂ d₃ := by
  simp only [dot3_vadd_right, dot3_vsmul_right]
  have h1 : dot3 (cross3 d₃ d₁) d₁ = 0 := by
    simpa [dot3, mul_comm] using dot3_cross3_right d₃ d₁
  have h3 : dot3 (cross3 d₃ d₁) d₃ = 0 := by
    simpa [dot3, mul_comm] using dot3_cross3_left d₃ d₁
  rw [h1, h3, mul_zero, mul_zero, zero_add, add_zero]
  have hcyc : dot3 (cross3 d₃ d₁) d₂ = det3 d₁ d₂ d₃ := by
    calc dot3 (cross3 d₃ d₁) d₂ = det3 d₂ d₃ d₁ := by simp only [det3, dot3, mul_comm]
      _ = det3 d₃ d₁ d₂ := det3_cyc d₂ d₃ d₁
      _ = det3 d₁ d₂ d₃ := det3_cyc d₃ d₁ d₂
  rw [hcyc]

lemma cramer_gamma (d₁ d₂ d₃ : AG3Pt K) (α β γ : K) :
    dot3 (cross3 d₁ d₂) (vadd (vsmul α d₁) (vadd (vsmul β d₂) (vsmul γ d₃))) = γ * det3 d₁ d₂ d₃ := by
  simp only [dot3_vadd_right, dot3_vsmul_right]
  have h1 : dot3 (cross3 d₁ d₂) d₁ = 0 := by
    simpa [dot3, mul_comm] using dot3_cross3_left d₁ d₂
  have h2 : dot3 (cross3 d₁ d₂) d₂ = 0 := by
    simpa [dot3, mul_comm] using dot3_cross3_right d₁ d₂
  rw [h1, h2, mul_zero, mul_zero, zero_add, zero_add]
  have hcyc : dot3 (cross3 d₁ d₂) d₃ = det3 d₁ d₂ d₃ := by
    calc dot3 (cross3 d₁ d₂) d₃ = det3 d₃ d₁ d₂ := by simp only [det3, dot3, mul_comm]
      _ = det3 d₁ d₂ d₃ := det3_cyc d₃ d₁ d₂
  rw [hcyc]

variable [Fintype K] [DecidableEq K]

/-- The simple undirected non-orthogonality graph `ag3Graph K = Orthᶜ(AG(3, K))`. -/
def ag3Graph (K : Type*) [Field K] [CharP K 2] : SimpleGraph (AG3Pt K) where
  Adj u v := u ≠ v ∧ dot4 u v ≠ 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [dot4_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelAg3Graph : DecidableRel (ag3Graph K).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ dot4 u v ≠ 0))

/-- The orthogonal hyperplane `hyp w = {v ∈ AG(3, K) | dot4 w v = 0}` (note `w ∉ hyp w`). -/
def hyp (w : AG3Pt K) : Finset (AG3Pt K) :=
  Finset.univ.filter (fun v => dot4 w v = 0)

/-- The affine line `{p + t • d | t ∈ K}`. -/
def affLine (p d : AG3Pt K) : Finset (AG3Pt K) :=
  Finset.univ.image (fun t : K => vadd p (vsmul t d))

/-- The affine plane `{a + α • d₁ + β • d₂ | α, β ∈ K}`. -/
def affPlane (a d₁ d₂ : AG3Pt K) : Finset (AG3Pt K) :=
  (Finset.univ.product Finset.univ).image (fun p : K × K => vadd a (vadd (vsmul p.1 d₁) (vsmul p.2 d₂)))

lemma card_AG3Pt : Fintype.card (AG3Pt K) = (Fintype.card K) ^ 3 := by
  simp only [AG3Pt, Fintype.card_prod]; ring

lemma mem_hyp_iff (w v : AG3Pt K) : v ∈ hyp w ↔ dot4 w v = 0 := by
  simp [hyp]

lemma self_notMem_hyp (w : AG3Pt K) : w ∉ hyp w := by
  rw [mem_hyp_iff, dot4_self]; exact one_ne_zero

lemma nuc_mem_hyp (w : AG3Pt K) : nuc w ∈ hyp w := by
  rw [mem_hyp_iff]; exact dot4_nuc_self w

/-- Exact cardinality `|hyp w| = |K|²` for every `w ∈ AG(3, K)`. -/
lemma card_hyp (w : AG3Pt K) : (hyp w).card = (Fintype.card K) ^ 2 := by
  rcases w with ⟨a, b, c⟩
  set d : K := 1 + a + b + c with hd
  -- At least one of `a + d`, `b + d`, `c + d` is nonzero because their sum is `1 + 2(a+b+c) + 1`?
  -- Actually `(a + d) + (b + d) + (c + d) = a + b + c + d = 1 ≠ 0`!
  have hsum_ne : (a + d) + (b + d) + (c + d) ≠ 0 := by
    have h : (a + d) + (b + d) + (c + d) = 1 := by
      simp only [hd]
      exact char2_eq_of_sub (c := 1 + 2 * a + 2 * b + 2 * c) (by ring)
    rw [h]
    exact one_ne_zero
  -- Helper: if `x` has coefficient `c0 ≠ 0`, `hyp w` bijects with `K × K`!
  have hdot_eq : ∀ x y z : K,
      dot4 (a, b, c) (x, y, z) = (a + d) * x + (b + d) * y + (c + d) * z + d := by
    intro x y z; simp only [dot4, coord4, hd]; ring
  by_cases ha : a + d ≠ 0
  · let e : (hyp (a, b, c) : Type _) ≃ (K × K) :=
      { toFun := fun v => (v.1.2.1, v.1.2.2)
        invFun := fun p =>
          ⟨((a + d)⁻¹ * ((b + d) * p.1 + (c + d) * p.2 + d), p.1, p.2), by
            rw [mem_hyp_iff, hdot_eq, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
            exact char2_eq_of_sub (c := (b + d) * p.1 + (c + d) * p.2 + d) (by ring)⟩
        left_inv := fun ⟨⟨x, y, z⟩, hv⟩ => by
          ext
          · dsimp only
            rw [mem_hyp_iff, hdot_eq] at hv
            have h1 : (a + d) * x = (b + d) * y + (c + d) * z + d := by
              rw [← char2_add_eq_zero_iff]
              have : (a + d) * x + ((b + d) * y + (c + d) * z + d) =
                  (a + d) * x + (b + d) * y + (c + d) * z + d := by ring
              rwa [this]
            rw [← h1, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
          · rfl
          · rfl
        right_inv := fun ⟨y, z⟩ => rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod, sq]
  · push Not at ha
    by_cases hb : b + d ≠ 0
    · let e : (hyp (a, b, c) : Type _) ≃ (K × K) :=
        { toFun := fun v => (v.1.1, v.1.2.2)
          invFun := fun p =>
            ⟨(p.1, (b + d)⁻¹ * ((c + d) * p.2 + d), p.2), by
              rw [mem_hyp_iff, hdot_eq, ha, zero_mul, zero_add,
                ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
              exact char2_eq_of_sub (c := (c + d) * p.2 + d) (by ring)⟩
          left_inv := fun ⟨⟨x, y, z⟩, hv⟩ => by
            ext
            · rfl
            · dsimp only
              rw [mem_hyp_iff, hdot_eq, ha, zero_mul, zero_add] at hv
              have h1 : (b + d) * y = (c + d) * z + d := by
                rw [← char2_add_eq_zero_iff]
                have : (b + d) * y + ((c + d) * z + d) = (b + d) * y + (c + d) * z + d := by ring
                rwa [this]
              rw [← h1, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]
            · rfl
          right_inv := fun ⟨x, z⟩ => rfl }
      rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod, sq]
    · push Not at hb
      have hc : c + d ≠ 0 := by rw [ha, hb, zero_add, zero_add] at hsum_ne; exact hsum_ne
      let e : (hyp (a, b, c) : Type _) ≃ (K × K) :=
        { toFun := fun v => (v.1.1, v.1.2.1)
          invFun := fun p =>
            ⟨(p.1, p.2, (c + d)⁻¹ * d), by
              rw [mem_hyp_iff, hdot_eq, ha, hb, zero_mul, zero_mul,
                zero_add, zero_add, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, char2_add_self]⟩
          left_inv := fun ⟨⟨x, y, z⟩, hv⟩ => by
            ext
            · rfl
            · rfl
            · dsimp only
              rw [mem_hyp_iff, hdot_eq, ha, hb, zero_mul, zero_mul,
                zero_add, zero_add] at hv
              have h1 : (c + d) * z = d := (char2_add_eq_zero_iff _ _).mp hv
              calc (c + d)⁻¹ * d = (c + d)⁻¹ * ((c + d) * z) := by rw [h1]
                _ = z := by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
          right_inv := fun ⟨x, y⟩ => rfl }
      rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod, sq]

/-- **Headline Theorem 1:** `ag3Graph K` has `|K|^3` vertices and is `(|K|^3 - |K|^2 - 1)`-regular. -/
theorem ag3Graph_card_and_regular (K : Type*) [Field K] [CharP K 2] [Fintype K] [DecidableEq K] :
    Fintype.card (AG3Pt K) = (Fintype.card K) ^ 3 ∧
      ∀ v : AG3Pt K, (ag3Graph K).degree v = (Fintype.card K) ^ 3 - (Fintype.card K) ^ 2 - 1 := by
  refine ⟨card_AG3Pt, fun v => ?_⟩
  rw [SimpleGraph.degree]
  have hnb : (ag3Graph K).neighborFinset v = Finset.univ \ insert v (hyp v) := by
    ext u
    rw [SimpleGraph.mem_neighborFinset]
    simp only [ag3Graph, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_insert, mem_hyp_iff, true_and, not_or, ne_comm]
  rw [hnb, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_AG3Pt,
    Finset.card_insert_of_notMem (self_notMem_hyp v), card_hyp v]
  omega

/-- The canonical 4-element independent set `{(0,0,0), (1,0,0), (0,1,0), (0,0,1)}` in `ag3Graph K`. -/
def stdBasis4 : Finset (AG3Pt K) := {(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)}

lemma card_stdBasis4 : (stdBasis4 (K := K)).card = 4 := by
  simp only [stdBasis4, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
    Finset.card_singleton, Prod.mk.injEq, not_or, zero_ne_one, one_ne_zero, and_false,
    false_and, and_self, not_false_eq_true]

/-- **Headline Theorem 2:** Universal nonlinear ceiling `|C| ≤ |S|^{|K|^3 - 4}` and exact
linear attainment `( |K|^d )^{|K|^3 - 4}` on `ag3Graph K` for every `d : ℕ`. -/
theorem ag3Graph_card_le_and_attainment
    (K : Type*) [Field K] [CharP K 2] [Fintype K] [DecidableEq K] :
    (∀ (S : Type*) [Fintype S] [DecidableEq S] (C : Finset (AG3Pt K → S)),
        IsRecoverableCode (ag3Graph K) C →
        C.card ≤ (Fintype.card S) ^ ((Fintype.card K) ^ 3 - 4)) ∧
    (∀ d : ℕ, ∃ C : Finset (AG3Pt K → (Fin d → K)),
        IsRecoverableCode (ag3Graph K) C ∧
        C.card = (Fintype.card (Fin d → K)) ^ ((Fintype.card K) ^ 3 - 4)) := by
  constructor
  · -- Universal ceiling: recover the 4 basis vertices one by one from `univ \ stdBasis4`!
    intro S _ _ C hC
    let B : Finset (AG3Pt K) := stdBasis4
    let U : Finset (AG3Pt K) := Finset.univ \ B
    have hinj : Set.InjOn (fun c : AG3Pt K → S => fun u : U => c u.1) (C : Set (AG3Pt K → S)) := by
      intro c₁ hc₁ c₂ hc₂ hEq
      have hagU : ∀ u ∈ U, c₁ u = c₂ u := fun u hu => congrFun hEq ⟨u, hu⟩
      have hnb_sub : ∀ b ∈ B, ∀ u : AG3Pt K, (ag3Graph K).Adj b u → u ∈ U := by
        intro b hb u hadj
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huB => ?_⟩
        simp only [B, stdBasis4, Finset.mem_insert, Finset.mem_singleton] at hb huB
        rcases hb with rfl | rfl | rfl | rfl <;> rcases huB with rfl | rfl | rfl | rfl
        all_goals
          first
          | exact hadj.1 rfl
          | (apply hadj.2; simp only [dot4, coord4]; ring_nf; simp [char2_two_eq_zero, char2_four_eq_zero])
      have hagB : ∀ b ∈ B, c₁ b = c₂ b := fun b hb =>
        hC b c₁ hc₁ c₂ hc₂ (fun u hadj => hagU u (hnb_sub b hb u hadj.symm))
      funext v
      by_cases hv : v ∈ B
      · exact hagB v hv
      · exact hagU v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
    calc C.card
        = (C.image (fun c : AG3Pt K → S => fun u : U => c u.1)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (U → S) := Finset.card_le_univ _
      _ = (Fintype.card S) ^ U.card := by rw [Fintype.card_fun, Fintype.card_coe]
      _ = (Fintype.card S) ^ ((Fintype.card K) ^ 3 - 4) := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              card_AG3Pt, card_stdBasis4]
  · -- Exact attainment: 4 parity-check equations `∑ v, emb(v) · c(v) = 0` over `Fin d → K`!
    intro d
    let B : Finset (AG3Pt K) := stdBasis4
    let U : Finset (AG3Pt K) := Finset.univ \ B
    -- Explicit encoder from free coordinates `f : U → (Fin d → K)` to a full codeword:
    let enc : (U → (Fin d → K)) → (AG3Pt K → (Fin d → K)) := fun f v i =>
      if hv : v ∈ U then f ⟨v, hv⟩ i
      else if v = (1, 0, 0) then ∑ u : U, u.1.1 * f u i
      else if v = (0, 1, 0) then ∑ u : U, u.1.2.1 * f u i
      else if v = (0, 0, 1) then ∑ u : U, u.1.2.2 * f u i
      else ∑ u : U, coord4 u.1 * f u i
    have henc_inj : Function.Injective enc := by
      intro f₁ f₂ hEq
      funext ⟨u, hu⟩ i
      have := congrFun (congrFun hEq u) i
      simpa only [enc, hu, ↓reduceDIte] using this
    let C : Finset (AG3Pt K → (Fin d → K)) := Finset.univ.image enc
    have hcardC : C.card = (Fintype.card (Fin d → K)) ^ ((Fintype.card K) ^ 3 - 4) := by
      rw [Finset.card_image_of_injective _ henc_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        card_AG3Pt, card_stdBasis4]
    -- Every `c = enc f` satisfies the 4 parity-check equations `∑ v, v_k * c v i = 0`:
    have hnotU : ∀ b ∈ B, b ∉ U := fun b hb hu => (Finset.mem_sdiff.mp hu).2 hb
    have h000_notU : (0, 0, 0) ∉ U := hnotU _ (by simp [B, stdBasis4])
    have h100_notU : (1, 0, 0) ∉ U := hnotU _ (by simp [B, stdBasis4])
    have h010_notU : (0, 1, 0) ∉ U := hnotU _ (by simp [B, stdBasis4])
    have h001_notU : (0, 0, 1) ∉ U := hnotU _ (by simp [B, stdBasis4])
    have hsum_split : ∀ (g : AG3Pt K → K),
        ∑ v : AG3Pt K, g v = g (0, 0, 0) + g (1, 0, 0) + g (0, 1, 0) + g (0, 0, 1) +
          ∑ u : U, g u.1 := by
      intro g
      have hunion : (Finset.univ : Finset (AG3Pt K)) = B ∪ U := by
        ext v; simp only [Finset.mem_union, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact ⟨fun _ => em (v ∈ B), fun _ => trivial⟩
      have hdisj : Disjoint B U := disjoint_sdiff_self_right
      have hB : ∑ v ∈ B, g v = g (0, 0, 0) + g (1, 0, 0) + g (0, 1, 0) + g (0, 0, 1) := by
        simp only [B, stdBasis4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq, zero_ne_one, one_ne_zero, and_false, false_and, or_self,
          not_false_eq_true, Finset.sum_singleton]
        ring
      have hU : ∑ u ∈ U, g u = ∑ u : U, g u.1 := (Finset.sum_coe_sort U g).symm
      rw [hunion, Finset.sum_union hdisj, hB, hU]
    have hparity : ∀ (f : U → (Fin d → K)) (w : AG3Pt K) (i : Fin d),
        ∑ v : AG3Pt K, dot4 w v * enc f v i = 0 := by
      intro f w i
      have hp1 : ∑ v : AG3Pt K, v.1 * enc f v i = 0 := by
        rw [hsum_split]
        have hval1 : enc f (1, 0, 0) i = ∑ u : U, u.1.1 * f u i := by
          simp [enc, h100_notU]
        have hU : ∑ u : U, u.1.1 * enc f u.1 i = ∑ u : U, u.1.1 * f u i :=
          Finset.sum_congr rfl fun u _ => by simp [enc, u.2]
        simp only [zero_mul, one_mul, zero_add, add_zero, hval1, hU, char2_add_self]
      have hp2 : ∑ v : AG3Pt K, v.2.1 * enc f v i = 0 := by
        rw [hsum_split]
        have hval2 : enc f (0, 1, 0) i = ∑ u : U, u.1.2.1 * f u i := by
          simp [enc, h010_notU]
        have hU : ∑ u : U, u.1.2.1 * enc f u.1 i = ∑ u : U, u.1.2.1 * f u i :=
          Finset.sum_congr rfl fun u _ => by simp [enc, u.2]
        simp only [zero_mul, one_mul, zero_add, add_zero, hval2, hU, char2_add_self]
      have hp3 : ∑ v : AG3Pt K, v.2.2 * enc f v i = 0 := by
        rw [hsum_split]
        have hval3 : enc f (0, 0, 1) i = ∑ u : U, u.1.2.2 * f u i := by
          simp [enc, h001_notU]
        have hU : ∑ u : U, u.1.2.2 * enc f u.1 i = ∑ u : U, u.1.2.2 * f u i :=
          Finset.sum_congr rfl fun u _ => by simp [enc, u.2]
        simp only [zero_mul, one_mul, zero_add, add_zero, hval3, hU, char2_add_self]
      have hp4 : ∑ v : AG3Pt K, coord4 v * enc f v i = 0 := by
        rw [hsum_split]
        have hval0 : enc f (0, 0, 0) i = ∑ u : U, coord4 u.1 * f u i := by
          simp [enc, h000_notU]
        have hU : ∑ u : U, coord4 u.1 * enc f u.1 i = ∑ u : U, coord4 u.1 * f u i :=
          Finset.sum_congr rfl fun u _ => by simp [enc, u.2]
        have hc0 : coord4 ((0, 0, 0) : AG3Pt K) = 1 := by simp [coord4]
        have hc1 : coord4 ((1, 0, 0) : AG3Pt K) = 0 := by simp [coord4, char2_add_self]
        have hc2 : coord4 ((0, 1, 0) : AG3Pt K) = 0 := by simp [coord4, char2_add_self]
        have hc3 : coord4 ((0, 0, 1) : AG3Pt K) = 0 := by simp [coord4, char2_add_self]
        rw [hc0, hc1, hc2, hc3, one_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero,
          add_zero, hval0, hU, char2_add_self]
      have hlin : ∑ v : AG3Pt K, dot4 w v * enc f v i =
          w.1 * (∑ v : AG3Pt K, v.1 * enc f v i) +
          w.2.1 * (∑ v : AG3Pt K, v.2.1 * enc f v i) +
          w.2.2 * (∑ v : AG3Pt K, v.2.2 * enc f v i) +
          coord4 w * (∑ v : AG3Pt K, coord4 v * enc f v i) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [dot4]; ring
      rw [hlin, hp1, hp2, hp3, hp4]; simp
    refine ⟨C, ?_, hcardC⟩
    intro w c₁ hc₁ c₂ hc₂ hnb
    rcases Finset.mem_image.mp hc₁ with ⟨f₁, _, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨f₂, _, rfl⟩
    funext i
    have h1 := hparity f₁ w i
    have h2 := hparity f₂ w i
    have hdiff : ∑ v : AG3Pt K, dot4 w v * (enc f₁ v i + enc f₂ v i) = 0 := by
      have : ∑ v : AG3Pt K, dot4 w v * (enc f₁ v i + enc f₂ v i) =
          (∑ v : AG3Pt K, dot4 w v * enc f₁ v i) + (∑ v : AG3Pt K, dot4 w v * enc f₂ v i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => mul_add _ _ _
      rw [this, h1, h2, add_zero]
    have hsingle : ∑ v : AG3Pt K, dot4 w v * (enc f₁ v i + enc f₂ v i) =
        dot4 w w * (enc f₁ w i + enc f₂ w i) := by
      refine Finset.sum_eq_single w (fun v _ hvw => ?_) (fun h => absurd (Finset.mem_univ w) h)
      by_cases hdot : dot4 w v = 0
      · rw [hdot, zero_mul]
      · have hEq := congrFun (hnb v ⟨hvw, by rwa [dot4_comm]⟩) i
        rw [hEq, char2_add_self, mul_zero]
    rw [hsingle, dot4_self, one_mul, char2_add_eq_zero_iff] at hdiff
    exact hdiff

end AG3Geometry

/-! ## Section 2: Zero-LP Dual Matroid Emergence on `AG(3, K)` for `8 ≤ Fintype.card K` -/

section DualMatroidEmergence

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

/-- Normalized dual polymatroid axioms induced by an optimal nonlinear code on `ag3Graph K`. -/
structure IsAG3DualPoly (K : Type*) [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (h : Finset (AG3Pt K) → ℝ) : Prop where
  poly : IsPolymatroid h
  univ_eq : h Finset.univ = 4
  marg : ∀ (v : AG3Pt K) (A : Finset (AG3Pt K)),
    v ∉ A → (∀ u ∈ A, ¬ (ag3Graph K).Adj v u) → h (insert v A) - h A = 1

lemma IsAG3DualPoly.le_four {h : Finset (AG3Pt K) → ℝ} (hh : IsAG3DualPoly K h)
    (A : Finset (AG3Pt K)) : h A ≤ 4 :=
  hh.univ_eq ▸ hh.poly.mono (Finset.subset_univ A)

lemma IsAG3DualPoly.singleton_eq_one {h : Finset (AG3Pt K) → ℝ} (hh : IsAG3DualPoly K h)
    (v : AG3Pt K) : h {v} = 1 := by
  have hm := hh.marg v ∅ (Finset.notMem_empty v) (fun _ hu => absurd hu (Finset.notMem_empty _))
  rw [hh.poly.empty_eq, sub_zero] at hm
  exact hm

lemma IsAG3DualPoly.insert_le_add_one {h : Finset (AG3Pt K) → ℝ} (hh : IsAG3DualPoly K h)
    (v : AG3Pt K) (A : Finset (AG3Pt K)) : h (insert v A) ≤ h A + 1 := by
  have hs := hh.poly.submod A {v}
  have hu : A ∪ {v} = insert v A := by ext x; simp [or_comm]
  have hnn := hh.poly.nonneg (A ∩ {v})
  have hv1 := hh.singleton_eq_one v
  rw [hu] at hs
  linarith

lemma IsAG3DualPoly.le_card {h : Finset (AG3Pt K) → ℝ} (hh : IsAG3DualPoly K h)
    (A : Finset (AG3Pt K)) : h A ≤ (A.card : ℝ) := by
  induction A using Finset.induction with
  | empty => simp [hh.poly.empty_eq]
  | @insert v S hv ih =>
    rw [Finset.card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
    linarith [hh.insert_le_add_one v S]

lemma IsAG3DualPoly.marg_of_subset_hyp {h : Finset (AG3Pt K) → ℝ} (hh : IsAG3DualPoly K h)
    {v : AG3Pt K} {A : Finset (AG3Pt K)} (hsub : A ⊆ hyp v) :
    h (insert v A) = h A + 1 := by
  have hvA : v ∉ A := fun hm => self_notMem_hyp v (hsub hm)
  have hno : ∀ u ∈ A, ¬ (ag3Graph K).Adj v u := fun u hu hadj =>
    hadj.2 ((mem_hyp_iff v u).mp (hsub hu))
  linarith [hh.marg v A hvA hno]

/-- Explicit Klein-4 orthogonal 4-basis containing any given `w ∈ AG(3, K)`:
`{(a,b,c,d), (b,a,d,c), (c,d,a,b), (d,c,b,a)}` where `d = 1 + a + b + c`. -/
lemma klein4_orth_basis (w : AG3Pt K) :
    ∃ x y z : AG3Pt K,
      dot4 w x = 0 ∧ dot4 w y = 0 ∧ dot4 w z = 0 ∧
      dot4 x y = 0 ∧ dot4 x z = 0 ∧ dot4 y z = 0 := by
  rcases w with ⟨a, b, c⟩
  set d : K := 1 + a + b + c with hd
  refine ⟨(b, a, d), (c, d, a), (d, c, b), ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [dot4, coord4, hd]
    have hsum : (1 + b + a + (1 + a + b + c)) = c := by
      have : 1 + b + a + (1 + a + b + c) = c + (2 : K) * (1 + a + b) := by ring
      rw [this, char2_two_eq_zero, zero_mul, add_zero]
    have hsum2 : (1 + c + (1 + a + b + c) + a) = b := by
      have : 1 + c + (1 + a + b + c) + a = b + (2 : K) * (1 + a + c) := by ring
      rw [this, char2_two_eq_zero, zero_mul, add_zero]
    have hsum3 : (1 + (1 + a + b + c) + c + b) = a := by
      have : 1 + (1 + a + b + c) + c + b = a + (2 : K) * (1 + b + c) := by ring
      rw [this, char2_two_eq_zero, zero_mul, add_zero]
    try rw [hsum]
    try rw [hsum2]
    try rw [hsum3]
    first
    | (have h0 : a * b + b * a + c * (1 + a + b + c) + (1 + a + b + c) * c =
          (2 : K) * (a * b + c * (1 + a + b + c)) := by ring
       rw [h0, char2_two_eq_zero, zero_mul])
    | (have h0 : a * c + b * (1 + a + b + c) + c * a + (1 + a + b + c) * b =
          (2 : K) * (a * c + b * (1 + a + b + c)) := by ring
       rw [h0, char2_two_eq_zero, zero_mul])
    | (have h0 : a * (1 + a + b + c) + b * c + c * b + (1 + a + b + c) * a =
          (2 : K) * (a * (1 + a + b + c) + b * c) := by ring
       rw [h0, char2_two_eq_zero, zero_mul])
    | (have h0 : b * c + a * (1 + a + b + c) + (1 + a + b + c) * a + c * b =
          (2 : K) * (b * c + a * (1 + a + b + c)) := by ring
       rw [h0, char2_two_eq_zero, zero_mul])
    | (have h0 : b * (1 + a + b + c) + a * c + (1 + a + b + c) * b + c * a =
          (2 : K) * (b * (1 + a + b + c) + a * c) := by ring
       rw [h0, char2_two_eq_zero, zero_mul])
    | (have h0 : c * (1 + a + b + c) + (1 + a + b + c) * c + a * b + b * a =
          (2 : K) * (c * (1 + a + b + c) + a * b) := by ring
       rw [h0, char2_two_eq_zero, zero_mul])

/-- Every orthogonal triple `{x, y, z}` has `h {x, y, z} = 3`, and every orthogonal quadruple
`{w, x, y, z}` has `h {w, x, y, z} = 4`. -/
lemma IsAG3DualPoly.orth_pair_eq_two {h : Finset (AG3Pt K) → ℝ} (hh : IsAG3DualPoly K h)
    {u v : AG3Pt K} (huv : dot4 u v = 0) : h {u, v} = 2 := by
  have h1 := hh.marg_of_subset_hyp (v := u) (A := {v}) (by
    intro x hx; rw [Finset.mem_singleton.mp hx, mem_hyp_iff]; exact huv)
  rw [hh.singleton_eq_one v] at h1
  linarith

lemma IsAG3DualPoly.orth_triple_eq_three {h : Finset (AG3Pt K) → ℝ} (hh : IsAG3DualPoly K h)
    {x y z : AG3Pt K} (hxy : dot4 x y = 0) (hxz : dot4 x z = 0) (hyz : dot4 y z = 0) :
    h {x, y, z} = 3 := by
  have h1 := hh.marg_of_subset_hyp (v := x) (A := {y, z}) (by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> rw [mem_hyp_iff] <;> assumption)
  rw [hh.orth_pair_eq_two hyz] at h1
  linarith

lemma IsAG3DualPoly.orth_quad_eq_four {h : Finset (AG3Pt K) → ℝ} (hh : IsAG3DualPoly K h)
    {w x y z : AG3Pt K}
    (hwx : dot4 w x = 0) (hwy : dot4 w y = 0) (hwz : dot4 w z = 0)
    (hxy : dot4 x y = 0) (hxz : dot4 x z = 0) (hyz : dot4 y z = 0) :
    h {w, x, y, z} = 4 := by
  have h1 := hh.marg_of_subset_hyp (v := w) (A := {x, y, z}) (by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> rw [mem_hyp_iff] <;> assumption)
  rw [hh.orth_triple_eq_three hxy hxz hyz] at h1
  linarith

/-- Every orthogonal hyperplane `hyp w` has `h (hyp w) = 3` and `h (insert w (hyp w)) = 4`. -/
lemma IsAG3DualPoly.hyp_eq_three {h : Finset (AG3Pt K) → ℝ} (hh : IsAG3DualPoly K h)
    (w : AG3Pt K) : h (hyp w) = 3 := by
  rcases klein4_orth_basis w with ⟨x, y, z, hwx, hwy, hwz, hxy, hxz, hyz⟩
  have hge : 3 ≤ h (hyp w) := by
    have hsub : ({x, y, z} : Finset (AG3Pt K)) ⊆ hyp w := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> rw [mem_hyp_iff] <;> assumption
    rw [← hh.orth_triple_eq_three hxy hxz hyz]
    exact hh.poly.mono hsub
  have hstep := hh.marg_of_subset_hyp (v := w) (A := hyp w) (Finset.Subset.refl _)
  have hle4 := hh.le_four (insert w (hyp w))
  linarith

/-- 3→4 completion: `nuc (vadd w (vadd x y))` completes any pairwise orthogonal triple `{w, x, y}`
to a pairwise orthogonal 4-basis! -/
def orth3Compl (w x y : AG3Pt K) : AG3Pt K := nuc (vadd w (vadd x y))

lemma dot4_orth3Compl_first {w x y : AG3Pt K} (hwx : dot4 w x = 0) (hwy : dot4 w y = 0) :
    dot4 w (orth3Compl w x y) = 0 := by
  rw [orth3Compl, dot4_nuc_right, dot4_comm, dot4_sum3, dot4_self,
    dot4_comm x w, hwx, dot4_comm y w, hwy, add_zero, add_zero, char2_add_self]

lemma dot4_orth3Compl_second {w x y : AG3Pt K} (hwx : dot4 w x = 0) (hxy : dot4 x y = 0) :
    dot4 x (orth3Compl w x y) = 0 := by
  rw [orth3Compl, dot4_nuc_right, dot4_comm, dot4_sum3, hwx, dot4_self,
    dot4_comm y x, hxy, zero_add, add_zero, char2_add_self]

lemma dot4_orth3Compl_third {w x y : AG3Pt K} (hwy : dot4 w y = 0) (hxy : dot4 x y = 0) :
    dot4 y (orth3Compl w x y) = 0 := by
  rw [orth3Compl, dot4_nuc_right, dot4_comm, dot4_sum3, hwy, hxy, dot4_self,
    zero_add, zero_add, char2_add_self]

/-- Every orthogonal quadruple `{w, x, y, z}` is an orthonormal basis of `K⁴` (`dot4 u v = δ_{u,v}`),
so every `v ∈ AG(3, K)` expands uniquely as `v = a·w + b·x + c·y + d·z` with `a+b+c+d = 1`
and `a = v·w, b = v·x, c = v·y, d = v·z`. -/
lemma orth4_expand {w x y z : AG3Pt K}
    (hwx : dot4 w x = 0) (hwy : dot4 w y = 0) (hwz : dot4 w z = 0)
    (hxy : dot4 x y = 0) (hxz : dot4 x z = 0) (hyz : dot4 y z = 0)
    (v : AG3Pt K) :
    v = vadd (vsmul (dot4 v w) w)
        (vadd (vsmul (dot4 v x) x)
        (vadd (vsmul (dot4 v y) y) (vsmul (dot4 v z) z))) ∧
      dot4 v w + dot4 v x + dot4 v y + dot4 v z = 1 := by
  -- First show `emb` coordinates of `w + x + y + z = (1, 1, 1, 1)` (i.e. `z = orth3Compl w x y`)!
  -- Actually even simpler: let `a := dot4 v w`, `b := dot4 v x`, `c := dot4 v y`, `d := dot4 v z`,
  -- and let `e := (e1, e2, e3, e4)` be the 4D difference `emb v + a·emb w + b·emb x + c·emb y + d·emb z`.
  -- Then `e` is orthogonal to all 4 vectors `emb w, emb x, emb y, emb z`!
  -- Write the 4×4 matrix `M` whose rows are `emb w, emb x, emb y, emb z`.
  -- Then `M * Mᵀ = I₄`, hence `Mᵀ * M = I₄`! (Wait: in `K⁴`, `M * Mᵀ = I₄` implies `M` is invertible,
  -- hence `Mᵀ = M⁻¹`, hence `Mᵀ * M = I₄`, so `M * e = 0 ⇒ e = 0`, AND summing the 4 rows of `M`
  -- gives `M * (1,1,1,1)ᵀ = (1,1,1,1)ᵀ`, so `a + b + c + d = v · (1,1,1,1) = 1`!!)
  let M : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j =>
    let pt : AG3Pt K := match i with | 0 => w | 1 => x | 2 => y | 3 => z
    match j with | 0 => pt.1 | 1 => pt.2.1 | 2 => pt.2.2 | 3 => coord4 pt
  have hMMt : M * M.transpose = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp only [M, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    all_goals
      change dot4 _ _ = _
      first
      | exact dot4_self _
      | exact hwx | exact hwy | exact hwz | exact hxy | exact hxz | exact hyz
      | (rw [dot4_comm]; assumption)
  have hMtM : M.transpose * M = 1 := mul_eq_one_comm.mp hMMt
  let ev : Fin 4 → K := fun j => match j with | 0 => v.1 | 1 => v.2.1 | 2 => v.2.2 | 3 => coord4 v
  let dv : Fin 4 → K := fun i => match i with | 0 => dot4 v w | 1 => dot4 v x | 2 => dot4 v y | 3 => dot4 v z
  have hMv : M.mulVec ev = dv := by
    ext i; fin_cases i <;>
      (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, M, Matrix.of_apply, ev, dv,
        Fin.isValue, dot4]; ring)
  have hrec : M.transpose.mulVec (M.mulVec ev) = ev := by
    rw [Matrix.mulVec_mulVec, hMtM, Matrix.one_mulVec]
  rw [hMv] at hrec
  have hc0 := congrFun hrec 0
  have hc1 := congrFun hrec 1
  have hc2 := congrFun hrec 2
  have hc3 := congrFun hrec 3
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.transpose_apply, M,
    Matrix.of_apply, ev, dv, Fin.isValue] at hc0 hc1 hc2 hc3
  have hv_eq : v = vadd (vsmul (dot4 v w) w)
      (vadd (vsmul (dot4 v x) x)
      (vadd (vsmul (dot4 v y) y) (vsmul (dot4 v z) z))) := by
    ext <;> dsimp only [vadd, vsmul]
    · rw [← hc0]; ring
    · rw [← hc1]; ring
    · rw [← hc2]; ring
  refine ⟨hv_eq, ?_⟩
  -- Sum the 4 coordinates of `ev`: `v1 + v2 + v3 + coord4 v = 1`!
  have hsum_ev : ev 0 + ev 1 + ev 2 + ev 3 = 1 := by
    simp only [ev, coord4]
    have h : v.1 + v.2.1 + v.2.2 + (1 + v.1 + v.2.1 + v.2.2) =
        1 + (2 : K) * (v.1 + v.2.1 + v.2.2) := by ring
    rw [h, char2_two_eq_zero, zero_mul, add_zero]
  have hsum_pt : ∀ u : AG3Pt K, u.1 + u.2.1 + u.2.2 + coord4 u = 1 := fun u => by
    simp only [coord4]
    have h : u.1 + u.2.1 + u.2.2 + (1 + u.1 + u.2.1 + u.2.2) =
        1 + (2 : K) * (u.1 + u.2.1 + u.2.2) := by ring
    rw [h, char2_two_eq_zero, zero_mul, add_zero]
  calc dot4 v w + dot4 v x + dot4 v y + dot4 v z
      = dot4 v w * (w.1 + w.2.1 + w.2.2 + coord4 w) +
        dot4 v x * (x.1 + x.2.1 + x.2.2 + coord4 x) +
        dot4 v y * (y.1 + y.2.1 + y.2.2 + coord4 y) +
        dot4 v z * (z.1 + z.2.1 + z.2.2 + coord4 z) := by
          rw [hsum_pt w, hsum_pt x, hsum_pt y, hsum_pt z]; ring
    _ = (w.1 * dot4 v w + x.1 * dot4 v x + y.1 * dot4 v y + z.1 * dot4 v z) +
        (w.2.1 * dot4 v w + x.2.1 * dot4 v x + y.2.1 * dot4 v y + z.2.1 * dot4 v z) +
        (w.2.2 * dot4 v w + x.2.2 * dot4 v x + y.2.2 * dot4 v y + z.2.2 * dot4 v z) +
        (coord4 w * dot4 v w + coord4 x * dot4 v x + coord4 y * dot4 v y + coord4 z * dot4 v z) := by
          ring
    _ = ev 0 + ev 1 + ev 2 + ev 3 := by rw [hc0, hc1, hc2, hc3]
    _ = 1 := hsum_ev

/-- **2→4 Orthogonal Completion:** For ANY orthogonal pair `u ⊥ v` with `v ≠ nuc u`, there exist
`x, y ∈ AG(3, K)` completing `{u, v, x, y}` to an orthogonal 4-basis! -/
lemma orth2_complete {u v : AG3Pt K} (huv : dot4 u v = 0) (hne : v ≠ nuc u) :
    ∃ x y : AG3Pt K,
      dot4 u x = 0 ∧ dot4 u y = 0 ∧ dot4 v x = 0 ∧ dot4 v y = 0 ∧ dot4 x y = 0 := by
  -- Expand `v` in a Klein-4 orth 4-basis `{u, a, b, c}` containing `u`!
  rcases klein4_orth_basis u with ⟨a, b, c, hua, hub, huc, hab, hac, hbc⟩
  obtain ⟨hv_exp, hv_sum⟩ := orth4_expand hua hub huc hab hac hbc v
  set α := dot4 v a
  set β := dot4 v b
  set γ := dot4 v c
  have hvu : dot4 v u = 0 := by rw [dot4_comm, huv]
  rw [hvu, zero_add] at hv_sum
  -- Not all three of `(α, β, γ)` equal `1` (otherwise `v = a + b + c = orth3Compl u a b?` Wait:
  -- `u + a + b + c = (1,1,1,1)` ⇒ `a + b + c = nuc u`, contradicting `v ≠ nuc u`!)
  have hnot111 : ¬ (α = 1 ∧ β = 1 ∧ γ = 1) := by
    rintro ⟨hα, hβ, hγ⟩
    apply hne
    -- Compute `dot4 (nuc u) w` for `w ∈ {u, a, b, c}`: `0, 1, 1, 1`!
    obtain ⟨hn_exp, _⟩ := orth4_expand hua hub huc hab hac hbc (nuc u)
    have hnu : dot4 (nuc u) u = 0 := by rw [dot4_comm]; exact dot4_nuc_self u
    have hna : dot4 (nuc u) a = 1 := by rw [dot4_nuc_left, hua, zero_add]
    have hnb : dot4 (nuc u) b = 1 := by rw [dot4_nuc_left, hub, zero_add]
    have hnc : dot4 (nuc u) c = 1 := by rw [dot4_nuc_left, huc, zero_add]
    rw [hv_exp, hn_exp, hvu, hnu, hna, hnb, hnc]
    change vadd (vsmul 0 u) (vadd (vsmul α a) (vadd (vsmul β b) (vsmul γ c))) =
      vadd (vsmul 0 u) (vadd (vsmul 1 a) (vadd (vsmul 1 b) (vsmul 1 c)))
    rw [hα, hβ, hγ]
  -- Pick two coordinates of `(α, β, γ)` that are NOT equal (Wait: since `α + β + γ = 1`, if
  -- `α = β = γ`, then `α = 3α = α + β + γ = 1`, contradicting `hnot111`!
  -- Even simpler: if `α + β ≠ 0`, set `x := (α + β)⁻¹ * (β·a + α·b)` — CHECK!
  -- `sum = (α + β)⁻¹ * (β + α) = 1`, `x · u = 0`, `x · v = (α + β)⁻¹ * (β α + α β) = 0`!!
  -- OH!! WHAT A 3-LINE EXPLICIT FORMULA!!)
  have hex_pair : (α + β ≠ 0) ∨ (α + γ ≠ 0) ∨ (β + γ ≠ 0) := by
    by_contra hall
    push_neg at hall
    rcases hall with ⟨hab0, hac0, _⟩
    have h1 : α = β := (char2_add_eq_zero_iff α β).mp hab0
    have h2 : α = γ := (char2_add_eq_zero_iff α γ).mp hac0
    rw [← h1, ← h2] at hv_sum
    have hα1 : α = 1 := by
      have : α + α + α = α := by rw [char2_add_self, zero_add]
      rwa [this] at hv_sum
    exact hnot111 ⟨hα1, h1.symm.trans hα1, h2.symm.trans hα1⟩
  have hmk : ∀ (p q : AG3Pt K), dot4 u p = 0 → dot4 u q = 0 → dot4 p q = 0 →
      dot4 v p + dot4 v q ≠ 0 →
      ∃ x y : AG3Pt K,
        dot4 u x = 0 ∧ dot4 u y = 0 ∧ dot4 v x = 0 ∧ dot4 v y = 0 ∧ dot4 x y = 0 := by
    intro p q hup huq hpq hsum
    let c0 : K := (dot4 v q) * (dot4 v p + dot4 v q)⁻¹
    have h1c0 : 1 + c0 = (dot4 v p) * (dot4 v p + dot4 v q)⁻¹ := by
      dsimp only [c0]
      have h1 : (dot4 v p + dot4 v q) * (dot4 v p + dot4 v q)⁻¹ = 1 := mul_inv_cancel₀ hsum
      calc 1 + dot4 v q * (dot4 v p + dot4 v q)⁻¹
          = (dot4 v p + dot4 v q) * (dot4 v p + dot4 v q)⁻¹ +
              dot4 v q * (dot4 v p + dot4 v q)⁻¹ := by rw [h1]
        _ = (dot4 v p + (dot4 v q + dot4 v q)) * (dot4 v p + dot4 v q)⁻¹ := by ring
        _ = dot4 v p * (dot4 v p + dot4 v q)⁻¹ := by rw [char2_add_self, add_zero]
    let x := vadd (vsmul c0 p) (vsmul (1 + c0) q)
    have hux : dot4 u x = 0 := by
      rw [dot4_affComb_right, hup, huq, mul_zero, mul_zero, add_zero]
    have hvx : dot4 v x = 0 := by
      rw [dot4_affComb_right, h1c0]
      dsimp only [c0]
      have : dot4 v q * (dot4 v p + dot4 v q)⁻¹ * dot4 v p +
          dot4 v p * (dot4 v p + dot4 v q)⁻¹ * dot4 v q =
          (2 : K) * (dot4 v p * dot4 v q * (dot4 v p + dot4 v q)⁻¹) := by ring
      rw [this, char2_two_eq_zero, zero_mul]
    let y := orth3Compl u v x
    refine ⟨x, y, hux, dot4_orth3Compl_first huv hux, hvx, dot4_orth3Compl_second huv hvx,
      dot4_orth3Compl_third hux hvx⟩
  rcases hex_pair with h | h | h
  · exact hmk a b hua hub hab h
  · exact hmk a c hua huc hac h
  · exact hmk b c hub huc hbc h

/-- Whenever `u ⊥ v` and `v ≠ nuc u`, `h (hyp u ∪ hyp v) = 4` and `h (hyp u ∩ hyp v) ≤ 2`! -/
lemma IsAG3DualPoly.orth_hyp_inter_le_two {h : Finset (AG3Pt K) → ℝ} (hh : IsAG3DualPoly K h)
    {u v : AG3Pt K} (huv : dot4 u v = 0) (hne : v ≠ nuc u) :
    h (hyp u ∩ hyp v) ≤ 2 := by
  rcases orth2_complete huv hne with ⟨x, y, hux, huy, hvx, hvy, hxy⟩
  have hsub : ({u, v, x, y} : Finset (AG3Pt K)) ⊆ hyp u ∪ hyp v := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h | h | h <;> rw [h]
    · exact Finset.mem_union_right _ ((mem_hyp_iff v u).mpr (by rw [dot4_comm, huv]))
    · exact Finset.mem_union_left _ ((mem_hyp_iff u v).mpr huv)
    · exact Finset.mem_union_left _ ((mem_hyp_iff u x).mpr hux)
    · exact Finset.mem_union_left _ ((mem_hyp_iff u y).mpr huy)
  have hu4 : 4 ≤ h (hyp u ∪ hyp v) := by
    rw [← hh.orth_quad_eq_four huv hux huy hvx hvy hxy]
    exact hh.poly.mono hsub
  have hs := hh.poly.submod (hyp u) (hyp v)
  rw [hh.hyp_eq_three u, hh.hyp_eq_three v] at hs
  linarith

/-- Zero-cost closure along an orthogonal intersection `hyp u ∩ hyp v` (`u ⊥ v, v ≠ nuc u`):
if `a, b ∈ hyp u ∩ hyp v` satisfy `h {a, b} = 2` (for instance `dot4 a b = 0`), then every
`r ∈ hyp u ∩ hyp v` can be adjoined to any `S ⊇ {a, b}` at zero cost! -/
lemma IsAG3DualPoly.zero_cost_in_orth_inter {h : Finset (AG3Pt K) → ℝ} (hh : IsAG3DualPoly K h)
    {u v a b r : AG3Pt K} {S : Finset (AG3Pt K)}
    (huv : dot4 u v = 0) (hne : v ≠ nuc u)
    (haL : a ∈ hyp u ∩ hyp v) (hbL : b ∈ hyp u ∩ hyp v) (hrL : r ∈ hyp u ∩ hyp v)
    (haS : a ∈ S) (hbS : b ∈ S) (hpair : h {a, b} = 2) :
    h (insert r S) ≤ h S := by
  let L := hyp u ∩ hyp v
  have hL2 : h L ≤ 2 := hh.orth_hyp_inter_le_two huv hne
  have hs := hh.poly.submod S L
  have hab_sub : ({a, b} : Finset (AG3Pt K)) ⊆ S ∩ L := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨haS, haL⟩
    · exact Finset.mem_inter.mpr ⟨hbS, hbL⟩
  have hge2 : 2 ≤ h (S ∩ L) := by rw [← hpair]; exact hh.poly.mono hab_sub
  have hr_sub : insert r S ⊆ S ∪ L := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact Finset.mem_union_right _ hrL
    · exact Finset.mem_union_left _ hxS
  linarith [hh.poly.mono hr_sub]

/-- Frobenius square root on any finite field `K` of characteristic `2`: `(frobSqrt x)^2 = x`. -/
noncomputable def frobSqrt (K : Type*) [Field K] [CharP K 2] [Fintype K] : K ≃ K :=
  haveI : ExpChar K 2 := ExpChar.prime Nat.prime_two
  Equiv.ofBijective (frobenius K 2)
    ((Finite.injective_iff_bijective).mp (frobenius_inj K 2))
  |>.symm

lemma frobSqrt_sq (x : K) : frobSqrt K x * frobSqrt K x = x := by
  haveI : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have h := (Equiv.ofBijective (frobenius K 2)
    ((Finite.injective_iff_bijective).mp (frobenius_inj K 2))).apply_symm_apply x
  simpa only [frobSqrt, Equiv.ofBijective_apply, frobenius_def, sq] using h

lemma sq_frobSqrt (x : K) : frobSqrt K (x * x) = x := by
  have h := frobSqrt_sq (K := K) (x * x)
  have h2 : (frobSqrt K (x * x) + x) * (frobSqrt K (x * x) + x) = 0 := by
    rw [char2_add_sq, h, char2_add_self]
  exact (char2_add_eq_zero_iff _ _).mp (mul_self_eq_zero.mp h2)

lemma frobSqrt_zero : frobSqrt K (0 : K) = 0 := by
  simpa [zero_mul] using sq_frobSqrt (0 : K)

lemma frobSqrt_one : frobSqrt K (1 : K) = 1 := by
  simpa [one_mul] using sq_frobSqrt (1 : K)

/-- Helper: in any finite type `K`, a Finset `T` of size `< |K|` leaves at least one available element. -/
lemma exists_notMem_of_card_lt {T : Finset K} (hT : T.card < Fintype.card K) :
    ∃ s : K, s ∉ T := by
  have hne : (Finset.univ \ T).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  rcases hne with ⟨s, hs⟩
  exact ⟨s, (Finset.mem_sdiff.mp hs).2⟩

/-- **Subcase 1 of Closed-Form Pair Lower Bound (`8 ≤ |K|`):**
For any `w ∈ AG(3, K)` and distinct `x, y ∈ hyp w \ {nuc w}` with `a := dot4 x y ∉ {0, 1}`,
we have `h {x, y} = 2` via the closed-form 4-exclusion involution `s₂ = a²(1 + s₁)/(a² + s₁)`. -/
lemma IsAG3DualPoly.pair_in_hyp_eq_two_of_dot_ne_zero_one
    (hK8 : 8 ≤ Fintype.card K) {h : Finset (AG3Pt K) → ℝ} (hh : IsAG3DualPoly K h)
    {w x y : AG3Pt K}
    (hxw : x ∈ hyp w) (hyw : y ∈ hyp w) (hx_nn : x ≠ nuc w) (hy_nn : y ≠ nuc w)
    (ha0 : dot4 x y ≠ 0) (ha1 : dot4 x y ≠ 1) :
    h {x, y} = 2 := by
  set a : K := dot4 x y with ha_def
  have hwx : dot4 w x = 0 := (mem_hyp_iff w x).mp hxw
  have hwy : dot4 w y = 0 := (mem_hyp_iff w y).mp hyw
  -- Complete `{w, x}` to an orth 4-basis `{w, x, u₀, v₀}`!
  rcases orth2_complete hwx hx_nn with ⟨u₀, v₀, hwu0, hwv0, hxu0, hxv0, hu0v0⟩
  obtain ⟨hy_exp, hy_sum⟩ := orth4_expand hwx hwu0 hwv0 hxu0 hxv0 hu0v0 y
  set β := dot4 y u₀
  set γ := dot4 y v₀
  have hyw' : dot4 y w = 0 := by rw [dot4_comm, hwy]
  have hyx' : dot4 y x = a := by rw [dot4_comm]
  rw [hyw', hyx', zero_add] at hy_sum
  have hbg_nz : β + γ ≠ 0 := by
    intro h0
    rw [add_assoc, h0, add_zero] at hy_sum
    exact ha1 hy_sum
  -- Explicit `z ∈ hyp w` orthogonal to BOTH `x` and `y`:
  -- `z = (γ/(β + γ)) u₀ + (β/(β + γ)) v₀`!
  let cz : K := γ * (β + γ)⁻¹
  have h1cz : 1 + cz = β * (β + γ)⁻¹ := by
    dsimp only [cz]
    calc 1 + γ * (β + γ)⁻¹
        = (β + γ) * (β + γ)⁻¹ + γ * (β + γ)⁻¹ := by rw [mul_inv_cancel₀ hbg_nz]
      _ = (β + (γ + γ)) * (β + γ)⁻¹ := by ring
      _ = β * (β + γ)⁻¹ := by rw [char2_add_self, add_zero]
  let z : AG3Pt K := vadd (vsmul cz u₀) (vsmul (1 + cz) v₀)
  have hwz : dot4 w z = 0 := by
    rw [dot4_affComb_right, hwu0, hwv0, mul_zero, mul_zero, add_zero]
  have hxz : dot4 x z = 0 := by
    rw [dot4_affComb_right, hxu0, hxv0, mul_zero, mul_zero, add_zero]
  have hyz : dot4 y z = 0 := by
    rw [dot4_affComb_right, h1cz]
    dsimp only [cz]
    have h0 : γ * (β + γ)⁻¹ * β + β * (β + γ)⁻¹ * γ =
        (2 : K) * (β * γ * (β + γ)⁻¹) := by ring
    change γ * (β + γ)⁻¹ * β + β * (β + γ)⁻¹ * γ = 0
    rw [h0, char2_two_eq_zero, zero_mul]
  have hz_nn : z ≠ nuc w := by
    intro heq; rw [heq, dot4_nuc_right, dot4_comm x w, hwx, zero_add] at hxz; exact one_ne_zero hxz
  -- Define `x* := orth3Compl w x z` (orthogonal to `w, x, z`) and `y* := orth3Compl w y z`:
  let xstar := orth3Compl w x z
  let ystar := orth3Compl w y z
  have hwxstar : dot4 w xstar = 0 := dot4_orth3Compl_first hwx hwz
  have hxxstar : dot4 x xstar = 0 := dot4_orth3Compl_second hwx hxz
  have hzxstar : dot4 z xstar = 0 := dot4_orth3Compl_third hwz hxz
  have hxstar_nn : xstar ≠ nuc w := by
    intro heq; rw [heq, dot4_nuc_right, dot4_comm x w, hwx, zero_add] at hxxstar; exact one_ne_zero hxxstar
  have hwystar : dot4 w ystar = 0 := dot4_orth3Compl_first hwy hwz
  have hyystar : dot4 y ystar = 0 := dot4_orth3Compl_second hwy hyz
  have hzystar : dot4 z ystar = 0 := dot4_orth3Compl_third hwz hyz
  have hystar_nn : ystar ≠ nuc w := by
    intro heq; rw [heq, dot4_nuc_right, dot4_comm y w, hwy, zero_add] at hyystar; exact one_ne_zero hyystar
  -- Pick `s₁ ∉ {0, 1, a, a²}` (exists since `|K| ≥ 8 > 4`) and set `s₂ := a²(1 + s₁)/(a² + s₁)`!
  let excl : Finset K := {0, 1, a, a * a}
  have hexcl_lt : excl.card < Fintype.card K := by
    have hle : excl.card ≤ 4 := by
      refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
      refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
      refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
      simp
    omega
  rcases exists_notMem_of_card_lt hexcl_lt with ⟨s₁, hs₁_not⟩
  simp only [excl, Finset.mem_insert, Finset.mem_singleton, not_or] at hs₁_not
  rcases hs₁_not with ⟨hs1_0, hs1_1, hs1_a, hs1_a2⟩
  have ha2_s1 : a * a + s₁ ≠ 0 := fun h0 => hs1_a2 ((char2_add_eq_zero_iff _ _).mp h0).symm
  let s₂ : K := (a * a * (1 + s₁)) * (a * a + s₁)⁻¹
  have hs2_1 : s₂ ≠ 1 := by
    intro h1
    have hmul := congrArg (· * (a * a + s₁)) h1
    dsimp only [s₂] at hmul
    rw [mul_assoc, inv_mul_cancel₀ ha2_s1, mul_one, one_mul] at hmul
    have h0 : a * a * s₁ + s₁ = 0 := by
      have := congrArg (a * a + ·) hmul
      have hL : a * a + a * a * (1 + s₁) = a * a * s₁ := by
        have : a * a + a * a * (1 + s₁) = a * a * s₁ + (2 : K) * (a * a) := by ring
        rw [this, char2_two_eq_zero, zero_mul, add_zero]
      have hR : a * a + (a * a + s₁) = s₁ := char2_add_cancel_left _ _
      rw [hL, hR] at this
      exact (char2_add_eq_zero_iff _ _).mpr this
    have hfac : (a + 1) * (a + 1) * s₁ = 0 := by
      rw [char2_add_sq, one_mul]; convert h0 using 1; ring
    have ha1' : a + 1 ≠ 0 := fun h => ha1 ((char2_add_eq_zero_iff _ _).mp h)
    exact mul_ne_zero (mul_ne_zero ha1' ha1') hs1_0 hfac
  have hs2_a : s₂ ≠ a := by
    intro h1
    have hmul := congrArg (· * (a * a + s₁)) h1
    dsimp only [s₂] at hmul
    rw [mul_assoc, inv_mul_cancel₀ ha2_s1, mul_one] at hmul
    have h0 : a * (a + 1) * (s₁ + a) = 0 := by
      have h1 : a * (a + 1) * (s₁ + a) = a * a * (1 + s₁) + a * (a * a + s₁) := by ring
      rw [h1, hmul, char2_add_self]
    have ha1' : a + 1 ≠ 0 := fun h => ha1 ((char2_add_eq_zero_iff _ _).mp h)
    have hs1a' : s₁ + a ≠ 0 := fun h => hs1_a ((char2_add_eq_zero_iff _ _).mp h)
    exact mul_ne_zero (mul_ne_zero ha0 ha1') hs1a' h0
  have hs2_a2 : s₂ ≠ a * a := by
    intro h1
    have hmul := congrArg (· * (a * a + s₁)) h1
    dsimp only [s₂] at hmul
    rw [mul_assoc, inv_mul_cancel₀ ha2_s1, mul_one] at hmul
    have hcancel : 1 + s₁ = a * a + s₁ := mul_left_cancel₀ (mul_ne_zero ha0 ha0) hmul
    have h1a2 : a * a = 1 := by
      have := congrArg (· + s₁) hcancel
      rw [add_assoc, char2_add_self, add_zero, add_assoc, char2_add_self, add_zero] at this
      exact this.symm
    have hsq : (a + 1) * (a + 1) = 0 := by
      rw [char2_add_sq, one_mul, h1a2, char2_add_self]
    exact ha1 ((char2_add_eq_zero_iff a 1).mp (mul_self_eq_zero.mp hsq))
  -- For any `s ∉ {1, a, a²}`, construct `r(s) := (a·x + s·y)/(a + s) ∈ hyp w ∩ hyp z` at zero cost from `{x, y, z}`!
  let S0 : Finset (AG3Pt K) := {x, y, z}
  let mkR (s : K) : AG3Pt K :=
    vadd (vsmul (a * (a + s)⁻¹) x) (vsmul (1 + a * (a + s)⁻¹) y)
  have h1c_r : ∀ s : K, s ≠ a → 1 + a * (a + s)⁻¹ = s * (a + s)⁻¹ := by
    intro s hsa
    have has : a + s ≠ 0 := fun h => hsa ((char2_add_eq_zero_iff _ _).mp h).symm
    calc 1 + a * (a + s)⁻¹ = (a + s) * (a + s)⁻¹ + a * (a + s)⁻¹ := by rw [mul_inv_cancel₀ has]
      _ = (s + (a + a)) * (a + s)⁻¹ := by ring
      _ = s * (a + s)⁻¹ := by rw [char2_add_self, add_zero]
  have hr_mem_Lz : ∀ s : K, s ≠ a → mkR s ∈ hyp w ∩ hyp z := by
    intro s _
    refine Finset.mem_inter.mpr ⟨(mem_hyp_iff _ _).mpr ?_, (mem_hyp_iff _ _).mpr ?_⟩
    · rw [dot4_affComb_right, hwx, hwy, mul_zero, mul_zero, add_zero]
    · rw [dot4_affComb_right, dot4_comm z x, hxz, dot4_comm z y, hyz,
        mul_zero, mul_zero, add_zero]
  have hr_zero_cost : ∀ s : K, s ≠ 1 → s ≠ a → s ≠ a * a → h (insert (mkR s) S0) ≤ h S0 := by
    intro s hs1 hsa hs_a2
    have has : a + s ≠ 0 := fun h => hsa ((char2_add_eq_zero_iff _ _).mp h).symm
    let t : K := frobSqrt K s
    have ht2 : t * t = s := frobSqrt_sq s
    have ht1 : 1 + t ≠ 0 := by
      intro h0
      have ht_eq : t = 1 := ((char2_add_eq_zero_iff _ _).mp h0).symm
      rw [ht_eq, mul_one] at ht2; exact hs1 ht2.symm
    have hta : a + t ≠ 0 := by
      intro h0
      have ht_eq : t = a := ((char2_add_eq_zero_iff _ _).mp h0).symm
      rw [ht_eq] at ht2; exact hs_a2 ht2.symm
    have h1_cu : 1 + (1 + t)⁻¹ = t * (1 + t)⁻¹ := by
      calc 1 + (1 + t)⁻¹ = (1 + t) * (1 + t)⁻¹ + 1 * (1 + t)⁻¹ := by rw [mul_inv_cancel₀ ht1, one_mul]
        _ = (t + (1 + 1)) * (1 + t)⁻¹ := by ring
        _ = t * (1 + t)⁻¹ := by rw [char2_add_self, add_zero]
    have h1_cq : 1 + a * (a + t)⁻¹ = t * (a + t)⁻¹ := by
      calc 1 + a * (a + t)⁻¹ = (a + t) * (a + t)⁻¹ + a * (a + t)⁻¹ := by rw [mul_inv_cancel₀ hta]
        _ = (t + (a + a)) * (a + t)⁻¹ := by ring
        _ = t * (a + t)⁻¹ := by rw [char2_add_self, add_zero]
    let u : AG3Pt K := vadd (vsmul (1 + t)⁻¹ x) (vsmul (1 + (1 + t)⁻¹) z)
    let q : AG3Pt K := vadd (vsmul (a * (a + t)⁻¹) z) (vsmul (1 + a * (a + t)⁻¹) y)
    have hwu : dot4 w u = 0 := by
      rw [dot4_affComb_right, hwx, hwz, mul_zero, mul_zero, add_zero]
    have hxsu : dot4 xstar u = 0 := by
      rw [dot4_affComb_right, dot4_comm xstar x, hxxstar, dot4_comm xstar z, hzxstar,
        mul_zero, mul_zero, add_zero]
    have hwq : dot4 w q = 0 := by
      rw [dot4_affComb_right, hwz, hwy, mul_zero, mul_zero, add_zero]
    have hysq : dot4 ystar q = 0 := by
      rw [dot4_affComb_right, dot4_comm ystar z, hzystar, dot4_comm ystar y, hyystar,
        mul_zero, mul_zero, add_zero]
    -- Step A: add `u` to `S0` via `hyp w ∩ hyp xstar`:
    have hu_le : h (insert u S0) ≤ h S0 := by
      refine hh.zero_cost_in_orth_inter hwxstar hxstar_nn ?_ ?_ ?_ (by simp [S0]) (by simp [S0])
        (hh.orth_pair_eq_two hxz)
      · exact Finset.mem_inter.mpr ⟨hxw, (mem_hyp_iff _ _).mpr (by rw [dot4_comm]; exact hxxstar)⟩
      · exact Finset.mem_inter.mpr ⟨(mem_hyp_iff _ _).mpr hwz,
          (mem_hyp_iff _ _).mpr (by rw [dot4_comm]; exact hzxstar)⟩
      · exact Finset.mem_inter.mpr ⟨(mem_hyp_iff _ _).mpr hwu, (mem_hyp_iff _ _).mpr hxsu⟩
    -- Step B: add `q` to `insert u S0` via `hyp w ∩ hyp ystar`:
    have hq_le : h (insert q (insert u S0)) ≤ h (insert u S0) := by
      refine hh.zero_cost_in_orth_inter hwystar hystar_nn ?_ ?_ ?_
        (Finset.mem_insert_of_mem (by simp [S0])) (Finset.mem_insert_of_mem (by simp [S0]))
        (hh.orth_pair_eq_two hyz)
      · exact Finset.mem_inter.mpr ⟨hyw, (mem_hyp_iff _ _).mpr (by rw [dot4_comm]; exact hyystar)⟩
      · exact Finset.mem_inter.mpr ⟨(mem_hyp_iff _ _).mpr hwz,
          (mem_hyp_iff _ _).mpr (by rw [dot4_comm]; exact hzystar)⟩
      · exact Finset.mem_inter.mpr ⟨(mem_hyp_iff _ _).mpr hwq, (mem_hyp_iff _ _).mpr hysq⟩
    -- Step C: `dot4 u q = 0`, and `mkR s` is an affine combination of `u` and `q`!
    have huq : dot4 u q = 0 := by
      have hxq : dot4 x q = t * (a + t)⁻¹ * a := by
        rw [dot4_affComb_right (a * (a + t)⁻¹) x z y, hxz, ← ha_def, h1_cq]; ring
      have hzq : dot4 z q = a * (a + t)⁻¹ := by
        rw [dot4_affComb_right (a * (a + t)⁻¹) z z y, dot4_self, dot4_comm z y, hyz]; ring
      rw [dot4_affComb_left (1 + t)⁻¹ x z q, hxq, hzq, h1_cu]
      exact char2_eq_of_sub (c := a * t * (1 + t)⁻¹ * (a + t)⁻¹) (by ring)
    let uqstar := orth3Compl w u q
    have hwuqs : dot4 w uqstar = 0 := dot4_orth3Compl_first hwu hwq
    have huuqs : dot4 u uqstar = 0 := dot4_orth3Compl_second hwu huq
    have hquqs : dot4 q uqstar = 0 := dot4_orth3Compl_third hwq huq
    have huqs_nn : uqstar ≠ nuc w := by
      intro heq; rw [heq, dot4_nuc_right, dot4_comm u w, hwu, zero_add] at huuqs; exact one_ne_zero huuqs
    let c1 : K := a * (1 + t) * (a + s)⁻¹
    have h1_c1 : 1 + c1 = t * (a + t) * (a + s)⁻¹ := by
      dsimp only [c1]
      calc 1 + a * (1 + t) * (a + s)⁻¹
          = (a + s) * (a + s)⁻¹ + a * (1 + t) * (a + s)⁻¹ := by rw [mul_inv_cancel₀ has]
        _ = (s + a * t + (2 : K) * a) * (a + s)⁻¹ := by ring
        _ = t * (a + t) * (a + s)⁻¹ := by
          rw [char2_two_eq_zero, zero_mul, add_zero, ← ht2]; ring
    have hr_comb : mkR s = vadd (vsmul c1 u) (vsmul (1 + c1) q) := by
      have hu_eq : vsmul c1 u = vadd (vsmul (a * (a + s)⁻¹) x) (vsmul (a * t * (a + s)⁻¹) z) := by
        rw [show u = vadd (vsmul (1 + t)⁻¹ x) (vsmul (t * (1 + t)⁻¹) z) by
              dsimp only [u]; rw [h1_cu],
          vsmul_vadd, vsmul_vsmul, vsmul_vsmul]
        have hx_c : c1 * (1 + t)⁻¹ = a * (a + s)⁻¹ := by
          dsimp only [c1]
          calc a * (1 + t) * (a + s)⁻¹ * (1 + t)⁻¹
              = a * (a + s)⁻¹ * ((1 + t) * (1 + t)⁻¹) := by ring
            _ = a * (a + s)⁻¹ := by rw [mul_inv_cancel₀ ht1, mul_one]
        have hz_c1 : c1 * (t * (1 + t)⁻¹) = a * t * (a + s)⁻¹ := by
          dsimp only [c1]
          calc a * (1 + t) * (a + s)⁻¹ * (t * (1 + t)⁻¹)
              = a * t * (a + s)⁻¹ * ((1 + t) * (1 + t)⁻¹) := by ring
            _ = a * t * (a + s)⁻¹ := by rw [mul_inv_cancel₀ ht1, mul_one]
        rw [hx_c, hz_c1]
      have hq_eq : vsmul (1 + c1) q = vadd (vsmul (a * t * (a + s)⁻¹) z) (vsmul (s * (a + s)⁻¹) y) := by
        rw [show q = vadd (vsmul (a * (a + t)⁻¹) z) (vsmul (t * (a + t)⁻¹) y) by
              dsimp only [q]; rw [h1_cq],
          vsmul_vadd, vsmul_vsmul, vsmul_vsmul, h1_c1]
        have hz_c2 : t * (a + t) * (a + s)⁻¹ * (a * (a + t)⁻¹) = a * t * (a + s)⁻¹ := by
          calc t * (a + t) * (a + s)⁻¹ * (a * (a + t)⁻¹)
              = a * t * (a + s)⁻¹ * ((a + t) * (a + t)⁻¹) := by ring
            _ = a * t * (a + s)⁻¹ := by rw [mul_inv_cancel₀ hta, mul_one]
        have hy_c : t * (a + t) * (a + s)⁻¹ * (t * (a + t)⁻¹) = s * (a + s)⁻¹ := by
          calc t * (a + t) * (a + s)⁻¹ * (t * (a + t)⁻¹)
              = (t * t) * (a + s)⁻¹ * ((a + t) * (a + t)⁻¹) := by ring
            _ = s * (a + s)⁻¹ := by rw [ht2, mul_inv_cancel₀ hta, mul_one]
        rw [hz_c2, hy_c]
      rw [hu_eq, hq_eq, vadd_assoc, ← vadd_assoc (vsmul (a * t * (a + s)⁻¹) z), vadd_self, zero_vadd]
      dsimp only [mkR]; rw [h1c_r s hsa]
    have hr_uqs : dot4 uqstar (mkR s) = 0 := by
      rw [hr_comb, dot4_affComb_right, dot4_comm uqstar u, huuqs, dot4_comm uqstar q, hquqs,
        mul_zero, mul_zero, add_zero]
    have hr_w : dot4 w (mkR s) = 0 := by
      rw [hr_comb, dot4_affComb_right, hwu, hwq, mul_zero, mul_zero, add_zero]
    have hr_le : h (insert (mkR s) (insert q (insert u S0))) ≤ h (insert q (insert u S0)) := by
      refine hh.zero_cost_in_orth_inter hwuqs huqs_nn ?_ ?_ ?_
        (Finset.mem_insert_of_mem (Finset.mem_insert_self u S0))
        (Finset.mem_insert_self q _)
        (hh.orth_pair_eq_two huq)
      · exact Finset.mem_inter.mpr ⟨(mem_hyp_iff _ _).mpr hwu,
          (mem_hyp_iff _ _).mpr (by rw [dot4_comm]; exact huuqs)⟩
      · exact Finset.mem_inter.mpr ⟨(mem_hyp_iff _ _).mpr hwq,
          (mem_hyp_iff _ _).mpr (by rw [dot4_comm]; exact hquqs)⟩
      · exact Finset.mem_inter.mpr ⟨(mem_hyp_iff _ _).mpr hr_w, (mem_hyp_iff _ _).mpr hr_uqs⟩
    have hsub : insert (mkR s) S0 ⊆ insert (mkR s) (insert q (insert u S0)) := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp0
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp0))
    exact le_trans (hh.poly.mono hsub) (le_trans hr_le (le_trans hq_le hu_le))
  -- Combine `mkR s₁` and `mkR s₂` at zero cost into `S0`:
  have hr1_le : h (insert (mkR s₁) S0) ≤ h S0 := hr_zero_cost s₁ hs1_1 hs1_a hs1_a2
  have hr2_le : h (insert (mkR s₂) S0) ≤ h S0 := hr_zero_cost s₂ hs2_1 hs2_a hs2_a2
  let S12 : Finset (AG3Pt K) := insert (mkR s₁) (insert (mkR s₂) S0)
  have hS12_le : h S12 ≤ h S0 := by
    have hs := hh.poly.submod (insert (mkR s₁) S0) (insert (mkR s₂) S0)
    have hu : insert (mkR s₁) S0 ∪ insert (mkR s₂) S0 = S12 := by
      ext p; simp only [S12, Finset.mem_union, Finset.mem_insert]; tauto
    have hi : S0 ⊆ insert (mkR s₁) S0 ∩ insert (mkR s₂) S0 := by
      intro p hp; exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hp, Finset.mem_insert_of_mem hp⟩
    rw [hu] at hs
    linarith [hh.poly.mono hi]
  -- Verify `dot4 (mkR s₁) (mkR s₂) = 0`!
  have hr12_orth : dot4 (mkR s₁) (mkR s₂) = 0 := by
    dsimp only [mkR]
    rw [dot4_affComb_left, dot4_affComb_right, dot4_affComb_right,
      dot4_self, dot4_self, dot4_comm y x, ← ha_def, h1c_r s₁ hs1_a, h1c_r s₂ hs2_a]
    have hnum : a * a * (1 + s₁) + (a * a + s₁) * s₂ = 0 := by
      dsimp only [s₂]
      have h1 : (a * a + s₁) * (a * a * (1 + s₁) * (a * a + s₁)⁻¹) = a * a * (1 + s₁) := by
        calc (a * a + s₁) * (a * a * (1 + s₁) * (a * a + s₁)⁻¹)
            = a * a * (1 + s₁) * ((a * a + s₁) * (a * a + s₁)⁻¹) := by ring
          _ = a * a * (1 + s₁) := by rw [mul_inv_cancel₀ ha2_s1, mul_one]
      rw [h1, char2_add_self]
    have hfac : a * (a + s₁)⁻¹ * (a * (a + s₂)⁻¹ * 1 + s₂ * (a + s₂)⁻¹ * a) +
        s₁ * (a + s₁)⁻¹ * (a * (a + s₂)⁻¹ * a + s₂ * (a + s₂)⁻¹ * 1) =
        (a * a * (1 + s₁) + (a * a + s₁) * s₂) * ((a + s₁)⁻¹ * (a + s₂)⁻¹) := by ring
    rw [hfac, hnum, zero_mul]
  -- Now add `xstar ∈ hyp w ∩ hyp z` at zero cost!
  have hxstar_le : h (insert xstar S12) ≤ h S12 := by
    refine hh.zero_cost_in_orth_inter hwz hz_nn (hr_mem_Lz s₁ hs1_a) (hr_mem_Lz s₂ hs2_a)
      (Finset.mem_inter.mpr ⟨(mem_hyp_iff _ _).mpr hwxstar, (mem_hyp_iff _ _).mpr hzxstar⟩)
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (hh.orth_pair_eq_two hr12_orth)
  have htrip_sub : ({x, xstar, z} : Finset (AG3Pt K)) ⊆ insert xstar S12 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simp [S0])))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simp [S0])))
  have h3_le : 3 ≤ h S0 := by
    have ht3 : h {x, xstar, z} = 3 := hh.orth_triple_eq_three hxxstar hxz (by rw [dot4_comm]; exact hzxstar)
    have hmono := hh.poly.mono htrip_sub
    rw [ht3] at hmono
    exact le_trans hmono (le_trans hxstar_le hS12_le)
  -- Finally `3 ≤ h {x, y, z} ≤ h {x, y} + h {z} = h {x, y} + 1` and `h {x, y} ≤ 2`:
  have hS0_le : h S0 ≤ h {x, y} + 1 := by
    have hs := hh.poly.submod {x, y} {z}
    have hu : ({x, y} : Finset (AG3Pt K)) ∪ {z} = S0 := by
      ext p; simp only [S0, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by rcases h with (rfl | rfl) | rfl <;> simp,
        fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
    rw [hu, hh.singleton_eq_one z] at hs
    have hnn := hh.poly.nonneg ({x, y} ∩ {z})
    linarith only [hs, hnn]
  have hle2 : h {x, y} ≤ 2 := by
    have h1 := hh.le_card {x, y}
    have h2 : ({x, y} : Finset (AG3Pt K)).card ≤ 2 :=
      le_trans (Finset.card_insert_le _ _) (by simp)
    have h3 : (({x, y} : Finset (AG3Pt K)).card : ℝ) ≤ 2 := by exact_mod_cast h2
    linarith only [h1, h3]
  linarith only [h3_le, hS0_le, hle2]

/-- **Subcase 2 of Closed-Form Pair Lower Bound (`8 ≤ |K|`):**
For any `w ∈ AG(3, K)` and distinct `x, y ∈ hyp w \ {nuc w}` with `dot4 x y = 1`,
we have `h {x, y} = 2` via the closed-form 4-exclusion involution
`s₂ = (1 + s₁) / (1 + (1 + b²) s₁)`. -/
lemma IsAG3DualPoly.pair_in_hyp_eq_two_of_dot_one
    (hK8 : 8 ≤ Fintype.card K) {h : Finset (AG3Pt K) → ℝ} (hh : IsAG3DualPoly K h)
    {w x y : AG3Pt K}
    (hxw : x ∈ hyp w) (hyw : y ∈ hyp w) (hx_nn : x ≠ nuc w) (hy_nn : y ≠ nuc w)
    (hxy_ne : x ≠ y) (hxy1 : dot4 x y = 1) :
    h {x, y} = 2 := by
  have hwx : dot4 w x = 0 := (mem_hyp_iff w x).mp hxw
  have hwy : dot4 w y = 0 := (mem_hyp_iff w y).mp hyw
  -- Complete `{w, x}` to an orth 4-basis `{w, x, z, w₀}`!
  rcases orth2_complete hwx hx_nn with ⟨z, w₀, hwz, hww0, hxz, hxw0, hzw0⟩
  obtain ⟨hy_exp, hy_sum⟩ := orth4_expand hwx hwz hww0 hxz hxw0 hzw0 y
  set b : K := dot4 y z with hb_def
  set c : K := dot4 y w₀ with hc_def
  have hyw' : dot4 y w = 0 := by rw [dot4_comm, hwy]
  have hyx' : dot4 y x = 1 := by rw [dot4_comm, hxy1]
  rw [hyw', hyx', zero_add] at hy_sum
  have hbc : b = c := by
    have h0 : b + c = 0 := by
      have := congrArg (1 + ·) hy_sum
      rw [← add_assoc, ← add_assoc, char2_add_self, zero_add] at this
      exact this
    exact (char2_add_eq_zero_iff b c).mp h0
  have hb0 : b ≠ 0 := by
    intro hb_eq
    have hc_eq : c = 0 := hbc.symm.trans hb_eq
    rw [hyw', hyx', hb_eq, hc_eq] at hy_exp
    simp only [zero_vsmul, one_vsmul, zero_vadd, vadd_zero] at hy_exp
    exact hxy_ne hy_exp.symm
  have hb1 : b ≠ 1 := by
    intro hb_eq
    have hc_eq : c = 1 := hbc.symm.trans hb_eq
    obtain ⟨hn_exp, _⟩ := orth4_expand hwx hwz hww0 hxz hxw0 hzw0 (nuc w)
    have hnw : dot4 (nuc w) w = 0 := by rw [dot4_comm]; exact dot4_nuc_self w
    have hnx : dot4 (nuc w) x = 1 := by rw [dot4_nuc_left, hwx, zero_add]
    have hnz : dot4 (nuc w) z = 1 := by rw [dot4_nuc_left, hwz, zero_add]
    have hnw0 : dot4 (nuc w) w₀ = 1 := by rw [dot4_nuc_left, hww0, zero_add]
    rw [hnw, hnx, hnz, hnw0] at hn_exp
    rw [hyw', hyx', hb_eq, hc_eq] at hy_exp
    exact hy_nn (hy_exp.trans hn_exp.symm)
  have h1b : 1 + b ≠ 0 := fun h => hb1 ((char2_add_eq_zero_iff 1 b).mp h).symm
  have hz_nn : z ≠ nuc w := by
    intro heq; rw [heq, dot4_nuc_right, dot4_comm x w, hwx, zero_add] at hxz; exact one_ne_zero hxz
  have hw0_nn : w₀ ≠ nuc w := by
    intro heq; rw [heq, dot4_nuc_right, dot4_comm x w, hwx, zero_add] at hxw0; exact one_ne_zero hxw0
  -- Subcase 1 gives `h {y, z} = 2` since `dot4 y z = b ∉ {0, 1}`!
  have hyz_two : h {y, z} = 2 :=
    hh.pair_in_hyp_eq_two_of_dot_ne_zero_one hK8 hyw ((mem_hyp_iff w z).mpr hwz)
      hy_nn hz_nn hb0 hb1
  -- Construct `y' = (b/(1+b)) x + (1/(1+b)) w₀ ∈ hyp w ∩ hyp z ∩ hyp y`:
  have h1_by' : 1 + b * (1 + b)⁻¹ = (1 + b)⁻¹ := by
    calc 1 + b * (1 + b)⁻¹ = (1 + b) * (1 + b)⁻¹ + b * (1 + b)⁻¹ := by rw [mul_inv_cancel₀ h1b]
      _ = (1 + (b + b)) * (1 + b)⁻¹ := by ring
      _ = (1 + b)⁻¹ := by rw [char2_add_self, add_zero, one_mul]
  let y' : AG3Pt K := vadd (vsmul (b * (1 + b)⁻¹) x) (vsmul (1 + b * (1 + b)⁻¹) w₀)
  have hwy' : dot4 w y' = 0 := by
    rw [dot4_affComb_right, hwx, hww0, mul_zero, mul_zero, add_zero]
  have hzy' : dot4 z y' = 0 := by
    rw [dot4_affComb_right, dot4_comm z x, hxz, hzw0, mul_zero, mul_zero, add_zero]
  have hyy' : dot4 y y' = 0 := by
    rw [dot4_affComb_right, hyx', h1_by', ← hc_def, ← hbc]
    have h0 : b * (1 + b)⁻¹ * 1 + (1 + b)⁻¹ * b = (2 : K) * (b * (1 + b)⁻¹) := by ring
    rw [h0, char2_two_eq_zero, zero_mul]
  have hy'_nn : y' ≠ nuc w := by
    intro heq; rw [heq, dot4_nuc_right, dot4_comm z w, hwz, zero_add] at hzy'; exact one_ne_zero hzy'
  -- Pick `s₁ ∉ {0, 1, (1+b)⁻¹, ((1+b)²)⁻¹}` (exists since `4 < 8 ≤ |K|`):
  let b12 : K := (1 + b) * (1 + b)
  have hb12_eq : b12 = 1 + b * b := by
    dsimp only [b12]; rw [char2_add_sq, one_mul]
  have hb12_nz : b12 ≠ 0 := mul_ne_zero h1b h1b
  let excl : Finset K := {0, 1, (1 + b)⁻¹, b12⁻¹}
  have hexcl_lt : excl.card < Fintype.card K := by
    have hle : excl.card ≤ 4 := by
      refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
      refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
      refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
      simp
    omega
  rcases exists_notMem_of_card_lt hexcl_lt with ⟨s₁, hs₁_not⟩
  simp only [excl, Finset.mem_insert, Finset.mem_singleton, not_or] at hs₁_not
  rcases hs₁_not with ⟨hs1_0, hs1_1, hs1_inv, hs1_inv2⟩
  have hden1 : 1 + b12 * s₁ ≠ 0 := by
    intro h0
    have h1 : b12 * s₁ = 1 := ((char2_add_eq_zero_iff 1 (b12 * s₁)).mp h0).symm
    have h2 : s₁ = b12⁻¹ := by
      calc s₁ = b12⁻¹ * (b12 * s₁) := by rw [← mul_assoc, inv_mul_cancel₀ hb12_nz, one_mul]
        _ = b12⁻¹ := by rw [h1, mul_one]
    exact hs1_inv2 h2
  let s₂ : K := (1 + s₁) * (1 + b12 * s₁)⁻¹
  have hs2_0 : s₂ ≠ 0 := by
    dsimp only [s₂]
    have h1s1 : 1 + s₁ ≠ 0 := fun h => hs1_1 ((char2_add_eq_zero_iff 1 s₁).mp h).symm
    exact mul_ne_zero h1s1 (inv_ne_zero hden1)
  have hs2_1 : s₂ ≠ 1 := by
    intro h1
    have hmul := congrArg (· * (1 + b12 * s₁)) h1
    dsimp only [s₂] at hmul
    rw [mul_assoc, inv_mul_cancel₀ hden1, mul_one, one_mul] at hmul
    have h0 : (b * b) * s₁ = 0 := by
      have := congrArg (1 + s₁ + ·) hmul
      rw [char2_add_self, hb12_eq] at this
      have hR : 1 + s₁ + (1 + (1 + b * b) * s₁) = (b * b) * s₁ + (2 : K) * (1 + s₁) := by ring
      rw [hR, char2_two_eq_zero, zero_mul, add_zero] at this
      exact this.symm
    exact mul_ne_zero (mul_ne_zero hb0 hb0) hs1_0 h0
  have hs2_inv2 : s₂ ≠ b12⁻¹ := by
    intro h1
    have hmul := congrArg (fun t => b12 * t * (1 + b12 * s₁)) h1
    dsimp only [s₂] at hmul
    have hL : b12 * ((1 + s₁) * (1 + b12 * s₁)⁻¹) * (1 + b12 * s₁) = b12 * (1 + s₁) := by
      rw [mul_assoc b12, mul_assoc (1 + s₁), inv_mul_cancel₀ hden1, mul_one]
    have hR : b12 * b12⁻¹ * (1 + b12 * s₁) = 1 + b12 * s₁ := by
      rw [mul_inv_cancel₀ hb12_nz, one_mul]
    rw [hL, hR] at hmul
    have h0 : b * b = 0 := by
      have := congrArg (· + b12 * s₁) hmul
      rw [mul_add, mul_one, add_assoc, char2_add_self, add_zero,
        add_assoc, char2_add_self, add_zero, hb12_eq] at this
      have h2 := congrArg (1 + ·) this
      rw [← add_assoc, char2_add_self, zero_add] at h2
      exact h2
    exact mul_ne_zero hb0 hb0 h0
  have hs2_inv : s₂ ≠ (1 + b)⁻¹ := by
    intro h1
    have hmul := congrArg (fun t => (1 + b) * t * (1 + b12 * s₁)) h1
    dsimp only [s₂] at hmul
    have hL : (1 + b) * ((1 + s₁) * (1 + b12 * s₁)⁻¹) * (1 + b12 * s₁) = (1 + b) * (1 + s₁) := by
      rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hden1, mul_one]
    have hR : (1 + b) * (1 + b)⁻¹ * (1 + b12 * s₁) = 1 + b12 * s₁ := by
      rw [mul_inv_cancel₀ h1b, one_mul]
    rw [hL, hR] at hmul
    have h0 : b * (1 + (1 + b) * s₁) = 0 := by
      have := congrArg (1 + s₁ + ·) hmul
      rw [hb12_eq] at this
      have hL2 : 1 + s₁ + (1 + b) * (1 + s₁) = b * (1 + s₁) + (2 : K) * (1 + s₁) := by ring
      have hR2 : 1 + s₁ + (1 + (1 + b * b) * s₁) = b * b * s₁ + (2 : K) * (1 + s₁) := by ring
      rw [hL2, hR2, char2_two_eq_zero, zero_mul, add_zero, add_zero] at this
      have h2 := congrArg (· + b * b * s₁) this
      rw [char2_add_self] at h2
      convert h2 using 1; ring
    have h1bs : 1 + (1 + b) * s₁ = 0 := by
      rcases mul_eq_zero.mp h0 with hb' | hrest
      · exact absurd hb' hb0
      · exact hrest
    have hs1_eq : s₁ = (1 + b)⁻¹ := by
      have h1' : (1 + b) * s₁ = 1 := ((char2_add_eq_zero_iff 1 _).mp h1bs).symm
      calc s₁ = (1 + b)⁻¹ * ((1 + b) * s₁) := by rw [← mul_assoc, inv_mul_cancel₀ h1b, one_mul]
        _ = (1 + b)⁻¹ := by rw [h1', mul_one]
    exact hs1_inv hs1_eq
  -- For any `s ∉ {0, 1, (1+b)⁻¹, b12⁻¹}`, define `r(s) ∈ hyp w ∩ hyp z` explicitly and show zero cost!
  let S0 : Finset (AG3Pt K) := {x, y, z}
  let mkR (s : K) : AG3Pt K :=
    vadd (vsmul ((1 + s) * (1 + (1 + b) * s)⁻¹) x)
      (vsmul (1 + (1 + s) * (1 + (1 + b) * s)⁻¹) w₀)
  have h1c_r : ∀ s : K, s ≠ (1 + b)⁻¹ →
      1 + (1 + s) * (1 + (1 + b) * s)⁻¹ = (b * s) * (1 + (1 + b) * s)⁻¹ := by
    intro s hsinv
    have hden : 1 + (1 + b) * s ≠ 0 := by
      intro h0
      have h1 : (1 + b) * s = 1 := ((char2_add_eq_zero_iff 1 _).mp h0).symm
      apply hsinv
      calc s = (1 + b)⁻¹ * ((1 + b) * s) := by rw [← mul_assoc, inv_mul_cancel₀ h1b, one_mul]
        _ = (1 + b)⁻¹ := by rw [h1, mul_one]
    calc 1 + (1 + s) * (1 + (1 + b) * s)⁻¹
        = (1 + (1 + b) * s) * (1 + (1 + b) * s)⁻¹ + (1 + s) * (1 + (1 + b) * s)⁻¹ := by
          rw [mul_inv_cancel₀ hden]
      _ = (b * s + (2 : K) * (1 + s)) * (1 + (1 + b) * s)⁻¹ := by ring
      _ = (b * s) * (1 + (1 + b) * s)⁻¹ := by rw [char2_two_eq_zero, zero_mul, add_zero]
  have hr_mem_Lz : ∀ s : K, mkR s ∈ hyp w ∩ hyp z := by
    intro s
    refine Finset.mem_inter.mpr ⟨(mem_hyp_iff _ _).mpr ?_, (mem_hyp_iff _ _).mpr ?_⟩
    · rw [dot4_affComb_right, hwx, hww0, mul_zero, mul_zero, add_zero]
    · rw [dot4_affComb_right, dot4_comm z x, hxz, hzw0, mul_zero, mul_zero, add_zero]
  have hr_zero_cost : ∀ s : K, s ≠ 0 → s ≠ 1 → s ≠ (1 + b)⁻¹ → s ≠ b12⁻¹ →
      h (insert (mkR s) S0) ≤ h S0 := by
    intro s hs0 hs1 hsinv hsinv2
    let α : K := frobSqrt K s
    have hα2 : α * α = s := frobSqrt_sq s
    have hα0 : α ≠ 0 := by intro h0; rw [h0, zero_mul] at hα2; exact hs0 hα2.symm
    have h1α : 1 + α ≠ 0 := by
      intro h0
      have h1 : α = 1 := ((char2_add_eq_zero_iff 1 α).mp h0).symm
      rw [h1, mul_one] at hα2; exact hs1 hα2.symm
    let β' : K := b + α⁻¹
    have h1β' : 1 + β' ≠ 0 := by
      intro h0
      dsimp only [β'] at h0
      have h1 : α⁻¹ = 1 + b := by
        have := congrArg (· + α⁻¹) h0
        rw [add_assoc, add_assoc, char2_add_self, add_zero, zero_add] at this
        exact this.symm
      have h2 : α = (1 + b)⁻¹ := by
        calc α = (α⁻¹)⁻¹ := (inv_inv α).symm
          _ = (1 + b)⁻¹ := by rw [h1]
      apply hsinv2
      rw [← hα2, h2]
      dsimp only [b12]; rw [mul_inv]
    have hden : 1 + (1 + b) * s ≠ 0 := by
      intro h0
      have h1 : (1 + b) * s = 1 := ((char2_add_eq_zero_iff 1 _).mp h0).symm
      apply hsinv
      calc s = (1 + b)⁻¹ * ((1 + b) * s) := by rw [← mul_assoc, inv_mul_cancel₀ h1b, one_mul]
        _ = (1 + b)⁻¹ := by rw [h1, mul_one]
    have h1_cu : 1 + (1 + α)⁻¹ = α * (1 + α)⁻¹ := by
      calc 1 + (1 + α)⁻¹ = (1 + α) * (1 + α)⁻¹ + 1 * (1 + α)⁻¹ := by rw [mul_inv_cancel₀ h1α, one_mul]
        _ = (α + (1 + 1)) * (1 + α)⁻¹ := by ring
        _ = α * (1 + α)⁻¹ := by rw [char2_add_self, add_zero]
    have h1_cv : 1 + (1 + β')⁻¹ = β' * (1 + β')⁻¹ := by
      calc 1 + (1 + β')⁻¹ = (1 + β') * (1 + β')⁻¹ + 1 * (1 + β')⁻¹ := by rw [mul_inv_cancel₀ h1β', one_mul]
        _ = (β' + (1 + 1)) * (1 + β')⁻¹ := by ring
        _ = β' * (1 + β')⁻¹ := by rw [char2_add_self, add_zero]
    let u : AG3Pt K := vadd (vsmul (1 + α)⁻¹ x) (vsmul (1 + (1 + α)⁻¹) z)
    let v : AG3Pt K := vadd (vsmul (1 + β')⁻¹ y) (vsmul (1 + (1 + β')⁻¹) z)
    have hwu : dot4 w u = 0 := by rw [dot4_affComb_right, hwx, hwz, mul_zero, mul_zero, add_zero]
    have hw0u : dot4 w₀ u = 0 := by
      rw [dot4_affComb_right, dot4_comm w₀ x, hxw0, dot4_comm w₀ z, hzw0, mul_zero, mul_zero, add_zero]
    have hwv : dot4 w v = 0 := by rw [dot4_affComb_right, hwy, hwz, mul_zero, mul_zero, add_zero]
    have hy'v : dot4 y' v = 0 := by
      rw [dot4_affComb_right, dot4_comm y' y, hyy', dot4_comm y' z, hzy', mul_zero, mul_zero, add_zero]
    -- Step A: add `u` via `hyp w ∩ hyp w₀`:
    have hu_le : h (insert u S0) ≤ h S0 := by
      refine hh.zero_cost_in_orth_inter hww0 hw0_nn ?_ ?_ ?_ (by simp [S0]) (by simp [S0])
        (hh.orth_pair_eq_two hxz)
      · exact Finset.mem_inter.mpr ⟨hxw, (mem_hyp_iff _ _).mpr (by rw [dot4_comm]; exact hxw0)⟩
      · exact Finset.mem_inter.mpr ⟨(mem_hyp_iff _ _).mpr hwz,
          (mem_hyp_iff _ _).mpr (by rw [dot4_comm]; exact hzw0)⟩
      · exact Finset.mem_inter.mpr ⟨(mem_hyp_iff _ _).mpr hwu, (mem_hyp_iff _ _).mpr hw0u⟩
    -- Step B: add `v` via `hyp w ∩ hyp y'`:
    have hv_le : h (insert v (insert u S0)) ≤ h (insert u S0) := by
      refine hh.zero_cost_in_orth_inter hwy' hy'_nn ?_ ?_ ?_
        (Finset.mem_insert_of_mem (by simp [S0])) (Finset.mem_insert_of_mem (by simp [S0])) hyz_two
      · exact Finset.mem_inter.mpr ⟨hyw, (mem_hyp_iff _ _).mpr (by rw [dot4_comm]; exact hyy')⟩
      · exact Finset.mem_inter.mpr ⟨(mem_hyp_iff _ _).mpr hwz,
          (mem_hyp_iff _ _).mpr (by rw [dot4_comm]; exact hzy')⟩
      · exact Finset.mem_inter.mpr ⟨(mem_hyp_iff _ _).mpr hwv, (mem_hyp_iff _ _).mpr hy'v⟩
    -- Step C: `dot4 u v = 0`:
    have huv : dot4 u v = 0 := by
      dsimp only [u, v]
      rw [dot4_affComb_left, dot4_affComb_right, dot4_affComb_right,
        hxy1, hxz, dot4_comm z y, ← hb_def, dot4_self, h1_cu, h1_cv]
      have hαβ : α * β' = α * b + 1 := by
        dsimp only [β']; rw [mul_add, mul_inv_cancel₀ hα0]
      have h0 : (1 + α)⁻¹ * ((1 + β')⁻¹ * 1 + β' * (1 + β')⁻¹ * 0) +
          α * (1 + α)⁻¹ * ((1 + β')⁻¹ * b + β' * (1 + β')⁻¹ * 1) =
          (1 + α * b + α * β') * ((1 + α)⁻¹ * (1 + β')⁻¹) := by ring
      rw [h0, hαβ]
      have h1 : 1 + α * b + (α * b + 1) = (2 : K) * (1 + α * b) := by ring
      rw [h1, char2_two_eq_zero, zero_mul, zero_mul]
    -- Step D: show `mkR s` is an affine combination of `u` and `v` via `orth4_expand`!
    let uvstar := orth3Compl w u v
    have hwuvs : dot4 w uvstar = 0 := dot4_orth3Compl_first hwu hwv
    have huuvs : dot4 u uvstar = 0 := dot4_orth3Compl_second hwu huv
    have hvuvs : dot4 v uvstar = 0 := dot4_orth3Compl_third hwv huv
    have huvs_nn : uvstar ≠ nuc w := by
      intro heq; rw [heq, dot4_nuc_right, dot4_comm u w, hwu, zero_add] at huuvs; exact one_ne_zero huuvs
    let c1 : K := (1 + α) * (1 + (1 + b) * s)⁻¹
    have h1_c1 : 1 + c1 = s * (1 + β') * (1 + (1 + b) * s)⁻¹ := by
      dsimp only [c1, β']
      have hα_inv : s * α⁻¹ = α := by rw [← hα2, mul_assoc, mul_inv_cancel₀ hα0, mul_one]
      calc 1 + (1 + α) * (1 + (1 + b) * s)⁻¹
          = (1 + (1 + b) * s) * (1 + (1 + b) * s)⁻¹ + (1 + α) * (1 + (1 + b) * s)⁻¹ := by
            rw [mul_inv_cancel₀ hden]
        _ = (s * (1 + b) + α + (2 : K) * 1) * (1 + (1 + b) * s)⁻¹ := by ring
        _ = (s * (1 + b) + s * α⁻¹) * (1 + (1 + b) * s)⁻¹ := by
          rw [char2_two_eq_zero, zero_mul, add_zero, hα_inv]
        _ = s * (1 + (b + α⁻¹)) * (1 + (1 + b) * s)⁻¹ := by ring
    -- Verify `mkR s = c1 • u + (1 + c1) • v` by comparing dot products with the orth 4-basis `{w, x, z, w₀}`!
    have hr_comb : mkR s = vadd (vsmul c1 u) (vsmul (1 + c1) v) := by
      let rhs := vadd (vsmul c1 u) (vsmul (1 + c1) v)
      obtain ⟨hL_exp, _⟩ := orth4_expand hwx hwz hww0 hxz hxw0 hzw0 (mkR s)
      obtain ⟨hR_exp, _⟩ := orth4_expand hwx hwz hww0 hxz hxw0 hzw0 rhs
      have hdw : dot4 (mkR s) w = dot4 rhs w := by
        rw [dot4_comm (mkR s) w, (mem_hyp_iff w _).mp (Finset.mem_inter.mp (hr_mem_Lz s)).1]
        rw [dot4_comm rhs w, dot4_affComb_right, hwu, hwv, mul_zero, mul_zero, add_zero]
      have hdz : dot4 (mkR s) z = dot4 rhs z := by
        rw [dot4_comm (mkR s) z, (mem_hyp_iff z _).mp (Finset.mem_inter.mp (hr_mem_Lz s)).2]
        rw [dot4_comm rhs z, dot4_affComb_right, h1_c1]
        have hzu : dot4 z u = α * (1 + α)⁻¹ := by
          dsimp only [u]; rw [dot4_affComb_right, dot4_comm z x, hxz, dot4_self, h1_cu]; ring
        have hzv : dot4 z v = α⁻¹ * (1 + β')⁻¹ := by
          dsimp only [v]; rw [dot4_affComb_right, dot4_comm z y, ← hb_def, dot4_self, h1_cv]
          have hbβ : b + β' = α⁻¹ := by
            dsimp only [β']; rw [← add_assoc, char2_add_self, zero_add]
          calc (1 + β')⁻¹ * b + β' * (1 + β')⁻¹ * 1 = (b + β') * (1 + β')⁻¹ := by ring
            _ = α⁻¹ * (1 + β')⁻¹ := by rw [hbβ]
        rw [hzu, hzv]
        dsimp only [c1]
        have h1 : (1 + α) * (1 + (1 + b) * s)⁻¹ * (α * (1 + α)⁻¹) = α * (1 + (1 + b) * s)⁻¹ := by
          calc (1 + α) * (1 + (1 + b) * s)⁻¹ * (α * (1 + α)⁻¹)
              = α * (1 + (1 + b) * s)⁻¹ * ((1 + α) * (1 + α)⁻¹) := by ring
            _ = α * (1 + (1 + b) * s)⁻¹ := by rw [mul_inv_cancel₀ h1α, mul_one]
        have h2 : s * (1 + β') * (1 + (1 + b) * s)⁻¹ * (α⁻¹ * (1 + β')⁻¹) =
            α * (1 + (1 + b) * s)⁻¹ := by
          have hsα : s * α⁻¹ = α := by rw [← hα2, mul_assoc, mul_inv_cancel₀ hα0, mul_one]
          calc s * (1 + β') * (1 + (1 + b) * s)⁻¹ * (α⁻¹ * (1 + β')⁻¹)
              = (s * α⁻¹) * (1 + (1 + b) * s)⁻¹ * ((1 + β') * (1 + β')⁻¹) := by ring
            _ = α * (1 + (1 + b) * s)⁻¹ := by rw [hsα, mul_inv_cancel₀ h1β', mul_one]
        rw [h1, h2, char2_add_self]
      have hdx : dot4 (mkR s) x = dot4 rhs x := by
        have hLx : dot4 (mkR s) x = (1 + s) * (1 + (1 + b) * s)⁻¹ := by
          dsimp only [mkR]; rw [dot4_affComb_left, dot4_self, dot4_comm w₀ x, hxw0]; ring
        have hxu : dot4 x u = (1 + α)⁻¹ := by
          dsimp only [u]; rw [dot4_affComb_right, dot4_self, hxz]; ring
        have hxv : dot4 x v = (1 + β')⁻¹ := by
          dsimp only [v]; rw [dot4_affComb_right, hxy1, hxz]; ring
        rw [hLx, dot4_comm rhs x, dot4_affComb_right, hxu, hxv, h1_c1]
        dsimp only [c1]
        have h1 : (1 + α) * (1 + (1 + b) * s)⁻¹ * (1 + α)⁻¹ = (1 + (1 + b) * s)⁻¹ := by
          calc (1 + α) * (1 + (1 + b) * s)⁻¹ * (1 + α)⁻¹
              = (1 + (1 + b) * s)⁻¹ * ((1 + α) * (1 + α)⁻¹) := by ring
            _ = (1 + (1 + b) * s)⁻¹ := by rw [mul_inv_cancel₀ h1α, mul_one]
        have h2 : s * (1 + β') * (1 + (1 + b) * s)⁻¹ * (1 + β')⁻¹ = s * (1 + (1 + b) * s)⁻¹ := by
          calc s * (1 + β') * (1 + (1 + b) * s)⁻¹ * (1 + β')⁻¹
              = s * (1 + (1 + b) * s)⁻¹ * ((1 + β') * (1 + β')⁻¹) := by ring
            _ = s * (1 + (1 + b) * s)⁻¹ := by rw [mul_inv_cancel₀ h1β', mul_one]
        rw [h1, h2]; ring
      have hdw0 : dot4 (mkR s) w₀ = dot4 rhs w₀ := by
        have hLw0 : dot4 (mkR s) w₀ = (b * s) * (1 + (1 + b) * s)⁻¹ := by
          dsimp only [mkR]; rw [dot4_affComb_left, hxw0, dot4_self, h1c_r s hsinv]; ring
        have hw0v : dot4 w₀ v = b * (1 + β')⁻¹ := by
          dsimp only [v]
          rw [dot4_affComb_right, dot4_comm w₀ y, ← hc_def, ← hbc, dot4_comm w₀ z, hzw0]; ring
        rw [hLw0, dot4_comm rhs w₀, dot4_affComb_right, hw0u, hw0v, h1_c1]
        have h2 : s * (1 + β') * (1 + (1 + b) * s)⁻¹ * (b * (1 + β')⁻¹) =
            b * s * (1 + (1 + b) * s)⁻¹ := by
          calc s * (1 + β') * (1 + (1 + b) * s)⁻¹ * (b * (1 + β')⁻¹)
              = b * s * (1 + (1 + b) * s)⁻¹ * ((1 + β') * (1 + β')⁻¹) := by ring
            _ = b * s * (1 + (1 + b) * s)⁻¹ := by rw [mul_inv_cancel₀ h1β', mul_one]
        rw [mul_zero, zero_add, h2]
      change mkR s = rhs
      rw [hL_exp, hR_exp, hdw, hdx, hdz, hdw0]
    have hr_uvs : dot4 uvstar (mkR s) = 0 := by
      rw [hr_comb, dot4_affComb_right, dot4_comm uvstar u, huuvs, dot4_comm uvstar v, hvuvs,
        mul_zero, mul_zero, add_zero]
    have hr_w : dot4 w (mkR s) = 0 := (mem_hyp_iff w _).mp (Finset.mem_inter.mp (hr_mem_Lz s)).1
    have hr_le : h (insert (mkR s) (insert v (insert u S0))) ≤ h (insert v (insert u S0)) := by
      refine hh.zero_cost_in_orth_inter hwuvs huvs_nn ?_ ?_ ?_
        (Finset.mem_insert_of_mem (Finset.mem_insert_self u S0))
        (Finset.mem_insert_self v _)
        (hh.orth_pair_eq_two huv)
      · exact Finset.mem_inter.mpr ⟨(mem_hyp_iff _ _).mpr hwu,
          (mem_hyp_iff _ _).mpr (by rw [dot4_comm]; exact huuvs)⟩
      · exact Finset.mem_inter.mpr ⟨(mem_hyp_iff _ _).mpr hwv,
          (mem_hyp_iff _ _).mpr (by rw [dot4_comm]; exact hvuvs)⟩
      · exact Finset.mem_inter.mpr ⟨(mem_hyp_iff _ _).mpr hr_w, (mem_hyp_iff _ _).mpr hr_uvs⟩
    have hsub : insert (mkR s) S0 ⊆ insert (mkR s) (insert v (insert u S0)) := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp0
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp0))
    exact le_trans (hh.poly.mono hsub) (le_trans hr_le (le_trans hv_le hu_le))
  -- Combine `mkR s₁` and `mkR s₂` at zero cost into `S0`:
  have hr1_le : h (insert (mkR s₁) S0) ≤ h S0 := hr_zero_cost s₁ hs1_0 hs1_1 hs1_inv hs1_inv2
  have hr2_le : h (insert (mkR s₂) S0) ≤ h S0 := hr_zero_cost s₂ hs2_0 hs2_1 hs2_inv hs2_inv2
  let S12 : Finset (AG3Pt K) := insert (mkR s₁) (insert (mkR s₂) S0)
  have hS12_le : h S12 ≤ h S0 := by
    have hs := hh.poly.submod (insert (mkR s₁) S0) (insert (mkR s₂) S0)
    have hu : insert (mkR s₁) S0 ∪ insert (mkR s₂) S0 = S12 := by
      ext p; simp only [S12, Finset.mem_union, Finset.mem_insert]; tauto
    have hi : S0 ⊆ insert (mkR s₁) S0 ∩ insert (mkR s₂) S0 := by
      intro p hp; exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hp, Finset.mem_insert_of_mem hp⟩
    rw [hu] at hs
    linarith [hh.poly.mono hi]
  -- Verify `dot4 (mkR s₁) (mkR s₂) = 0`:
  have hr12_orth : dot4 (mkR s₁) (mkR s₂) = 0 := by
    dsimp only [mkR]
    rw [dot4_affComb_left, dot4_affComb_right, dot4_affComb_right,
      dot4_self, dot4_self, hxw0, dot4_comm w₀ x, hxw0, h1c_r s₁ hs1_inv, h1c_r s₂ hs2_inv]
    have hnum : (1 + s₁) * (1 + s₂) + (b * s₁) * (b * s₂) = 0 := by
      have hfac : (1 + s₁) * (1 + s₂) + (b * s₁) * (b * s₂) =
          (1 + s₁) + (1 + b12 * s₁) * s₂ := by
        rw [hb12_eq]; ring
      rw [hfac]
      dsimp only [s₂]
      have h1 : (1 + b12 * s₁) * ((1 + s₁) * (1 + b12 * s₁)⁻¹) = 1 + s₁ := by
        calc (1 + b12 * s₁) * ((1 + s₁) * (1 + b12 * s₁)⁻¹)
            = (1 + s₁) * ((1 + b12 * s₁) * (1 + b12 * s₁)⁻¹) := by ring
          _ = 1 + s₁ := by rw [mul_inv_cancel₀ hden1, mul_one]
      rw [h1, char2_add_self]
    have hrew : (1 + s₁) * (1 + (1 + b) * s₁)⁻¹ *
          ((1 + s₂) * (1 + (1 + b) * s₂)⁻¹ * 1 + b * s₂ * (1 + (1 + b) * s₂)⁻¹ * 0) +
        b * s₁ * (1 + (1 + b) * s₁)⁻¹ *
          ((1 + s₂) * (1 + (1 + b) * s₂)⁻¹ * 0 + b * s₂ * (1 + (1 + b) * s₂)⁻¹ * 1) =
        ((1 + s₁) * (1 + s₂) + (b * s₁) * (b * s₂)) *
          ((1 + (1 + b) * s₁)⁻¹ * (1 + (1 + b) * s₂)⁻¹) := by ring
    rw [hrew, hnum, zero_mul]
  -- Add `w₀ ∈ hyp w ∩ hyp z` at zero cost!
  have hw0_le : h (insert w₀ S12) ≤ h S12 := by
    refine hh.zero_cost_in_orth_inter hwz hz_nn (hr_mem_Lz s₁) (hr_mem_Lz s₂)
      (Finset.mem_inter.mpr ⟨(mem_hyp_iff _ _).mpr hww0, (mem_hyp_iff _ _).mpr hzw0⟩)
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (hh.orth_pair_eq_two hr12_orth)
  have htrip_sub : ({x, z, w₀} : Finset (AG3Pt K)) ⊆ insert w₀ S12 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simp [S0])))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simp [S0])))
    · exact Finset.mem_insert_self _ _
  have h3_le : 3 ≤ h S0 := by
    have ht3 : h {x, z, w₀} = 3 := hh.orth_triple_eq_three hxz hxw0 hzw0
    have hmono := hh.poly.mono htrip_sub
    rw [ht3] at hmono
    exact le_trans hmono (le_trans hw0_le hS12_le)
  have hS0_le : h S0 ≤ h {x, y} + 1 := by
    have hs := hh.poly.submod {x, y} {z}
    have hu : ({x, y} : Finset (AG3Pt K)) ∪ {z} = S0 := by
      ext p; simp only [S0, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by rcases h with (rfl | rfl) | rfl <;> simp,
        fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
    rw [hu, hh.singleton_eq_one z] at hs
    have hnn := hh.poly.nonneg ({x, y} ∩ {z})
    linarith only [hs, hnn]
  have hle2 : h {x, y} ≤ 2 := by
    have h1 := hh.le_card {x, y}
    have h2 : ({x, y} : Finset (AG3Pt K)).card ≤ 2 :=
      le_trans (Finset.card_insert_le _ _) (by simp)
    have h3 : (({x, y} : Finset (AG3Pt K)).card : ℝ) ≤ 2 := by exact_mod_cast h2
    linarith only [h1, h3]
  linarith only [h3_le, hS0_le, hle2]

/-- Normal vector `hypNormal u = (u₁ + u₄, u₂ + u₄, u₃ + u₄)` satisfying
`dot4 u w = dot3 (hypNormal u) w + coord4 u`. -/
def hypNormal (u : AG3Pt K) : AG3Pt K :=
  (u.1 + coord4 u, u.2.1 + coord4 u, u.2.2 + coord4 u)

lemma dot4_eq_dot3_hypNormal (u w : AG3Pt K) :
    dot4 u w = dot3 (hypNormal u) w + coord4 u := by
  rcases u with ⟨u1, u2, u3⟩; rcases w with ⟨w1, w2, w3⟩
  simp only [dot4, dot3, hypNormal, coord4]; ring

lemma dirSum_hypNormal (u : AG3Pt K) : dirSum (hypNormal u) = 1 := by
  rcases u with ⟨u1, u2, u3⟩
  simp only [dirSum, hypNormal, coord4]
  have h : u1 + (1 + u1 + u2 + u3) + (u2 + (1 + u1 + u2 + u3)) + (u3 + (1 + u1 + u2 + u3)) =
      1 + (2 : K) * (1 + 2 * u1 + 2 * u2 + 2 * u3) := by ring
  rw [h, char2_two_eq_zero, zero_mul, add_zero]

lemma cross3_hypNormal_ne_zero {u v : AG3Pt K} (hnm : ¬ IsMissingDir (vadd u v)) :
    cross3 (hypNormal u) (hypNormal v) ≠ (0, 0, 0) := by
  intro hc0
  have hc1 : (cross3 (hypNormal u) (hypNormal v)).1 = 0 := congrArg Prod.fst hc0
  have hc2 : (cross3 (hypNormal u) (hypNormal v)).2.1 = 0 := congrArg (fun p => p.2.1) hc0
  have hc3 : (cross3 (hypNormal u) (hypNormal v)).2.2 = 0 := congrArg (fun p => p.2.2) hc0
  have hdu := dirSum_hypNormal u
  have hdv := dirSum_hypNormal v
  set nu := hypNormal u
  set nv := hypNormal v
  have heq1 : nu.1 = nv.1 := by
    rw [← char2_add_eq_zero_iff]
    have h1 : nu.1 + nv.1 = nu.1 * dirSum nv + nv.1 * dirSum nu := by rw [hdv, hdu, mul_one, mul_one]
    have h2 : nu.1 * dirSum nv + nv.1 * dirSum nu =
        (cross3 nu nv).2.2 + (cross3 nu nv).2.1 + (2 : K) * (nu.1 * nv.1) := by
      simp only [dirSum, cross3]; ring
    rw [h1, h2, hc3, hc2, char2_two_eq_zero, zero_mul, add_zero, add_zero]
  have heq2 : nu.2.1 = nv.2.1 := by
    rw [← char2_add_eq_zero_iff]
    have h1 : nu.2.1 + nv.2.1 = nu.2.1 * dirSum nv + nv.2.1 * dirSum nu := by
      rw [hdv, hdu, mul_one, mul_one]
    have h2 : nu.2.1 * dirSum nv + nv.2.1 * dirSum nu =
        (cross3 nu nv).2.2 + (cross3 nu nv).1 + (2 : K) * (nu.2.1 * nv.2.1) := by
      simp only [dirSum, cross3]; ring
    rw [h1, h2, hc3, hc1, char2_two_eq_zero, zero_mul, add_zero, add_zero]
  have heq3 : nu.2.2 = nv.2.2 := by
    rw [← char2_add_eq_zero_iff]
    have h1 : nu.2.2 + nv.2.2 = nu.2.2 * dirSum nv + nv.2.2 * dirSum nu := by
      rw [hdv, hdu, mul_one, mul_one]
    have h2 : nu.2.2 * dirSum nv + nv.2.2 * dirSum nu =
        (cross3 nu nv).2.1 + (cross3 nu nv).1 + (2 : K) * (nu.2.2 * nv.2.2) := by
      simp only [dirSum, cross3]; ring
    rw [h1, h2, hc2, hc1, char2_two_eq_zero, zero_mul, add_zero, add_zero]
  have h12 : u.1 + v.1 = u.2.1 + v.2.1 := by
    have h1 : u.1 + v.1 = coord4 u + coord4 v := by
      have := congrArg (· + v.1 + coord4 u) heq1
      dsimp only [nu, nv, hypNormal] at this
      have hL : u.1 + coord4 u + v.1 + coord4 u = u.1 + v.1 + (2 : K) * coord4 u := by ring
      have hR : v.1 + coord4 v + v.1 + coord4 u = coord4 u + coord4 v + (2 : K) * v.1 := by ring
      rw [hL, hR] at this
      simpa only [char2_two_eq_zero, zero_mul, add_zero] using this
    have h2 : u.2.1 + v.2.1 = coord4 u + coord4 v := by
      have := congrArg (· + v.2.1 + coord4 u) heq2
      dsimp only [nu, nv, hypNormal] at this
      have hL : u.2.1 + coord4 u + v.2.1 + coord4 u = u.2.1 + v.2.1 + (2 : K) * coord4 u := by ring
      have hR : v.2.1 + coord4 v + v.2.1 + coord4 u = coord4 u + coord4 v + (2 : K) * v.2.1 := by ring
      rw [hL, hR] at this
      simpa only [char2_two_eq_zero, zero_mul, add_zero] using this
    exact h1.trans h2.symm
  have h23 : u.2.1 + v.2.1 = u.2.2 + v.2.2 := by
    have h2 : u.2.1 + v.2.1 = coord4 u + coord4 v := by
      have := congrArg (· + v.2.1 + coord4 u) heq2
      dsimp only [nu, nv, hypNormal] at this
      have hL : u.2.1 + coord4 u + v.2.1 + coord4 u = u.2.1 + v.2.1 + (2 : K) * coord4 u := by ring
      have hR : v.2.1 + coord4 v + v.2.1 + coord4 u = coord4 u + coord4 v + (2 : K) * v.2.1 := by ring
      rw [hL, hR] at this
      simpa only [char2_two_eq_zero, zero_mul, add_zero] using this
    have h3 : u.2.2 + v.2.2 = coord4 u + coord4 v := by
      have := congrArg (· + v.2.2 + coord4 u) heq3
      dsimp only [nu, nv, hypNormal] at this
      have hL : u.2.2 + coord4 u + v.2.2 + coord4 u = u.2.2 + v.2.2 + (2 : K) * coord4 u := by ring
      have hR : v.2.2 + coord4 v + v.2.2 + coord4 u = coord4 u + coord4 v + (2 : K) * v.2.2 := by ring
      rw [hL, hR] at this
      simpa only [char2_two_eq_zero, zero_mul, add_zero] using this
    exact h2.trans h3.symm
  exact hnm ⟨h12, h23⟩

/-- If `¬ IsMissingDir (vadd u v)`, then `hyp u ∩ hyp v` is an affine line `affLine p₀ d`
with `d ≠ (0, 0, 0)`, hence has exact cardinality `|K|`. -/
lemma hyp_inter_eq_affLine {u v : AG3Pt K} (hnm : ¬ IsMissingDir (vadd u v)) :
    ∃ p₀ d : AG3Pt K, d ≠ (0, 0, 0) ∧ hyp u ∩ hyp v = affLine p₀ d := by
  set nu := hypNormal u
  set nv := hypNormal v
  set d := cross3 nu nv
  have hd_ne : d ≠ (0, 0, 0) := cross3_hypNormal_ne_zero hnm
  have hdu : dot3 nu d = 0 := dot3_cross3_left nu nv
  have hdv : dot3 nv d = 0 := dot3_cross3_right nu nv
  -- Helper: given a particular solution `p₀ ∈ hyp u ∩ hyp v`, prove `hyp u ∩ hyp v = affLine p₀ d`!
  have hfrom_sol : ∀ p₀ : AG3Pt K, dot4 u p₀ = 0 → dot4 v p₀ = 0 →
      hyp u ∩ hyp v = affLine p₀ d := by
    intro p₀ hup0 hvp0
    ext w
    simp only [Finset.mem_inter, mem_hyp_iff, affLine, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨huw, hvw⟩
      have h1 : dot3 nu (vadd w p₀) = 0 := by
        rw [dot3_vadd_right]
        have hu1 := dot4_eq_dot3_hypNormal u w
        have hu2 := dot4_eq_dot3_hypNormal u p₀
        rw [huw] at hu1; rw [hup0] at hu2
        have hsum := congrArg₂ (· + ·) hu1 hu2
        rw [zero_add] at hsum
        have hR : dot3 nu w + coord4 u + (dot3 nu p₀ + coord4 u) =
            dot3 nu w + dot3 nu p₀ + (2 : K) * coord4 u := by ring
        rw [hR, char2_two_eq_zero, zero_mul, add_zero] at hsum
        exact hsum.symm
      have h2 : dot3 nv (vadd w p₀) = 0 := by
        rw [dot3_vadd_right]
        have hv1 := dot4_eq_dot3_hypNormal v w
        have hv2 := dot4_eq_dot3_hypNormal v p₀
        rw [hvw] at hv1; rw [hvp0] at hv2
        have hsum := congrArg₂ (· + ·) hv1 hv2
        rw [zero_add] at hsum
        have hR : dot3 nv w + coord4 v + (dot3 nv p₀ + coord4 v) =
            dot3 nv w + dot3 nv p₀ + (2 : K) * coord4 v := by ring
        rw [hR, char2_two_eq_zero, zero_mul, add_zero] at hsum
        exact hsum.symm
      -- Show `vadd w p₀ = t • d` by picking a nonzero coordinate of `d`:
      set δ := vadd w p₀
      have hvec_from_t : ∀ t : K, δ = vsmul t d → ∃ t0 : K, vadd p₀ (vsmul t0 d) = w := by
        intro t ht
        refine ⟨t, ?_⟩
        rw [← ht]; dsimp only [δ]; rw [vadd_comm w p₀, ← vadd_assoc, vadd_self, zero_vadd]
      by_cases hd3 : d.2.2 ≠ 0
      · refine hvec_from_t (δ.2.2 * d.2.2⁻¹) ?_
        -- Set `e := vadd δ (vsmul (δ.2.2 * d.2.2⁻¹) d)`: its 3rd coord is 0 and `dot3 nu e = dot3 nv e = 0`!
        let t := δ.2.2 * d.2.2⁻¹
        let e := vadd δ (vsmul t d)
        have he3 : e.2.2 = 0 := by
          dsimp only [e, vadd, vsmul, t]
          rw [mul_assoc, inv_mul_cancel₀ hd3, mul_one, char2_add_self]
        have heu : dot3 nu e = 0 := by
          rw [dot3_vadd_right, dot3_vsmul_right, h1, hdu, mul_zero, add_zero]
        have hev : dot3 nv e = 0 := by
          rw [dot3_vadd_right, dot3_vsmul_right, h2, hdv, mul_zero, add_zero]
        simp only [dot3, he3, mul_zero, add_zero] at heu hev
        have he1 : e.1 = 0 := by
          have hcomb : d.2.2 * e.1 = nv.2.1 * (nu.1 * e.1 + nu.2.1 * e.2.1) +
              nu.2.1 * (nv.1 * e.1 + nv.2.1 * e.2.1) := by
            have h0 : nv.2.1 * (nu.1 * e.1 + nu.2.1 * e.2.1) +
                nu.2.1 * (nv.1 * e.1 + nv.2.1 * e.2.1) =
                (nu.1 * nv.2.1 + nu.2.1 * nv.1) * e.1 + (2 : K) * (nu.2.1 * nv.2.1 * e.2.1) := by ring
            rw [h0, char2_two_eq_zero, zero_mul, add_zero]; rfl
          rw [heu, hev, mul_zero, mul_zero, add_zero] at hcomb
          exact (mul_eq_zero.mp hcomb).resolve_left hd3
        have he2 : e.2.1 = 0 := by
          have hcomb : d.2.2 * e.2.1 = nu.1 * (nv.1 * e.1 + nv.2.1 * e.2.1) +
              nv.1 * (nu.1 * e.1 + nu.2.1 * e.2.1) := by
            have h0 : nu.1 * (nv.1 * e.1 + nv.2.1 * e.2.1) +
                nv.1 * (nu.1 * e.1 + nu.2.1 * e.2.1) =
                (nu.1 * nv.2.1 + nu.2.1 * nv.1) * e.2.1 + (2 : K) * (nu.1 * nv.1 * e.1) := by ring
            rw [h0, char2_two_eq_zero, zero_mul, add_zero]; rfl
          rw [heu, hev, mul_zero, mul_zero, add_zero] at hcomb
          exact (mul_eq_zero.mp hcomb).resolve_left hd3
        have he0 : e = (0, 0, 0) := by
          rcases e with ⟨e1, e2, e3⟩; dsimp only at he1 he2 he3; rw [he1, he2, he3]
        exact (vadd_eq_zero_iff δ (vsmul t d)).mp he0
      · push_neg at hd3
        by_cases hd2 : d.2.1 ≠ 0
        · refine hvec_from_t (δ.2.1 * d.2.1⁻¹) ?_
          let t := δ.2.1 * d.2.1⁻¹
          let e := vadd δ (vsmul t d)
          have he2 : e.2.1 = 0 := by
            dsimp only [e, vadd, vsmul, t]
            rw [mul_assoc, inv_mul_cancel₀ hd2, mul_one, char2_add_self]
          have heu : dot3 nu e = 0 := by
            rw [dot3_vadd_right, dot3_vsmul_right, h1, hdu, mul_zero, add_zero]
          have hev : dot3 nv e = 0 := by
            rw [dot3_vadd_right, dot3_vsmul_right, h2, hdv, mul_zero, add_zero]
          simp only [dot3, he2, mul_zero, add_zero] at heu hev
          have he1 : e.1 = 0 := by
            have hcomb : d.2.1 * e.1 = nu.2.2 * (nv.1 * e.1 + nv.2.2 * e.2.2) +
                nv.2.2 * (nu.1 * e.1 + nu.2.2 * e.2.2) := by
              have h0 : nu.2.2 * (nv.1 * e.1 + nv.2.2 * e.2.2) +
                  nv.2.2 * (nu.1 * e.1 + nu.2.2 * e.2.2) =
                  (nu.2.2 * nv.1 + nu.1 * nv.2.2) * e.1 + (2 : K) * (nu.2.2 * nv.2.2 * e.2.2) := by ring
              rw [h0, char2_two_eq_zero, zero_mul, add_zero]; rfl
            rw [heu, hev, mul_zero, mul_zero, add_zero] at hcomb
            exact (mul_eq_zero.mp hcomb).resolve_left hd2
          have he3 : e.2.2 = 0 := by
            have hcomb : d.2.1 * e.2.2 = nv.1 * (nu.1 * e.1 + nu.2.2 * e.2.2) +
                nu.1 * (nv.1 * e.1 + nv.2.2 * e.2.2) := by
              have h0 : nv.1 * (nu.1 * e.1 + nu.2.2 * e.2.2) +
                  nu.1 * (nv.1 * e.1 + nv.2.2 * e.2.2) =
                  (nu.2.2 * nv.1 + nu.1 * nv.2.2) * e.2.2 + (2 : K) * (nu.1 * nv.1 * e.1) := by ring
              rw [h0, char2_two_eq_zero, zero_mul, add_zero]; rfl
            rw [heu, hev, mul_zero, mul_zero, add_zero] at hcomb
            exact (mul_eq_zero.mp hcomb).resolve_left hd2
          have he0 : e = (0, 0, 0) := by
            rcases e with ⟨e1, e2, e3⟩; dsimp only at he1 he2 he3; rw [he1, he2, he3]
          exact (vadd_eq_zero_iff δ (vsmul t d)).mp he0
        · push_neg at hd2
          have hd1 : d.1 ≠ 0 := by
            intro h0; apply hd_ne
            rcases d with ⟨d1, d2, d3⟩; dsimp only at h0 hd2 hd3; rw [h0, hd2, hd3]
          refine hvec_from_t (δ.1 * d.1⁻¹) ?_
          let t := δ.1 * d.1⁻¹
          let e := vadd δ (vsmul t d)
          have he1 : e.1 = 0 := by
            dsimp only [e, vadd, vsmul, t]
            rw [mul_assoc, inv_mul_cancel₀ hd1, mul_one, char2_add_self]
          have heu : dot3 nu e = 0 := by
            rw [dot3_vadd_right, dot3_vsmul_right, h1, hdu, mul_zero, add_zero]
          have hev : dot3 nv e = 0 := by
            rw [dot3_vadd_right, dot3_vsmul_right, h2, hdv, mul_zero, add_zero]
          simp only [dot3, he1, mul_zero, zero_add] at heu hev
          have he2 : e.2.1 = 0 := by
            have hcomb : d.1 * e.2.1 = nv.2.2 * (nu.2.1 * e.2.1 + nu.2.2 * e.2.2) +
                nu.2.2 * (nv.2.1 * e.2.1 + nv.2.2 * e.2.2) := by
              have h0 : nv.2.2 * (nu.2.1 * e.2.1 + nu.2.2 * e.2.2) +
                  nu.2.2 * (nv.2.1 * e.2.1 + nv.2.2 * e.2.2) =
                  (nu.2.1 * nv.2.2 + nu.2.2 * nv.2.1) * e.2.1 + (2 : K) * (nu.2.2 * nv.2.2 * e.2.2) := by ring
              rw [h0, char2_two_eq_zero, zero_mul, add_zero]; rfl
            rw [heu, hev, mul_zero, mul_zero, add_zero] at hcomb
            exact (mul_eq_zero.mp hcomb).resolve_left hd1
          have he3 : e.2.2 = 0 := by
            have hcomb : d.1 * e.2.2 = nu.2.1 * (nv.2.1 * e.2.1 + nv.2.2 * e.2.2) +
                nv.2.1 * (nu.2.1 * e.2.1 + nu.2.2 * e.2.2) := by
              have h0 : nu.2.1 * (nv.2.1 * e.2.1 + nv.2.2 * e.2.2) +
                  nv.2.1 * (nu.2.1 * e.2.1 + nu.2.2 * e.2.2) =
                  (nu.2.1 * nv.2.2 + nu.2.2 * nv.2.1) * e.2.2 + (2 : K) * (nu.2.1 * nv.2.1 * e.2.1) := by ring
              rw [h0, char2_two_eq_zero, zero_mul, add_zero]; rfl
            rw [heu, hev, mul_zero, mul_zero, add_zero] at hcomb
            exact (mul_eq_zero.mp hcomb).resolve_left hd1
          have he0 : e = (0, 0, 0) := by
            rcases e with ⟨e1, e2, e3⟩; dsimp only at he1 he2 he3; rw [he1, he2, he3]
          exact (vadd_eq_zero_iff δ (vsmul t d)).mp he0
    · rintro ⟨t, rfl⟩
      constructor
      · rw [dot4_eq_dot3_hypNormal, dot3_vadd_right, dot3_vsmul_right, hdu, mul_zero, add_zero]
        rw [← dot4_eq_dot3_hypNormal]; exact hup0
      · rw [dot4_eq_dot3_hypNormal, dot3_vadd_right, dot3_vsmul_right, hdv, mul_zero, add_zero]
        rw [← dot4_eq_dot3_hypNormal]; exact hvp0
  -- Construct an explicit particular solution `p₀` depending on which coordinate of `d` is nonzero:
  by_cases hd3 : d.2.2 ≠ 0
  · let p₀ : AG3Pt K := ((coord4 u * nv.2.1 + coord4 v * nu.2.1) * d.2.2⁻¹,
      (nu.1 * coord4 v + nv.1 * coord4 u) * d.2.2⁻¹, 0)
    refine ⟨p₀, d, hd_ne, hfrom_sol p₀ ?_ ?_⟩
    · rw [dot4_eq_dot3_hypNormal]
      simp only [dot3, p₀, mul_zero, add_zero]
      have h0 : nu.1 * ((coord4 u * nv.2.1 + coord4 v * nu.2.1) * d.2.2⁻¹) +
          nu.2.1 * ((nu.1 * coord4 v + nv.1 * coord4 u) * d.2.2⁻¹) + coord4 u =
          coord4 u * (d.2.2 * d.2.2⁻¹ + 1) + (2 : K) * (nu.1 * nu.2.1 * coord4 v * d.2.2⁻¹) := by
        change nu.1 * ((coord4 u * nv.2.1 + coord4 v * nu.2.1) * d.2.2⁻¹) +
          nu.2.1 * ((nu.1 * coord4 v + nv.1 * coord4 u) * d.2.2⁻¹) + coord4 u =
          coord4 u * ((nu.1 * nv.2.1 + nu.2.1 * nv.1) * d.2.2⁻¹ + 1) +
          (2 : K) * (nu.1 * nu.2.1 * coord4 v * d.2.2⁻¹)
        ring
      rw [h0, mul_inv_cancel₀ hd3, char2_add_self, mul_zero, char2_two_eq_zero, zero_mul, add_zero]
    · rw [dot4_eq_dot3_hypNormal]
      simp only [dot3, p₀, mul_zero, add_zero]
      have h0 : nv.1 * ((coord4 u * nv.2.1 + coord4 v * nu.2.1) * d.2.2⁻¹) +
          nv.2.1 * ((nu.1 * coord4 v + nv.1 * coord4 u) * d.2.2⁻¹) + coord4 v =
          coord4 v * (d.2.2 * d.2.2⁻¹ + 1) + (2 : K) * (nv.1 * nv.2.1 * coord4 u * d.2.2⁻¹) := by
        change nv.1 * ((coord4 u * nv.2.1 + coord4 v * nu.2.1) * d.2.2⁻¹) +
          nv.2.1 * ((nu.1 * coord4 v + nv.1 * coord4 u) * d.2.2⁻¹) + coord4 v =
          coord4 v * ((nu.1 * nv.2.1 + nu.2.1 * nv.1) * d.2.2⁻¹ + 1) +
          (2 : K) * (nv.1 * nv.2.1 * coord4 u * d.2.2⁻¹)
        ring
      rw [h0, mul_inv_cancel₀ hd3, char2_add_self, mul_zero, char2_two_eq_zero, zero_mul, add_zero]
  · push_neg at hd3
    by_cases hd2 : d.2.1 ≠ 0
    · let p₀ : AG3Pt K := ((nu.2.2 * coord4 v + nv.2.2 * coord4 u) * d.2.1⁻¹, 0,
        (nv.1 * coord4 u + nu.1 * coord4 v) * d.2.1⁻¹)
      refine ⟨p₀, d, hd_ne, hfrom_sol p₀ ?_ ?_⟩
      · rw [dot4_eq_dot3_hypNormal]
        simp only [dot3, p₀, mul_zero, add_zero]
        have h0 : nu.1 * ((nu.2.2 * coord4 v + nv.2.2 * coord4 u) * d.2.1⁻¹) +
            nu.2.2 * ((nv.1 * coord4 u + nu.1 * coord4 v) * d.2.1⁻¹) + coord4 u =
            coord4 u * (d.2.1 * d.2.1⁻¹ + 1) + (2 : K) * (nu.1 * nu.2.2 * coord4 v * d.2.1⁻¹) := by
          change nu.1 * ((nu.2.2 * coord4 v + nv.2.2 * coord4 u) * d.2.1⁻¹) +
            nu.2.2 * ((nv.1 * coord4 u + nu.1 * coord4 v) * d.2.1⁻¹) + coord4 u =
            coord4 u * ((nu.2.2 * nv.1 + nu.1 * nv.2.2) * d.2.1⁻¹ + 1) +
            (2 : K) * (nu.1 * nu.2.2 * coord4 v * d.2.1⁻¹)
          ring
        rw [h0, mul_inv_cancel₀ hd2, char2_add_self, mul_zero, char2_two_eq_zero, zero_mul, add_zero]
      · rw [dot4_eq_dot3_hypNormal]
        simp only [dot3, p₀, mul_zero, add_zero]
        have h0 : nv.1 * ((nu.2.2 * coord4 v + nv.2.2 * coord4 u) * d.2.1⁻¹) +
            nv.2.2 * ((nv.1 * coord4 u + nu.1 * coord4 v) * d.2.1⁻¹) + coord4 v =
            coord4 v * (d.2.1 * d.2.1⁻¹ + 1) + (2 : K) * (nv.1 * nv.2.2 * coord4 u * d.2.1⁻¹) := by
          change nv.1 * ((nu.2.2 * coord4 v + nv.2.2 * coord4 u) * d.2.1⁻¹) +
            nv.2.2 * ((nv.1 * coord4 u + nu.1 * coord4 v) * d.2.1⁻¹) + coord4 v =
            coord4 v * ((nu.2.2 * nv.1 + nu.1 * nv.2.2) * d.2.1⁻¹ + 1) +
            (2 : K) * (nv.1 * nv.2.2 * coord4 u * d.2.1⁻¹)
          ring
        rw [h0, mul_inv_cancel₀ hd2, char2_add_self, mul_zero, char2_two_eq_zero, zero_mul, add_zero]
    · push_neg at hd2
      have hd1 : d.1 ≠ 0 := by
        intro h0; apply hd_ne
        rcases d with ⟨d1, d2, d3⟩; dsimp only at h0 hd2 hd3; rw [h0, hd2, hd3]
      let p₀ : AG3Pt K := (0, (coord4 u * nv.2.2 + coord4 v * nu.2.2) * d.1⁻¹,
        (nu.2.1 * coord4 v + nv.2.1 * coord4 u) * d.1⁻¹)
      refine ⟨p₀, d, hd_ne, hfrom_sol p₀ ?_ ?_⟩
      · rw [dot4_eq_dot3_hypNormal]
        simp only [dot3, p₀, mul_zero, zero_add]
        have h0 : nu.2.1 * ((coord4 u * nv.2.2 + coord4 v * nu.2.2) * d.1⁻¹) +
            nu.2.2 * ((nu.2.1 * coord4 v + nv.2.1 * coord4 u) * d.1⁻¹) + coord4 u =
            coord4 u * (d.1 * d.1⁻¹ + 1) + (2 : K) * (nu.2.1 * nu.2.2 * coord4 v * d.1⁻¹) := by
          change nu.2.1 * ((coord4 u * nv.2.2 + coord4 v * nu.2.2) * d.1⁻¹) +
            nu.2.2 * ((nu.2.1 * coord4 v + nv.2.1 * coord4 u) * d.1⁻¹) + coord4 u =
            coord4 u * ((nu.2.1 * nv.2.2 + nu.2.2 * nv.2.1) * d.1⁻¹ + 1) +
            (2 : K) * (nu.2.1 * nu.2.2 * coord4 v * d.1⁻¹)
          ring
        rw [h0, mul_inv_cancel₀ hd1, char2_add_self, mul_zero, char2_two_eq_zero, zero_mul, add_zero]
      · rw [dot4_eq_dot3_hypNormal]
        simp only [dot3, p₀, mul_zero, zero_add]
        have h0 : nv.2.1 * ((coord4 u * nv.2.2 + coord4 v * nu.2.2) * d.1⁻¹) +
            nv.2.2 * ((nu.2.1 * coord4 v + nv.2.1 * coord4 u) * d.1⁻¹) + coord4 v =
            coord4 v * (d.1 * d.1⁻¹ + 1) + (2 : K) * (nv.2.1 * nv.2.2 * coord4 u * d.1⁻¹) := by
          change nv.2.1 * ((coord4 u * nv.2.2 + coord4 v * nu.2.2) * d.1⁻¹) +
            nv.2.2 * ((nu.2.1 * coord4 v + nv.2.1 * coord4 u) * d.1⁻¹) + coord4 v =
            coord4 v * ((nu.2.1 * nv.2.2 + nu.2.2 * nv.2.1) * d.1⁻¹ + 1) +
            (2 : K) * (nv.2.1 * nv.2.2 * coord4 u * d.1⁻¹)
          ring
        rw [h0, mul_inv_cancel₀ hd1, char2_add_self, mul_zero, char2_two_eq_zero, zero_mul, add_zero]

lemma card_affLine {p d : AG3Pt K} (hd : d ≠ (0, 0, 0)) :
    (affLine p d).card = Fintype.card K := by
  dsimp only [affLine]
  rw [Finset.card_image_of_injective]
  · simp
  · intro t1 t2 heq
    have h1 := congrArg (vadd p) heq
    rw [← vadd_assoc, vadd_self, zero_vadd, ← vadd_assoc, vadd_self, zero_vadd] at h1
    have h2 : vsmul (t1 + t2) d = (0, 0, 0) := by
      rw [add_vsmul, h1, vadd_self]
    by_contra hne
    have ht0 : t1 + t2 ≠ 0 := fun h => hne ((char2_add_eq_zero_iff t1 t2).mp h)
    have h3 := congrArg (vsmul (t1 + t2)⁻¹) h2
    rw [vsmul_vsmul, inv_mul_cancel₀ ht0, one_vsmul] at h3
    simp only [vsmul, mul_zero] at h3
    exact hd h3

lemma card_hyp_inter {u v : AG3Pt K} (hnm : ¬ IsMissingDir (vadd u v)) :
    (hyp u ∩ hyp v).card = Fintype.card K := by
  rcases hyp_inter_eq_affLine hnm with ⟨p₀, d, hd, heq⟩
  rw [heq, card_affLine hd]

lemma not_isMissingDir_of_mem_hyp {w u v : AG3Pt K} (hu : u ∈ hyp w) (hv : v ∈ hyp w)
    (hne : u ≠ v) : ¬ IsMissingDir (vadd u v) := by
  intro hm
  rcases (isMissingDir_iff _).mp hm with ⟨c, hc⟩
  have hveq : v = vadd u (c, c, c) := by
    have := congrArg (vadd u) hc
    rwa [← vadd_assoc, vadd_self, zero_vadd] at this
  have hwv : dot4 w v = dot4 w u + c := by
    rw [hveq]
    rcases w with ⟨w1, w2, w3⟩; rcases u with ⟨u1, u2, u3⟩
    simp only [dot4, vadd, coord4]
    have h0 : w1 * (u1 + c) + w2 * (u2 + c) + w3 * (u3 + c) +
        (1 + w1 + w2 + w3) * (1 + (u1 + c) + (u2 + c) + (u3 + c)) =
        (w1 * u1 + w2 * u2 + w3 * u3 + (1 + w1 + w2 + w3) * (1 + u1 + u2 + u3)) + c +
        (2 : K) * (c * (1 + 2 * w1 + 2 * w2 + 2 * w3)) := by ring
    rw [h0, char2_two_eq_zero, zero_mul, add_zero]
  rw [(mem_hyp_iff w v).mp hv, (mem_hyp_iff w u).mp hu, zero_add] at hwv
  have hc0 : c = 0 := hwv.symm
  subst hc0
  rw [vadd_zero] at hveq
  exact hne hveq.symm

/-- **Every non-missing pair has `h {u, v} = 2` (`8 ≤ |K|`).** -/
lemma IsAG3DualPoly.nonmissing_pair_eq_two
    (hK8 : 8 ≤ Fintype.card K) {h : Finset (AG3Pt K) → ℝ} (hh : IsAG3DualPoly K h)
    {u v : AG3Pt K} (hnm : ¬ IsMissingDir (vadd u v)) :
    h {u, v} = 2 := by
  have huv_ne : u ≠ v := by intro heq; subst heq; exact hnm (by rw [vadd_self]; exact ⟨rfl, rfl⟩)
  by_cases h0 : dot4 u v = 0
  · exact hh.orth_pair_eq_two h0
  · have hcard : (hyp u ∩ hyp v).card = Fintype.card K := card_hyp_inter hnm
    have hsub : ((hyp u ∩ hyp v) \ ({nuc u, nuc v} : Finset (AG3Pt K))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have h1 : hyp u ∩ hyp v ⊆ {nuc u, nuc v} := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have h2 := Finset.card_le_card h1
      have h3 : ({nuc u, nuc v} : Finset (AG3Pt K)).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (by simp)
      omega
    rcases hsub with ⟨w, hw⟩
    have hw_in := (Finset.mem_sdiff.mp hw).1
    have hw_out := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_out
    have hwu : dot4 w u = 0 := by
      rw [dot4_comm]; exact (mem_hyp_iff u w).mp (Finset.mem_inter.mp hw_in).1
    have hwv : dot4 w v = 0 := by
      rw [dot4_comm]; exact (mem_hyp_iff v w).mp (Finset.mem_inter.mp hw_in).2
    have hu_nn : u ≠ nuc w := fun heq => hw_out.1 (by rw [heq, nuc_invol])
    have hv_nn : v ≠ nuc w := fun heq => hw_out.2 (by rw [heq, nuc_invol])
    by_cases h1 : dot4 u v = 1
    · exact hh.pair_in_hyp_eq_two_of_dot_one hK8 ((mem_hyp_iff w u).mpr hwu)
        ((mem_hyp_iff w v).mpr hwv) hu_nn hv_nn huv_ne h1
    · exact hh.pair_in_hyp_eq_two_of_dot_ne_zero_one hK8 ((mem_hyp_iff w u).mpr hwu)
        ((mem_hyp_iff w v).mpr hwv) hu_nn hv_nn h0 h1

lemma lin_indep_of_cross3_ne_zero {d₁ d₂ : AG3Pt K} (hc : cross3 d₁ d₂ ≠ (0, 0, 0))
    {α β : K} (h0 : vadd (vsmul α d₁) (vsmul β d₂) = (0, 0, 0)) : α = 0 ∧ β = 0 := by
  have h1 : α * d₁.1 + β * d₂.1 = 0 := congrArg Prod.fst h0
  have h2 : α * d₁.2.1 + β * d₂.2.1 = 0 := congrArg (fun p => p.2.1) h0
  have h3 : α * d₁.2.2 + β * d₂.2.2 = 0 := congrArg (fun p => p.2.2) h0
  have hα_c : ∀ c : K, c ∈ ({(cross3 d₁ d₂).1, (cross3 d₁ d₂).2.1, (cross3 d₁ d₂).2.2} : Finset K) →
      α * c = 0 := by
    intro c hc_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
    rcases hc_mem with rfl | rfl | rfl
    · have hcomb : α * (cross3 d₁ d₂).1 = d₂.2.2 * (α * d₁.2.1 + β * d₂.2.1) +
          d₂.2.1 * (α * d₁.2.2 + β * d₂.2.2) := by
        simp only [cross3]
        have : d₂.2.2 * (α * d₁.2.1 + β * d₂.2.1) + d₂.2.1 * (α * d₁.2.2 + β * d₂.2.2) =
            α * (d₁.2.1 * d₂.2.2 + d₁.2.2 * d₂.2.1) + (2 : K) * (β * d₂.2.1 * d₂.2.2) := by ring
        rw [this, char2_two_eq_zero, zero_mul, add_zero]
      rw [hcomb, h2, h3, mul_zero, mul_zero, add_zero]
    · have hcomb : α * (cross3 d₁ d₂).2.1 = d₂.1 * (α * d₁.2.2 + β * d₂.2.2) +
          d₂.2.2 * (α * d₁.1 + β * d₂.1) := by
        simp only [cross3]
        have : d₂.1 * (α * d₁.2.2 + β * d₂.2.2) + d₂.2.2 * (α * d₁.1 + β * d₂.1) =
            α * (d₁.2.2 * d₂.1 + d₁.1 * d₂.2.2) + (2 : K) * (β * d₂.1 * d₂.2.2) := by ring
        rw [this, char2_two_eq_zero, zero_mul, add_zero]
      rw [hcomb, h3, h1, mul_zero, mul_zero, add_zero]
    · have hcomb : α * (cross3 d₁ d₂).2.2 = d₂.2.1 * (α * d₁.1 + β * d₂.1) +
          d₂.1 * (α * d₁.2.1 + β * d₂.2.1) := by
        simp only [cross3]
        have : d₂.2.1 * (α * d₁.1 + β * d₂.1) + d₂.1 * (α * d₁.2.1 + β * d₂.2.1) =
            α * (d₁.1 * d₂.2.1 + d₁.2.1 * d₂.1) + (2 : K) * (β * d₂.1 * d₂.2.1) := by ring
        rw [this, char2_two_eq_zero, zero_mul, add_zero]
      rw [hcomb, h1, h2, mul_zero, mul_zero, add_zero]
  have hβ_c : ∀ c : K, c ∈ ({(cross3 d₁ d₂).1, (cross3 d₁ d₂).2.1, (cross3 d₁ d₂).2.2} : Finset K) →
      β * c = 0 := by
    intro c hc_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
    rcases hc_mem with rfl | rfl | rfl
    · have hcomb : β * (cross3 d₁ d₂).1 = d₁.2.1 * (α * d₁.2.2 + β * d₂.2.2) +
          d₁.2.2 * (α * d₁.2.1 + β * d₂.2.1) := by
        simp only [cross3]
        have : d₁.2.1 * (α * d₁.2.2 + β * d₂.2.2) + d₁.2.2 * (α * d₁.2.1 + β * d₂.2.1) =
            β * (d₁.2.1 * d₂.2.2 + d₁.2.2 * d₂.2.1) + (2 : K) * (α * d₁.2.1 * d₁.2.2) := by ring
        rw [this, char2_two_eq_zero, zero_mul, add_zero]
      rw [hcomb, h3, h2, mul_zero, mul_zero, add_zero]
    · have hcomb : β * (cross3 d₁ d₂).2.1 = d₁.2.2 * (α * d₁.1 + β * d₂.1) +
          d₁.1 * (α * d₁.2.2 + β * d₂.2.2) := by
        simp only [cross3]
        have : d₁.2.2 * (α * d₁.1 + β * d₂.1) + d₁.1 * (α * d₁.2.2 + β * d₂.2.2) =
            β * (d₁.2.2 * d₂.1 + d₁.1 * d₂.2.2) + (2 : K) * (α * d₁.1 * d₁.2.2) := by ring
        rw [this, char2_two_eq_zero, zero_mul, add_zero]
      rw [hcomb, h1, h3, mul_zero, mul_zero, add_zero]
    · have hcomb : β * (cross3 d₁ d₂).2.2 = d₁.1 * (α * d₁.2.1 + β * d₂.2.1) +
          d₁.2.1 * (α * d₁.1 + β * d₂.1) := by
        simp only [cross3]
        have : d₁.1 * (α * d₁.2.1 + β * d₂.2.1) + d₁.2.1 * (α * d₁.1 + β * d₂.1) =
            β * (d₁.1 * d₂.2.1 + d₁.2.1 * d₂.1) + (2 : K) * (α * d₁.1 * d₁.2.1) := by ring
        rw [this, char2_two_eq_zero, zero_mul, add_zero]
      rw [hcomb, h2, h1, mul_zero, mul_zero, add_zero]
  have hex : ∃ c ∈ ({(cross3 d₁ d₂).1, (cross3 d₁ d₂).2.1, (cross3 d₁ d₂).2.2} : Finset K), c ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hc
    rcases hcr : cross3 d₁ d₂ with ⟨c1, c2, c3⟩
    have hc1 : c1 = 0 := by simpa [hcr] using hall c1 (by simp [hcr])
    have hc2 : c2 = 0 := by simpa [hcr] using hall c2 (by simp [hcr])
    have hc3 : c3 = 0 := by simpa [hcr] using hall c3 (by simp [hcr])
    rw [hc1, hc2, hc3]
  rcases hex with ⟨c, hc_mem, hc_nz⟩
  exact ⟨(mul_eq_zero.mp (hα_c c hc_mem)).resolve_right hc_nz,
    (mul_eq_zero.mp (hβ_c c hc_mem)).resolve_right hc_nz⟩

lemma cross3_vsmul_self (t : K) (u : AG3Pt K) : cross3 u (vsmul t u) = (0, 0, 0) := by
  rcases u with ⟨u1, u2, u3⟩
  simp only [cross3, vsmul]
  ext <;> dsimp only
  · have : u2 * (t * u3) + u3 * (t * u2) = (2 : K) * (t * u2 * u3) := by ring
    rw [this, char2_two_eq_zero, zero_mul]
  · have : u3 * (t * u1) + u1 * (t * u3) = (2 : K) * (t * u1 * u3) := by ring
    rw [this, char2_two_eq_zero, zero_mul]
  · have : u1 * (t * u2) + u2 * (t * u1) = (2 : K) * (t * u1 * u2) := by ring
    rw [this, char2_two_eq_zero, zero_mul]

lemma cross3_zero_of_mem_affLine {a b c p₀ d : AG3Pt K}
    (ha : a ∈ affLine p₀ d) (hb : b ∈ affLine p₀ d) (hc : c ∈ affLine p₀ d) :
    cross3 (vadd b a) (vadd c a) = (0, 0, 0) := by
  rcases Finset.mem_image.mp ha with ⟨ta, _, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨tb, _, rfl⟩
  rcases Finset.mem_image.mp hc with ⟨tc, _, rfl⟩
  have hba : vadd (vadd p₀ (vsmul tb d)) (vadd p₀ (vsmul ta d)) = vsmul (tb + ta) d := by
    rw [vadd_comm p₀ (vsmul tb d), vadd_assoc, ← vadd_assoc p₀ p₀, vadd_self, zero_vadd, ← add_vsmul]
  have hca : vadd (vadd p₀ (vsmul tc d)) (vadd p₀ (vsmul ta d)) = vsmul (tc + ta) d := by
    rw [vadd_comm p₀ (vsmul tc d), vadd_assoc, ← vadd_assoc p₀ p₀, vadd_self, zero_vadd, ← add_vsmul]
  rw [hba, hca]
  rcases d with ⟨d1, d2, d3⟩
  simp only [cross3, vsmul]
  ext <;> dsimp only
  · have : (tb + ta) * d2 * ((tc + ta) * d3) + (tb + ta) * d3 * ((tc + ta) * d2) =
        (2 : K) * ((tb + ta) * (tc + ta) * d2 * d3) := by ring
    rw [this, char2_two_eq_zero, zero_mul]
  · have : (tb + ta) * d3 * ((tc + ta) * d1) + (tb + ta) * d1 * ((tc + ta) * d3) =
        (2 : K) * ((tb + ta) * (tc + ta) * d1 * d3) := by ring
    rw [this, char2_two_eq_zero, zero_mul]
  · have : (tb + ta) * d1 * ((tc + ta) * d2) + (tb + ta) * d2 * ((tc + ta) * d1) =
        (2 : K) * ((tb + ta) * (tc + ta) * d1 * d2) := by ring
    rw [this, char2_two_eq_zero, zero_mul]

/-- Helper for non-collinear triple closure in `hyp w \ {nuc w}` when `nuc w` avoids
both lines `a-b` and `a-c`. -/
private lemma IsAG3DualPoly.noncollinear_in_hyp_eq_three_aux
    (hK8 : 8 ≤ Fintype.card K) {h : Finset (AG3Pt K) → ℝ} (hh : IsAG3DualPoly K h)
    {w a b c : AG3Pt K}
    (haw : a ∈ hyp w) (hbw : b ∈ hyp w) (hcw : c ∈ hyp w)
    (ha_nn : a ≠ nuc w)
    (hnc : cross3 (vadd b a) (vadd c a) ≠ (0, 0, 0))
    (hnb : nuc w ∉ affLine a (vadd b a))
    (hnc_l : nuc w ∉ affLine a (vadd c a)) :
    h {a, b, c} = 3 := by
  have hwa : dot4 w a = 0 := (mem_hyp_iff w a).mp haw
  have hwb : dot4 w b = 0 := (mem_hyp_iff w b).mp hbw
  have hwc : dot4 w c = 0 := (mem_hyp_iff w c).mp hcw
  have hab_ne : a ≠ b := by
    intro heq; subst heq; apply hnc; rw [vadd_self]; simp [cross3]
  have hac_ne : a ≠ c := by
    intro heq; subst heq; apply hnc; rw [vadd_self]; simp [cross3]
  rcases orth2_complete hwa ha_nn with ⟨u₀, v₀, hwu0, hwv0, hau0, hav0, hu0v0⟩
  -- For any `p ∈ hyp w \ {a}` with `nuc w ∉ affLine a (vadd p a)`, construct `z ∈ hyp w ∩ hyp a ∩ hyp p`:
  have hmkZ : ∀ p : AG3Pt K, dot4 w p = 0 → p ≠ a → nuc w ∉ affLine a (vadd p a) →
      ∃ z : AG3Pt K, dot4 w z = 0 ∧ dot4 a z = 0 ∧ dot4 p z = 0 ∧ z ≠ nuc w := by
    intro p hwp hpa_ne hnp
    obtain ⟨hp_exp, hp_sum⟩ := orth4_expand hwa hwu0 hwv0 hau0 hav0 hu0v0 p
    set β := dot4 p u₀
    set γ := dot4 p v₀
    have hpw : dot4 p w = 0 := by rw [dot4_comm, hwp]
    rw [hpw, zero_add] at hp_sum
    have hbg : β + γ ≠ 0 := by
      intro h0
      have hpa : dot4 p a = 1 := by
        rw [add_assoc, h0, add_zero] at hp_sum; exact hp_sum
      have hβγ : β = γ := (char2_add_eq_zero_iff β γ).mp h0
      have hβ0 : β ≠ 0 := by
        intro hβeq
        have hγeq : γ = 0 := hβγ.symm.trans hβeq
        rw [hpw, hpa, hβeq, hγeq] at hp_exp
        simp only [zero_vsmul, one_vsmul, zero_vadd, vadd_zero] at hp_exp
        exact hpa_ne hp_exp
      -- Then `p = a + β (u₀ + v₀)`, so `a + β⁻¹ (p + a) = a + u₀ + v₀ = nuc w`!
      have hnw_eq : nuc w = vadd a (vadd u₀ v₀) := by
        obtain ⟨hn_exp, _⟩ := orth4_expand hwa hwu0 hwv0 hau0 hav0 hu0v0 (nuc w)
        have h1 : dot4 (nuc w) w = 0 := by rw [dot4_comm]; exact dot4_nuc_self w
        have h2 : dot4 (nuc w) a = 1 := by rw [dot4_nuc_left, hwa, zero_add]
        have h3 : dot4 (nuc w) u₀ = 1 := by rw [dot4_nuc_left, hwu0, zero_add]
        have h4 : dot4 (nuc w) v₀ = 1 := by rw [dot4_nuc_left, hwv0, zero_add]
        rw [h1, h2, h3, h4] at hn_exp
        simpa [zero_vsmul, one_vsmul, zero_vadd] using hn_exp
      apply hnp
      refine Finset.mem_image.mpr ⟨β⁻¹, Finset.mem_univ _, ?_⟩
      rw [hpw, hpa, ← hβγ] at hp_exp
      simp only [zero_vsmul, one_vsmul, zero_vadd] at hp_exp
      have hpa_v : vadd p a = vsmul β (vadd u₀ v₀) := by
        rw [hp_exp, vadd_comm a, vadd_assoc, vadd_self, vadd_zero, vsmul_vadd]
      rw [hpa_v, vsmul_vsmul, inv_mul_cancel₀ hβ0, one_vsmul, ← hnw_eq]
    let cz : K := γ * (β + γ)⁻¹
    have h1cz : 1 + cz = β * (β + γ)⁻¹ := by
      dsimp only [cz]
      calc 1 + γ * (β + γ)⁻¹ = (β + γ) * (β + γ)⁻¹ + γ * (β + γ)⁻¹ := by rw [mul_inv_cancel₀ hbg]
        _ = (β + (γ + γ)) * (β + γ)⁻¹ := by ring
        _ = β * (β + γ)⁻¹ := by rw [char2_add_self, add_zero]
    let z := vadd (vsmul cz u₀) (vsmul (1 + cz) v₀)
    have hwz : dot4 w z = 0 := by rw [dot4_affComb_right, hwu0, hwv0, mul_zero, mul_zero, add_zero]
    have haz : dot4 a z = 0 := by rw [dot4_affComb_right, hau0, hav0, mul_zero, mul_zero, add_zero]
    have hpz : dot4 p z = 0 := by
      rw [dot4_affComb_right, h1cz]
      dsimp only [cz]
      have h0 : γ * (β + γ)⁻¹ * β + β * (β + γ)⁻¹ * γ =
          (2 : K) * (β * γ * (β + γ)⁻¹) := by ring
      change γ * (β + γ)⁻¹ * β + β * (β + γ)⁻¹ * γ = 0
      rw [h0, char2_two_eq_zero, zero_mul]
    have hznn : z ≠ nuc w := by
      intro heq; rw [heq, dot4_nuc_right, dot4_comm a w, hwa, zero_add] at haz; exact one_ne_zero haz
    exact ⟨z, hwz, haz, hpz, hznn⟩
  rcases hmkZ b hwb hab_ne.symm hnb with ⟨z₁, hwz1, haz1, hbz1, hz1_nn⟩
  rcases hmkZ c hwc hac_ne.symm hnc_l with ⟨z₂, hwz2, haz2, hcz2, hz2_nn⟩
  have hz12_ne : z₁ ≠ z₂ := by
    intro heq; subst heq
    have hnm_wz : ¬ IsMissingDir (vadd w z₁) := by
      intro hm
      rcases (isMissingDir_iff _).mp hm with ⟨k, hk⟩
      have hzeq : z₁ = vadd w (k, k, k) := by
        have := congrArg (vadd w) hk
        rwa [← vadd_assoc, vadd_self, zero_vadd] at this
      have hk1 : k = 1 := by
        have h0 : dot4 w z₁ = dot4 w w + k := by
          rw [hzeq]
          rcases w with ⟨w1, w2, w3⟩
          simp only [dot4, vadd, coord4]
          have h1 : w1 * (w1 + k) + w2 * (w2 + k) + w3 * (w3 + k) +
              (1 + w1 + w2 + w3) * (1 + (w1 + k) + (w2 + k) + (w3 + k)) =
              (w1 * w1 + w2 * w2 + w3 * w3 + (1 + w1 + w2 + w3) * (1 + w1 + w2 + w3)) + k +
              (2 : K) * (k * (1 + 2 * w1 + 2 * w2 + 2 * w3)) := by ring
          rw [h1, char2_two_eq_zero, zero_mul, add_zero]
        rw [hwz1, dot4_self] at h0
        exact ((char2_add_eq_zero_iff 1 k).mp h0.symm).symm
      subst hk1
      exact hz1_nn hzeq
    rcases hyp_inter_eq_affLine hnm_wz with ⟨p₀, d, _, hL⟩
    have haL : a ∈ affLine p₀ d := by
      rw [← hL]; exact Finset.mem_inter.mpr ⟨haw, (mem_hyp_iff _ _).mpr (by rw [dot4_comm]; exact haz1)⟩
    have hbL : b ∈ affLine p₀ d := by
      rw [← hL]; exact Finset.mem_inter.mpr ⟨hbw, (mem_hyp_iff _ _).mpr (by rw [dot4_comm]; exact hbz1)⟩
    have hcL : c ∈ affLine p₀ d := by
      rw [← hL]; exact Finset.mem_inter.mpr ⟨hcw, (mem_hyp_iff _ _).mpr (by rw [dot4_comm]; exact hcz2)⟩
    exact hnc (cross3_zero_of_mem_affLine haL hbL hcL)
  let u₁ := orth3Compl w a z₁
  let u₂ := orth3Compl w a z₂
  let S0 : Finset (AG3Pt K) := {a, b, c}
  have hab_two : h {a, b} = 2 :=
    hh.nonmissing_pair_eq_two hK8 (not_isMissingDir_of_mem_hyp haw hbw hab_ne)
  have hac_two : h {a, c} = 2 :=
    hh.nonmissing_pair_eq_two hK8 (not_isMissingDir_of_mem_hyp haw hcw hac_ne)
  have hu1_le : h (insert u₁ S0) ≤ h S0 := by
    refine hh.zero_cost_in_orth_inter hwz1 hz1_nn ?_ ?_ ?_ (by simp [S0]) (by simp [S0]) hab_two
    · exact Finset.mem_inter.mpr ⟨haw, (mem_hyp_iff _ _).mpr (by rw [dot4_comm]; exact haz1)⟩
    · exact Finset.mem_inter.mpr ⟨hbw, (mem_hyp_iff _ _).mpr (by rw [dot4_comm]; exact hbz1)⟩
    · exact Finset.mem_inter.mpr ⟨(mem_hyp_iff _ _).mpr (dot4_orth3Compl_first hwa hwz1),
        (mem_hyp_iff _ _).mpr (dot4_orth3Compl_third hwz1 haz1)⟩
  have hu2_le : h (insert u₂ (insert u₁ S0)) ≤ h (insert u₁ S0) := by
    refine hh.zero_cost_in_orth_inter hwz2 hz2_nn ?_ ?_ ?_
      (Finset.mem_insert_of_mem (by simp [S0])) (Finset.mem_insert_of_mem (by simp [S0])) hac_two
    · exact Finset.mem_inter.mpr ⟨haw, (mem_hyp_iff _ _).mpr (by rw [dot4_comm]; exact haz2)⟩
    · exact Finset.mem_inter.mpr ⟨hcw, (mem_hyp_iff _ _).mpr (by rw [dot4_comm]; exact hcz2)⟩
    · exact Finset.mem_inter.mpr ⟨(mem_hyp_iff _ _).mpr (dot4_orth3Compl_first hwa hwz2),
        (mem_hyp_iff _ _).mpr (dot4_orth3Compl_third hwz2 haz2)⟩
  have hu12_ne : u₁ ≠ u₂ := by
    intro heq
    have h1 := congrArg nuc heq
    simp only [u₁, u₂, orth3Compl, nuc_invol] at h1
    have h2 := congrArg (vadd (vadd w a)) h1
    simp only [← vadd_assoc, vadd_self, zero_vadd] at h2
    exact hz12_ne h2
  have hu1w : u₁ ∈ hyp w := (mem_hyp_iff _ _).mpr (dot4_orth3Compl_first hwa hwz1)
  have hu2w : u₂ ∈ hyp w := (mem_hyp_iff _ _).mpr (dot4_orth3Compl_first hwa hwz2)
  have hu1a : dot4 a u₁ = 0 := dot4_orth3Compl_second hwa haz1
  have hu2a : dot4 a u₂ = 0 := dot4_orth3Compl_second hwa haz2
  have hu12_two : h {u₁, u₂} = 2 :=
    hh.nonmissing_pair_eq_two hK8 (not_isMissingDir_of_mem_hyp hu1w hu2w hu12_ne)
  have hz1_le : h (insert z₁ (insert u₂ (insert u₁ S0))) ≤ h (insert u₂ (insert u₁ S0)) := by
    refine hh.zero_cost_in_orth_inter hwa ha_nn
      (Finset.mem_inter.mpr ⟨hu1w, (mem_hyp_iff _ _).mpr hu1a⟩)
      (Finset.mem_inter.mpr ⟨hu2w, (mem_hyp_iff _ _).mpr hu2a⟩)
      (Finset.mem_inter.mpr ⟨(mem_hyp_iff _ _).mpr hwz1, (mem_hyp_iff _ _).mpr haz1⟩)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self u₁ S0))
      (Finset.mem_insert_self u₂ _) hu12_two
  have htrip_sub : ({a, u₁, z₁} : Finset (AG3Pt K)) ⊆ insert z₁ (insert u₂ (insert u₁ S0)) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simp [S0])))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · exact Finset.mem_insert_self _ _
  have ht3 : h {a, u₁, z₁} = 3 :=
    hh.orth_triple_eq_three hu1a haz1 (by rw [dot4_comm]; exact dot4_orth3Compl_third hwz1 haz1)
  have hge3 : 3 ≤ h S0 := by linarith [hh.poly.mono htrip_sub]
  have hle3 : h S0 ≤ 3 := by
    have h1 := hh.le_card S0
    have h2 : S0.card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
    have h3 : (S0.card : ℝ) ≤ 3 := by exact_mod_cast h2
    linarith
  linarith

/-- **Non-collinear triple closure inside `hyp w \ {nuc w}` (`8 ≤ |K|`).** -/
lemma IsAG3DualPoly.noncollinear_in_hyp_eq_three
    (hK8 : 8 ≤ Fintype.card K) {h : Finset (AG3Pt K) → ℝ} (hh : IsAG3DualPoly K h)
    {w a b c : AG3Pt K}
    (haw : a ∈ hyp w) (hbw : b ∈ hyp w) (hcw : c ∈ hyp w)
    (ha_nn : a ≠ nuc w) (hb_nn : b ≠ nuc w) (hc_nn : c ≠ nuc w)
    (hnc : cross3 (vadd b a) (vadd c a) ≠ (0, 0, 0)) :
    h {a, b, c} = 3 := by
  by_cases hnb : nuc w ∈ affLine a (vadd b a)
  · -- Then `nuc w` avoids both `affLine c (vadd a c)` and `affLine c (vadd b c)`!
    have hnc_c : cross3 (vadd a c) (vadd b c) ≠ (0, 0, 0) := by
      have heq : cross3 (vadd a c) (vadd b c) = cross3 (vadd b a) (vadd c a) := by
        rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; rcases c with ⟨c1, c2, c3⟩
        simp only [cross3, vadd]
        ext <;> dsimp only
        · exact char2_eq_of_sub (c := c2 * c3 - a2 * a3) (by ring)
        · exact char2_eq_of_sub (c := c1 * c3 - a1 * a3) (by ring)
        · exact char2_eq_of_sub (c := c1 * c2 - a1 * a2) (by ring)
      rwa [heq]
    have hna_c : nuc w ∉ affLine c (vadd a c) := by
      intro hmem
      rcases Finset.mem_image.mp hnb with ⟨t1, _, ht1⟩
      rcases Finset.mem_image.mp hmem with ⟨t2, _, ht2⟩
      have haL : a ∈ affLine a (vadd b a) :=
        Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by rw [zero_vsmul, vadd_zero]⟩
      have hbL : b ∈ affLine a (vadd b a) :=
        Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by rw [one_vsmul, vadd_comm b a, ← vadd_assoc, vadd_self, zero_vadd]⟩
      have ht2_ne : t2 ≠ 1 := by
        intro h1; subst h1
        rw [one_vsmul, vadd_comm a c, ← vadd_assoc, vadd_self, zero_vadd] at ht2
        exact ha_nn ht2
      have hcL : c ∈ affLine a (vadd b a) := by
        have h1t2 : 1 + t2 ≠ 0 := fun h0 => ht2_ne ((char2_add_eq_zero_iff 1 t2).mp h0).symm
        have hc_eq : c = vadd a (vsmul (t1 * (1 + t2)⁻¹) (vadd b a)) := by
          have heq1 : vadd (vsmul (1 + t2) c) (vsmul t2 a) = vadd a (vsmul t1 (vadd b a)) := by
            calc vadd (vsmul (1 + t2) c) (vsmul t2 a)
                = vadd c (vsmul t2 (vadd a c)) := by
                    rw [vsmul_vadd, add_vsmul, one_vsmul, vadd_comm (vsmul t2 a), vadd_assoc]
              _ = nuc w := ht2
              _ = vadd a (vsmul t1 (vadd b a)) := ht1.symm
          have heq2 := congrArg (vadd · (vsmul t2 a)) heq1
          rw [vadd_assoc, vadd_self, vadd_zero] at heq2
          have hR : vadd (vadd a (vsmul t1 (vadd b a))) (vsmul t2 a) =
              vadd (vsmul (1 + t2) a) (vsmul t1 (vadd b a)) := by
            rw [vadd_comm a, vadd_assoc, add_vsmul, one_vsmul, vadd_comm]
          rw [hR] at heq2
          have heq3 := congrArg (vsmul (1 + t2)⁻¹) heq2
          rw [vsmul_vsmul, inv_mul_cancel₀ h1t2, one_vsmul, vsmul_vadd, vsmul_vsmul,
            inv_mul_cancel₀ h1t2, one_vsmul, vsmul_vsmul, mul_comm (1 + t2)⁻¹] at heq3
          exact heq3
        exact Finset.mem_image.mpr ⟨t1 * (1 + t2)⁻¹, Finset.mem_univ _, hc_eq.symm⟩
      exact hnc (cross3_zero_of_mem_affLine haL hbL hcL)
    have hnb_c : nuc w ∉ affLine c (vadd b c) := by
      intro hmem
      rcases Finset.mem_image.mp hnb with ⟨t1, _, ht1⟩
      rcases Finset.mem_image.mp hmem with ⟨t2, _, ht2⟩
      have haL : a ∈ affLine a (vadd b a) :=
        Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by rw [zero_vsmul, vadd_zero]⟩
      have hbL : b ∈ affLine a (vadd b a) :=
        Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by rw [one_vsmul, vadd_comm b a, ← vadd_assoc, vadd_self, zero_vadd]⟩
      have ht2_ne : t2 ≠ 1 := by
        intro h1; subst h1
        rw [one_vsmul, vadd_comm b c, ← vadd_assoc, vadd_self, zero_vadd] at ht2
        exact hb_nn ht2
      have hcL : c ∈ affLine a (vadd b a) := by
        have h1t2 : 1 + t2 ≠ 0 := fun h0 => ht2_ne ((char2_add_eq_zero_iff 1 t2).mp h0).symm
        have hc_eq : c = vadd a (vsmul ((t1 + t2) * (1 + t2)⁻¹) (vadd b a)) := by
          have heq1 : vadd (vsmul (1 + t2) c) (vsmul t2 b) = vadd a (vsmul t1 (vadd b a)) := by
            calc vadd (vsmul (1 + t2) c) (vsmul t2 b)
                = vadd c (vsmul t2 (vadd b c)) := by
                    rw [vsmul_vadd, add_vsmul, one_vsmul, vadd_comm (vsmul t2 b), vadd_assoc]
              _ = nuc w := ht2
              _ = vadd a (vsmul t1 (vadd b a)) := ht1.symm
          have heq2 := congrArg (vadd · (vsmul t2 b)) heq1
          rw [vadd_assoc, vadd_self, vadd_zero] at heq2
          have hR : vadd (vadd a (vsmul t1 (vadd b a))) (vsmul t2 b) =
              vadd (vsmul (1 + t2) a) (vsmul (t1 + t2) (vadd b a)) := by
            ext <;> dsimp only [vadd, vsmul]
            · exact char2_eq_of_sub (c := -(t2 * a.1)) (by ring)
            · exact char2_eq_of_sub (c := -(t2 * a.2.1)) (by ring)
            · exact char2_eq_of_sub (c := -(t2 * a.2.2)) (by ring)
          rw [hR] at heq2
          have heq3 := congrArg (vsmul (1 + t2)⁻¹) heq2
          rw [vsmul_vsmul, inv_mul_cancel₀ h1t2, one_vsmul, vsmul_vadd, vsmul_vsmul,
            inv_mul_cancel₀ h1t2, one_vsmul, vsmul_vsmul, mul_comm (1 + t2)⁻¹] at heq3
          exact heq3
        exact Finset.mem_image.mpr ⟨(t1 + t2) * (1 + t2)⁻¹, Finset.mem_univ _, hc_eq.symm⟩
      exact hnc (cross3_zero_of_mem_affLine haL hbL hcL)
    have hset : ({a, b, c} : Finset (AG3Pt K)) = {c, a, b} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hset]
    exact hh.noncollinear_in_hyp_eq_three_aux hK8 hcw haw hbw hc_nn hnc_c hna_c hnb_c
  · by_cases hnc_l : nuc w ∈ affLine a (vadd c a)
    · -- Symmetric: switch basepoint to `b`!
      have hnc_b : cross3 (vadd a b) (vadd c b) ≠ (0, 0, 0) := by
        have heq : cross3 (vadd a b) (vadd c b) = cross3 (vadd b a) (vadd c a) := by
          rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; rcases c with ⟨c1, c2, c3⟩
          simp only [cross3, vadd]
          ext <;> dsimp only
          · exact char2_eq_of_sub (c := b2 * b3 - a2 * a3) (by ring)
          · exact char2_eq_of_sub (c := b1 * b3 - a1 * a3) (by ring)
          · exact char2_eq_of_sub (c := b1 * b2 - a1 * a2) (by ring)
        rwa [heq]
      have hna_b : nuc w ∉ affLine b (vadd a b) := by
        intro hmem; apply hnb
        rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
        refine Finset.mem_image.mpr ⟨1 + t, Finset.mem_univ _, ?_⟩
        rw [← ht]
        ext <;> dsimp only [vadd, vsmul]
        · exact char2_eq_of_sub (c := a.1) (by ring)
        · exact char2_eq_of_sub (c := a.2.1) (by ring)
        · exact char2_eq_of_sub (c := a.2.2) (by ring)
      have hnc_b_l : nuc w ∉ affLine b (vadd c b) := by
        intro hmem
        rcases Finset.mem_image.mp hnc_l with ⟨t1, _, ht1⟩
        rcases Finset.mem_image.mp hmem with ⟨t2, _, ht2⟩
        have haL : a ∈ affLine a (vadd c a) :=
          Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by rw [zero_vsmul, vadd_zero]⟩
        have hcL : c ∈ affLine a (vadd c a) :=
          Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by rw [one_vsmul, vadd_comm c a, ← vadd_assoc, vadd_self, zero_vadd]⟩
        have ht2_ne : t2 ≠ 1 := by
          intro h1; subst h1
          rw [one_vsmul, vadd_comm c b, ← vadd_assoc, vadd_self, zero_vadd] at ht2
          exact hc_nn ht2
        have hbL : b ∈ affLine a (vadd c a) := by
          have h1t2 : 1 + t2 ≠ 0 := fun h0 => ht2_ne ((char2_add_eq_zero_iff 1 t2).mp h0).symm
          have hb_eq : b = vadd a (vsmul ((t1 + t2) * (1 + t2)⁻¹) (vadd c a)) := by
            have heq1 : vadd (vsmul (1 + t2) b) (vsmul t2 c) = vadd a (vsmul t1 (vadd c a)) := by
              calc vadd (vsmul (1 + t2) b) (vsmul t2 c)
                  = vadd b (vsmul t2 (vadd c b)) := by
                      rw [vsmul_vadd, add_vsmul, one_vsmul, vadd_comm (vsmul t2 c), vadd_assoc]
                _ = nuc w := ht2
                _ = vadd a (vsmul t1 (vadd c a)) := ht1.symm
            have heq2 := congrArg (vadd · (vsmul t2 c)) heq1
            rw [vadd_assoc, vadd_self, vadd_zero] at heq2
            have hR : vadd (vadd a (vsmul t1 (vadd c a))) (vsmul t2 c) =
                vadd (vsmul (1 + t2) a) (vsmul (t1 + t2) (vadd c a)) := by
              ext <;> dsimp only [vadd, vsmul]
              · exact char2_eq_of_sub (c := -(t2 * a.1)) (by ring)
              · exact char2_eq_of_sub (c := -(t2 * a.2.1)) (by ring)
              · exact char2_eq_of_sub (c := -(t2 * a.2.2)) (by ring)
            rw [hR] at heq2
            have heq3 := congrArg (vsmul (1 + t2)⁻¹) heq2
            rw [vsmul_vsmul, inv_mul_cancel₀ h1t2, one_vsmul, vsmul_vadd, vsmul_vsmul,
              inv_mul_cancel₀ h1t2, one_vsmul, vsmul_vsmul, mul_comm (1 + t2)⁻¹] at heq3
            exact heq3
          exact Finset.mem_image.mpr ⟨(t1 + t2) * (1 + t2)⁻¹, Finset.mem_univ _, hb_eq.symm⟩
        exact hnc (cross3_zero_of_mem_affLine haL hbL hcL)
      have hset : ({a, b, c} : Finset (AG3Pt K)) = {b, a, c} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hset]
      exact hh.noncollinear_in_hyp_eq_three_aux hK8 hbw haw hcw hb_nn hnc_b hna_b hnc_b_l
    · exact hh.noncollinear_in_hyp_eq_three_aux hK8 haw hbw hcw ha_nn hnc hnb hnc_l

/-- **Every non-missing line `affLine p d` (`¬ IsMissingDir d`) has `h (affLine p d) = 2` (`8 ≤ |K|`).** -/
lemma IsAG3DualPoly.nonmissing_line_eq_two
    (hK8 : 8 ≤ Fintype.card K) {h : Finset (AG3Pt K) → ℝ} (hh : IsAG3DualPoly K h)
    {p d : AG3Pt K} (hnm : ¬ IsMissingDir d) :
    h (affLine p d) = 2 := by
  let q := vadd p d
  have hpq : vadd p q = d := by dsimp only [q]; rw [← vadd_assoc, vadd_self, zero_vadd]
  have hnm_pq : ¬ IsMissingDir (vadd p q) := by rwa [hpq]
  have hge2 : 2 ≤ h (affLine p d) := by
    have h2 : h {p, q} = 2 := hh.nonmissing_pair_eq_two hK8 hnm_pq
    have hsub : ({p, q} : Finset (AG3Pt K)) ⊆ affLine p d := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by rw [zero_vsmul, vadd_zero]⟩
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by rw [one_vsmul]⟩
    linarith [hh.poly.mono hsub]
  -- Pick distinct `w₁, w₂ ∈ hyp p ∩ hyp q` so `affLine p d ⊆ hyp w₁ ∩ hyp w₂`!
  rcases hyp_inter_eq_affLine hnm_pq with ⟨w₁, e, he_ne, hLpq⟩
  let w₂ := vadd w₁ e
  have hw1_in : w₁ ∈ hyp p ∩ hyp q := by
    rw [hLpq]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by rw [zero_vsmul, vadd_zero]⟩
  have hw2_in : w₂ ∈ hyp p ∩ hyp q := by
    rw [hLpq]; exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by rw [one_vsmul]⟩
  have hw12_ne : w₁ ≠ w₂ := by
    intro heq
    have h1 := congrArg (vadd w₁) heq
    dsimp only [w₂] at h1
    rw [vadd_self, ← vadd_assoc, vadd_self, zero_vadd] at h1
    exact he_ne h1.symm
  have hsub_inter : affLine p d ⊆ hyp w₁ ∩ hyp w₂ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    have hfor : ∀ w ∈ hyp p ∩ hyp q, vadd p (vsmul t d) ∈ hyp w := by
      intro w hw
      have hwp : dot4 w p = 0 := by rw [dot4_comm]; exact (mem_hyp_iff p w).mp (Finset.mem_inter.mp hw).1
      have hwq : dot4 w q = 0 := by rw [dot4_comm]; exact (mem_hyp_iff q w).mp (Finset.mem_inter.mp hw).2
      rw [mem_hyp_iff]
      have heq : vadd p (vsmul t d) = vadd (vsmul (1 + t) p) (vsmul t q) := by
        dsimp only [q]
        rw [vsmul_vadd, add_vsmul, one_vsmul, vadd_assoc, ← vadd_assoc (vsmul t p), vadd_self, zero_vadd]
      rw [heq, vadd_comm, dot4_affComb_right, hwq, hwp, mul_zero, mul_zero, add_zero]
    exact Finset.mem_inter.mpr ⟨hfor w₁ hw1_in, hfor w₂ hw2_in⟩
  -- Prove `h (hyp w₁ ∩ hyp w₂) ≤ 2`!
  have hnm_w12 : ¬ IsMissingDir (vadd w₁ w₂) :=
    not_isMissingDir_of_mem_hyp (Finset.mem_inter.mp hw1_in).1 (Finset.mem_inter.mp hw2_in).1 hw12_ne
  have hinter_le2 : h (hyp w₁ ∩ hyp w₂) ≤ 2 := by
    by_cases horth : dot4 w₁ w₂ = 0
    · have hw2_nn : w₂ ≠ nuc w₁ := by
        intro heq; apply hnm_w12
        rw [heq]; refine ⟨?_, ?_⟩ <;> dsimp only [vadd, nuc]
        · rw [← add_assoc, char2_add_self, zero_add, ← add_assoc, char2_add_self, zero_add]
        · rw [← add_assoc, char2_add_self, zero_add, ← add_assoc, char2_add_self, zero_add]
      exact hh.orth_hyp_inter_le_two horth hw2_nn
    · -- Non-orthogonal `w₁, w₂`: pick `z ∈ (hyp w₁ ∩ hyp w₂) \ {nuc w₁, nuc w₂}`!
      have hcard_w := card_hyp_inter hnm_w12
      have hne_z : ((hyp w₁ ∩ hyp w₂) \ ({nuc w₁, nuc w₂} : Finset (AG3Pt K))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have h1 : hyp w₁ ∩ hyp w₂ ⊆ {nuc w₁, nuc w₂} := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have h2 := Finset.card_le_card h1
        have h3 : ({nuc w₁, nuc w₂} : Finset (AG3Pt K)).card ≤ 2 :=
          le_trans (Finset.card_insert_le _ _) (by simp)
        omega
      rcases hne_z with ⟨z, hz⟩
      have hz_in := (Finset.mem_sdiff.mp hz).1
      have hz_out := (Finset.mem_sdiff.mp hz).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_out
      have hzw1 : dot4 z w₁ = 0 := by rw [dot4_comm]; exact (mem_hyp_iff w₁ z).mp (Finset.mem_inter.mp hz_in).1
      have hzw2 : dot4 z w₂ = 0 := by rw [dot4_comm]; exact (mem_hyp_iff w₂ z).mp (Finset.mem_inter.mp hz_in).2
      have hw1_nn : w₁ ≠ nuc z := fun heq => hz_out.1 (by rw [heq, nuc_invol])
      have hw2_nn : w₂ ≠ nuc z := fun heq => hz_out.2 (by rw [heq, nuc_invol])
      rcases orth2_complete hzw1 hw1_nn with ⟨u₀, v₀, hzu0, hzv0, hw1u0, hw1v0, hu0v0⟩
      obtain ⟨hw2_exp, hw2_sum⟩ := orth4_expand hzw1 hzu0 hzv0 hw1u0 hw1v0 hu0v0 w₂
      set α := dot4 w₂ w₁
      set β := dot4 w₂ u₀
      set γ := dot4 w₂ v₀
      have hα_nz : α ≠ 0 := by dsimp only [α]; rwa [dot4_comm]
      have hw2z : dot4 w₂ z = 0 := by rw [dot4_comm, hzw2]
      rw [hw2z, zero_add] at hw2_sum
      -- Construct explicit `p₃ = x₁ w₁ + x₂ u₀ + x₃ v₀ ∈ (hyp z ∩ hyp w₂) \ (hyp w₁ ∪ {nuc z})`!
      have hex_p3 : ∃ p₃ : AG3Pt K, p₃ ∈ hyp z ∧ p₃ ∈ hyp w₂ ∧ p₃ ≠ nuc z ∧ dot4 w₁ p₃ ≠ 0 := by
        by_cases hbg : β + γ ≠ 0
        · -- Pick `x₁ ∈ K \ {0, 1}` (since `|K| ≥ 8 > 2`):
          have hex_x1 : ∃ x₁ : K, x₁ ∉ ({0, 1} : Finset K) := by
            apply exists_notMem_of_card_lt
            have hle : ({0, 1} : Finset K).card ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)
            omega
          rcases hex_x1 with ⟨x₁, hx1_not⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx1_not
          let x₂ : K := (x₁ * α + (1 + x₁) * γ) * (β + γ)⁻¹
          let x₃ : K := (x₁ * α + (1 + x₁) * β) * (β + γ)⁻¹
          have hx_sum : x₁ + x₂ + x₃ = 1 := by
            dsimp only [x₂, x₃]
            have h23 : (x₁ * α + (1 + x₁) * γ) * (β + γ)⁻¹ + (x₁ * α + (1 + x₁) * β) * (β + γ)⁻¹ =
                1 + x₁ := by
              have h0 : (x₁ * α + (1 + x₁) * γ) * (β + γ)⁻¹ + (x₁ * α + (1 + x₁) * β) * (β + γ)⁻¹ =
                  (1 + x₁) * ((β + γ) * (β + γ)⁻¹) + (2 : K) * (x₁ * α * (β + γ)⁻¹) := by ring
              rw [h0, mul_inv_cancel₀ hbg, mul_one, char2_two_eq_zero, zero_mul, add_zero]
            rw [add_assoc, h23, ← add_assoc, add_comm x₁ 1, add_assoc, char2_add_self, add_zero]
          let p₃ := vadd (vsmul x₁ w₁) (vadd (vsmul x₂ u₀) (vsmul x₃ v₀))
          have hdot_p3 : ∀ q : AG3Pt K, dot4 p₃ q =
              x₁ * dot4 w₁ q + x₂ * dot4 u₀ q + x₃ * dot4 v₀ q := by
            intro q
            have hx23 : x₂ + x₃ = 1 + x₁ := by
              have := congrArg (x₁ + ·) hx_sum
              rwa [← add_assoc, ← add_assoc, char2_add_self, zero_add, add_comm x₁ 1] at this
            by_cases hx1_1 : 1 + x₁ = 0
            · exfalso; exact hx1_not.2 ((char2_add_eq_zero_iff 1 x₁).mp hx1_1).symm
            · have hp3_rew : p₃ = vadd (vsmul x₁ w₁)
                  (vsmul (1 + x₁) (vadd (vsmul (x₂ * (1 + x₁)⁻¹) u₀)
                    (vsmul (1 + x₂ * (1 + x₁)⁻¹) v₀))) := by
                have h1c : 1 + x₂ * (1 + x₁)⁻¹ = x₃ * (1 + x₁)⁻¹ := by
                  calc 1 + x₂ * (1 + x₁)⁻¹
                      = (1 + x₁) * (1 + x₁)⁻¹ + x₂ * (1 + x₁)⁻¹ := by rw [mul_inv_cancel₀ hx1_1]
                    _ = (x₂ + x₃ + x₂) * (1 + x₁)⁻¹ := by rw [← hx23]; ring
                    _ = x₃ * (1 + x₁)⁻¹ := by rw [add_comm x₂ x₃, add_assoc, char2_add_self, add_zero]
                rw [h1c, vsmul_vadd, vsmul_vsmul, vsmul_vsmul]
                have hm2 : (1 + x₁) * (x₂ * (1 + x₁)⁻¹) = x₂ := by
                  calc (1 + x₁) * (x₂ * (1 + x₁)⁻¹) = x₂ * ((1 + x₁) * (1 + x₁)⁻¹) := by ring
                    _ = x₂ := by rw [mul_inv_cancel₀ hx1_1, mul_one]
                have hm3 : (1 + x₁) * (x₃ * (1 + x₁)⁻¹) = x₃ := by
                  calc (1 + x₁) * (x₃ * (1 + x₁)⁻¹) = x₃ * ((1 + x₁) * (1 + x₁)⁻¹) := by ring
                    _ = x₃ := by rw [mul_inv_cancel₀ hx1_1, mul_one]
                rw [hm2, hm3]
              rw [hp3_rew, dot4_affComb_left, dot4_affComb_left]
              have h1c : 1 + x₂ * (1 + x₁)⁻¹ = x₃ * (1 + x₁)⁻¹ := by
                calc 1 + x₂ * (1 + x₁)⁻¹
                    = (1 + x₁) * (1 + x₁)⁻¹ + x₂ * (1 + x₁)⁻¹ := by rw [mul_inv_cancel₀ hx1_1]
                  _ = (x₂ + x₃ + x₂) * (1 + x₁)⁻¹ := by rw [← hx23]; ring
                  _ = x₃ * (1 + x₁)⁻¹ := by rw [add_comm x₂ x₃, add_assoc, char2_add_self, add_zero]
              rw [h1c, mul_add]
              have hm2 : (1 + x₁) * (x₂ * (1 + x₁)⁻¹ * dot4 u₀ q) = x₂ * dot4 u₀ q := by
                calc (1 + x₁) * (x₂ * (1 + x₁)⁻¹ * dot4 u₀ q)
                    = x₂ * dot4 u₀ q * ((1 + x₁) * (1 + x₁)⁻¹) := by ring
                  _ = x₂ * dot4 u₀ q := by rw [mul_inv_cancel₀ hx1_1, mul_one]
              have hm3 : (1 + x₁) * (x₃ * (1 + x₁)⁻¹ * dot4 v₀ q) = x₃ * dot4 v₀ q := by
                calc (1 + x₁) * (x₃ * (1 + x₁)⁻¹ * dot4 v₀ q)
                    = x₃ * dot4 v₀ q * ((1 + x₁) * (1 + x₁)⁻¹) := by ring
                  _ = x₃ * dot4 v₀ q := by rw [mul_inv_cancel₀ hx1_1, mul_one]
              rw [hm2, hm3, add_assoc]
          refine ⟨p₃, (mem_hyp_iff _ _).mpr ?_, (mem_hyp_iff _ _).mpr ?_, ?_, ?_⟩
          · rw [dot4_comm, hdot_p3, dot4_comm w₁ z, hzw1, dot4_comm u₀ z, hzu0,
              dot4_comm v₀ z, hzv0]; ring
          · rw [dot4_comm, hdot_p3, dot4_comm w₁ w₂, dot4_comm u₀ w₂, dot4_comm v₀ w₂]
            dsimp only [x₂, x₃]
            have h0 : x₁ * α + (x₁ * α + (1 + x₁) * γ) * (β + γ)⁻¹ * β +
                (x₁ * α + (1 + x₁) * β) * (β + γ)⁻¹ * γ =
                x₁ * α * (1 + (β + γ) * (β + γ)⁻¹) +
                (2 : K) * ((1 + x₁) * β * γ * (β + γ)⁻¹) := by ring
            change x₁ * α + (x₁ * α + (1 + x₁) * γ) * (β + γ)⁻¹ * β +
                (x₁ * α + (1 + x₁) * β) * (β + γ)⁻¹ * γ = 0
            rw [h0, mul_inv_cancel₀ hbg, char2_add_self, mul_zero, char2_two_eq_zero, zero_mul, add_zero]
          · intro heq
            have h1 : dot4 p₃ w₁ = x₁ := by
              rw [hdot_p3, dot4_self, dot4_comm u₀ w₁, hw1u0, dot4_comm v₀ w₁, hw1v0]; ring
            rw [heq, dot4_nuc_left, hzw1, zero_add] at h1
            exact hx1_not.2 h1.symm
          · rw [dot4_comm, hdot_p3, dot4_self, dot4_comm u₀ w₁, hw1u0, dot4_comm v₀ w₁, hw1v0]
            simpa using hx1_not.1
        · -- Case `β + γ = 0`: so `α = 1`, `β = γ`, `β ≠ 0` (since `w₂ ≠ w₁`), `β ≠ 1` (since `w₂ ≠ nuc z`)!
          push_neg at hbg
          have hα1 : α = 1 := by rw [add_assoc, hbg, add_zero] at hw2_sum; exact hw2_sum
          have hβγ : β = γ := (char2_add_eq_zero_iff β γ).mp hbg
          have hβ0 : β ≠ 0 := by
            intro hb0; have hc0 : γ = 0 := hβγ.symm.trans hb0
            rw [hw2z, hα1, hb0, hc0] at hw2_exp
            simp only [zero_vsmul, one_vsmul, zero_vadd, vadd_zero] at hw2_exp
            exact hw12_ne hw2_exp.symm
          have hβ1 : β ≠ 1 := by
            intro hb1; have hc1 : γ = 1 := hβγ.symm.trans hb1
            obtain ⟨hn_exp, _⟩ := orth4_expand hzw1 hzu0 hzv0 hw1u0 hw1v0 hu0v0 (nuc z)
            have h1 : dot4 (nuc z) z = 0 := by rw [dot4_comm]; exact dot4_nuc_self z
            have h2 : dot4 (nuc z) w₁ = 1 := by rw [dot4_nuc_left, hzw1, zero_add]
            have h3 : dot4 (nuc z) u₀ = 1 := by rw [dot4_nuc_left, hzu0, zero_add]
            have h4 : dot4 (nuc z) v₀ = 1 := by rw [dot4_nuc_left, hzv0, zero_add]
            rw [h1, h2, h3, h4] at hn_exp
            rw [hw2z, hα1, hb1, hc1] at hw2_exp
            exact hw2_nn (hw2_exp.trans hn_exp.symm)
          have h1β : 1 + β ≠ 0 := fun h => hβ1 ((char2_add_eq_zero_iff 1 β).mp h).symm
          let x₁ : K := β * (1 + β)⁻¹
          have h1x1 : 1 + x₁ = (1 + β)⁻¹ := by
            dsimp only [x₁]
            calc 1 + β * (1 + β)⁻¹ = (1 + β) * (1 + β)⁻¹ + β * (1 + β)⁻¹ := by rw [mul_inv_cancel₀ h1β]
              _ = (1 + (β + β)) * (1 + β)⁻¹ := by ring
              _ = (1 + β)⁻¹ := by rw [char2_add_self, add_zero, one_mul]
          let p₃ := vadd (vsmul x₁ w₁) (vsmul (1 + x₁) v₀)
          refine ⟨p₃, (mem_hyp_iff _ _).mpr ?_, (mem_hyp_iff _ _).mpr ?_, ?_, ?_⟩
          · rw [dot4_affComb_right, hzw1, hzv0, mul_zero, mul_zero, add_zero]
          · rw [dot4_affComb_right, h1x1]
            change β * (1 + β)⁻¹ * α + (1 + β)⁻¹ * γ = 0
            rw [hα1, ← hβγ]
            have h0 : β * (1 + β)⁻¹ * 1 + (1 + β)⁻¹ * β = (2 : K) * (β * (1 + β)⁻¹) := by ring
            rw [h0, char2_two_eq_zero, zero_mul]
          · intro heq
            have hu : dot4 u₀ p₃ = 0 := by
              rw [dot4_affComb_right, dot4_comm u₀ w₁, hw1u0, hu0v0, mul_zero, mul_zero, add_zero]
            rw [heq, dot4_nuc_right, dot4_comm u₀ z, hzu0, zero_add] at hu
            exact one_ne_zero hu
          · rw [dot4_affComb_right, dot4_self, hw1v0, mul_one, mul_zero, add_zero]
            exact mul_ne_zero hβ0 (inv_ne_zero h1β)
      rcases hex_p3 with ⟨p₃, hp3z, hp3w2, hp3_nn, hp3_nw1⟩
      -- Show `{u₀, v₀, p₃} ⊆ hyp z \ {nuc z}` is non-collinear!
      have hu0_nn : u₀ ≠ nuc z := by
        intro heq; rw [heq, dot4_nuc_right, dot4_comm w₁ z, hzw1, zero_add] at hw1u0; exact one_ne_zero hw1u0
      have hv0_nn : v₀ ≠ nuc z := by
        intro heq; rw [heq, dot4_nuc_right, dot4_comm w₁ z, hzw1, zero_add] at hw1v0; exact one_ne_zero hw1v0
      have hnc_p : cross3 (vadd v₀ u₀) (vadd p₃ u₀) ≠ (0, 0, 0) := by
        intro hc0
        -- Since `vadd v₀ u₀ ≠ 0`, `vadd p₃ u₀` must be a scalar multiple of `vadd v₀ u₀`!
        have hv0u0 : vadd v₀ u₀ ≠ (0, 0, 0) := by
          intro h0
          have heq := (vadd_eq_zero_iff v₀ u₀).mp h0
          rw [heq, dot4_self] at hu0v0; exact one_ne_zero hu0v0
        -- Apply `dot3 (hypNormal w₁)`: `dot3 (hypNormal w₁) (vadd v₀ u₀) = 0` while `dot3 (hypNormal w₁) (vadd p₃ u₀) ≠ 0`!
        have hdot_v0u0 : dot3 (hypNormal w₁) (vadd v₀ u₀) = 0 := by
          rw [dot3_vadd_right]
          have h1 := dot4_eq_dot3_hypNormal w₁ v₀
          have h2 := dot4_eq_dot3_hypNormal w₁ u₀
          rw [hw1v0] at h1; rw [hw1u0] at h2
          have hs := congrArg₂ (· + ·) h1 h2; rw [zero_add] at hs
          have hR : dot3 (hypNormal w₁) v₀ + coord4 w₁ + (dot3 (hypNormal w₁) u₀ + coord4 w₁) =
              dot3 (hypNormal w₁) v₀ + dot3 (hypNormal w₁) u₀ + (2 : K) * coord4 w₁ := by ring
          rw [hR, char2_two_eq_zero, zero_mul, add_zero] at hs; exact hs.symm
        have hdot_p3u0 : dot3 (hypNormal w₁) (vadd p₃ u₀) ≠ 0 := by
          intro h0
          rw [dot3_vadd_right] at h0
          have h1 := dot4_eq_dot3_hypNormal w₁ p₃
          have h2 := dot4_eq_dot3_hypNormal w₁ u₀
          rw [hw1u0] at h2
          have hs := congrArg₂ (· + ·) h1 h2; rw [add_zero] at hs
          have hR : dot3 (hypNormal w₁) p₃ + coord4 w₁ + (dot3 (hypNormal w₁) u₀ + coord4 w₁) =
              dot3 (hypNormal w₁) p₃ + dot3 (hypNormal w₁) u₀ + (2 : K) * coord4 w₁ := by ring
          rw [hR, h0, char2_two_eq_zero, zero_mul, add_zero] at hs
          exact hp3_nw1 hs
        -- Contradiction from `cross3 a b = 0`: `a_i b_j = a_j b_i`, so for nonzero coord `a_k ≠ 0`, `a_k • b = b_k • a`!
        set a0 := vadd v₀ u₀
        set b0 := vadd p₃ u₀
        have hc1 : a0.2.1 * b0.2.2 + a0.2.2 * b0.2.1 = 0 := congrArg Prod.fst hc0
        have hc2 : a0.2.2 * b0.1 + a0.1 * b0.2.2 = 0 := congrArg (fun p => p.2.1) hc0
        have hc3 : a0.1 * b0.2.1 + a0.2.1 * b0.1 = 0 := congrArg (fun p => p.2.2) hc0
        have hprop : ∀ k : K, (k = a0.1 ∨ k = a0.2.1 ∨ k = a0.2.2) →
            k * dot3 (hypNormal w₁) b0 = 0 := by
          intro k hk
          rcases hk with rfl | rfl | rfl
          · have hmul : vsmul a0.1 b0 = vsmul b0.1 a0 := by
              simp only [vsmul]; ext <;> dsimp only
              · ring
              · rw [mul_comm b0.1 a0.2.1]; exact (char2_add_eq_zero_iff _ _).mp hc3
              · rw [mul_comm b0.1 a0.2.2]; exact ((char2_add_eq_zero_iff _ _).mp hc2).symm
            rw [← dot3_vsmul_right, hmul, dot3_vsmul_right, hdot_v0u0, mul_zero]
          · have hmul : vsmul a0.2.1 b0 = vsmul b0.2.1 a0 := by
              simp only [vsmul]; ext <;> dsimp only
              · rw [mul_comm b0.2.1 a0.1]
                exact ((char2_add_eq_zero_iff _ _).mp hc3).symm
              · ring
              · rw [mul_comm b0.2.1 a0.2.2]; exact (char2_add_eq_zero_iff _ _).mp hc1
            rw [← dot3_vsmul_right, hmul, dot3_vsmul_right, hdot_v0u0, mul_zero]
          · have hmul : vsmul a0.2.2 b0 = vsmul b0.2.2 a0 := by
              simp only [vsmul]; ext <;> dsimp only
              · rw [mul_comm b0.2.2 a0.1]; exact (char2_add_eq_zero_iff _ _).mp hc2
              · rw [mul_comm b0.2.2 a0.2.1]
                exact ((char2_add_eq_zero_iff _ _).mp hc1).symm
              · ring
            rw [← dot3_vsmul_right, hmul, dot3_vsmul_right, hdot_v0u0, mul_zero]
        by_cases ha1 : a0.1 ≠ 0
        · exact hdot_p3u0 ((mul_eq_zero.mp (hprop a0.1 (Or.inl rfl))).resolve_left ha1)
        · push_neg at ha1
          by_cases ha2 : a0.2.1 ≠ 0
          · exact hdot_p3u0 ((mul_eq_zero.mp (hprop a0.2.1 (Or.inr (Or.inl rfl)))).resolve_left ha2)
          · push_neg at ha2
            have ha3 : a0.2.2 ≠ 0 := by
              intro h3; apply hv0u0
              rcases a0 with ⟨x1, x2, x3⟩; dsimp only at ha1 ha2 h3; rw [ha1, ha2, h3]
            exact hdot_p3u0 ((mul_eq_zero.mp (hprop a0.2.2 (Or.inr (Or.inr rfl)))).resolve_left ha3)
      have htrip3 : h {u₀, v₀, p₃} = 3 :=
        hh.noncollinear_in_hyp_eq_three hK8 ((mem_hyp_iff z u₀).mpr hzu0)
          ((mem_hyp_iff z v₀).mpr hzv0) hp3z hu0_nn hv0_nn hp3_nn hnc_p
      -- Now `h ((hyp w₁ ∪ hyp w₂) ∩ hyp z) ≥ 3 = h (hyp z)` ⇒ `h (hyp w₁ ∪ hyp w₂) ≥ h (insert w₁ (hyp w₁)) = 4`!
      have hsub_inter_z : ({u₀, v₀, p₃} : Finset (AG3Pt K)) ⊆ (hyp w₁ ∪ hyp w₂) ∩ hyp z := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ((mem_hyp_iff _ _).mpr hw1u0),
            (mem_hyp_iff _ _).mpr hzu0⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ((mem_hyp_iff _ _).mpr hw1v0),
            (mem_hyp_iff _ _).mpr hzv0⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hp3w2, hp3z⟩
      have hsub_union_z : ({w₁, z, u₀, v₀} : Finset (AG3Pt K)) ⊆ (hyp w₁ ∪ hyp w₂) ∪ hyp z := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact Finset.mem_union_right _ ((mem_hyp_iff _ _).mpr hzw1)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            ((mem_hyp_iff _ _).mpr (by rw [dot4_comm]; exact hzw1)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((mem_hyp_iff _ _).mpr hw1u0))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((mem_hyp_iff _ _).mpr hw1v0))
      have h4_eq : h {w₁, z, u₀, v₀} = 4 :=
        hh.orth_quad_eq_four (by rw [dot4_comm]; exact hzw1) hw1u0 hw1v0 hzu0 hzv0 hu0v0
      have hs1 := hh.poly.submod (hyp w₁ ∪ hyp w₂) (hyp z)
      rw [hh.hyp_eq_three z] at hs1
      have hU4 : 4 ≤ h (hyp w₁ ∪ hyp w₂) := by
        linarith [hh.poly.mono hsub_inter_z, hh.poly.mono hsub_union_z]
      have hs2 := hh.poly.submod (hyp w₁) (hyp w₂)
      rw [hh.hyp_eq_three w₁, hh.hyp_eq_three w₂] at hs2
      linarith
  have hle2 : h (affLine p d) ≤ 2 := le_trans (hh.poly.mono hsub_inter) hinter_le2
  linarith

/-- Zero-cost closure along a non-missing line hitting `S` in two distinct points `u, v`. -/
lemma IsAG3DualPoly.zero_cost_nonmissing_line
    (hK8 : 8 ≤ Fintype.card K) {h : Finset (AG3Pt K) → ℝ} (hh : IsAG3DualPoly K h)
    {S : Finset (AG3Pt K)} {u v q : AG3Pt K}
    (hu : u ∈ S) (hv : v ∈ S) (hnm : ¬ IsMissingDir (vadd u v))
    (hq : q ∈ affLine u (vadd u v)) : h (insert q S) ≤ h S := by
  let L := affLine u (vadd u v)
  have hL : h L = 2 := hh.nonmissing_line_eq_two hK8 hnm
  have huv_sub : ({u, v} : Finset (AG3Pt K)) ⊆ S ∩ L := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hu,
        Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by rw [zero_vsmul, vadd_zero]⟩⟩
    · exact Finset.mem_inter.mpr ⟨hv,
        Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by rw [one_vsmul, ← vadd_assoc, vadd_self, zero_vadd]⟩⟩
  have huv_eq : h {u, v} = 2 := hh.nonmissing_pair_eq_two hK8 hnm
  have hs := hh.poly.submod S L
  have hm1 := hh.poly.mono huv_sub
  have hq_sub : insert q S ⊆ S ∪ L := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact Finset.mem_union_right _ hq
    · exact Finset.mem_union_left _ hxS
  linarith [hh.poly.mono hq_sub]

/-- Helper: if both spanning directions `d₁, d₂` are non-missing and linearly independent,
then `affPlane a d₁ d₂` closes at zero cost from `{a, a + d₁, a + d₂}`. -/
private lemma IsAG3DualPoly.affPlane_h_le_of_nonmissing_dirs
    (hK8 : 8 ≤ Fintype.card K) {h : Finset (AG3Pt K) → ℝ} (hh : IsAG3DualPoly K h)
    {a d₁ d₂ : AG3Pt K} (hc : cross3 d₁ d₂ ≠ (0, 0, 0))
    (hnm1 : ¬ IsMissingDir d₁) (hnm2 : ¬ IsMissingDir d₂) :
    h (affPlane a d₁ d₂) ≤ h {a, vadd a d₁, vadd a d₂} := by
  let S0 : Finset (AG3Pt K) := {a, vadd a d₁, vadd a d₂}
  let L1 := affLine a d₁
  let L2 := affLine a d₂
  let S2 : Finset (AG3Pt K) := S0 ∪ L1 ∪ L2
  have hS1 : h (S0 ∪ L1) ≤ h S0 := by
    refine polymatroid_union_le_of_insert_le hh.poly S0 L1 (fun q hq => ?_)
    have hnm' : ¬ IsMissingDir (vadd a (vadd a d₁)) := by rwa [← vadd_assoc, vadd_self, zero_vadd]
    have hq' : q ∈ affLine a (vadd a (vadd a d₁)) := by rwa [← vadd_assoc, vadd_self, zero_vadd]
    exact hh.zero_cost_nonmissing_line hK8 (by simp [S0]) (by simp [S0]) hnm' hq'
  have hS2 : h S2 ≤ h S0 := by
    have hstep : h ((S0 ∪ L1) ∪ L2) ≤ h (S0 ∪ L1) := by
      refine polymatroid_union_le_of_insert_le hh.poly (S0 ∪ L1) L2 (fun q hq => ?_)
      have hnm' : ¬ IsMissingDir (vadd a (vadd a d₂)) := by rwa [← vadd_assoc, vadd_self, zero_vadd]
      have hq' : q ∈ affLine a (vadd a (vadd a d₂)) := by rwa [← vadd_assoc, vadd_self, zero_vadd]
      exact hh.zero_cost_nonmissing_line hK8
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
      · -- Pick two distinct `t₁, t₂ ∈ K \ {0, t}` (exists since `|K| ≥ 8 > 3`):
        have hex_t1 : ∃ t₁ : K, t₁ ∉ ({0, t} : Finset K) := by
          apply exists_notMem_of_card_lt
          have hle : ({0, t} : Finset K).card ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)
          omega
        rcases hex_t1 with ⟨t₁, ht1_not⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht1_not
        rcases ht1_not with ⟨ht1_0, ht1_t⟩
        have hex_t2 : ∃ t₂ : K, t₂ ∉ ({0, t, t₁} : Finset K) := by
          apply exists_notMem_of_card_lt
          have hle : ({0, t, t₁} : Finset K).card ≤ 3 :=
            le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
          omega
        rcases hex_t2 with ⟨t₂, ht2_not⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht2_not
        rcases ht2_not with ⟨ht2_0, ht2_t, ht21⟩
        have ht12 : t₁ ≠ t₂ := Ne.symm ht21
        let lam (x : K) : K := 1 + t * x⁻¹
        let sfun (x : K) : K := s * (lam x)⁻¹
        have hlam_nz : ∀ x : K, x ≠ 0 → x ≠ t → lam x ≠ 0 := by
          intro x hx0 hxt h0
          have h1 : t * x⁻¹ = 1 := ((char2_add_eq_zero_iff 1 _).mp h0).symm
          have h2 := congrArg (· * x) h1
          rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one, one_mul] at h2
          exact hxt h2.symm
        let u (x : K) : AG3Pt K := vadd a (vsmul x d₁)
        let v (x : K) : AG3Pt K := vadd a (vsmul (sfun x) d₂)
        have hgood : ¬ IsMissingDir (vadd (u t₁) (v t₁)) ∨ ¬ IsMissingDir (vadd (u t₂) (v t₂)) := by
          by_contra hboth
          push_neg at hboth
          rcases (isMissingDir_iff _).mp hboth.1 with ⟨c₁, hc₁⟩
          rcases (isMissingDir_iff _).mp hboth.2 with ⟨c₂, hc₂⟩
          have hd_eq : ∀ x : K, vadd (u x) (v x) = vadd (vsmul x d₁) (vsmul (sfun x) d₂) := by
            intro x; simp only [u, v]
            rw [vadd_comm a (vsmul x d₁), vadd_assoc, ← vadd_assoc a a, vadd_self, zero_vadd]
          rw [hd_eq t₁] at hc₁; rw [hd_eq t₂] at hc₂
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
          have hk1 : t₂ = c₂ * c₁⁻¹ * t₁ := (char2_add_eq_zero_iff _ _).mp hα0
          have hk2 : sfun t₂ = c₂ * c₁⁻¹ * sfun t₁ := (char2_add_eq_zero_iff _ _).mp hβ0
          have hratio : t₂ * sfun t₁ = t₁ * sfun t₂ := by
            calc t₂ * sfun t₁ = (c₂ * c₁⁻¹ * t₁) * sfun t₁ := by rw [hk1]
              _ = t₁ * (c₂ * c₁⁻¹ * sfun t₁) := by ring
              _ = t₁ * sfun t₂ := by rw [hk2]
          have hl1 := hlam_nz t₁ ht1_0 ht1_t
          have hl2 := hlam_nz t₂ ht2_0 ht2_t
          have hmul := congrArg (· * (lam t₁ * lam t₂)) hratio
          have hL : t₂ * (s * (lam t₁)⁻¹) * (lam t₁ * lam t₂) = s * (t₂ * lam t₂) := by
            calc t₂ * (s * (lam t₁)⁻¹) * (lam t₁ * lam t₂)
                = s * (t₂ * ((lam t₁)⁻¹ * lam t₁) * lam t₂) := by ring
              _ = s * (t₂ * lam t₂) := by rw [inv_mul_cancel₀ hl1, mul_one]
          have hR : t₁ * (s * (lam t₂)⁻¹) * (lam t₁ * lam t₂) = s * (t₁ * lam t₁) := by
            calc t₁ * (s * (lam t₂)⁻¹) * (lam t₁ * lam t₂)
                = s * (t₁ * ((lam t₂)⁻¹ * lam t₂) * lam t₁) := by ring
              _ = s * (t₁ * lam t₁) := by rw [inv_mul_cancel₀ hl2, mul_one]
          dsimp only [sfun] at hmul
          rw [hL, hR] at hmul
          have heq_tl : t₂ * lam t₂ = t₁ * lam t₁ := mul_left_cancel₀ hs hmul
          have htl : ∀ x : K, x ≠ 0 → x * lam x = x + t := fun x hx0 => by
            simp only [lam, mul_add, mul_one]
            rw [mul_comm t x⁻¹, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
          rw [htl t₂ ht2_0, htl t₁ ht1_0] at heq_tl
          have ht_eq : t₂ = t₁ := by
            have := congrArg (· + t) heq_tl
            rwa [add_assoc, char2_add_self, add_zero, add_assoc, char2_add_self, add_zero] at this
          exact ht12 ht_eq.symm
        have huse : ∀ x : K, x ≠ 0 → x ≠ t → ¬ IsMissingDir (vadd (u x) (v x)) →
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
            rw [vadd_assoc, ← vadd_assoc (vsmul x d₁), ← add_vsmul, ← add_assoc, char2_add_self, zero_add]
          exact hh.zero_cost_nonmissing_line hK8 hu_mem hv_mem hnm_uv hq_line
        rcases hgood with hg1 | hg2
        · exact huse t₁ ht1_0 ht1_t hg1
        · exact huse t₂ ht2_0 ht2_t hg2
  have hU : h (S2 ∪ affPlane a d₁ d₂) ≤ h S2 :=
    polymatroid_union_le_of_insert_le hh.poly S2 (affPlane a d₁ d₂) hP_step
  have hsub : affPlane a d₁ d₂ ⊆ S2 ∪ affPlane a d₁ d₂ := Finset.subset_union_right
  exact le_trans (hh.poly.mono hsub) (le_trans hU hS2)

/-- Every affine plane `affPlane a d₁ d₂` (`cross3 d₁ d₂ ≠ 0`) closes from 3 points,
so `h (affPlane a d₁ d₂) ≤ h {a, a + d₁, a + d₂} ≤ 3` (`8 ≤ |K|`). -/
lemma IsAG3DualPoly.affPlane_h_le_triple
    (hK8 : 8 ≤ Fintype.card K) {h : Finset (AG3Pt K) → ℝ} (hh : IsAG3DualPoly K h)
    {a d₁ d₂ : AG3Pt K} (hc : cross3 d₁ d₂ ≠ (0, 0, 0)) :
    h (affPlane a d₁ d₂) ≤ h {a, vadd a d₁, vadd a d₂} := by
  by_cases hm1 : IsMissingDir d₁
  · have hnm2 : ¬ IsMissingDir d₂ := by
      intro hm2
      rcases (isMissingDir_iff d₁).mp hm1 with ⟨c₁, rfl⟩
      rcases (isMissingDir_iff d₂).mp hm2 with ⟨c₂, rfl⟩
      apply hc; simp only [cross3]; ext <;> dsimp only <;> rw [mul_comm c₁ c₂, char2_add_self]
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
        simp only [cross3, vadd]; ext <;> dsimp only
        · have h1 : (b1 + b2) * c2 + (c1 + c2) * b2 = b1 * c2 + c1 * b2 + (2 : K) * (b2 * c2) := by ring
          rw [h1, char2_two_eq_zero, zero_mul, add_zero]
        · have h1 : (c1 + c2) * a2 + (a1 + a2) * c2 = c1 * a2 + a1 * c2 + (2 : K) * (a2 * c2) := by ring
          rw [h1, char2_two_eq_zero, zero_mul, add_zero]
        · have h1 : (a1 + a2) * b2 + (b1 + b2) * a2 = a1 * b2 + b1 * a2 + (2 : K) * (a2 * b2) := by ring
          rw [h1, char2_two_eq_zero, zero_mul, add_zero]
      rwa [heq]
    have hP_eq : affPlane a d₁ d₂ = affPlane (vadd a d₂) (vadd d₁ d₂) d₂ := by
      ext x; simp only [affPlane, Finset.mem_image]
      constructor
      · rintro ⟨⟨α, β⟩, _, rfl⟩
        refine ⟨(α, α + β + 1), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
        rw [vsmul_vadd, add_vsmul, add_vsmul, one_vsmul]
        rcases a with ⟨a0, a1, a2⟩; rcases d₁ with ⟨x0, x1, x2⟩; rcases d₂ with ⟨y0, y1, y2⟩
        simp only [vadd, vsmul]; ext <;> dsimp only
        · exact char2_eq_of_sub (c := y0 + α * y0) (by ring)
        · exact char2_eq_of_sub (c := y1 + α * y1) (by ring)
        · exact char2_eq_of_sub (c := y2 + α * y2) (by ring)
      · rintro ⟨⟨α, β⟩, _, rfl⟩
        refine ⟨(α, α + β + 1), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
        rw [vsmul_vadd, add_vsmul, add_vsmul, one_vsmul]
        rcases a with ⟨a0, a1, a2⟩; rcases d₁ with ⟨x0, x1, x2⟩; rcases d₂ with ⟨y0, y1, y2⟩
        simp only [vadd, vsmul]; ext <;> dsimp only <;> ring
    have hT_eq : ({vadd a d₂, vadd (vadd a d₂) (vadd d₁ d₂), vadd (vadd a d₂) d₂} : Finset (AG3Pt K)) =
        {a, vadd a d₁, vadd a d₂} := by
      have h1 : vadd (vadd a d₂) (vadd d₁ d₂) = vadd a d₁ := by
        rw [vadd_comm d₁ d₂, ← vadd_assoc, vadd_assoc a d₂ d₂, vadd_self, vadd_zero]
      have h2 : vadd (vadd a d₂) d₂ = a := by rw [vadd_assoc, vadd_self, vadd_zero]
      rw [h1, h2]; ext x; simp [or_comm, or_assoc]
    rw [hP_eq, ← hT_eq]
    exact hh.affPlane_h_le_of_nonmissing_dirs hK8 hc' hnm12 hnm2
  · by_cases hm2 : IsMissingDir d₂
    · have hnm12 : ¬ IsMissingDir (vadd d₁ d₂) := by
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
          simp only [cross3, vadd]; ext <;> dsimp only
          · have h1 : b1 * (c1 + c2) + c1 * (b1 + b2) = b1 * c2 + c1 * b2 + (2 : K) * (b1 * c1) := by ring
            rw [h1, char2_two_eq_zero, zero_mul, add_zero]
          · have h1 : c1 * (a1 + a2) + a1 * (c1 + c2) = c1 * a2 + a1 * c2 + (2 : K) * (a1 * c1) := by ring
            rw [h1, char2_two_eq_zero, zero_mul, add_zero]
          · have h1 : a1 * (b1 + b2) + b1 * (a1 + a2) = a1 * b2 + b1 * a2 + (2 : K) * (a1 * b1) := by ring
            rw [h1, char2_two_eq_zero, zero_mul, add_zero]
        rwa [heq]
      have hP_eq : affPlane a d₁ d₂ = affPlane (vadd a d₁) d₁ (vadd d₁ d₂) := by
        ext x; simp only [affPlane, Finset.mem_image]
        constructor
        · rintro ⟨⟨α, β⟩, _, rfl⟩
          refine ⟨(α + β + 1, β), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
          rw [vsmul_vadd, add_vsmul, add_vsmul, one_vsmul]
          rcases a with ⟨a0, a1, a2⟩; rcases d₁ with ⟨x0, x1, x2⟩; rcases d₂ with ⟨y0, y1, y2⟩
          simp only [vadd, vsmul]; ext <;> dsimp only
          · exact char2_eq_of_sub (c := x0 + β * x0) (by ring)
          · exact char2_eq_of_sub (c := x1 + β * x1) (by ring)
          · exact char2_eq_of_sub (c := x2 + β * x2) (by ring)
        · rintro ⟨⟨α, β⟩, _, rfl⟩
          refine ⟨(α + β + 1, β), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
          rw [vsmul_vadd, add_vsmul, add_vsmul, one_vsmul]
          rcases a with ⟨a0, a1, a2⟩; rcases d₁ with ⟨x0, x1, x2⟩; rcases d₂ with ⟨y0, y1, y2⟩
          simp only [vadd, vsmul]; ext <;> dsimp only <;> ring
      have hT_eq : ({vadd a d₁, vadd (vadd a d₁) d₁, vadd (vadd a d₁) (vadd d₁ d₂)} : Finset (AG3Pt K)) =
          {a, vadd a d₁, vadd a d₂} := by
        have h1 : vadd (vadd a d₁) d₁ = a := by rw [vadd_assoc, vadd_self, vadd_zero]
        have h2 : vadd (vadd a d₁) (vadd d₁ d₂) = vadd a d₂ := by
          rw [← vadd_assoc, vadd_assoc a d₁ d₁, vadd_self, vadd_zero]
        rw [h1, h2]; ext x; simp [or_left_comm]
      rw [hP_eq, ← hT_eq]
      exact hh.affPlane_h_le_of_nonmissing_dirs hK8 hc' hm1 hnm12
    · exact hh.affPlane_h_le_of_nonmissing_dirs hK8 hc hm1 hm2

/-- **Exact Dual Matroid Rank on Non-Coplanar 4-Sets (`8 ≤ |K|`):**
Every 4 non-coplanar points `{a, b, c, d}` in `AG(3, K)` (`det3 (b-a) (c-a) (d-a) ≠ 0`)
close to all of `AG(3, K)` at zero cost, forcing `h {a, b, c, d} = 4`! -/
theorem IsAG3DualPoly.noncoplanar_h_eq_four
    (hK8 : 8 ≤ Fintype.card K) {h : Finset (AG3Pt K) → ℝ} (hh : IsAG3DualPoly K h)
    {a b c d : AG3Pt K} (hdet : det3 (vadd b a) (vadd c a) (vadd d a) ≠ 0) :
    h {a, b, c, d} = 4 := by
  let d₁ := vadd b a
  let d₂ := vadd c a
  let d₃ := vadd d a
  have hdet' : det3 d₁ d₂ d₃ ≠ 0 := hdet
  have hc12 : cross3 d₁ d₂ ≠ (0, 0, 0) := by
    intro h0; apply hdet'
    rw [det3_cyc, det3_cyc, det3, h0]; simp [dot3]
  let P := affPlane a d₁ d₂
  let coord (x : AG3Pt K) : K × K × K :=
    let y := vadd x a
    let detInv := (det3 d₁ d₂ d₃)⁻¹
    (dot3 (cross3 d₂ d₃) y * detInv,
     dot3 (cross3 d₃ d₁) y * detInv,
     dot3 (cross3 d₁ d₂) y * detInv)
  let mkPt (α β γ : K) : AG3Pt K :=
    vadd a (vadd (vsmul α d₁) (vadd (vsmul β d₂) (vsmul γ d₃)))
  have hcoord_mk : ∀ α β γ : K, coord (mkPt α β γ) = (α, β, γ) := by
    intro α β γ
    have hy : vadd (mkPt α β γ) a = vadd (vsmul α d₁) (vadd (vsmul β d₂) (vsmul γ d₃)) := by
      simp only [mkPt]; rw [vadd_comm a, vadd_assoc, vadd_self, vadd_zero]
    simp only [coord, hy, cramer_alpha, cramer_beta, cramer_gamma, mul_assoc,
      mul_inv_cancel₀ hdet', mul_one]
  have hmk_surj : ∀ x : AG3Pt K, ∃ α β γ : K, mkPt α β γ = x := by
    have hinj : Function.Injective (fun t : K × K × K => mkPt t.1 t.2.1 t.2.2) := by
      intro t1 t2 heq
      have := congrArg coord heq
      rwa [hcoord_mk, hcoord_mk] at this
    have hbij : Function.Bijective (fun t : K × K × K => mkPt t.1 t.2.1 t.2.2) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩
    intro x
    rcases hbij.2 x with ⟨⟨α, β, γ⟩, rfl⟩
    exact ⟨α, β, γ, rfl⟩
  have hmk_coord : ∀ x : AG3Pt K, mkPt (coord x).1 (coord x).2.1 (coord x).2.2 = x := by
    intro x; rcases hmk_surj x with ⟨α, β, γ, rfl⟩; rw [hcoord_mk]
  have hgamma_vadd : ∀ x y : AG3Pt K,
      dot3 (cross3 d₁ d₂) (vadd x y) = ((coord x).2.2 + (coord y).2.2) * det3 d₁ d₂ d₃ := by
    intro x y
    have hxy : vadd x y = vadd (vadd x a) (vadd y a) := by
      rw [vadd_comm y a, ← vadd_assoc, vadd_assoc x a a, vadd_self, vadd_zero]
    rw [hxy, dot3_vadd_right]
    simp only [coord, add_mul, mul_assoc, inv_mul_cancel₀ hdet', mul_one]
  have hmem_P_iff : ∀ x : AG3Pt K, x ∈ P ↔ (coord x).2.2 = 0 := by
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
      exact Finset.mem_image.mpr ⟨((coord x).1, (coord x).2.1),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hx⟩
  -- Step 0: `h (insert d P) ≤ h {a, b, c, d}` via `affPlane_h_le_triple`:
  have hS1_le : h (insert d P) ≤ h {a, b, c, d} := by
    have hP_le := hh.affPlane_h_le_triple hK8 (a := a) hc12
    have hba : vadd a d₁ = b := by simp only [d₁]; rw [vadd_comm b a, ← vadd_assoc, vadd_self, zero_vadd]
    have hca : vadd a d₂ = c := by simp only [d₂]; rw [vadd_comm c a, ← vadd_assoc, vadd_self, zero_vadd]
    rw [hba, hca] at hP_le
    have hs := hh.poly.submod P {a, b, c, d}
    have haP : a ∈ P := (hmem_P_iff a).mpr (by
      have : a = mkPt 0 0 0 := by simp [mkPt, zero_vsmul, vadd_zero]
      rw [this, hcoord_mk])
    have hbP : b ∈ P := (hmem_P_iff b).mpr (by
      have : b = mkPt 1 0 0 := by simp [mkPt, one_vsmul, zero_vsmul, vadd_zero, hba]
      rw [this, hcoord_mk])
    have hcP : c ∈ P := (hmem_P_iff c).mpr (by
      have : c = mkPt 0 1 0 := by simp [mkPt, one_vsmul, zero_vsmul, zero_vadd, vadd_zero, hca]
      rw [this, hcoord_mk])
    have hu : P ∪ {a, b, c, d} = insert d P := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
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
    have hi : ({a, b, c} : Finset (AG3Pt K)) ⊆ P ∩ {a, b, c, d} := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_inter.mpr ⟨haP, by simp⟩
      · exact Finset.mem_inter.mpr ⟨hbP, by simp⟩
      · exact Finset.mem_inter.mpr ⟨hcP, by simp⟩
    rw [hu] at hs
    linarith [hh.poly.mono hi]
  have hd_coord : coord d = (0, 0, 1) := by
    have : d = mkPt 0 0 1 := by
      simp only [mkPt, d₃, zero_vsmul, one_vsmul, zero_vadd]
      rw [vadd_comm d a, ← vadd_assoc, vadd_self, zero_vadd]
    rw [this, hcoord_mk]
  -- Round 1: Close `R1 := insert d P ∪ {x | γ(x) ∉ {0, 1} ∧ ¬ IsMissingDir (x + d)}` at zero cost!
  let S1 := insert d P
  let T1 := Finset.univ.filter (fun x : AG3Pt K =>
    ((coord x).2.2 ≠ 0 ∧ (coord x).2.2 ≠ 1) ∧ ¬ IsMissingDir (vadd x d))
  let R1 := S1 ∪ T1
  have hR1_le : h R1 ≤ h S1 := by
    refine polymatroid_union_le_of_insert_le hh.poly S1 T1 (fun x hx => ?_)
    rcases (Finset.mem_filter.mp hx).2 with ⟨⟨_, hγ1⟩, hnm_xd⟩
    let γ := (coord x).2.2
    have h1γ : 1 + γ ≠ 0 := fun h0 => hγ1 ((char2_add_eq_zero_iff 1 γ).mp h0).symm
    let u := vadd d (vsmul (1 + γ)⁻¹ (vadd x d))
    have hu_P : u ∈ P := by
      rw [hmem_P_iff]
      have hdot_u : dot3 (cross3 d₁ d₂) (vadd u a) = 0 := by
        have hua : vadd u a = vadd d₃ (vsmul (1 + γ)⁻¹ (vadd x d)) := by
          simp only [u, d₃]
          rw [vadd_assoc, vadd_comm (vsmul (1 + γ)⁻¹ (vadd x d)) a, ← vadd_assoc]
        rw [hua, dot3_vadd_right, dot3_vsmul_right, hgamma_vadd x d, hd_coord]
        have hdot_d3 : dot3 (cross3 d₁ d₂) d₃ = det3 d₁ d₂ d₃ := by
          calc dot3 (cross3 d₁ d₂) d₃ = det3 d₃ d₁ d₂ := by simp only [det3, dot3, mul_comm]
            _ = det3 d₁ d₂ d₃ := det3_cyc d₃ d₁ d₂
        rw [hdot_d3]
        change det3 d₁ d₂ d₃ + (1 + γ)⁻¹ * ((γ + 1) * det3 d₁ d₂ d₃) = 0
        rw [add_comm γ 1, ← mul_assoc, inv_mul_cancel₀ h1γ, one_mul, char2_add_self]
      simp only [coord, hdot_u, zero_mul]
    have hdu : vadd d u = vsmul (1 + γ)⁻¹ (vadd x d) := by
      simp only [u]; rw [← vadd_assoc, vadd_self, zero_vadd]
    have hnm_du : ¬ IsMissingDir (vadd d u) := by
      rw [hdu, isMissingDir_vsmul (inv_ne_zero h1γ)]; exact hnm_xd
    have hx_line : x ∈ affLine d (vadd d u) := by
      refine Finset.mem_image.mpr ⟨1 + γ, Finset.mem_univ _, ?_⟩
      rw [hdu, vsmul_vsmul, mul_inv_cancel₀ h1γ, one_vsmul]
      rw [vadd_comm x d, ← vadd_assoc, vadd_self, zero_vadd]
    exact hh.zero_cost_nonmissing_line hK8 (Finset.mem_insert_self d P)
      (Finset.mem_insert_of_mem hu_P) hnm_du hx_line
  -- Helper: on any fixed `γ ≠ 0` slice, at most 1 point in `P` makes an affine bijection miss-directed!
  have hbad_card_le_one : ∀ (f : AG3Pt K → AG3Pt K),
      Function.Injective f →
      (∃ k : K, k ≠ 0 ∧ ∀ u ∈ P, dot3 (cross3 d₁ d₂) (f u) = k) →
      (P.filter (fun u => IsMissingDir (f u))).card ≤ 1 := by
    intro f hf_inj ⟨k, hk0, hfk⟩
    refine Finset.card_le_one.mpr (fun u₁ hu₁ u₂ hu₂ => ?_)
    have hu1P := (Finset.mem_filter.mp hu₁).1
    have hu2P := (Finset.mem_filter.mp hu₂).1
    rcases (isMissingDir_iff _).mp (Finset.mem_filter.mp hu₁).2 with ⟨c₁, hc₁⟩
    rcases (isMissingDir_iff _).mp (Finset.mem_filter.mp hu₂).2 with ⟨c₂, hc₂⟩
    have heq_dot : dot3 (cross3 d₁ d₂) (c₁, c₁, c₁) = dot3 (cross3 d₁ d₂) (c₂, c₂, c₂) := by
      rw [← hc₁, ← hc₂, hfk u₁ hu1P, hfk u₂ hu2P]
    have hdot_c : ∀ t : K, dot3 (cross3 d₁ d₂) (t, t, t) = t * dot3 (cross3 d₁ d₂) (1, 1, 1) := by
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
  have hP_card : P.card = (Fintype.card K) ^ 2 := by
    dsimp only [P, affPlane]
    rw [Finset.card_image_of_injective]
    · simp [sq]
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
  have hR2_step : ∀ y ∈ (Finset.univ : Finset (AG3Pt K)), h (insert y R1) ≤ h R1 := by
    intro y _
    let γ := (coord y).2.2
    by_cases hγ0 : γ = 0
    · have hyP : y ∈ P := (hmem_P_iff y).mpr hγ0
      rw [Finset.insert_eq_of_mem (Finset.mem_union_left _ (Finset.mem_insert_of_mem hyP))]
    · -- Pick `γ' ∈ K \ {0, 1, γ}` (exists since `3 < 8 ≤ |K|`):
      have hex_g' : ∃ γ' : K, γ' ∉ ({0, 1, γ} : Finset K) := by
        apply exists_notMem_of_card_lt
        have hle : ({0, 1, γ} : Finset K).card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
        omega
      rcases hex_g' with ⟨γ', hγ'_not⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hγ'_not
      rcases hγ'_not with ⟨hγ'_0, hγ'_1, hγ'_ne⟩
      let lam := γ' * γ⁻¹
      have h1lam : 1 + lam ≠ 0 := by
        intro h0
        have h1 : lam = 1 := ((char2_add_eq_zero_iff 1 lam).mp h0).symm
        have h2 := congrArg (· * γ) h1
        simp only [lam, mul_assoc, inv_mul_cancel₀ hγ0, mul_one, one_mul] at h2
        exact hγ'_ne h2
      let f1 : AG3Pt K → AG3Pt K := fun u => vadd y u
      let vfun : AG3Pt K → AG3Pt K := fun u => vadd u (vsmul lam (vadd y u))
      let f2 : AG3Pt K → AG3Pt K := fun u => vadd (vfun u) d
      have hf1_inj : Function.Injective f1 := by
        intro u₁ u₂ heq
        have := congrArg (vadd y) heq
        rwa [← vadd_assoc, vadd_self, zero_vadd, ← vadd_assoc, vadd_self, zero_vadd] at this
      have hv_eq : ∀ u : AG3Pt K, vfun u = vadd (vsmul (1 + lam) u) (vsmul lam y) := by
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
        have hγ'1 : γ' + 1 ≠ 0 := fun h0 => hγ'_1 ((char2_add_eq_zero_iff γ' 1).mp h0)
        refine hbad_card_le_one f2 hf2_inj ⟨(γ' + 1) * det3 d₁ d₂ d₃, mul_ne_zero hγ'1 hdet', ?_⟩
        intro u hu
        rw [hgamma_vadd (vfun u) d, hv_gamma u hu, hd_coord]
      let bad := P.filter (fun u => IsMissingDir (f1 u)) ∪ P.filter (fun u => IsMissingDir (f2 u))
      have hbad_lt : bad.card < P.card := by
        dsimp only [bad]
        have hle := Finset.card_union_le (P.filter (fun u => IsMissingDir (f1 u)))
          (P.filter (fun u => IsMissingDir (f2 u)))
        have hq2 : 64 ≤ (Fintype.card K) ^ 2 := by nlinarith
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
        ⟨Finset.mem_univ _, by rw [hv_gamma u huP]; exact ⟨hγ'_0, hγ'_1⟩, hnm2⟩)
      have hlam_nz : lam ≠ 0 := mul_ne_zero hγ'_0 (inv_ne_zero hγ0)
      have huv_eq : vadd u (vfun u) = vsmul lam (vadd y u) := by
        simp only [vfun]; rw [← vadd_assoc, vadd_self, zero_vadd]
      have hnm_uv : ¬ IsMissingDir (vadd u (vfun u)) := by
        rw [huv_eq, isMissingDir_vsmul hlam_nz]; exact hnm1
      have hy_line : y ∈ affLine u (vadd u (vfun u)) := by
        refine Finset.mem_image.mpr ⟨lam⁻¹, Finset.mem_univ _, ?_⟩
        rw [huv_eq, vsmul_vsmul, inv_mul_cancel₀ hlam_nz, one_vsmul]
        rw [vadd_comm y u, ← vadd_assoc, vadd_self, zero_vadd]
      exact hh.zero_cost_nonmissing_line hK8 hu_R1 hv_R1 hnm_uv hy_line
  have hU_le : h (R1 ∪ Finset.univ) ≤ h R1 :=
    polymatroid_union_le_of_insert_le hh.poly R1 Finset.univ hR2_step
  have hU_eq : R1 ∪ Finset.univ = Finset.univ := by ext x; simp
  rw [hU_eq, hh.univ_eq] at hU_le
  have hle4 : h {a, b, c, d} ≤ 4 := hh.le_four _
  linarith

/-- **Exact Dual Matroid Rank on Affine Planes (`8 ≤ |K|`):**
Every affine plane `affPlane a d₁ d₂` (`cross3 d₁ d₂ ≠ 0`) has `h (affPlane a d₁ d₂) = 3`! -/
theorem IsAG3DualPoly.affPlane_h_eq_three
    (hK8 : 8 ≤ Fintype.card K) {h : Finset (AG3Pt K) → ℝ} (hh : IsAG3DualPoly K h)
    {a d₁ d₂ : AG3Pt K} (hc : cross3 d₁ d₂ ≠ (0, 0, 0)) :
    h (affPlane a d₁ d₂) = 3 := by
  have hle3 : h (affPlane a d₁ d₂) ≤ 3 := by
    have h1 := hh.affPlane_h_le_triple hK8 (a := a) hc
    have h2 := hh.le_card {a, vadd a d₁, vadd a d₂}
    have h3 : ({a, vadd a d₁, vadd a d₂} : Finset (AG3Pt K)).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
    have h4 : (({a, vadd a d₁, vadd a d₂} : Finset (AG3Pt K)).card : ℝ) ≤ 3 := by exact_mod_cast h3
    linarith
  have hex_d : ∃ d₃ : AG3Pt K, det3 d₁ d₂ d₃ ≠ 0 := by
    by_cases h0 : (cross3 d₁ d₂).1 ≠ 0
    · exact ⟨(1, 0, 0), by rw [det3_cyc, det3_cyc]; simp [det3, dot3, h0]⟩
    · push Not at h0
      by_cases h1 : (cross3 d₁ d₂).2.1 ≠ 0
      · exact ⟨(0, 1, 0), by rw [det3_cyc, det3_cyc]; simp [det3, dot3, h1]⟩
      · push Not at h1
        have h2 : (cross3 d₁ d₂).2.2 ≠ 0 := by
          intro h2; apply hc
          rcases hcr : cross3 d₁ d₂ with ⟨c1, c2, c3⟩
          rw [hcr] at h0 h1 h2; dsimp only at h0 h1 h2; rw [h0, h1, h2]
        exact ⟨(0, 0, 1), by rw [det3_cyc, det3_cyc]; simp [det3, dot3, h2]⟩
  rcases hex_d with ⟨d₃, hd₃⟩
  let d := vadd a d₃
  have hdet : det3 (vadd (vadd a d₁) a) (vadd (vadd a d₂) a) (vadd d a) ≠ 0 := by
    have h1 : vadd (vadd a d₁) a = d₁ := by rw [vadd_comm a d₁, vadd_assoc, vadd_self, vadd_zero]
    have h2 : vadd (vadd a d₂) a = d₂ := by rw [vadd_comm a d₂, vadd_assoc, vadd_self, vadd_zero]
    have h3 : vadd d a = d₃ := by simp only [d]; rw [vadd_comm a d₃, vadd_assoc, vadd_self, vadd_zero]
    rwa [h1, h2, h3]
  have h4 := hh.noncoplanar_h_eq_four hK8 hdet
  have hsub : ({a, vadd a d₁, vadd a d₂, d} : Finset (AG3Pt K)) ⊆ affPlane a d₁ d₂ ∪ {d} := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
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

end DualMatroidEmergence

/-! ## Section 3: `PG(2, K)` Cross-Section, Frozen Slice Extraction (`8 ≤ |K|`), and `|K| = 4` Bridge -/

section PG2KExtraction

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

/-- Canonical projective normalization predicate for `PG(2, K)` inside `AG(3, K) = K³`:
first nonzero coordinate equals `1`. -/
def IsPG2KRep (v : AG3Pt K) : Prop :=
  v.1 = 1 ∨ (v.1 = 0 ∧ v.2.1 = 1) ∨ (v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 = 1)

instance instDecidablePredIsPG2KRep : DecidablePred (IsPG2KRep (K := K)) :=
  fun v => inferInstanceAs (Decidable (v.1 = 1 ∨ (v.1 = 0 ∧ v.2.1 = 1) ∨ (v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 = 1)))

/-- The `q² + q + 1` projective points of `PG(2, K)` (`q = |K|`). -/
abbrev PG2KPt (K : Type*) [Field K] [CharP K 2] := {v : AG3Pt K // IsPG2KRep v}

lemma card_PG2KPt : Fintype.card (PG2KPt K) = (Fintype.card K) ^ 2 + Fintype.card K + 1 := by
  let e : PG2KPt K ≃ ((K × K) ⊕ K ⊕ Unit) :=
    { toFun := fun ⟨⟨x, y, z⟩, h⟩ =>
        if x = 1 then Sum.inl (y, z)
        else if y = 1 then Sum.inr (Sum.inl z)
        else Sum.inr (Sum.inr ())
      invFun := fun s =>
        match s with
        | Sum.inl (y, z) => ⟨(1, y, z), Or.inl rfl⟩
        | Sum.inr (Sum.inl z) => ⟨(0, 1, z), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        | Sum.inr (Sum.inr ()) => ⟨(0, 0, 1), Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
      left_inv := fun ⟨⟨x, y, z⟩, h⟩ => by
        apply Subtype.ext
        rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · dsimp only at h1; simp [h1]
        · dsimp only at h1 h2; simp [h1, h2, zero_ne_one]
        · dsimp only at h1 h2 h3; simp [h1, h2, h3, zero_ne_one]
      right_inv := fun s => by
        rcases s with ⟨y, z⟩ | z | ⟨⟩ <;> simp [zero_ne_one] }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unique, sq]
  ring

/-- Collinearity of three points in `PG(2, K)`: `det3 a b c = 0`. -/
def PG2KCollinear (a b c : PG2KPt K) : Prop := det3 a.1 b.1 c.1 = 0

instance instDecidablePG2KCollinear (a b c : PG2KPt K) : Decidable (PG2KCollinear a b c) :=
  inferInstanceAs (Decidable (det3 a.1 b.1 c.1 = 0))

/-- The projective line through `a, b` in `PG(2, K)`. -/
def pg2KLine (a b : PG2KPt K) : Finset (PG2KPt K) :=
  Finset.univ.filter (fun p => det3 a.1 b.1 p.1 = 0)

lemma pg2K_ne_zero (a : PG2KPt K) : a.1 ≠ (0, 0, 0) := by
  intro h0
  rcases a with ⟨⟨x, y, z⟩, ha⟩
  dsimp only at h0
  rcases Prod.mk.inj h0 with ⟨rfl, h2⟩
  rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
  rcases ha with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> exact zero_ne_one h

lemma pg2K_cross3_ne_zero {a b : PG2KPt K} (hab : a ≠ b) : cross3 a.1 b.1 ≠ (0, 0, 0) := by
  intro hc
  apply hab; apply Subtype.ext
  have hc1 : a.1.2.1 * b.1.2.2 + a.1.2.2 * b.1.2.1 = 0 := congrArg Prod.fst hc
  have hc2 : a.1.2.2 * b.1.1 + a.1.1 * b.1.2.2 = 0 := congrArg (fun p => p.2.1) hc
  have hc3 : a.1.1 * b.1.2.1 + a.1.2.1 * b.1.1 = 0 := congrArg (fun p => p.2.2) hc
  rcases a.2 with ha1 | ⟨ha1, ha2⟩ | ⟨ha1, ha2, ha3⟩ <;>
    rcases b.2 with hb1 | ⟨hb1, hb2⟩ | ⟨hb1, hb2, hb3⟩
  · rw [ha1, hb1, one_mul, mul_one] at hc2 hc3
    have h2 : a.1.2.1 = b.1.2.1 := ((char2_add_eq_zero_iff _ _).mp hc3).symm
    have h3 : a.1.2.2 = b.1.2.2 := (char2_add_eq_zero_iff _ _).mp hc2
    ext <;> simp only [ha1, hb1, h2, h3]
  · rw [ha1, hb1, hb2, one_mul, mul_zero, add_zero] at hc3; exact absurd hc3 one_ne_zero
  · rw [ha1, hb1, hb3, one_mul, mul_zero, zero_add] at hc2; exact absurd hc2 one_ne_zero
  · rw [ha1, ha2, hb1, one_mul, zero_mul, zero_add] at hc3; exact absurd hc3 one_ne_zero
  · rw [ha2, hb2, one_mul, mul_one] at hc1
    have h3 : a.1.2.2 = b.1.2.2 := ((char2_add_eq_zero_iff _ _).mp hc1).symm
    ext <;> simp only [ha1, hb1, ha2, hb2, h3]
  · rw [ha2, hb2, hb3, one_mul, mul_zero, add_zero] at hc1; exact absurd hc1 one_ne_zero
  · rw [ha1, ha3, hb1, one_mul, zero_mul, add_zero] at hc2; exact absurd hc2 one_ne_zero
  · rw [ha2, ha3, hb2, one_mul, zero_mul, zero_add] at hc1; exact absurd hc1 one_ne_zero
  · ext <;> simp only [ha1, hb1, ha2, hb2, ha3, hb3]

lemma det3_eq_dot3_cross3 (u v w : AG3Pt K) : det3 u v w = dot3 (cross3 u v) w := by
  calc det3 u v w = det3 v w u := det3_cyc u v w
    _ = det3 w u v := det3_cyc v w u
    _ = dot3 (cross3 u v) w := by simp only [det3, dot3, mul_comm]

lemma pg2K_mem_affPlane_iff {a b : PG2KPt K} (hab : a ≠ b) (p : PG2KPt K) :
    p.1 ∈ affPlane (0, 0, 0) a.1 b.1 ↔ p ∈ pg2KLine a b := by
  have hc := pg2K_cross3_ne_zero hab
  constructor
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨⟨α, β⟩, _, heq⟩
    simp only [pg2KLine, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← heq, zero_vadd, det3_eq_dot3_cross3, dot3_vadd_right, dot3_vsmul_right, dot3_vsmul_right]
    have h1 : dot3 (cross3 a.1 b.1) a.1 = 0 := by simpa [dot3, mul_comm] using dot3_cross3_left a.1 b.1
    have h2 : dot3 (cross3 a.1 b.1) b.1 = 0 := by simpa [dot3, mul_comm] using dot3_cross3_right a.1 b.1
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  · intro hp
    have hdet0 : det3 a.1 b.1 p.1 = 0 := (Finset.mem_filter.mp hp).2
    let P := affPlane (0, 0, 0) a.1 b.1
    let Z := Finset.univ.filter (fun x : AG3Pt K => det3 a.1 b.1 x = 0)
    have hsub : P ⊆ Z := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨α, β⟩, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [zero_vadd, det3_eq_dot3_cross3, dot3_vadd_right, dot3_vsmul_right, dot3_vsmul_right]
      have h1 : dot3 (cross3 a.1 b.1) a.1 = 0 := by simpa [dot3, mul_comm] using dot3_cross3_left a.1 b.1
      have h2 : dot3 (cross3 a.1 b.1) b.1 = 0 := by simpa [dot3, mul_comm] using dot3_cross3_right a.1 b.1
      rw [h1, h2, mul_zero, mul_zero, add_zero]
    have hP_card : P.card = (Fintype.card K) ^ 2 := by
      dsimp only [P, affPlane]
      rw [Finset.card_image_of_injective]
      · simp [sq]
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
            ext <;> dsimp only [vadd, vsmul] <;> ring
          rwa [← h2]
        obtain ⟨hα, hβ⟩ := lin_indep_of_cross3_ne_zero hc hdiff
        rw [(char2_add_eq_zero_iff _ _).mp hα, (char2_add_eq_zero_iff _ _).mp hβ]
    have hZ_card : Z.card = (Fintype.card K) ^ 2 := by
      let n := cross3 a.1 b.1
      have hZ_eq : Z = Finset.univ.filter (fun x : AG3Pt K => dot3 n x = 0) := by
        ext x; simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, det3_eq_dot3_cross3, n]
      rw [hZ_eq]
      have hcard_norm : ∀ u : AG3Pt K, u ≠ (0, 0, 0) →
          (Finset.univ.filter (fun x : AG3Pt K => dot3 u x = 0)).card = (Fintype.card K) ^ 2 := by
        intro u hu
        by_cases hu0 : u.1 ≠ 0
        · let e : K × K → AG3Pt K := fun p => ((u.2.1 * p.1 + u.2.2 * p.2) * u.1⁻¹, p.1, p.2)
          have him : (Finset.univ : Finset (K × K)).image e =
              Finset.univ.filter (fun x : AG3Pt K => dot3 u x = 0) := by
            ext ⟨x0, x1, x2⟩
            rw [Finset.mem_image, Finset.mem_filter]
            simp only [Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨p1, p2⟩, heq⟩
              rw [← heq]; simp only [e, dot3]
              have h1 : u.1 * ((u.2.1 * p1 + u.2.2 * p2) * u.1⁻¹) = u.2.1 * p1 + u.2.2 * p2 := by
                rw [mul_comm (u.2.1 * p1 + u.2.2 * p2), ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
              rw [h1, add_assoc, char2_add_self]
            · intro hdot
              dsimp only [dot3] at hdot
              have hx0 : (u.2.1 * x1 + u.2.2 * x2) * u.1⁻¹ = x0 := by
                have h1 : u.2.1 * x1 + u.2.2 * x2 = u.1 * x0 := by
                  rw [add_assoc] at hdot; exact ((char2_add_eq_zero_iff _ _).mp hdot).symm
                rw [h1, mul_comm u.1 x0, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
              exact ⟨(x1, x2), by simp only [e, hx0]⟩
          rw [← him, Finset.card_image_of_injective]
          · simp [sq]
          · intro ⟨a1, a2⟩ ⟨b1, b2⟩ heq
            exact Prod.ext (congrArg (fun p : AG3Pt K => p.2.1) heq) (congrArg (fun p : AG3Pt K => p.2.2) heq)
        · push Not at hu0
          by_cases hu1 : u.2.1 ≠ 0
          · let e : K × K → AG3Pt K := fun p => (p.1, (u.2.2 * p.2) * u.2.1⁻¹, p.2)
            have him : (Finset.univ : Finset (K × K)).image e =
                Finset.univ.filter (fun x : AG3Pt K => dot3 u x = 0) := by
              ext ⟨x0, x1, x2⟩
              rw [Finset.mem_image, Finset.mem_filter]
              simp only [Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨p1, p2⟩, heq⟩
                rw [← heq]; simp only [e, dot3, hu0, zero_mul, zero_add]
                have h1 : u.2.1 * (u.2.2 * p2 * u.2.1⁻¹) = u.2.2 * p2 := by
                  rw [mul_comm (u.2.2 * p2), ← mul_assoc, mul_inv_cancel₀ hu1, one_mul]
                rw [h1, char2_add_self]
              · intro hdot
                simp only [dot3, hu0, zero_mul, zero_add] at hdot
                have hx1 : u.2.2 * x2 * u.2.1⁻¹ = x1 := by
                  have h1 : u.2.2 * x2 = u.2.1 * x1 := ((char2_add_eq_zero_iff _ _).mp hdot).symm
                  rw [h1, mul_comm u.2.1 x1, mul_assoc, mul_inv_cancel₀ hu1, mul_one]
                exact ⟨(x0, x2), by simp only [e, hx1]⟩
            rw [← him, Finset.card_image_of_injective]
            · simp [sq]
            · intro ⟨a1, a2⟩ ⟨b1, b2⟩ heq
              exact Prod.ext (congrArg (fun p : AG3Pt K => p.1) heq) (congrArg (fun p : AG3Pt K => p.2.2) heq)
          · push Not at hu1
            have hu2 : u.2.2 ≠ 0 := by
              intro h2; apply hu
              rcases u with ⟨u1, u2, u3⟩; dsimp only at hu0 hu1 h2; rw [hu0, hu1, h2]
            let e : K × K → AG3Pt K := fun p => (p.1, p.2, 0)
            have him : (Finset.univ : Finset (K × K)).image e =
                Finset.univ.filter (fun x : AG3Pt K => dot3 u x = 0) := by
              ext ⟨x0, x1, x2⟩
              rw [Finset.mem_image, Finset.mem_filter]
              simp only [Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨p1, p2⟩, heq⟩; rw [← heq]; simp [e, dot3, hu0, hu1]
              · intro hdot
                simp only [dot3, hu0, hu1, zero_mul, zero_add] at hdot
                have hx2 : x2 = 0 := (mul_eq_zero.mp hdot).resolve_left hu2
                exact ⟨(x0, x1), by subst hx2; rfl⟩
            rw [← him, Finset.card_image_of_injective]
            · simp [sq]
            · intro ⟨a1, a2⟩ ⟨b1, b2⟩ heq
              exact Prod.ext (congrArg (fun p : AG3Pt K => p.1) heq) (congrArg (fun p : AG3Pt K => p.2.1) heq)
      exact hcard_norm n hc
    have hPZ : P = Z := Finset.eq_of_subset_of_card_le hsub (by omega)
    change p.1 ∈ P
    rw [hPZ]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdet0⟩

/-- Exact specification of a `PG(2, K)*` almost-affine code extracted from an optimal
recoverable code on `ag3Graph K` (`q = |K|`, dimension `q² + q - 2`). -/
structure PG2KCodeSpec (K : Type*) [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    {S : Type*} [Fintype S] [DecidableEq S]
    (C' : Finset (PG2KPt K → S)) : Prop where
  card_eq : C'.card = (Fintype.card S) ^ ((Fintype.card K) ^ 2 + Fintype.card K - 2)
  noncollinear_bijective :
    ∀ a b c : PG2KPt K, ¬ PG2KCollinear a b c →
      Function.Bijective
        (fun x : {y // y ∈ C'} =>
          fun p : {q : PG2KPt K // q ∉ ({a, b, c} : Finset (PG2KPt K))} => x.1 p.1)
  line_recovery :
    ∀ a b v : PG2KPt K, a ≠ b → v ∉ pg2KLine a b →
      ∀ x₁ ∈ C', ∀ x₂ ∈ C',
        (∀ p : PG2KPt K, p ∉ insert v (pg2KLine a b) → x₁ p = x₂ p) → x₁ v = x₂ v

/-- The `(q² + q + 1)`-point projective cross-section of `PG(2, K)` inside `AG(3, K)`. -/
def pg2KSection (K : Type*) [Field K] [CharP K 2] [Fintype K] [DecidableEq K] : Finset (AG3Pt K) :=
  Finset.univ.image (fun p : PG2KPt K => p.1)

/-- The frozen coordinates outside `{(0, 0, 0)} ∪ pg2KSection K`. -/
def frozenSetK (K : Type*) [Field K] [CharP K 2] [Fintype K] [DecidableEq K] : Finset (AG3Pt K) :=
  Finset.univ \ insert (0, 0, 0) (pg2KSection K)

lemma zero_notMem_pg2KSection : ((0, 0, 0) : AG3Pt K) ∉ pg2KSection K := by
  intro hm
  rcases Finset.mem_image.mp hm with ⟨p, _, hp⟩
  exact pg2K_ne_zero p hp

lemma pg2KSection_card : (pg2KSection K).card = (Fintype.card K) ^ 2 + Fintype.card K + 1 := by
  rw [pg2KSection, Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, card_PG2KPt]

lemma frozenSetK_card (hK4 : 4 ≤ Fintype.card K) :
    (frozenSetK K).card = (Fintype.card K) ^ 3 - (Fintype.card K) ^ 2 - Fintype.card K - 2 := by
  rw [frozenSetK, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_AG3Pt,
    Finset.card_insert_of_notMem zero_notMem_pg2KSection, pg2KSection_card]
  have h1 : (Fintype.card K) ^ 2 + Fintype.card K + 2 ≤ (Fintype.card K) ^ 3 := by nlinarith
  omega

/-- **Zero-LP `PG(2, K)*` Extraction Theorem (`8 ≤ |K|`):**
Every optimal (possibly nonlinear) recoverable code `C` on `ag3Graph K` (`|C| = |S|^{q^3 - 4}`,
`|S| ≥ 2`) over any characteristic-2 finite field `K` with `8 ≤ |K|` contracts at `(0, 0, 0)`
to an exact `PG(2, K)*` code `C'` satisfying `PG2KCodeSpec K C'`. -/
theorem ag3K_optimal_code_extracts_pg2K
    (hK8 : 8 ≤ Fintype.card K)
    {S : Type*} [Fintype S] [DecidableEq S]
    (hS : 2 ≤ Fintype.card S)
    (C : Finset (AG3Pt K → S))
    (hrec : IsRecoverableCode (ag3Graph K) C)
    (hcard : C.card = (Fintype.card S) ^ ((Fintype.card K) ^ 3 - 4)) :
    ∃ C' : Finset (PG2KPt K → S), PG2KCodeSpec K C' := by
  classical
  set q := Fintype.card K with hq_def
  have hK4 : 4 ≤ q := by omega
  have hq3_ge : 4 ≤ q ^ 3 := by
    have hq2 : 16 ≤ q ^ 2 := by nlinarith
    nlinarith
  have hdim_split : (q ^ 3 - 4) = (q ^ 2 + q - 2) + (q ^ 3 - q ^ 2 - q - 2) := by
    have h1 : q ^ 2 + q + 2 ≤ q ^ 3 := by nlinarith
    have h2 : 2 ≤ q ^ 2 + q := by nlinarith
    omega
  have hS_pos : 0 < Fintype.card S := by omega
  have : Nonempty S := Fintype.card_pos_iff.mp hS_pos
  have hC_pos : 0 < C.card := by rw [hcard]; exact pow_pos hS_pos _
  have hC_ne : C.Nonempty := Finset.card_pos.mp hC_pos
  have : Nonempty {c // c ∈ C} := ⟨⟨hC_ne.choose, hC_ne.choose_spec⟩⟩
  let logS : ℝ := Real.log (Fintype.card S : ℝ)
  have hlogS_pos : 0 < logS := by
    apply Real.log_pos; exact_mod_cast (show 1 < Fintype.card S by omega)
  let P : FinDist {c // c ∈ C} := uniformFinDist {c // c ∈ C}
  let X : ∀ _ : AG3Pt K, {c // c ∈ C} → S := fun v c => c.1 v
  obtain ⟨hf_poly, hf_univ, hf_marg⟩ :=
    dualCodePolymatroid_spec (ag3Graph K).Adj (fun v => (ag3Graph K).loopless.irrefl v) C hrec
  let h : Finset (AG3Pt K) → ℝ := fun A => dualCodePolymatroid C A / logS
  have hC_log : Real.log (C.card : ℝ) = ((q ^ 3 - 4 : ℕ) : ℝ) * logS := by
    rw [hcard, Nat.cast_pow, Real.log_pow]
  have hh : IsAG3DualPoly K h :=
    { poly :=
        { empty_eq := by simp [h, hf_poly.empty_eq]
          mono := fun hAB => div_le_div_of_nonneg_right (hf_poly.mono hAB) hlogS_pos.le
          submod := fun A B => by
            dsimp only [h]; rw [← add_div, ← add_div]
            exact div_le_div_of_nonneg_right (hf_poly.submod A B) hlogS_pos.le }
      univ_eq := by
        dsimp only [h]
        rw [hf_univ, card_AG3Pt, ← hq_def, hC_log]
        have hsub : ((q ^ 3 : ℕ) : ℝ) - ((q ^ 3 - 4 : ℕ) : ℝ) = 4 := by
          have : ((q ^ 3 - 4 : ℕ) : ℝ) + 4 = ((q ^ 3 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel hq3_ge
          linarith
        have hnum : ((q ^ 3 : ℕ) : ℝ) * logS - ((q ^ 3 - 4 : ℕ) : ℝ) * logS = 4 * logS := by
          rw [← sub_mul, hsub]
        change (((q ^ 3 : ℕ) : ℝ) * logS - ((q ^ 3 - 4 : ℕ) : ℝ) * logS) / logS = 4
        rw [hnum, mul_div_cancel_right₀ _ hlogS_pos.ne']
      marg := fun v A hv hno => by
        dsimp only [h]
        rw [← sub_div, hf_marg v A hv (fun u hu hadj => hno u hu hadj.symm), div_self hlogS_pos.ne'] }
  have hP_univ : P.H (restrictX X Finset.univ) = ((q ^ 3 - 4 : ℕ) : ℝ) * logS := by
    have hinj : Function.Injective (restrictX X (Finset.univ : Finset (AG3Pt K))) := by
      intro c₁ c₂ heq
      apply Subtype.ext; funext v; exact congrFun heq ⟨v, Finset.mem_univ v⟩
    have h1 : P.H (restrictX X Finset.univ) = P.H id := by
      simpa [Function.comp_def] using P.H_comp_injective id (restrictX X Finset.univ) hinj
    have h2 : P.H id = P.ent := by
      simp only [FinDist.H, FinDist.ent, FinDist.map, id_eq]
      refine Finset.sum_congr rfl fun ω _ => by simp
    rw [h1, h2, ent_uniformFinDist, Fintype.card_coe, hC_log]
  have hH_compl : ∀ A : Finset (AG3Pt K),
      P.H (restrictX X (Finset.univ \ A)) = (((q ^ 3 - 4 : ℕ) : ℝ) - (A.card : ℝ) + h A) * logS := by
    intro A
    have hdef : h A * logS = dualCodePolymatroid C A := div_mul_cancel₀ _ hlogS_pos.ne'
    dsimp only [dualCodePolymatroid] at hdef
    change h A * logS = (A.card : ℝ) * logS + P.H (restrictX X (Finset.univ \ A)) - P.H (restrictX X Finset.univ) at hdef
    rw [hP_univ] at hdef
    linarith
  -- Step 1: `h (insert (0,0,0) (pg2KSection K)) = 4`:
  have hK_eq : h (insert (0, 0, 0) (pg2KSection K)) = 4 := by
    have hdet : det3 (vadd ((1, 0, 0) : AG3Pt K) (0, 0, 0))
        (vadd ((0, 1, 0) : AG3Pt K) (0, 0, 0))
        (vadd ((0, 0, 1) : AG3Pt K) (0, 0, 0)) ≠ 0 := by
      simp [det3, dot3, cross3, vadd]
    have h4 : h {(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)} = 4 := hh.noncoplanar_h_eq_four hK8 hdet
    have hsub : ({(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)} : Finset (AG3Pt K)) ⊆
        insert (0, 0, 0) (pg2KSection K) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨(1, 0, 0), Or.inl rfl⟩, Finset.mem_univ _, rfl⟩)
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨(0, 1, 0), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, Finset.mem_univ _, rfl⟩)
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨(0, 0, 1), Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩, Finset.mem_univ _, rfl⟩)
    linarith [hh.poly.mono hsub, hh.le_four (insert (0, 0, 0) (pg2KSection K))]
  have hH_frozen : P.H (restrictX X (frozenSetK K)) = Real.log (Fintype.card (∀ _ : frozenSetK K, S) : ℝ) := by
    have h1 := hH_compl (insert (0, 0, 0) (pg2KSection K))
    have hKc : (insert (0, 0, 0) (pg2KSection K)).card = q ^ 2 + q + 2 := by
      rw [Finset.card_insert_of_notMem zero_notMem_pg2KSection, pg2KSection_card, ← hq_def]
    have hfc : (frozenSetK K).card = q ^ 3 - q ^ 2 - q - 2 := frozenSetK_card hK4
    have hcard_f : (Fintype.card (∀ _ : frozenSetK K, S) : ℝ) = (Fintype.card S : ℝ) ^ (q ^ 3 - q ^ 2 - q - 2) := by
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hfc]
      push_cast; rfl
    rw [hK_eq, hKc] at h1
    rw [hcard_f, Real.log_pow]
    have hnat : (q ^ 3 - 4) + 4 = (q ^ 3 - q ^ 2 - q - 2) + (q ^ 2 + q + 2) := by
      have h1' : q ^ 2 + q + 2 ≤ q ^ 3 := by nlinarith
      omega
    have hreal : ((q ^ 3 - 4 : ℕ) : ℝ) - ((q ^ 2 + q + 2 : ℕ) : ℝ) + 4 = ((q ^ 3 - q ^ 2 - q - 2 : ℕ) : ℝ) := by
      have : ((q ^ 3 - 4 : ℕ) : ℝ) + 4 = ((q ^ 3 - q ^ 2 - q - 2 : ℕ) : ℝ) + ((q ^ 2 + q + 2 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    rw [hreal] at h1
    exact h1
  let s0 : S := Classical.arbitrary S
  let y0 : (∀ _ : frozenSetK K, S) := fun _ => s0
  let Cf : Finset (AG3Pt K → S) := C.filter (fun c => ∀ v ∈ frozenSetK K, c v = s0)
  have hCf_card : Cf.card = (Fintype.card S) ^ (q ^ 2 + q - 2) := by
    have hfib := uniformFinDist_fiber_card_of_H_eq_log_card (restrictX X (frozenSetK K)) hH_frozen y0
    have hcard_fib : (Finset.univ.filter (fun ω : {c // c ∈ C} => restrictX X (frozenSetK K) ω = y0)).card = Cf.card := by
      refine Finset.card_bij (fun ω _ => ω.1) ?_ ?_ ?_
      · intro ω hω
        have hEq := (Finset.mem_filter.mp hω).2
        exact Finset.mem_filter.mpr ⟨ω.2, fun v hv => congrFun hEq ⟨v, hv⟩⟩
      · intro ω₁ _ ω₂ _ hEq; exact Subtype.ext hEq
      · intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hcC, hcy⟩
        refine ⟨⟨c, hcC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        funext ⟨v, hv⟩; exact hcy v hv
    rw [hcard_fib, Fintype.card_coe, hcard] at hfib
    have hcard_f : Fintype.card (∀ _ : frozenSetK K, S) = (Fintype.card S) ^ (q ^ 3 - q ^ 2 - q - 2) := by
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe, frozenSetK_card hK4]
    rw [hcard_f] at hfib
    have hpow : (Fintype.card S) ^ (q ^ 3 - 4) =
        (Fintype.card S) ^ (q ^ 2 + q - 2) * (Fintype.card S) ^ (q ^ 3 - q ^ 2 - q - 2) := by
      rw [← pow_add, ← hdim_split]
    rw [hpow] at hfib
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hS_pos _) hfib
  let proj : (AG3Pt K → S) → (PG2KPt K → S) := fun c p => c p.1
  let C' : Finset (PG2KPt K → S) := Cf.image proj
  have hproj_inj : Set.InjOn proj Cf := by
    intro c₁ hc₁ c₂ hc₂ hEq
    rcases Finset.mem_filter.mp hc₁ with ⟨hc₁C, hf₁⟩
    rcases Finset.mem_filter.mp hc₂ with ⟨hc₂C, hf₂⟩
    have hag_ne0 : ∀ v : AG3Pt K, v ≠ (0, 0, 0) → c₁ v = c₂ v := by
      intro v hv0
      by_cases hsec : v ∈ pg2KSection K
      · rcases Finset.mem_image.mp hsec with ⟨p, _, rfl⟩
        exact congrFun hEq p
      · have hfr : v ∈ frozenSetK K := by
          simp only [frozenSetK, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, not_or]
          exact ⟨hv0, hsec⟩
        rw [hf₁ v hfr, hf₂ v hfr]
    funext v
    by_cases hv0 : v = (0, 0, 0)
    · subst hv0
      exact hrec (0, 0, 0) c₁ hc₁C c₂ hc₂C (fun u hadj => hag_ne0 u hadj.1)
    · exact hag_ne0 v hv0
  have hC'_card : C'.card = (Fintype.card S) ^ (q ^ 2 + q - 2) := by
    rw [Finset.card_image_of_injOn hproj_inj, hCf_card]
  refine ⟨C', ⟨hC'_card, ?_, ?_⟩⟩
  · -- Non-collinear triple `{a, b, c}`: `univ \ {a, b, c}` bijects `C'` onto `S^{q² + q - 2}`!
    intro a b c hnc
    let A4 : Finset (AG3Pt K) := {(0, 0, 0), a.1, b.1, c.1}
    have hdet4 : det3 (vadd a.1 (0, 0, 0)) (vadd b.1 (0, 0, 0)) (vadd c.1 (0, 0, 0)) ≠ 0 := by
      rwa [vadd_zero, vadd_zero, vadd_zero]
    have hA4 : h A4 = 4 := hh.noncoplanar_h_eq_four hK8 hdet4
    have hab : a ≠ b := by
      intro heq; subst heq; apply hnc
      rw [PG2KCollinear, det3_eq_dot3_cross3]
      have hcr : cross3 a.1 a.1 = (0, 0, 0) := by
        simp only [cross3]; ext <;> dsimp only
        · rw [mul_comm a.1.2.2, char2_add_self]
        · rw [mul_comm a.1.1, char2_add_self]
        · rw [mul_comm a.1.2.1, char2_add_self]
      rw [hcr]; simp [dot3]
    have hac : a ≠ c := by
      intro heq; subst heq; apply hnc
      rw [PG2KCollinear, det3_eq_dot3_cross3]
      simpa [dot3, mul_comm] using dot3_cross3_left a.1 b.1
    have hbc : b ≠ c := by
      intro heq; subst heq; apply hnc
      rw [PG2KCollinear, det3_eq_dot3_cross3]
      simpa [dot3, mul_comm] using dot3_cross3_right a.1 b.1
    have hA4_card : A4.card = 4 := by
      have ha0 : a.1 ≠ (0, 0, 0) := pg2K_ne_zero a
      have hb0 : b.1 ≠ (0, 0, 0) := pg2K_ne_zero b
      have hc0 : c.1 ≠ (0, 0, 0) := pg2K_ne_zero c
      have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      have hac' : a.1 ≠ c.1 := fun h => hac (Subtype.ext h)
      have hbc' : b.1 ≠ c.1 := fun h => hbc (Subtype.ext h)
      simp only [A4, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
        Finset.card_singleton, not_or, ha0.symm, hb0.symm, hc0.symm, hab', hac', hbc',
        not_false_eq_true, and_self]
    have hH_A4 : P.H (restrictX X (Finset.univ \ A4)) = ((Finset.univ \ A4).card : ℝ) * logS := by
      have h1 := hH_compl A4
      have hc_diff : (Finset.univ \ A4).card = q ^ 3 - 4 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_AG3Pt, hA4_card]
      rw [hA4, hA4_card] at h1
      rw [hc_diff]
      have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
      rw [h4] at h1; linarith
    have hsurj_A4 := restrictX_surjective_of_H_eq_card_mul_log P X (Finset.univ \ A4) hH_A4
    have hsurj' : Function.Surjective
        (fun x : {y // y ∈ C'} =>
          fun p : {r : PG2KPt K // r ∉ ({a, b, c} : Finset (PG2KPt K))} => x.1 p.1) := by
      intro g
      let full : (∀ _ : (Finset.univ \ A4 : Finset (AG3Pt K)), S) := fun ⟨v, _⟩ =>
        if hv_sec : v ∈ pg2KSection K then
          let p : PG2KPt K := ⟨v, by rcases Finset.mem_image.mp hv_sec with ⟨r, _, rfl⟩; exact r.2⟩
          if hp_not : p ∉ ({a, b, c} : Finset (PG2KPt K)) then g ⟨p, hp_not⟩ else s0
        else s0
      rcases hsurj_A4 full with ⟨⟨c0, hc0C⟩, hEq⟩
      have hc0_Cf : c0 ∈ Cf := by
        refine Finset.mem_filter.mpr ⟨hc0C, fun v hv_fr => ?_⟩
        have hv_n0 : v ≠ (0, 0, 0) := by
          have := (Finset.mem_sdiff.mp hv_fr).2; simp only [Finset.mem_insert, not_or] at this; exact this.1
        have hv_nsec : v ∉ pg2KSection K := by
          have := (Finset.mem_sdiff.mp hv_fr).2; simp only [Finset.mem_insert, not_or] at this; exact this.2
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
      have hp_sec : p.1 ∈ pg2KSection K := Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
      have hp_nA4 : p.1 ∈ Finset.univ \ A4 := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [A4, Finset.mem_insert, Finset.mem_singleton, not_or]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        exact ⟨pg2K_ne_zero p, fun h => hp.1 (Subtype.ext h), fun h => hp.2.1 (Subtype.ext h),
          fun h => hp.2.2 (Subtype.ext h)⟩
      have hval := congrFun hEq ⟨p.1, hp_nA4⟩
      simp only [restrictX, X, full, hp_sec, ↓reduceDIte, Subtype.eta, hp] at hval
      exact hval
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj', ?_⟩
    rw [Fintype.card_coe, hC'_card, Fintype.card_fun]
    have hcard_abc : ({a, b, c} : Finset (PG2KPt K)).card = 3 := by
      simp only [Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
        Finset.card_singleton, not_or, hab, hac, hbc, not_false_eq_true, and_self]
    have hsub_card : Fintype.card {r : PG2KPt K // r ∉ ({a, b, c} : Finset (PG2KPt K))} = q ^ 2 + q - 2 := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, card_PG2KPt, hcard_abc, ← hq_def]
      omega
    rw [hsub_card]
  · -- Line recovery: `h(P_L) = 3` and `h(insert v.1 P_L) = 4`!
    intro a b v hab hv x₁ hx₁ x₂ hx₂ hag
    let P_L : Finset (AG3Pt K) := affPlane (0, 0, 0) a.1 b.1
    have hc_ab : cross3 a.1 b.1 ≠ (0, 0, 0) := pg2K_cross3_ne_zero hab
    have hP_L_eq : h P_L = 3 := hh.affPlane_h_eq_three hK8 hc_ab
    have hv_not_PL : v.1 ∉ P_L := fun hm => hv ((pg2K_mem_affPlane_iff hab v).mp hm)
    have hdet_v : det3 (vadd a.1 (0, 0, 0)) (vadd b.1 (0, 0, 0)) (vadd v.1 (0, 0, 0)) ≠ 0 := by
      rw [vadd_zero, vadd_zero, vadd_zero]
      intro h0; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    have hvPL_eq : h (insert v.1 P_L) = 4 := by
      have h4 := hh.noncoplanar_h_eq_four hK8 hdet_v
      have hsub : ({(0, 0, 0), a.1, b.1, v.1} : Finset (AG3Pt K)) ⊆ insert v.1 P_L := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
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
    let U : Finset (AG3Pt K) := Finset.univ \ insert v.1 P_L
    have hHU_eq : P.H (restrictX X (Finset.univ \ P_L)) = P.H (restrictX X U) := by
      have h1 := hH_compl P_L
      have h2 := hH_compl (insert v.1 P_L)
      rw [hP_L_eq] at h1
      rw [hvPL_eq, Finset.card_insert_of_notMem hv_not_PL, Nat.cast_add, Nat.cast_one] at h2
      linarith
    have hH_pair : P.H (fun ω : {c // c ∈ C} => (restrictX X U ω, X v.1 ω)) = P.H (restrictX X U) := by
      have hcomp : P.H (fun ω : {c // c ∈ C} => (restrictX X U ω, X v.1 ω)) =
          P.H (restrictX X (Finset.univ \ P_L)) := by
        let e : ((∀ _ : U, S) × S) → (∀ _ : (Finset.univ \ P_L : Finset (AG3Pt K)), S) := fun ⟨f, s⟩ ⟨u, hu⟩ =>
          if huv : u = v.1 then s
          else f ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
            simp only [Finset.mem_insert, not_or]; exact ⟨huv, (Finset.mem_sdiff.mp hu).2⟩⟩⟩
        have he_inj : Function.Injective e := by
          intro ⟨f₁, s₁⟩ ⟨f₂, s₂⟩ hEq
          have hs : s₁ = s₂ := by
            have hv_mem : v.1 ∈ Finset.univ \ P_L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_not_PL⟩
            simpa only [e, ↓reduceDIte] using congrFun hEq ⟨v.1, hv_mem⟩
          have hf : f₁ = f₂ := by
            funext ⟨u, hu⟩
            have hu_nPL : u ∉ P_L := fun hm => (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert_of_mem hm)
            have hu_nv : u ≠ v.1 := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ Finset.mem_insert_self _ _)
            simpa only [e, hu_nv, ↓reduceDIte] using congrFun hEq ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_nPL⟩⟩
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
    by_cases hsec : u ∈ pg2KSection K
    · rcases Finset.mem_image.mp hsec with ⟨p, _, rfl⟩
      have hp_not : p ∉ insert v (pg2KLine a b) := by
        intro hmem
        have hu_not := (Finset.mem_sdiff.mp hu).2
        rcases Finset.mem_insert.mp hmem with rfl | hpL
        · exact hu_not (Finset.mem_insert_self _ _)
        · exact hu_not (Finset.mem_insert_of_mem ((pg2K_mem_affPlane_iff hab p).mpr hpL))
      exact hag p hp_not
    · have hu_ne0 : u ≠ (0, 0, 0) := by
        intro h0; subst h0
        apply (Finset.mem_sdiff.mp hu).2
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by simp [zero_vsmul, vadd_zero]⟩)
      have hu_fr : u ∈ frozenSetK K := by
        simp only [frozenSetK, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, not_or]
        exact ⟨hu_ne0, hsec⟩
      rw [hf₁ u hu_fr, hf₂ u hu_fr]

/-- Explicit ring isomorphism `GF4 ≃+* K` for any characteristic-2 field `K` of cardinality `4`. -/
noncomputable def gf4RingEquivOfCardFour (hK4 : Fintype.card K = 4) :
    PureGraphF4Rigidity.GF4 ≃+* K := by
  have hex_a : ∃ a : K, a ∉ ({0, 1} : Finset K) := by
    apply exists_notMem_of_card_lt
    have hle : ({0, 1} : Finset K).card ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)
    omega
  let a : K := hex_a.choose
  have ha_not : a ∉ ({0, 1} : Finset K) := hex_a.choose_spec
  have ha0 : a ≠ 0 := fun h => ha_not (by simp [h])
  have ha1 : a ≠ 1 := fun h => ha_not (by simp [h])
  have ha1_0 : a + 1 ≠ 0 := fun h => ha1 ((char2_add_eq_zero_iff a 1).mp h)
  have ha1_1 : a + 1 ≠ 1 := fun h => ha0 (by
    have := congrArg (· + 1) h
    rw [add_assoc, char2_add_self, add_zero] at this
    exact this)
  have ha1_a : a + 1 ≠ a := fun h => one_ne_zero (by
    have := congrArg (a + ·) h
    rw [← add_assoc, char2_add_self, zero_add] at this
    exact this)
  have hall : ({0, 1, a, a + 1} : Finset K) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hK4]
    simp only [Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
      Finset.card_singleton, not_or, zero_ne_one, ha0.symm, ha1.symm, ha1_0.symm, ha1_1.symm,
      ha1_a.symm, not_false_eq_true, and_self]
  have ha2 : a * a = a + 1 := by
    have hmem : a * a ∈ ({0, 1, a, a + 1} : Finset K) := by rw [hall]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h1 | ha_eq | hok
    · exact absurd (mul_self_eq_zero.mp h0) ha0
    · exfalso
      have hsq : (a + 1) * (a + 1) = 0 := by rw [char2_add_sq, one_mul, h1, char2_add_self]
      exact ha1_0 (mul_self_eq_zero.mp hsq)
    · exfalso
      have h0 : a * (a + 1) = 0 := by rw [mul_add, mul_one, ha_eq, char2_add_self]
      exact mul_ne_zero ha0 ha1_0 h0
    · exact hok
  let f : PureGraphF4Rigidity.GF4 → K := fun x =>
    match x with
    | .z0 => 0
    | .z1 => 1
    | .w  => a
    | .w2 => a + 1
  have hbij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩
    · intro x y hxy
      cases x <;> cases y <;> dsimp only [f] at hxy
      all_goals
        first
        | rfl
        | exact absurd hxy zero_ne_one | exact absurd hxy.symm zero_ne_one
        | exact absurd hxy ha0 | exact absurd hxy.symm ha0
        | exact absurd hxy ha1 | exact absurd hxy.symm ha1
        | exact absurd hxy ha1_0 | exact absurd hxy.symm ha1_0
        | exact absurd hxy ha1_1 | exact absurd hxy.symm ha1_1
        | exact absurd hxy ha1_a | exact absurd hxy.symm ha1_a
    · rw [PureGraphF4Rigidity.card_GF4, hK4]
  have hmap_add : ∀ x y : PureGraphF4Rigidity.GF4, f (x + y) = f x + f y := by
    intro x y
    cases x <;> cases y
    · change (0 : K) = 0 + 0; ring
    · change (1 : K) = 0 + 1; ring
    · change a = 0 + a; ring
    · change a + 1 = 0 + (a + 1); ring
    · change (1 : K) = 1 + 0; ring
    · change (0 : K) = 1 + 1; exact (char2_add_self (1 : K)).symm
    · change a + 1 = 1 + a; ring
    · change a = 1 + (a + 1); exact char2_eq_of_sub (c := -1) (by ring)
    · change a = a + 0; ring
    · change a + 1 = a + 1; rfl
    · change (0 : K) = a + a; exact (char2_add_self a).symm
    · change (1 : K) = a + (a + 1); exact char2_eq_of_sub (c := -a) (by ring)
    · change a + 1 = (a + 1) + 0; ring
    · change a = (a + 1) + 1; exact char2_eq_of_sub (c := -1) (by ring)
    · change (1 : K) = (a + 1) + a; exact char2_eq_of_sub (c := -a) (by ring)
    · change (0 : K) = (a + 1) + (a + 1); exact (char2_add_self (a + 1)).symm
  have hmap_mul : ∀ x y : PureGraphF4Rigidity.GF4, f (x * y) = f x * f y := by
    intro x y
    cases x <;> cases y
    · change (0 : K) = 0 * 0; ring
    · change (0 : K) = 0 * 1; ring
    · change (0 : K) = 0 * a; ring
    · change (0 : K) = 0 * (a + 1); ring
    · change (0 : K) = 1 * 0; ring
    · change (1 : K) = 1 * 1; ring
    · change a = 1 * a; ring
    · change a + 1 = 1 * (a + 1); ring
    · change (0 : K) = a * 0; ring
    · change a = a * 1; ring
    · change a + 1 = a * a; exact ha2.symm
    · change (1 : K) = a * (a + 1); rw [mul_add, mul_one, ha2]; exact char2_eq_of_sub (c := -a) (by ring)
    · change (0 : K) = (a + 1) * 0; ring
    · change a + 1 = (a + 1) * 1; ring
    · change (1 : K) = (a + 1) * a; rw [add_mul, one_mul, ha2]; exact char2_eq_of_sub (c := -a) (by ring)
    · change a = (a + 1) * (a + 1); rw [char2_add_sq, one_mul, ha2]; exact char2_eq_of_sub (c := -1) (by ring)
  exact RingEquiv.ofBijective
    ({ toFun := f
       map_one' := rfl
       map_zero' := rfl
       map_add' := hmap_add
       map_mul' := hmap_mul } :
      PureGraphF4Rigidity.GF4 →+* K) hbij

/-- **Uniform `PG(2, K)*` Extraction Theorem for ALL characteristic-2 finite fields `K` (`4 ≤ |K|`):**
Glues the zero-LP analytic extraction (`8 ≤ |K|`) with the `|K| = 4` `RingEquiv` bridge from
`AG34MatroidEmergence.ag34_optimal_code_extracts_pg24`. -/
theorem ag3K_optimal_code_extracts_pg2K_all
    (hK4 : 4 ≤ Fintype.card K)
    {S : Type*} [Fintype S] [DecidableEq S]
    (hS : 2 ≤ Fintype.card S)
    (C : Finset (AG3Pt K → S))
    (hrec : IsRecoverableCode (ag3Graph K) C)
    (hcard : C.card = (Fintype.card S) ^ ((Fintype.card K) ^ 3 - 4)) :
    ∃ C' : Finset (PG2KPt K → S), PG2KCodeSpec K C' := by
  -- Every finite field of char 2 has `|K| = 2 ^ r`; since `4 ≤ |K|`, either `|K| = 4` or `8 ≤ |K|`!
  rcases FiniteField.card K 2 with ⟨n, _, hcardK⟩
  have hn2 : 2 ≤ (n : ℕ) := by
    by_contra hlt
    have : (n : ℕ) ≤ 1 := by omega
    have : 2 ^ (n : ℕ) ≤ 2 := by
      have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) this
      simpa using this
    omega
  by_cases hn_eq : (n : ℕ) = 2
  · have hK4_eq : Fintype.card K = 4 := by rw [hcardK, hn_eq]; norm_num
    let e : PureGraphF4Rigidity.GF4 ≃+* K := gf4RingEquivOfCardFour hK4_eq
    let mapPt : PureGraphF4Rigidity.AG34Pt ≃ AG3Pt K :=
      { toFun := fun v => (e v.1, e v.2.1, e v.2.2)
        invFun := fun v => (e.symm v.1, e.symm v.2.1, e.symm v.2.2)
        left_inv := fun ⟨x, y, z⟩ => by simp
        right_inv := fun ⟨x, y, z⟩ => by simp }
    have hdot_e : ∀ u v : PureGraphF4Rigidity.AG34Pt,
        e (PureGraphF4Rigidity.dot u v) = dot4 (mapPt u) (mapPt v) := by
      intro ⟨u1, u2, u3⟩ ⟨v1, v2, v3⟩
      simp only [PureGraphF4Rigidity.dot, dot4, coord4, mapPt,
        Equiv.coe_fn_mk, map_add, map_mul, map_one]
    have hadj_iff : ∀ u v : PureGraphF4Rigidity.AG34Pt,
        PureGraphF4Rigidity.ag34Graph.Adj u v ↔ (ag3Graph K).Adj (mapPt u) (mapPt v) := by
      intro u v
      simp only [PureGraphF4Rigidity.ag34Graph, ag3Graph]
      constructor
      · rintro ⟨hne, hdot⟩
        refine ⟨fun h => hne (mapPt.injective h), fun h0 => hdot (e.injective ?_)⟩
        rw [hdot_e, h0, map_zero]
      · rintro ⟨hne, hdot⟩
        refine ⟨fun h => hne (by rw [h]), fun h0 => hdot ?_⟩
        rw [← hdot_e, h0, map_zero]
    let pull : (AG3Pt K → S) → (PureGraphF4Rigidity.AG34Pt → S) := fun c u => c (mapPt u)
    have hpull_inj : Function.Injective pull := by
      intro c₁ c₂ hEq; funext v
      have := congrFun hEq (mapPt.symm v)
      simpa only [pull, Equiv.apply_symm_apply] using this
    let C4 : Finset (PureGraphF4Rigidity.AG34Pt → S) := C.image pull
    have hC4_card : C4.card = (Fintype.card S) ^ 60 := by
      rw [Finset.card_image_of_injective _ hpull_inj, hcard, hK4_eq]; norm_num
    have hC4_rec : IsRecoverableCode PureGraphF4Rigidity.ag34Graph C4 := by
      intro v c₁ hc₁ c₂ hc₂ hnb
      rcases Finset.mem_image.mp hc₁ with ⟨d₁, hd₁, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨d₂, hd₂, rfl⟩
      refine hrec (mapPt v) d₁ hd₁ d₂ hd₂ (fun u hadj => ?_)
      have hadj' : PureGraphF4Rigidity.ag34Graph.Adj (mapPt.symm u) v := by
        rw [hadj_iff, Equiv.apply_symm_apply]; exact hadj
      have hEq := hnb (mapPt.symm u) hadj'
      simpa only [pull, Equiv.apply_symm_apply] using hEq
    rcases PureGraphF4Rigidity.ag34_optimal_code_extracts_pg24 hS C4 hC4_rec hC4_card with ⟨C4', hC4'⟩
    -- Transport `PG24Pt ≃ PG2KPt K` via `mapPt`:
    have hrep_iff : ∀ v : PureGraphF4Rigidity.AG34Pt,
        PureGraphF4Rigidity.isPG24Rep v = true ↔ IsPG2KRep (mapPt v) := by
      intro ⟨x, y, z⟩
      simp only [PureGraphF4Rigidity.isPG24Rep, IsPG2KRep, mapPt, Equiv.coe_fn_mk,
        Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      have h0 : ∀ t : PureGraphF4Rigidity.GF4, e t = 0 ↔ t = 0 := fun t =>
        ⟨fun h => e.injective (h.trans (map_zero e).symm), fun h => by rw [h, map_zero]⟩
      have h1 : ∀ t : PureGraphF4Rigidity.GF4, e t = 1 ↔ t = 1 := fun t =>
        ⟨fun h => e.injective (h.trans (map_one e).symm), fun h => by rw [h, map_one]⟩
      simp only [h0, h1]
      tauto
    let mapPG : PureGraphF4Rigidity.PG24Pt ≃ PG2KPt K :=
      { toFun := fun p => ⟨mapPt p.1, (hrep_iff p.1).mp p.2⟩
        invFun := fun p => ⟨mapPt.symm p.1, (hrep_iff (mapPt.symm p.1)).mpr (by simpa using p.2)⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (mapPt.left_inv v)
        right_inv := fun ⟨v, _⟩ => Subtype.ext (mapPt.right_inv v) }
    have hdet_e : ∀ a b c : PureGraphF4Rigidity.PG24Pt,
        e (PureGraphF4Rigidity.det3 a.1 b.1 c.1) = det3 (mapPG a).1 (mapPG b).1 (mapPG c).1 := by
      intro ⟨⟨a1, a2, a3⟩, _⟩ ⟨⟨b1, b2, b3⟩, _⟩ ⟨⟨c1, c2, c3⟩, _⟩
      simp only [PureGraphF4Rigidity.det3, PureGraphF4Rigidity.dot3, PureGraphF4Rigidity.cross3,
        det3, dot3, cross3, mapPG, mapPt, Equiv.coe_fn_mk, map_add, map_mul]
      ring
    have hcol_iff : ∀ a b c : PureGraphF4Rigidity.PG24Pt,
        PureGraphF4Rigidity.PG24Collinear a b c ↔ PG2KCollinear (mapPG a) (mapPG b) (mapPG c) := by
      intro a b c
      simp only [PureGraphF4Rigidity.PG24Collinear, PG2KCollinear]
      constructor
      · intro h0; rw [← hdet_e, h0, map_zero]
      · intro h0; exact e.injective (by rw [hdet_e, h0, map_zero])
    let push : (PureGraphF4Rigidity.PG24Pt → S) → (PG2KPt K → S) := fun c p => c (mapPG.symm p)
    have hpush_inj : Function.Injective push := by
      intro c₁ c₂ hEq; funext p
      have := congrFun hEq (mapPG p)
      simpa only [push, Equiv.symm_apply_apply] using this
    let C' : Finset (PG2KPt K → S) := C4'.image push
    refine ⟨C', ⟨?_, ?_, ?_⟩⟩
    · rw [Finset.card_image_of_injective _ hpush_inj, hC4'.card_eq, hK4_eq]; norm_num
    · intro a b c hnc
      have hnc4 : ¬ PureGraphF4Rigidity.PG24Collinear (mapPG.symm a) (mapPG.symm b) (mapPG.symm c) := by
        intro hc4; apply hnc
        simpa only [Equiv.apply_symm_apply] using (hcol_iff (mapPG.symm a) (mapPG.symm b) (mapPG.symm c)).mp hc4
      have hbij4 := hC4'.noncollinear_bijective (mapPG.symm a) (mapPG.symm b) (mapPG.symm c) hnc4
      let eC : {y // y ∈ C'} ≃ {y // y ∈ C4'} :=
        { toFun := fun ⟨y, hy⟩ => ⟨fun p => y (mapPG p), by
            rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
            have : (fun p => push z (mapPG p)) = z := by funext p; simp [push]
            rwa [this]⟩
          invFun := fun ⟨z, hz⟩ => ⟨push z, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
          left_inv := fun ⟨y, _⟩ => Subtype.ext (by funext p; simp [push])
          right_inv := fun ⟨z, _⟩ => Subtype.ext (by funext p; simp [push]) }
      let eDom : {q : PG2KPt K // q ∉ ({a, b, c} : Finset (PG2KPt K))} ≃
          {q : PureGraphF4Rigidity.PG24Pt // q ∉ ({mapPG.symm a, mapPG.symm b, mapPG.symm c} : Finset PureGraphF4Rigidity.PG24Pt)} :=
        { toFun := fun ⟨q, hq⟩ => ⟨mapPG.symm q, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq ⊢
            exact ⟨fun h => hq.1 (mapPG.symm.injective h), fun h => hq.2.1 (mapPG.symm.injective h),
              fun h => hq.2.2 (mapPG.symm.injective h)⟩⟩
          invFun := fun ⟨q, hq⟩ => ⟨mapPG q, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq ⊢
            exact ⟨fun h => hq.1 (by rw [← h, Equiv.symm_apply_apply]),
              fun h => hq.2.1 (by rw [← h, Equiv.symm_apply_apply]),
              fun h => hq.2.2 (by rw [← h, Equiv.symm_apply_apply])⟩⟩
          left_inv := fun ⟨q, _⟩ => Subtype.ext (mapPG.apply_symm_apply q)
          right_inv := fun ⟨q, _⟩ => Subtype.ext (mapPG.symm_apply_apply q) }
      let eFun := Equiv.arrowCongr eDom (Equiv.refl S)
      have hcomp : (fun x : {y // y ∈ C'} => fun p : {q : PG2KPt K // q ∉ ({a, b, c} : Finset (PG2KPt K))} => x.1 p.1) =
          eFun.symm ∘ (fun x : {y // y ∈ C4'} => fun p => x.1 p.1) ∘ eC := by
        funext x ⟨p, hp⟩
        simp [eFun, eDom, eC, Equiv.arrowCongr]
      rw [hcomp]
      exact eFun.symm.bijective.comp (hbij4.comp eC.bijective)
    · intro a b v hab hv x₁ hx₁ x₂ hx₂ hag
      rcases Finset.mem_image.mp hx₁ with ⟨z₁, hz₁, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨z₂, hz₂, rfl⟩
      have hab4 : mapPG.symm a ≠ mapPG.symm b := fun h => hab (mapPG.symm.injective h)
      have hv4 : mapPG.symm v ∉ PureGraphF4Rigidity.pg24Line (mapPG.symm a) (mapPG.symm b) := by
        intro hm; apply hv
        have h0 : PureGraphF4Rigidity.det3 (mapPG.symm a).1 (mapPG.symm b).1 (mapPG.symm v).1 = 0 :=
          (Finset.mem_filter.mp hm).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have := hdet_e (mapPG.symm a) (mapPG.symm b) (mapPG.symm v)
        simp only [Equiv.apply_symm_apply, h0, map_zero] at this
        exact this.symm
      refine hC4'.line_recovery (mapPG.symm a) (mapPG.symm b) (mapPG.symm v) hab4 hv4 z₁ hz₁ z₂ hz₂ (fun p hp => ?_)
      have hp_not : mapPG p ∉ insert v (pg2KLine a b) := by
        intro hm; apply hp
        rcases Finset.mem_insert.mp hm with heq | hline
        · exact Finset.mem_insert.mpr (Or.inl (by rw [← heq, Equiv.symm_apply_apply]))
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          have h0 : det3 a.1 b.1 (mapPG p).1 = 0 := (Finset.mem_filter.mp hline).2
          have := hdet_e (mapPG.symm a) (mapPG.symm b) p
          simp only [Equiv.apply_symm_apply, h0] at this
          exact e.injective (this.trans (map_zero e).symm)
      have hEq := hag (mapPG p) hp_not
      simpa only [push, Equiv.symm_apply_apply] using hEq
  · -- `3 ≤ n`, so `8 ≤ 2 ^ n = Fintype.card K`: apply our zero-LP analytic extraction directly!
    have hn3 : 3 ≤ (n : ℕ) := by omega
    have hK8 : 8 ≤ Fintype.card K := by
      rw [hcardK]
      exact le_trans (by norm_num) (Nat.pow_le_pow_right (show 1 ≤ 2 by omega) hn3)
    exact ag3K_optimal_code_extracts_pg2K hK8 hS C hrec hcard

end PG2KExtraction

/-! ## Section 4: Universal 7-Point Fano Core + `PGL(3, K)` Rescaling ⇒ Free `Kˣ`-Action & Quantization -/

section UniversalFieldRigidity

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

private def ptP1 : PG2KPt K := ⟨(1, 0, 0), Or.inl rfl⟩
private def ptP2 : PG2KPt K := ⟨(0, 1, 0), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
private def ptP3 : PG2KPt K := ⟨(0, 0, 1), Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
private def ptQ1 : PG2KPt K := ⟨(0, 1, 1), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
private def ptQ2 : PG2KPt K := ⟨(1, 0, 1), Or.inl rfl⟩
private def ptQ3 : PG2KPt K := ⟨(1, 1, 0), Or.inl rfl⟩
private def ptQ4 : PG2KPt K := ⟨(1, 1, 1), Or.inl rfl⟩
private def ptA (t : Kˣ) : PG2KPt K := ⟨(1, (t : K), 0), Or.inl rfl⟩
private def ptB (t : Kˣ) : PG2KPt K := ⟨(0, 1, (t : K)), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
private def ptC (t : Kˣ) : PG2KPt K := ⟨(1, 0, (t : K)), Or.inl rfl⟩
private def ptP (t u : Kˣ) : PG2KPt K := ⟨(1, (t : K), (u : K)), Or.inl rfl⟩

private lemma ptA_one : ptA (1 : Kˣ) = ptQ3 := Subtype.ext rfl
private lemma ptB_one : ptB (1 : Kˣ) = ptQ1 := Subtype.ext rfl
private lemma ptC_one : ptC (1 : Kˣ) = ptQ2 := Subtype.ext rfl

private lemma nc_p1_p2_p3 : ¬ PG2KCollinear (ptP1 (K := K)) ptP2 ptP3 := by
  simp [PG2KCollinear, det3, dot3, cross3, ptP1, ptP2, ptP3]

private lemma nc_of_fst_ne_zero {v : PG2KPt K} (hv : v.1.1 ≠ 0) :
    ¬ PG2KCollinear v ptP2 ptP3 := by
  simp [PG2KCollinear, det3, dot3, cross3, ptP2, ptP3, hv]

private lemma nc_of_snd_ne_zero {v : PG2KPt K} (hv : v.1.2.1 ≠ 0) :
    ¬ PG2KCollinear ptP1 v ptP3 := by
  simp [PG2KCollinear, det3, dot3, cross3, ptP1, ptP3, hv]

private lemma nc_of_thd_ne_zero {v : PG2KPt K} (hv : v.1.2.2 ≠ 0) :
    ¬ PG2KCollinear ptP1 ptP2 v := by
  simp [PG2KCollinear, det3, dot3, cross3, ptP1, ptP2, hv]

private lemma pg2K_ne_of_val {a b : PG2KPt K} (h : a.1 ≠ b.1) : a ≠ b :=
  fun heq => h (congrArg Subtype.val heq)

private lemma existsUnique_cw
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C')
    {a b c : PG2KPt K} (hnc : ¬ PG2KCollinear a b c)
    (g : {q : PG2KPt K // q ∉ ({a, b, c} : Finset (PG2KPt K))} → S) :
    ∃! x : {y // y ∈ C'}, ∀ p : {q : PG2KPt K // q ∉ ({a, b, c} : Finset (PG2KPt K))}, x.1 p.1 = g p := by
  have hbij := hC.noncollinear_bijective a b c hnc
  rcases hbij.2 g with ⟨x, hx⟩
  refine ⟨x, fun p => congrFun hx p, fun y hy => hbij.1 ?_⟩
  funext p; exact (hy p).trans (congrFun hx p).symm

/-- Generic slot bijectivity lemma for `PG2KCodeSpec`: replacing one of `{ptP1, ptP2, ptP3}`
with a free point `u` keeping non-collinearity makes `u ↦ c v` bijective. -/
private lemma pg2K_bijective_slot
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C')
    (v u w₁ w₂ : PG2KPt K)
    (hnc : ¬ PG2KCollinear u w₁ w₂)
    (hset : ({v, w₁, w₂} : Finset (PG2KPt K)) = {ptP1, ptP2, ptP3})
    (hv_not : v ∉ ({u, w₁, w₂} : Finset (PG2KPt K)))
    (mk : S → {y // y ∈ C'})
    (hmk_u : ∀ x : S, (mk x).1 u = x)
    (hmk_other : ∀ (x₁ x₂ : S) (r : PG2KPt K),
      r ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) → r ≠ u → (mk x₁).1 r = (mk x₂).1 r)
    (hmk_of_mem : ∀ (y : PG2KPt K → S), y ∈ C' →
      (∀ r : PG2KPt K, r ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) → r ≠ u → y r = (mk (y u)).1 r) →
      y = (mk (y u)).1) :
    Function.Bijective (fun x : S => (mk x).1 v) := by
  have hbij := hC.noncollinear_bijective u w₁ w₂ hnc
  constructor
  · intro x₁ x₂ hv_eq
    have hEq_out : (fun r : {q : PG2KPt K // q ∉ ({u, w₁, w₂} : Finset (PG2KPt K))} => (mk x₁).1 r.1) =
        (fun r : {q : PG2KPt K // q ∉ ({u, w₁, w₂} : Finset (PG2KPt K))} => (mk x₂).1 r.1) := by
      funext ⟨r, hr⟩
      by_cases hrv : r = v
      · subst hrv; exact hv_eq
      · have hr_not123 : r ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := by
          rw [← hset]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr ⊢
          exact ⟨hrv, hr.2.1, hr.2.2⟩
        have hr_neu : r ≠ u := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; exact hr.1
        exact hmk_other x₁ x₂ r hr_not123 hr_neu
    have hmk_eq : mk x₁ = mk x₂ := hbij.1 hEq_out
    have := congrArg (fun c : {y // y ∈ C'} => c.1 u) hmk_eq
    rwa [hmk_u x₁, hmk_u x₂] at this
  · intro target
    let g : {q : PG2KPt K // q ∉ ({u, w₁, w₂} : Finset (PG2KPt K))} → S := fun ⟨r, _⟩ =>
      if r = v then target else (mk target).1 r
    rcases hbij.2 g with ⟨⟨y, hyC⟩, hy_eq⟩
    have hy_other : ∀ r : PG2KPt K, r ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) → r ≠ u →
        y r = (mk (y u)).1 r := by
      intro r hr123 hru
      have hr_not : r ∉ ({u, w₁, w₂} : Finset (PG2KPt K)) := by
        rw [← hset] at hr123; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr123 ⊢
        exact ⟨hru, hr123.2.1, hr123.2.2⟩
      have hrv : r ≠ v := by
        rw [← hset] at hr123; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr123
        exact hr123.1
      have hval := congrFun hy_eq ⟨r, hr_not⟩
      simp only [g, hrv, ↓reduceIte] at hval
      exact hval.trans (hmk_other target (y u) r hr123 hru)
    have hy_mk : y = (mk (y u)).1 := hmk_of_mem y hyC hy_other
    refine ⟨y u, ?_⟩
    dsimp only; rw [← hy_mk]
    simpa only [g, ↓reduceIte] using congrFun hy_eq ⟨v, hv_not⟩

/-- Unique codeword in `C'` taking value `x` at `v` and `o` on all other points outside `{p1, p2, p3}`. -/
private noncomputable def singleCW
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C')
    (o : S) (v : PG2KPt K) (x : S) : {y // y ∈ C'} :=
  (existsUnique_cw hC nc_p1_p2_p3 (fun ⟨r, _⟩ => if r = v then x else o)).choose

private lemma singleCW_val
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C')
    (o : S) (v : PG2KPt K) (x : S) (r : PG2KPt K)
    (hr : r ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K))) :
    (singleCW hC o v x).1 r = if r = v then x else o :=
  (existsUnique_cw hC nc_p1_p2_p3 (fun ⟨q, _⟩ => if q = v then x else o)).choose_spec.1 ⟨r, hr⟩

private lemma singleCW_eq_of_mem
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C')
    (o : S) (v : PG2KPt K) (x : S) {y : PG2KPt K → S} (hy : y ∈ C')
    (hmatch : ∀ r : PG2KPt K, r ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) →
      y r = if r = v then x else o) :
    y = (singleCW hC o v x).1 :=
  congrArg Subtype.val ((existsUnique_cw hC nc_p1_p2_p3
    (fun ⟨q, _⟩ => if q = v then x else o)).choose_spec.2 ⟨y, hy⟩ (fun ⟨r, hr⟩ => hmatch r hr))

private lemma singleCW_zero_eq
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C')
    (o : S) (v w : PG2KPt K) :
    (singleCW hC o v o).1 = (singleCW hC o w o).1 :=
  singleCW_eq_of_mem hC o w o (singleCW hC o v o).2 (fun r hr => by
    rw [singleCW_val hC o v o r hr]; split_ifs <;> rfl)

private lemma singleCW_bij1
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C')
    (o : S) (v : PG2KPt K)
    (hv_not : v ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K))) (hv1 : v.1.1 ≠ 0) :
    Function.Bijective (fun x : S => (singleCW hC o v x).1 ptP1) := by
  have hp1_not : ptP1 ∉ ({v, ptP2, ptP3} : Finset (PG2KPt K)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => hv_not (by simp [h]), ?_, ?_⟩
    · exact pg2K_ne_of_val (by simp [ptP1, ptP2])
    · exact pg2K_ne_of_val (by simp [ptP1, ptP3])
  exact pg2K_bijective_slot hC ptP1 v ptP2 ptP3 (nc_of_fst_ne_zero hv1) rfl hp1_not
    (singleCW hC o v)
    (fun x => by rw [singleCW_val hC o v x v hv_not]; simp)
    (fun x₁ x₂ r hr hrv => by
      rw [singleCW_val hC o v x₁ r hr, singleCW_val hC o v x₂ r hr]; simp [hrv])
    (fun y hy hother => singleCW_eq_of_mem hC o v (y v) hy fun r hr => by
      by_cases hrv : r = v
      · subst hrv; simp
      · exact (hother r hr hrv).trans (singleCW_val hC o v (y v) r hr))

private lemma singleCW_bij2
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C')
    (o : S) (v : PG2KPt K)
    (hv_not : v ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K))) (hv2 : v.1.2.1 ≠ 0) :
    Function.Bijective (fun x : S => (singleCW hC o v x).1 ptP2) := by
  have hp2_not : ptP2 ∉ ({v, ptP1, ptP3} : Finset (PG2KPt K)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => hv_not (by simp [h]), ?_, ?_⟩
    · exact pg2K_ne_of_val (by simp [ptP2, ptP1])
    · exact pg2K_ne_of_val (by simp [ptP2, ptP3])
  have hnc : ¬ PG2KCollinear v ptP1 ptP3 := by
    intro h0; apply nc_of_snd_ne_zero hv2
    rw [PG2KCollinear] at h0 ⊢
    calc det3 ptP1.1 v.1 ptP3.1 = det3 v.1 ptP1.1 ptP3.1 := by
          simp only [det3, dot3, cross3, ptP1, ptP3]; ring
      _ = 0 := h0
  have hset : ({ptP2, ptP1, ptP3} : Finset (PG2KPt K)) = {ptP1, ptP2, ptP3} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  exact pg2K_bijective_slot hC ptP2 v ptP1 ptP3 hnc hset hp2_not
    (singleCW hC o v)
    (fun x => by rw [singleCW_val hC o v x v hv_not]; simp)
    (fun x₁ x₂ r hr hrv => by
      rw [singleCW_val hC o v x₁ r hr, singleCW_val hC o v x₂ r hr]; simp [hrv])
    (fun y hy hother => singleCW_eq_of_mem hC o v (y v) hy fun r hr => by
      by_cases hrv : r = v
      · subst hrv; simp
      · exact (hother r hr hrv).trans (singleCW_val hC o v (y v) r hr))

private lemma singleCW_bij3
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C')
    (o : S) (v : PG2KPt K)
    (hv_not : v ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K))) (hv3 : v.1.2.2 ≠ 0) :
    Function.Bijective (fun x : S => (singleCW hC o v x).1 ptP3) := by
  have hp3_not : ptP3 ∉ ({v, ptP1, ptP2} : Finset (PG2KPt K)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => hv_not (by simp [h]), ?_, ?_⟩
    · exact pg2K_ne_of_val (by simp [ptP3, ptP1])
    · exact pg2K_ne_of_val (by simp [ptP3, ptP2])
  have hnc : ¬ PG2KCollinear v ptP1 ptP2 := by
    intro h0; apply nc_of_thd_ne_zero hv3
    rw [PG2KCollinear] at h0 ⊢
    rw [det3_cyc, det3_cyc]; exact h0
  have hset : ({ptP3, ptP1, ptP2} : Finset (PG2KPt K)) = {ptP1, ptP2, ptP3} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  exact pg2K_bijective_slot hC ptP3 v ptP1 ptP2 hnc hset hp3_not
    (singleCW hC o v)
    (fun x => by rw [singleCW_val hC o v x v hv_not]; simp)
    (fun x₁ x₂ r hr hrv => by
      rw [singleCW_val hC o v x₁ r hr, singleCW_val hC o v x₂ r hr]; simp [hrv])
    (fun y hy hother => singleCW_eq_of_mem hC o v (y v) hy fun r hr => by
      by_cases hrv : r = v
      · subst hrv; simp
      · exact (hother r hr hrv).trans (singleCW_val hC o v (y v) r hr))

private lemma ptA_notMem (t : Kˣ) : ptA t ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨pg2K_ne_of_val ?_, pg2K_ne_of_val ?_, pg2K_ne_of_val ?_⟩
  · intro h; exact t.ne_zero (congrArg (fun p : AG3Pt K => p.2.1) h)
  · intro h; exact one_ne_zero (congrArg Prod.fst h)
  · intro h; exact one_ne_zero (congrArg Prod.fst h)

private lemma ptB_notMem (t : Kˣ) : ptB t ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨pg2K_ne_of_val ?_, pg2K_ne_of_val ?_, pg2K_ne_of_val ?_⟩
  · intro h; exact zero_ne_one (congrArg Prod.fst h)
  · intro h; exact t.ne_zero (congrArg (fun p : AG3Pt K => p.2.2) h)
  · intro h; exact one_ne_zero (congrArg (fun p : AG3Pt K => p.2.1) h)

private lemma ptC_notMem (t : Kˣ) : ptC t ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨pg2K_ne_of_val ?_, pg2K_ne_of_val ?_, pg2K_ne_of_val ?_⟩
  · intro h; exact t.ne_zero (congrArg (fun p : AG3Pt K => p.2.2) h)
  · intro h; exact one_ne_zero (congrArg Prod.fst h)
  · intro h; exact one_ne_zero (congrArg Prod.fst h)

private lemma ptP_notMem (t u : Kˣ) : ptP t u ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨pg2K_ne_of_val ?_, pg2K_ne_of_val ?_, pg2K_ne_of_val ?_⟩
  · intro h; exact t.ne_zero (congrArg (fun p : AG3Pt K => p.2.1) h)
  · intro h; exact one_ne_zero (congrArg Prod.fst h)
  · intro h; exact one_ne_zero (congrArg Prod.fst h)

private lemma ptQ4_notMem : (ptQ4 (K := K)) ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) :=
  ptP_notMem (1 : Kˣ) (1 : Kˣ)

/-- Intrinsic single-point ratio bijections `rawA, rawB, rawC : S ≃ S` attached to `ptA t, ptB t, ptC t`. -/
private noncomputable def rawA
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C') (o : S) (t : Kˣ) : S ≃ S :=
  (Equiv.ofBijective _ (singleCW_bij1 hC o (ptA t) (ptA_notMem t) one_ne_zero)).symm.trans
    (Equiv.ofBijective _ (singleCW_bij2 hC o (ptA t) (ptA_notMem t) t.ne_zero))

private noncomputable def rawB
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C') (o : S) (t : Kˣ) : S ≃ S :=
  (Equiv.ofBijective _ (singleCW_bij3 hC o (ptB t) (ptB_notMem t) t.ne_zero)).symm.trans
    (Equiv.ofBijective _ (singleCW_bij2 hC o (ptB t) (ptB_notMem t) one_ne_zero))

private noncomputable def rawC
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C') (o : S) (t : Kˣ) : S ≃ S :=
  (Equiv.ofBijective _ (singleCW_bij1 hC o (ptC t) (ptC_notMem t) one_ne_zero)).symm.trans
    (Equiv.ofBijective _ (singleCW_bij3 hC o (ptC t) (ptC_notMem t) t.ne_zero))

private lemma rawA_apply
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C') (o : S) (t : Kˣ) (z : S) :
    rawA hC o t ((singleCW hC o (ptA t) z).1 ptP1) = (singleCW hC o (ptA t) z).1 ptP2 := by
  dsimp only [rawA, Equiv.trans_apply]
  have h := (Equiv.ofBijective _ (singleCW_bij1 hC o (ptA t) (ptA_notMem t) one_ne_zero)).symm_apply_apply z
  change (Equiv.ofBijective _ (singleCW_bij2 hC o (ptA t) (ptA_notMem t) t.ne_zero))
    ((Equiv.ofBijective _ (singleCW_bij1 hC o (ptA t) (ptA_notMem t) one_ne_zero)).symm
      ((Equiv.ofBijective _ (singleCW_bij1 hC o (ptA t) (ptA_notMem t) one_ne_zero)) z)) = _
  rw [h]; rfl

private lemma rawB_apply
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C') (o : S) (t : Kˣ) (z : S) :
    rawB hC o t ((singleCW hC o (ptB t) z).1 ptP3) = (singleCW hC o (ptB t) z).1 ptP2 := by
  dsimp only [rawB, Equiv.trans_apply]
  have h := (Equiv.ofBijective _ (singleCW_bij3 hC o (ptB t) (ptB_notMem t) t.ne_zero)).symm_apply_apply z
  change (Equiv.ofBijective _ (singleCW_bij2 hC o (ptB t) (ptB_notMem t) one_ne_zero))
    ((Equiv.ofBijective _ (singleCW_bij3 hC o (ptB t) (ptB_notMem t) t.ne_zero)).symm
      ((Equiv.ofBijective _ (singleCW_bij3 hC o (ptB t) (ptB_notMem t) t.ne_zero)) z)) = _
  rw [h]; rfl

private lemma rawC_apply
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C') (o : S) (t : Kˣ) (z : S) :
    rawC hC o t ((singleCW hC o (ptC t) z).1 ptP1) = (singleCW hC o (ptC t) z).1 ptP3 := by
  dsimp only [rawC, Equiv.trans_apply]
  have h := (Equiv.ofBijective _ (singleCW_bij1 hC o (ptC t) (ptC_notMem t) one_ne_zero)).symm_apply_apply z
  change (Equiv.ofBijective _ (singleCW_bij3 hC o (ptC t) (ptC_notMem t) t.ne_zero))
    ((Equiv.ofBijective _ (singleCW_bij1 hC o (ptC t) (ptC_notMem t) one_ne_zero)).symm
      ((Equiv.ofBijective _ (singleCW_bij1 hC o (ptC t) (ptC_notMem t) one_ne_zero)) z)) = _
  rw [h]; rfl

private def assignF {S : Type*} (o q1 q2 q3 q4 : S) :
    {q : PG2KPt K // q ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K))} → S := fun ⟨r, _⟩ =>
  if r = ptQ1 then q1
  else if r = ptQ2 then q2
  else if r = ptQ3 then q3
  else if r = ptQ4 then q4
  else o

private noncomputable def cwF
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C') (o q1 q2 q3 q4 : S) : {y // y ∈ C'} :=
  (existsUnique_cw hC nc_p1_p2_p3 (assignF o q1 q2 q3 q4)).choose

private lemma cwF_val
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C') (o q1 q2 q3 q4 : S) (r : PG2KPt K)
    (hr : r ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K))) :
    (cwF hC o q1 q2 q3 q4).1 r =
      if r = ptQ1 then q1 else if r = ptQ2 then q2 else if r = ptQ3 then q3 else if r = ptQ4 then q4 else o :=
  (existsUnique_cw hC nc_p1_p2_p3 (assignF o q1 q2 q3 q4)).choose_spec.1 ⟨r, hr⟩

private lemma cwF_uniq
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C') (o q1 q2 q3 q4 : S)
    (y : PG2KPt K → S) (hy : y ∈ C')
    (hm : ∀ r : PG2KPt K, r ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) →
      y r = if r = ptQ1 then q1 else if r = ptQ2 then q2 else if r = ptQ3 then q3 else if r = ptQ4 then q4 else o) :
    y = (cwF hC o q1 q2 q3 q4).1 :=
  congrArg Subtype.val ((existsUnique_cw hC nc_p1_p2_p3 (assignF o q1 q2 q3 q4)).choose_spec.2
    ⟨y, hy⟩ (fun ⟨r, hr⟩ => hm r hr))

/-- Purely algebraic 7-point Fano group extraction from normalized ternary laws `F1, F2, F3`
satisfying the four line-recovery identities `B.1, B.2, B.3, B.6`. -/
private theorem fano_group_of_laws {S : Type*} (o : S) (F1 F2 F3 : S → S → S → S)
    (hF1_q2 : ∀ x, F1 x o o = x)
    (hF1_q3 : ∀ x, F1 o x o = x)
    (hF1_q4 : ∀ x, F1 o o x = x)
    (hF2_q1 : ∀ x, F2 x o o = x)
    (hF2_q4 : ∀ x, F2 o o x = x)
    (hF3_q4 : ∀ x, F3 o o x = x)
    (hbij_F1_q2 : ∀ q3 q4, Function.Bijective (fun x => F1 x q3 q4))
    (hB1 : ∀ q1 q1' q2 q3 q4 q4' : S, F2 q1 q3 q4 = F2 q1' q3 q4' ↔ F3 q1 q2 q4 = F3 q1' q2 q4')
    (hB2 : ∀ q1 q2 q2' q3 q4 q4' : S, F1 q2 q3 q4 = F1 q2' q3 q4' ↔ F3 q1 q2 q4 = F3 q1 q2' q4')
    (hB3 : ∀ q1 q2 q3 q3' q4 q4' : S, F1 q2 q3 q4 = F1 q2 q3' q4' ↔ F2 q1 q3 q4 = F2 q1 q3' q4')
    (hB6 : ∀ q1 q1' q2 q2' q3 q3' q4 : S,
      F1 q2 q3 q4 = F1 q2' q3' q4 → F2 q1 q3 q4 = F2 q1' q3' q4 → F3 q1 q2 q4 = F3 q1' q2' q4) :
    ∃ inst : AddCommGroup S,
      inst.zero = o ∧
      (∀ x : S, inst.add x x = inst.zero) ∧
      (∀ q2 q3 q4 : S, F1 q2 q3 q4 = inst.add (inst.add q2 q3) q4) ∧
      (∀ q1 q3 q4 : S, F2 q1 q3 q4 = inst.add (inst.add q1 q3) q4) ∧
      (∀ q1 q2 q4 : S, F3 q1 q2 q4 = inst.add (inst.add q1 q2) q4) := by
  let addS : S → S → S := fun x z => F1 x o z
  let addS' : S → S → S := fun y z => F1 o y z
  have hF1_eq_L : ∀ x y z, F1 x y z = addS' y (addS x z) := fun x y z => by
    have h1 : F1 x o z = F1 o o (addS x z) := (hF1_q4 (addS x z)).symm
    have h3 : F3 o x z = F3 o o (addS x z) := (hB2 o x o o z (addS x z)).mp h1
    exact (hB2 o x o y z (addS x z)).mpr h3
  have hF1_eq_R : ∀ x y z, F1 x y z = addS x (addS' y z) := fun x y z => by
    have h1 : F1 o y z = F1 o o (addS' y z) := (hF1_q4 (addS' y z)).symm
    have h2 : F2 o y z = F2 o o (addS' y z) := (hB3 o o y o z (addS' y z)).mp h1
    exact (hB3 o x y o z (addS' y z)).mpr h2
  have haddS'_eq : ∀ y x, addS' y x = addS x y := fun y x => by
    have h := (hF1_eq_L x y o).symm.trans (hF1_eq_R x y o)
    simpa only [addS, addS', hF1_q2, hF1_q3] using h
  have haddS_assoc : ∀ x z y, addS (addS x z) y = addS x (addS z y) := fun x z y => by
    have h := (hF1_eq_L x y z).symm.trans (hF1_eq_R x y z)
    rwa [haddS'_eq y (addS x z), haddS'_eq y z] at h
  have hF2_step : ∀ q1 q3 q4, F2 q1 q3 q4 = F2 q1 o (addS q4 q3) := fun q1 q3 q4 => by
    have h1 : F1 o q3 q4 = F1 o o (addS q4 q3) := by rw [hF1_q4]; exact haddS'_eq q3 q4
    exact (hB3 q1 o q3 o q4 (addS q4 q3)).mp h1
  have hF2_0 : ∀ q3 q4, F2 o q3 q4 = addS q4 q3 := fun q3 q4 => by rw [hF2_step o q3 q4, hF2_q4]
  have hF3_step : ∀ q1 q2 q4, F3 q1 q2 q4 = F3 q1 o (addS q2 q4) := fun q1 q2 q4 => by
    have h1 : F1 q2 o q4 = F1 o o (addS q2 q4) := (hF1_q4 (addS q2 q4)).symm
    exact (hB2 q1 q2 o o q4 (addS q2 q4)).mp h1
  have hF3_0 : ∀ q2 q4, F3 o q2 q4 = addS q2 q4 := fun q2 q4 => by rw [hF3_step o q2 q4, hF3_q4]
  let mul1 : S → S → S := fun q1 q4 => F2 q1 o q4
  have hF3_q1 : ∀ q1 q4, F3 q1 o q4 = mul1 q1 q4 := fun q1 q4 => by
    have h2 : F2 q1 o q4 = F2 o o (mul1 q1 q4) := (hF2_q4 (mul1 q1 q4)).symm
    have h3 := (hB1 q1 o o o q4 (mul1 q1 q4)).mp h2
    rwa [hF3_q4] at h3
  have hF3_q1q2 : ∀ q1 q2 q4, F3 q1 q2 q4 = addS q2 (mul1 q1 q4) := fun q1 q2 q4 => by
    have h2 : F2 q1 o q4 = F2 o o (mul1 q1 q4) := (hF2_q4 (mul1 q1 q4)).symm
    have h3 := (hB1 q1 o q2 o q4 (mul1 q1 q4)).mp h2
    rwa [hF3_0] at h3
  have hadd_zero : ∀ x, addS x o = x := hF1_q2
  have hzero_add : ∀ x, addS o x = x := hF1_q4
  have hmul1_eq : ∀ q1 q2, mul1 q1 q2 = addS q2 q1 := fun q1 q2 => by
    have h := (hF3_step q1 q2 o).symm.trans (hF3_q1q2 q1 q2 o)
    rw [hF3_q1, hadd_zero] at h
    have hmo : mul1 q1 o = q1 := hF2_q1 q1
    rwa [hmo] at h
  have hF2_q1q3 : ∀ q1 q3 q4, F2 q1 q3 q4 = addS (addS q4 q1) q3 := fun q1 q3 q4 => by
    have h3 : F3 q1 o q4 = F3 o o (mul1 q1 q4) := by rw [hF3_q1, hF3_q4]
    have h2 := (hB1 q1 o o q3 q4 (mul1 q1 q4)).mpr h3
    rw [hF2_0, hmul1_eq] at h2; exact h2
  have haddS_comm : ∀ x y, addS x y = addS y x := fun x y => by
    have h := (hF2_step y x o).symm.trans (hF2_q1q3 y x o)
    change mul1 y (addS o x) = addS (addS o y) x at h
    rw [hmul1_eq, hzero_add, hzero_add] at h; exact h
  have haddS_inv_exists : ∀ x : S, ∃ y : S, addS y x = o := fun x =>
    (hbij_F1_q2 o x).2 o
  let negS : S → S := fun x => (haddS_inv_exists x).choose
  have hnegS_add : ∀ x : S, addS (negS x) x = o := fun x => (haddS_inv_exists x).choose_spec
  let instGrp : AddCommGroup S :=
    { add := addS
      add_assoc := haddS_assoc
      zero := o
      zero_add := hzero_add
      add_zero := hadd_zero
      nsmul := @nsmulRec S ⟨o⟩ ⟨addS⟩
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      neg := negS
      zsmul := @zsmulRec S ⟨o⟩ ⟨addS⟩ ⟨negS⟩ (@nsmulRec S ⟨o⟩ ⟨addS⟩)
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      neg_add_cancel := hnegS_add
      add_comm := haddS_comm }
  have hF1_core : ∀ q2 q3 q4 : S, F1 q2 q3 q4 = addS (addS q2 q3) q4 := fun q2 q3 q4 => by
    rw [hF1_eq_L q2 q3 q4, haddS'_eq, haddS_assoc, haddS_comm q4 q3, ← haddS_assoc]
  have hF2_core : ∀ q1 q3 q4 : S, F2 q1 q3 q4 = addS (addS q1 q3) q4 := fun q1 q3 q4 => by
    rw [hF2_q1q3 q1 q3 q4, haddS_comm q4 q1, haddS_assoc, haddS_comm q4 q3, ← haddS_assoc]
  have hF3_core : ∀ q1 q2 q4 : S, F3 q1 q2 q4 = addS (addS q1 q2) q4 := fun q1 q2 q4 => by
    rw [hF3_q1q2 q1 q2 q4, hmul1_eq, haddS_comm q4 q1, ← haddS_assoc, haddS_comm q2 q1]
  have hchar2 : ∀ x : S, addS x x = o := fun x => by
    have h1 : F1 x (negS x) o = F1 o o o := by
      rw [hF1_core, hF1_core, haddS_comm x (negS x), hnegS_add, hzero_add, hzero_add]
    have h2 : F2 x (negS x) o = F2 o o o := by
      rw [hF2_core, hF2_core, haddS_comm x (negS x), hnegS_add, hzero_add, hzero_add]
    have h3 := hB6 x o x o (negS x) o o h1 h2
    rw [hF3_core, hF3_core, hadd_zero, hadd_zero, hadd_zero] at h3
    exact h3
  exact ⟨instGrp, rfl, hchar2, hF1_core, hF2_core, hF3_core⟩

private lemma cwF_p1_indep
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C') (o q1 q1' q2 q3 q4 : S) :
    (cwF hC o q1 q2 q3 q4).1 ptP1 = (cwF hC o q1' q2 q3 q4).1 ptP1 := by
  refine hC.line_recovery ptP2 ptP3 ptP1 (pg2K_ne_of_val (by simp [ptP2, ptP3]))
    (by simp [pg2KLine, det3, dot3, cross3, ptP1, ptP2, ptP3])
    _ (cwF hC o q1 q2 q3 q4).2 _ (cwF hC o q1' q2 q3 q4).2 (fun r hr => ?_)
  have hr1 : r.1.1 ≠ 0 := by
    intro h0; apply hr; refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    simp [det3, dot3, cross3, ptP2, ptP3, h0]
  have hr123 : r ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr ⊢
    refine ⟨hr.1, fun h => hr1 (by simp [h, ptP2]), fun h => hr1 (by simp [h, ptP3])⟩
  have hr_nq1 : r ≠ ptQ1 := fun h => hr1 (by simp [h, ptQ1])
  rw [cwF_val hC o q1 q2 q3 q4 r hr123, cwF_val hC o q1' q2 q3 q4 r hr123]; simp [hr_nq1]

private lemma cwF_p2_indep
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C') (o q1 q2 q2' q3 q4 : S) :
    (cwF hC o q1 q2 q3 q4).1 ptP2 = (cwF hC o q1 q2' q3 q4).1 ptP2 := by
  refine hC.line_recovery ptP1 ptP3 ptP2 (pg2K_ne_of_val (by simp [ptP1, ptP3]))
    (by simp [pg2KLine, det3, dot3, cross3, ptP1, ptP2, ptP3])
    _ (cwF hC o q1 q2 q3 q4).2 _ (cwF hC o q1 q2' q3 q4).2 (fun r hr => ?_)
  have hr2 : r.1.2.1 ≠ 0 := by
    intro h0; apply hr; refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    simp [det3, dot3, cross3, ptP1, ptP3, h0]
  have hr123 : r ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr ⊢
    refine ⟨fun h => hr2 (by simp [h, ptP1]), hr.1, fun h => hr2 (by simp [h, ptP3])⟩
  have hr_nq2 : r ≠ ptQ2 := fun h => hr2 (by simp [h, ptQ2])
  rw [cwF_val hC o q1 q2 q3 q4 r hr123, cwF_val hC o q1 q2' q3 q4 r hr123]; simp [hr_nq2]

private lemma cwF_p3_indep
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C') (o q1 q2 q3 q3' q4 : S) :
    (cwF hC o q1 q2 q3 q4).1 ptP3 = (cwF hC o q1 q2 q3' q4).1 ptP3 := by
  refine hC.line_recovery ptP1 ptP2 ptP3 (pg2K_ne_of_val (by simp [ptP1, ptP2]))
    (by simp [pg2KLine, det3, dot3, cross3, ptP1, ptP2, ptP3])
    _ (cwF hC o q1 q2 q3 q4).2 _ (cwF hC o q1 q2 q3' q4).2 (fun r hr => ?_)
  have hr3 : r.1.2.2 ≠ 0 := by
    intro h0; apply hr; refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    simp [det3, dot3, cross3, ptP1, ptP2, h0]
  have hr123 : r ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr ⊢
    refine ⟨fun h => hr3 (by simp [h, ptP1]), fun h => hr3 (by simp [h, ptP2]), hr.1⟩
  have hr_nq3 : r ≠ ptQ3 := fun h => hr3 (by simp [h, ptQ3])
  rw [cwF_val hC o q1 q2 q3 q4 r hr123, cwF_val hC o q1 q2 q3' q4 r hr123]; simp [hr_nq3]

private lemma cwF_B1
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C') (o q1 q1' q2 q3 q4 q4' : S) :
    (cwF hC o q1 q2 q3 q4).1 ptP2 = (cwF hC o q1' q2 q3 q4').1 ptP2 ↔
    (cwF hC o q1 q2 q3 q4).1 ptP3 = (cwF hC o q1' q2 q3 q4').1 ptP3 := by
  have hline_det : ∀ r : PG2KPt K, r ∈ pg2KLine ptP1 ptQ1 ↔ r.1.2.1 = r.1.2.2 := fun r => by
    rw [pg2KLine, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, det3, dot3, cross3, ptP1, ptQ1,
      zero_mul, one_mul, zero_add, add_zero]
    rw [add_comm]; exact char2_add_eq_zero_iff (K := K) _ _
  constructor
  · intro h2
    refine hC.line_recovery ptP1 ptQ1 ptP3 (pg2K_ne_of_val (by simp [ptP1, ptQ1]))
      (by rw [hline_det]; simp [ptP3]) _ (cwF hC o q1 q2 q3 q4).2 _ (cwF hC o q1' q2 q3 q4').2 (fun r hr => ?_)
    by_cases hrp2 : r = ptP2
    · subst hrp2; exact h2
    · have hne23 : r.1.2.1 ≠ r.1.2.2 := fun h => hr (Finset.mem_insert_of_mem ((hline_det r).mpr h))
      have hr123 : r ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr ⊢
        exact ⟨fun h => hne23 (by simp [h, ptP1]), hrp2, hr.1⟩
      have hrq1 : r ≠ ptQ1 := fun h => hne23 (by simp [h, ptQ1])
      have hrq4 : r ≠ ptQ4 := fun h => hne23 (by simp [h, ptQ4])
      rw [cwF_val hC o _ _ _ _ r hr123, cwF_val hC o _ _ _ _ r hr123]; simp [hrq1, hrq4]
  · intro h3
    refine hC.line_recovery ptP1 ptQ1 ptP2 (pg2K_ne_of_val (by simp [ptP1, ptQ1]))
      (by rw [hline_det]; simp [ptP2]) _ (cwF hC o q1 q2 q3 q4).2 _ (cwF hC o q1' q2 q3 q4').2 (fun r hr => ?_)
    by_cases hrp3 : r = ptP3
    · subst hrp3; exact h3
    · have hne23 : r.1.2.1 ≠ r.1.2.2 := fun h => hr (Finset.mem_insert_of_mem ((hline_det r).mpr h))
      have hr123 : r ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr ⊢
        exact ⟨fun h => hne23 (by simp [h, ptP1]), hr.1, hrp3⟩
      have hrq1 : r ≠ ptQ1 := fun h => hne23 (by simp [h, ptQ1])
      have hrq4 : r ≠ ptQ4 := fun h => hne23 (by simp [h, ptQ4])
      rw [cwF_val hC o _ _ _ _ r hr123, cwF_val hC o _ _ _ _ r hr123]; simp [hrq1, hrq4]

private lemma cwF_B2
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C') (o q1 q2 q2' q3 q4 q4' : S) :
    (cwF hC o q1 q2 q3 q4).1 ptP1 = (cwF hC o q1 q2' q3 q4').1 ptP1 ↔
    (cwF hC o q1 q2 q3 q4).1 ptP3 = (cwF hC o q1 q2' q3 q4').1 ptP3 := by
  have hline_det : ∀ r : PG2KPt K, r ∈ pg2KLine ptP2 ptQ2 ↔ r.1.1 = r.1.2.2 := fun r => by
    rw [pg2KLine, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, det3, dot3, cross3, ptP2, ptQ2,
      zero_mul, one_mul, zero_add, add_zero]
    exact char2_add_eq_zero_iff (K := K) _ _
  constructor
  · intro h1
    refine hC.line_recovery ptP2 ptQ2 ptP3 (pg2K_ne_of_val (by simp [ptP2, ptQ2]))
      (by rw [hline_det]; simp [ptP3]) _ (cwF hC o q1 q2 q3 q4).2 _ (cwF hC o q1 q2' q3 q4').2 (fun r hr => ?_)
    by_cases hrp1 : r = ptP1
    · subst hrp1; exact h1
    · have hne13 : r.1.1 ≠ r.1.2.2 := fun h => hr (Finset.mem_insert_of_mem ((hline_det r).mpr h))
      have hr123 : r ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr ⊢
        exact ⟨hrp1, fun h => hne13 (by simp [h, ptP2]), hr.1⟩
      have hrq2 : r ≠ ptQ2 := fun h => hne13 (by simp [h, ptQ2])
      have hrq4 : r ≠ ptQ4 := fun h => hne13 (by simp [h, ptQ4])
      rw [cwF_val hC o _ _ _ _ r hr123, cwF_val hC o _ _ _ _ r hr123]; simp [hrq2, hrq4]
  · intro h3
    refine hC.line_recovery ptP2 ptQ2 ptP1 (pg2K_ne_of_val (by simp [ptP2, ptQ2]))
      (by rw [hline_det]; simp [ptP1]) _ (cwF hC o q1 q2 q3 q4).2 _ (cwF hC o q1 q2' q3 q4').2 (fun r hr => ?_)
    by_cases hrp3 : r = ptP3
    · subst hrp3; exact h3
    · have hne13 : r.1.1 ≠ r.1.2.2 := fun h => hr (Finset.mem_insert_of_mem ((hline_det r).mpr h))
      have hr123 : r ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr ⊢
        exact ⟨hr.1, fun h => hne13 (by simp [h, ptP2]), hrp3⟩
      have hrq2 : r ≠ ptQ2 := fun h => hne13 (by simp [h, ptQ2])
      have hrq4 : r ≠ ptQ4 := fun h => hne13 (by simp [h, ptQ4])
      rw [cwF_val hC o _ _ _ _ r hr123, cwF_val hC o _ _ _ _ r hr123]; simp [hrq2, hrq4]

private lemma cwF_B3
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C') (o q1 q2 q3 q3' q4 q4' : S) :
    (cwF hC o q1 q2 q3 q4).1 ptP1 = (cwF hC o q1 q2 q3' q4').1 ptP1 ↔
    (cwF hC o q1 q2 q3 q4).1 ptP2 = (cwF hC o q1 q2 q3' q4').1 ptP2 := by
  have hline_det : ∀ r : PG2KPt K, r ∈ pg2KLine ptP3 ptQ3 ↔ r.1.1 = r.1.2.1 := fun r => by
    rw [pg2KLine, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, det3, dot3, cross3, ptP3, ptQ3,
      zero_mul, one_mul, zero_add, add_zero]
    rw [add_comm]; exact char2_add_eq_zero_iff (K := K) _ _
  constructor
  · intro h1
    refine hC.line_recovery ptP3 ptQ3 ptP2 (pg2K_ne_of_val (by simp [ptP3, ptQ3]))
      (by rw [hline_det]; simp [ptP2]) _ (cwF hC o q1 q2 q3 q4).2 _ (cwF hC o q1 q2 q3' q4').2 (fun r hr => ?_)
    by_cases hrp1 : r = ptP1
    · subst hrp1; exact h1
    · have hne12 : r.1.1 ≠ r.1.2.1 := fun h => hr (Finset.mem_insert_of_mem ((hline_det r).mpr h))
      have hr123 : r ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr ⊢
        exact ⟨hrp1, hr.1, fun h => hne12 (by simp [h, ptP3])⟩
      have hrq3 : r ≠ ptQ3 := fun h => hne12 (by simp [h, ptQ3])
      have hrq4 : r ≠ ptQ4 := fun h => hne12 (by simp [h, ptQ4])
      rw [cwF_val hC o _ _ _ _ r hr123, cwF_val hC o _ _ _ _ r hr123]; simp [hrq3, hrq4]
  · intro h2
    refine hC.line_recovery ptP3 ptQ3 ptP1 (pg2K_ne_of_val (by simp [ptP3, ptQ3]))
      (by rw [hline_det]; simp [ptP1]) _ (cwF hC o q1 q2 q3 q4).2 _ (cwF hC o q1 q2 q3' q4').2 (fun r hr => ?_)
    by_cases hrp2 : r = ptP2
    · subst hrp2; exact h2
    · have hne12 : r.1.1 ≠ r.1.2.1 := fun h => hr (Finset.mem_insert_of_mem ((hline_det r).mpr h))
      have hr123 : r ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr ⊢
        exact ⟨hr.1, hrp2, fun h => hne12 (by simp [h, ptP3])⟩
      have hrq3 : r ≠ ptQ3 := fun h => hne12 (by simp [h, ptQ3])
      have hrq4 : r ≠ ptQ4 := fun h => hne12 (by simp [h, ptQ4])
      rw [cwF_val hC o _ _ _ _ r hr123, cwF_val hC o _ _ _ _ r hr123]; simp [hrq3, hrq4]

private lemma cwF_B6
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C') (o q1 q1' q2 q2' q3 q3' q4 : S)
    (hc1 : (cwF hC o q1 q2 q3 q4).1 ptP1 = (cwF hC o q1' q2' q3' q4).1 ptP1)
    (hc2 : (cwF hC o q1 q2 q3 q4).1 ptP2 = (cwF hC o q1' q2' q3' q4).1 ptP2) :
    (cwF hC o q1 q2 q3 q4).1 ptP3 = (cwF hC o q1' q2' q3' q4).1 ptP3 := by
  have hline_det : ∀ r : PG2KPt K, r ∈ pg2KLine ptQ1 ptQ2 ↔ r.1.1 + r.1.2.1 + r.1.2.2 = 0 := fun r => by
    rw [pg2KLine, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, det3, dot3, cross3, ptQ1, ptQ2,
      zero_mul, one_mul, zero_add, add_zero]
    constructor <;> intro h <;> (convert h using 1; ring)
  refine hC.line_recovery ptQ1 ptQ2 ptP3 (pg2K_ne_of_val (by simp [ptQ1, ptQ2]))
    (by rw [hline_det]; simp [ptP3]) _ (cwF hC o q1 q2 q3 q4).2 _ (cwF hC o q1' q2' q3' q4).2 (fun r hr => ?_)
  by_cases hrp1 : r = ptP1
  · subst hrp1; exact hc1
  · by_cases hrp2 : r = ptP2
    · subst hrp2; exact hc2
    · have hsum_ne : r.1.1 + r.1.2.1 + r.1.2.2 ≠ 0 :=
        fun h => hr (Finset.mem_insert_of_mem ((hline_det r).mpr h))
      have hr123 : r ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr ⊢
        exact ⟨hrp1, hrp2, hr.1⟩
      have hrq1 : r ≠ ptQ1 := fun h => hsum_ne (by simp [h, ptQ1, char2_add_self])
      have hrq2 : r ≠ ptQ2 := fun h => hsum_ne (by simp [h, ptQ2, char2_add_self])
      have hrq3 : r ≠ ptQ3 := fun h => hsum_ne (by simp [h, ptQ3, char2_add_self])
      rw [cwF_val hC o _ _ _ _ r hr123, cwF_val hC o _ _ _ _ r hr123]; simp [hrq1, hrq2, hrq3]

/-- **7-Point Fano Core over ANY char-2 finite field `K`:**
Extracts an exponent-2 `AddCommGroup S`, canonical axis gauges `eP1, eP2, eP3`, the three
single-point gauge laws on `rawA 1, rawB 1, rawC 1`, and the additive Fano codewords `fano_cw`. -/
private theorem pg2K_fano_core
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C') (o : S) :
    ∃ (inst : AddCommGroup S) (eP1 eP2 eP3 : S ≃ S),
      inst.zero = o ∧
      (∀ x : S, inst.add x x = inst.zero) ∧
      eP1 ((singleCW hC o ptQ4 o).1 ptP1) = inst.zero ∧
      eP2 ((singleCW hC o ptQ4 o).1 ptP2) = inst.zero ∧
      eP3 ((singleCW hC o ptQ4 o).1 ptP3) = inst.zero ∧
      (∀ s : S, eP2 (rawA hC o 1 s) = eP1 s) ∧
      (∀ s : S, eP3 (rawC hC o 1 s) = eP1 s) ∧
      (∀ s : S, eP2 (rawB hC o 1 s) = eP3 s) ∧
      (∀ x y : S, ∃ c ∈ C',
        eP1 (c ptP1) = x ∧ eP2 (c ptP2) = y ∧ eP3 (c ptP3) = inst.add x y ∧
        ∀ r : PG2KPt K, r ∉ ({ptP1, ptP2, ptP3, ptQ1, ptQ2} : Finset (PG2KPt K)) → c r = o) := by
  have hq12 : (ptQ1 (K := K)) ≠ ptQ2 := pg2K_ne_of_val (by simp [ptQ1, ptQ2])
  have hq13 : (ptQ1 (K := K)) ≠ ptQ3 := pg2K_ne_of_val (by simp [ptQ1, ptQ3])
  have hq14 : (ptQ1 (K := K)) ≠ ptQ4 := pg2K_ne_of_val (by simp [ptQ1, ptQ4])
  have hq23 : (ptQ2 (K := K)) ≠ ptQ3 := pg2K_ne_of_val (by simp [ptQ2, ptQ3])
  have hq24 : (ptQ2 (K := K)) ≠ ptQ4 := pg2K_ne_of_val (by simp [ptQ2, ptQ4])
  have hq34 : (ptQ3 (K := K)) ≠ ptQ4 := pg2K_ne_of_val (by simp [ptQ3, ptQ4])
  have hq1_not : (ptQ1 (K := K)) ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := ptB_notMem 1
  have hq2_not : (ptQ2 (K := K)) ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := ptC_notMem 1
  have hq3_not : (ptQ3 (K := K)) ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := ptA_notMem 1
  have hq4_not : (ptQ4 (K := K)) ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := ptQ4_notMem
  let f1 : S → S → S → S := fun q2 q3 q4 => (cwF hC o o q2 q3 q4).1 ptP1
  let f2 : S → S → S → S := fun q1 q3 q4 => (cwF hC o q1 o q3 q4).1 ptP2
  let f3 : S → S → S → S := fun q1 q2 q4 => (cwF hC o q1 q2 o q4).1 ptP3
  have hcw1 : ∀ q1 q2 q3 q4, (cwF hC o q1 q2 q3 q4).1 ptP1 = f1 q2 q3 q4 := fun q1 q2 q3 q4 =>
    cwF_p1_indep hC o q1 o q2 q3 q4
  have hcw2 : ∀ q1 q2 q3 q4, (cwF hC o q1 q2 q3 q4).1 ptP2 = f2 q1 q3 q4 := fun q1 q2 q3 q4 =>
    cwF_p2_indep hC o q1 q2 o q3 q4
  have hcw3 : ∀ q1 q2 q3 q4, (cwF hC o q1 q2 q3 q4).1 ptP3 = f3 q1 q2 q4 := fun q1 q2 q3 q4 =>
    cwF_p3_indep hC o q1 q2 q3 o q4
  -- Match single-point codewords with `cwF`:
  have hcw_q1 : ∀ x, (cwF hC o x o o o).1 = (singleCW hC o ptQ1 x).1 := fun x =>
    singleCW_eq_of_mem hC o ptQ1 x (cwF hC o x o o o).2 (fun r hr => by
      rw [cwF_val hC o x o o o r hr]; split_ifs <;> rfl)
  have hcw_q2 : ∀ x, (cwF hC o o x o o).1 = (singleCW hC o ptQ2 x).1 := fun x =>
    singleCW_eq_of_mem hC o ptQ2 x (cwF hC o o x o o).2 (fun r hr => by
      rw [cwF_val hC o o x o o r hr]; split_ifs <;> simp_all [hq12])
  have hcw_q3 : ∀ x, (cwF hC o o o x o).1 = (singleCW hC o ptQ3 x).1 := fun x =>
    singleCW_eq_of_mem hC o ptQ3 x (cwF hC o o o x o).2 (fun r hr => by
      rw [cwF_val hC o o o x o r hr]; split_ifs <;> simp_all [hq13, hq23])
  have hcw_q4 : ∀ x, (cwF hC o o o o x).1 = (singleCW hC o ptQ4 x).1 := fun x =>
    singleCW_eq_of_mem hC o ptQ4 x (cwF hC o o o o x).2 (fun r hr => by
      rw [cwF_val hC o o o o x r hr]; split_ifs <;> simp_all [hq14, hq24, hq34])
  -- Axis gauge bijections `eP1, eP2, eP3, eQ1, eQ2, eQ3`:
  let eP1 : S ≃ S := (Equiv.ofBijective _ (singleCW_bij1 hC o ptQ4 hq4_not one_ne_zero)).symm
  let eP2 : S ≃ S := (Equiv.ofBijective _ (singleCW_bij2 hC o ptQ4 hq4_not one_ne_zero)).symm
  let eP3 : S ≃ S := (Equiv.ofBijective _ (singleCW_bij3 hC o ptQ4 hq4_not one_ne_zero)).symm
  have hbij_f1_q2 : ∀ q3 q4, Function.Bijective (fun x => f1 x q3 q4) := fun q3 q4 => by
    have hp1_not : ptP1 ∉ ({ptQ2, ptP2, ptP3} : Finset (PG2KPt K)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨pg2K_ne_of_val (by simp [ptP1, ptQ2]), pg2K_ne_of_val (by simp [ptP1, ptP2]),
        pg2K_ne_of_val (by simp [ptP1, ptP3])⟩
    exact pg2K_bijective_slot hC ptP1 ptQ2 ptP2 ptP3 (nc_of_fst_ne_zero (v := ptQ2) one_ne_zero) rfl hp1_not
      (fun x => cwF hC o o x q3 q4)
      (fun x => by rw [cwF_val hC o o x q3 q4 ptQ2 hq2_not]; simp [hq12.symm])
      (fun x₁ x₂ r hr hru => by rw [cwF_val hC o o x₁ q3 q4 r hr, cwF_val hC o o x₂ q3 q4 r hr]; simp [hru])
      (fun y hy ho => cwF_uniq hC o o (y ptQ2) q3 q4 y hy fun r hr => by
        by_cases hru : r = ptQ2
        · subst hru; simp [hq12.symm]
        · exact (ho r hr hru).trans (cwF_val hC o o (y ptQ2) q3 q4 r hr))
  let eQ1 : S ≃ S :=
    ((Equiv.ofBijective _ (singleCW_bij2 hC o ptQ1 hq1_not one_ne_zero)).trans eP2).symm
  let eQ2 : S ≃ S :=
    ((Equiv.ofBijective _ (singleCW_bij1 hC o ptQ2 hq2_not one_ne_zero)).trans eP1).symm
  let eQ3 : S ≃ S :=
    ((Equiv.ofBijective _ (singleCW_bij1 hC o ptQ3 hq3_not one_ne_zero)).trans eP1).symm
  have heP1_zero : eP1 ((singleCW hC o ptQ4 o).1 ptP1) = o :=
    (Equiv.ofBijective _ (singleCW_bij1 hC o ptQ4 hq4_not one_ne_zero)).symm_apply_apply o
  have heP2_zero : eP2 ((singleCW hC o ptQ4 o).1 ptP2) = o :=
    (Equiv.ofBijective _ (singleCW_bij2 hC o ptQ4 hq4_not one_ne_zero)).symm_apply_apply o
  have heP3_zero : eP3 ((singleCW hC o ptQ4 o).1 ptP3) = o :=
    (Equiv.ofBijective _ (singleCW_bij3 hC o ptQ4 hq4_not one_ne_zero)).symm_apply_apply o
  have heQ1_o : eQ1 o = o := by
    apply eQ1.symm.injective; rw [Equiv.symm_apply_apply]
    change o = eP2 ((singleCW hC o ptQ1 o).1 ptP2)
    rw [singleCW_zero_eq hC o ptQ1 ptQ4, heP2_zero]
  have heQ2_o : eQ2 o = o := by
    apply eQ2.symm.injective; rw [Equiv.symm_apply_apply]
    change o = eP1 ((singleCW hC o ptQ2 o).1 ptP1)
    rw [singleCW_zero_eq hC o ptQ2 ptQ4, heP1_zero]
  have heQ3_o : eQ3 o = o := by
    apply eQ3.symm.injective; rw [Equiv.symm_apply_apply]
    change o = eP1 ((singleCW hC o ptQ3 o).1 ptP1)
    rw [singleCW_zero_eq hC o ptQ3 ptQ4, heP1_zero]
  -- Normalized Fano functions `F1, F2, F3`:
  let F1 (q2 q3 q4 : S) : S := eP1 (f1 (eQ2 q2) (eQ3 q3) q4)
  let F2 (q1 q3 q4 : S) : S := eP2 (f2 (eQ1 q1) (eQ3 q3) q4)
  let F3 (q1 q2 q4 : S) : S := eP3 (f3 (eQ1 q1) (eQ2 q2) q4)
  have hF1_q2 : ∀ x, F1 x o o = x := fun x => by
    dsimp only [F1, f1]; rw [heQ3_o, hcw_q2]
    exact eQ2.symm.apply_symm_apply x
  have hF1_q3 : ∀ x, F1 o x o = x := fun x => by
    dsimp only [F1, f1]; rw [heQ2_o, hcw_q3]
    exact eQ3.symm.apply_symm_apply x
  have hF1_q4 : ∀ x, F1 o o x = x := fun x => by
    dsimp only [F1, f1]; rw [heQ2_o, heQ3_o, hcw_q4]
    exact (Equiv.ofBijective _ (singleCW_bij1 hC o ptQ4 hq4_not one_ne_zero)).symm_apply_apply x
  have hF2_q1 : ∀ x, F2 x o o = x := fun x => by
    dsimp only [F2, f2]; rw [heQ3_o, hcw_q1]
    exact eQ1.symm.apply_symm_apply x
  have hF2_q4 : ∀ x, F2 o o x = x := fun x => by
    dsimp only [F2, f2]; rw [heQ1_o, heQ3_o, hcw_q4]
    exact (Equiv.ofBijective _ (singleCW_bij2 hC o ptQ4 hq4_not one_ne_zero)).symm_apply_apply x
  have hF3_q4 : ∀ x, F3 o o x = x := fun x => by
    dsimp only [F3, f3]; rw [heQ1_o, heQ2_o, hcw_q4]
    exact (Equiv.ofBijective _ (singleCW_bij3 hC o ptQ4 hq4_not one_ne_zero)).symm_apply_apply x
  have hB1 : ∀ q1 q1' q2 q3 q4 q4' : S,
      F2 q1 q3 q4 = F2 q1' q3 q4' ↔ F3 q1 q2 q4 = F3 q1' q2 q4' := fun q1 q1' q2 q3 q4 q4' => by
    dsimp only [F2, F3]
    rw [eP2.injective.eq_iff, eP3.injective.eq_iff, ← hcw2 _ (eQ2 q2), ← hcw2 _ (eQ2 q2),
      ← hcw3 _ _ (eQ3 q3), ← hcw3 _ _ (eQ3 q3)]
    exact cwF_B1 hC o (eQ1 q1) (eQ1 q1') (eQ2 q2) (eQ3 q3) q4 q4'
  have hB2 : ∀ q1 q2 q2' q3 q4 q4' : S,
      F1 q2 q3 q4 = F1 q2' q3 q4' ↔ F3 q1 q2 q4 = F3 q1 q2' q4' := fun q1 q2 q2' q3 q4 q4' => by
    dsimp only [F1, F3]
    rw [eP1.injective.eq_iff, eP3.injective.eq_iff, ← hcw1 (eQ1 q1), ← hcw1 (eQ1 q1),
      ← hcw3 _ _ (eQ3 q3), ← hcw3 _ _ (eQ3 q3)]
    exact cwF_B2 hC o (eQ1 q1) (eQ2 q2) (eQ2 q2') (eQ3 q3) q4 q4'
  have hB3 : ∀ q1 q2 q3 q3' q4 q4' : S,
      F1 q2 q3 q4 = F1 q2 q3' q4' ↔ F2 q1 q3 q4 = F2 q1 q3' q4' := fun q1 q2 q3 q3' q4 q4' => by
    dsimp only [F1, F2]
    rw [eP1.injective.eq_iff, eP2.injective.eq_iff, ← hcw1 (eQ1 q1), ← hcw1 (eQ1 q1),
      ← hcw2 _ (eQ2 q2), ← hcw2 _ (eQ2 q2)]
    exact cwF_B3 hC o (eQ1 q1) (eQ2 q2) (eQ3 q3) (eQ3 q3') q4 q4'
  have hB6 : ∀ q1 q1' q2 q2' q3 q3' q4 : S,
      F1 q2 q3 q4 = F1 q2' q3' q4 → F2 q1 q3 q4 = F2 q1' q3' q4 → F3 q1 q2 q4 = F3 q1' q2' q4 :=
    fun q1 q1' q2 q2' q3 q3' q4 h1 h2 => by
      dsimp only [F1, F2, F3] at h1 h2 ⊢
      have hc1 : (cwF hC o (eQ1 q1) (eQ2 q2) (eQ3 q3) q4).1 ptP1 =
          (cwF hC o (eQ1 q1') (eQ2 q2') (eQ3 q3') q4).1 ptP1 := by
        rw [hcw1, hcw1]; exact eP1.injective h1
      have hc2 : (cwF hC o (eQ1 q1) (eQ2 q2) (eQ3 q3) q4).1 ptP2 =
          (cwF hC o (eQ1 q1') (eQ2 q2') (eQ3 q3') q4).1 ptP2 := by
        rw [hcw2, hcw2]; exact eP2.injective h2
      rw [← hcw3 _ _ (eQ3 q3), ← hcw3 _ _ (eQ3 q3')]
      exact congrArg eP3 (cwF_B6 hC o (eQ1 q1) (eQ1 q1') (eQ2 q2) (eQ2 q2') (eQ3 q3) (eQ3 q3') q4 hc1 hc2)
  -- Apply purely algebraic `fano_group_of_laws`!
  have hbij_F1_q2 : ∀ q3 q4, Function.Bijective (fun x => F1 x q3 q4) := fun q3 q4 =>
    (eP1.bijective.comp (hbij_f1_q2 (eQ3 q3) q4)).comp eQ2.bijective
  rcases fano_group_of_laws o F1 F2 F3 hF1_q2 hF1_q3 hF1_q4 hF2_q1 hF2_q4 hF3_q4
      hbij_F1_q2 hB1 hB2 hB3 hB6 with
    ⟨instGrp, hzero_eq, hchar2, hF1_core, hF2_core, hF3_core⟩
  -- Read off the 3 single-point gauge laws on `rawA 1`, `rawC 1`, `rawB 1`!
  have hza : ∀ x : S, instGrp.add instGrp.zero x = x := fun x => instGrp.zero_add x
  have haz : ∀ x : S, instGrp.add x instGrp.zero = x := fun x => instGrp.add_zero x
  have hac : ∀ x y : S, instGrp.add x y = instGrp.add y x := fun x y => instGrp.add_comm x y
  have hgaugeA1 : ∀ s : S, eP2 (rawA hC o 1 s) = eP1 s := fun s => by
    obtain ⟨z, hz⟩ := (singleCW_bij1 hC o (ptA 1) (ptA_notMem 1) one_ne_zero).2 s
    subst hz
    dsimp only
    rw [rawA_apply hC o 1 z]
    have hq3_eq : (singleCW hC o (ptA 1) z).1 = (cwF hC o o o z o).1 := by rw [ptA_one, hcw_q3]
    rw [hq3_eq, hcw1, hcw2]
    let y := eQ3.symm z
    have hy : eQ3 y = z := eQ3.apply_symm_apply z
    rw [← hy]
    have h : F2 o y o = F1 o y o := by rw [hF2_core, hF1_core]
    simpa only [F2, F1, heQ1_o, heQ2_o] using h
  have hgaugeC1 : ∀ s : S, eP3 (rawC hC o 1 s) = eP1 s := fun s => by
    obtain ⟨z, hz⟩ := (singleCW_bij1 hC o (ptC 1) (ptC_notMem 1) one_ne_zero).2 s
    subst hz
    dsimp only
    rw [rawC_apply hC o 1 z]
    have hq2_eq : (singleCW hC o (ptC 1) z).1 = (cwF hC o o z o o).1 := by rw [ptC_one, hcw_q2]
    rw [hq2_eq, hcw1, hcw3]
    let y := eQ2.symm z
    have hy : eQ2 y = z := eQ2.apply_symm_apply z
    rw [← hy]
    have h : F3 o y o = F1 y o o := by rw [hF3_core, hF1_core, ← hzero_eq, hza, haz, haz]
    simpa only [F3, F1, heQ1_o, heQ3_o] using h
  have hgaugeB1 : ∀ s : S, eP2 (rawB hC o 1 s) = eP3 s := fun s => by
    obtain ⟨z, hz⟩ := (singleCW_bij3 hC o (ptB 1) (ptB_notMem 1) one_ne_zero).2 s
    subst hz
    dsimp only
    rw [rawB_apply hC o 1 z]
    have hq1_eq : (singleCW hC o (ptB 1) z).1 = (cwF hC o z o o o).1 := by rw [ptB_one, hcw_q1]
    rw [hq1_eq, hcw2, hcw3]
    let y := eQ1.symm z
    have hy : eQ1 y = z := eQ1.apply_symm_apply z
    rw [← hy]
    have h : F2 y o o = F3 y o o := by rw [hF2_core, hF3_core]
    simpa only [F2, F3, heQ2_o, heQ3_o] using h
  have hfano_cw : ∀ x y : S, ∃ c ∈ C',
      eP1 (c ptP1) = x ∧ eP2 (c ptP2) = y ∧ eP3 (c ptP3) = instGrp.add x y ∧
      ∀ r : PG2KPt K, r ∉ ({ptP1, ptP2, ptP3, ptQ1, ptQ2} : Finset (PG2KPt K)) → c r = o := fun x y => by
    refine ⟨(cwF hC o (eQ1 y) (eQ2 x) o o).1, (cwF hC o (eQ1 y) (eQ2 x) o o).2, ?_, ?_, ?_, ?_⟩
    · rw [hcw1]; simpa only [F1, heQ3_o] using hF1_q2 x
    · rw [hcw2]; simpa only [F2, heQ3_o] using hF2_q1 y
    · rw [hcw3]; change F3 y x o = instGrp.add x y
      rw [hF3_core, ← hzero_eq, haz, hac]
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      have hr123 : r ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hr.1, hr.2.1, hr.2.2.1⟩
      rw [cwF_val hC o _ _ _ _ r hr123]; simp [hr.2.2.2.1, hr.2.2.2.2]
  exact ⟨instGrp, eP1, eP2, eP3, hzero_eq, hchar2, hzero_eq.symm ▸ heP1_zero,
    hzero_eq.symm ▸ heP2_zero, hzero_eq.symm ▸ heP3_zero,
    hgaugeA1, hgaugeC1, hgaugeB1, hfano_cw⟩

/-- **Intrinsic Fano Raw Identity:** For every `PG2KCodeSpec K C'` and basepoint `o`,
`rawA hC o 1 s = rawB hC o 1 (rawC hC o 1 s)`. -/
private lemma pg2K_raw_identity_one
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C') (o : S) (s : S) :
    rawA hC o 1 s = rawB hC o 1 (rawC hC o 1 s) := by
  rcases pg2K_fano_core hC o with ⟨_, _, eP2, _, _, _, _, _, _, hA1, hC1, hB1, _⟩
  apply eP2.injective
  rw [hA1 s, hB1, hC1 s]

/-- Diagonal projective automorphism `D(a, b)([x, y, z]) = [x, a y, b z]` (normalized) on `PG(2, K)`. -/
private def diagPerm (a b : Kˣ) : PG2KPt K ≃ PG2KPt K where
  toFun := fun ⟨⟨x, y, z⟩, _⟩ =>
    if x = 1 then ⟨(1, (a : K) * y, (b : K) * z), Or.inl rfl⟩
    else if y = 1 then ⟨(0, 1, ((a⁻¹ * b : Kˣ) : K) * z), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    else ⟨(0, 0, 1), Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
  invFun := fun ⟨⟨x, y, z⟩, _⟩ =>
    if x = 1 then ⟨(1, ((a⁻¹ : Kˣ) : K) * y, ((b⁻¹ : Kˣ) : K) * z), Or.inl rfl⟩
    else if y = 1 then ⟨(0, 1, ((a * b⁻¹ : Kˣ) : K) * z), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    else ⟨(0, 0, 1), Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
  left_inv := fun ⟨⟨x, y, z⟩, h⟩ => by
    apply Subtype.ext
    rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · dsimp only at h1; subst h1
      simp only [↓reduceIte, Units.val_inv_eq_inv_val, ← mul_assoc, inv_mul_cancel₀ a.ne_zero,
        inv_mul_cancel₀ b.ne_zero, one_mul]
    · dsimp only at h1 h2; subst h1; subst h2
      simp only [zero_ne_one, ↓reduceIte, Units.val_mul, Units.val_inv_eq_inv_val, ← mul_assoc]
      have hcancel : (a : K) * (b : K)⁻¹ * (a : K)⁻¹ * (b : K) = 1 := by
        calc (a : K) * (b : K)⁻¹ * (a : K)⁻¹ * (b : K)
            = ((a : K) * (a : K)⁻¹) * ((b : K)⁻¹ * (b : K)) := by ring
          _ = 1 := by rw [mul_inv_cancel₀ a.ne_zero, inv_mul_cancel₀ b.ne_zero, mul_one]
      rw [hcancel, one_mul]
    · dsimp only at h1 h2 h3; subst h1; subst h2; subst h3
      simp [zero_ne_one]
  right_inv := fun ⟨⟨x, y, z⟩, h⟩ => by
    apply Subtype.ext
    rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · dsimp only at h1; subst h1
      simp only [↓reduceIte, Units.val_inv_eq_inv_val, ← mul_assoc, mul_inv_cancel₀ a.ne_zero,
        mul_inv_cancel₀ b.ne_zero, one_mul]
    · dsimp only at h1 h2; subst h1; subst h2
      simp only [zero_ne_one, ↓reduceIte, Units.val_mul, Units.val_inv_eq_inv_val, ← mul_assoc]
      have hcancel : (a : K)⁻¹ * (b : K) * (a : K) * (b : K)⁻¹ = 1 := by
        calc (a : K)⁻¹ * (b : K) * (a : K) * (b : K)⁻¹
            = ((a : K)⁻¹ * (a : K)) * ((b : K) * (b : K)⁻¹) := by ring
          _ = 1 := by rw [inv_mul_cancel₀ a.ne_zero, mul_inv_cancel₀ b.ne_zero, mul_one]
      rw [hcancel, one_mul]
    · dsimp only at h1 h2 h3; subst h1; subst h2; subst h3
      simp [zero_ne_one]

private lemma diagPerm_ptP1 (a b : Kˣ) : diagPerm a b ptP1 = ptP1 := by
  apply Subtype.ext; simp [diagPerm, ptP1]

private lemma diagPerm_ptP2 (a b : Kˣ) : diagPerm a b ptP2 = ptP2 := by
  apply Subtype.ext; simp [diagPerm, ptP2, zero_ne_one]

private lemma diagPerm_ptP3 (a b : Kˣ) : diagPerm a b ptP3 = ptP3 := by
  apply Subtype.ext; simp [diagPerm, ptP3, zero_ne_one]

private lemma diagPerm_ptA1 (a b : Kˣ) : diagPerm a b (ptA 1) = ptA a := by
  apply Subtype.ext; simp [diagPerm, ptA]

private lemma diagPerm_ptC1 (a b : Kˣ) : diagPerm a b (ptC 1) = ptC b := by
  apply Subtype.ext; simp [diagPerm, ptC]

private lemma diagPerm_ptB1 (a b : Kˣ) : diagPerm a b (ptB 1) = ptB (a⁻¹ * b) := by
  apply Subtype.ext; simp [diagPerm, ptB, zero_ne_one]

private lemma diagPerm_scale (a b : Kˣ) (p : PG2KPt K) :
    ∃ s : K, s ≠ 0 ∧ (diagPerm a b p).1 = vsmul s (p.1.1, (a : K) * p.1.2.1, (b : K) * p.1.2.2) := by
  rcases p with ⟨⟨x, y, z⟩, h⟩
  rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · dsimp only at h1; subst h1
    exact ⟨1, one_ne_zero, by simp [diagPerm, vsmul]⟩
  · dsimp only at h1 h2; subst h1; subst h2
    refine ⟨(a : K)⁻¹, inv_ne_zero a.ne_zero, ?_⟩
    simp only [diagPerm, Equiv.coe_fn_mk, zero_ne_one, ↓reduceIte, vsmul, mul_zero, mul_one,
      Units.val_mul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ a.ne_zero, mul_assoc]
  · dsimp only at h1 h2 h3; subst h1; subst h2; subst h3
    refine ⟨(b : K)⁻¹, inv_ne_zero b.ne_zero, ?_⟩
    simp only [diagPerm, Equiv.coe_fn_mk, zero_ne_one, ↓reduceIte, vsmul, mul_zero, mul_one,
      inv_mul_cancel₀ b.ne_zero]

private lemma det3_diagPerm_zero_iff (a b : Kˣ) (p q r : PG2KPt K) :
    det3 (diagPerm a b p).1 (diagPerm a b q).1 (diagPerm a b r).1 = 0 ↔ det3 p.1 q.1 r.1 = 0 := by
  rcases diagPerm_scale a b p with ⟨sp, hsp, hp⟩
  rcases diagPerm_scale a b q with ⟨sq, hsq, hq⟩
  rcases diagPerm_scale a b r with ⟨sr, hsr, hr⟩
  have hdet : det3 (diagPerm a b p).1 (diagPerm a b q).1 (diagPerm a b r).1 =
      (sp * sq * sr * (a : K) * (b : K)) * det3 p.1 q.1 r.1 := by
    rw [hp, hq, hr]; simp only [det3, dot3, cross3, vsmul]; ring
  have hnz : sp * sq * sr * (a : K) * (b : K) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hsp hsq) hsr) a.ne_zero) b.ne_zero
  rw [hdet, mul_eq_zero, or_iff_right hnz]

/-- Pulling back `PG2KCodeSpec K C'` along `diagPerm a b` preserves `PG2KCodeSpec` and shifts
`rawA 1 ↦ rawA a`, `rawB 1 ↦ rawB (a⁻¹ * b)`, `rawC 1 ↦ rawC b`! -/
private lemma pg2K_raw_identity_diag
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C') (o : S) (a b : Kˣ) (s : S) :
    rawA hC o a s = rawB hC o (a⁻¹ * b) (rawC hC o b s) := by
  let D := diagPerm a b
  let pull : (PG2KPt K → S) → (PG2KPt K → S) := fun c p => c (D p)
  have hpull_inj : Function.Injective pull := by
    intro c₁ c₂ hEq; funext p
    simpa only [pull, Equiv.apply_symm_apply] using congrFun hEq (D.symm p)
  let C_ab : Finset (PG2KPt K → S) := C'.image pull
  have hC_ab : PG2KCodeSpec K C_ab := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hpull_inj, hC.card_eq]
    · intro u v w hnc
      have hncD : ¬ PG2KCollinear (D u) (D v) (D w) := by
        intro hc; exact hnc ((det3_diagPerm_zero_iff a b u v w).mp hc)
      have hbijD := hC.noncollinear_bijective (D u) (D v) (D w) hncD
      let eC : {y // y ∈ C_ab} ≃ {y // y ∈ C'} :=
        { toFun := fun ⟨y, hy⟩ => ⟨fun p => y (D.symm p), by
            rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
            have : (fun p => pull z (D.symm p)) = z := by funext p; simp [pull]
            rwa [this]⟩
          invFun := fun ⟨z, hz⟩ => ⟨pull z, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
          left_inv := fun ⟨y, _⟩ => Subtype.ext (by funext p; simp [pull])
          right_inv := fun ⟨z, _⟩ => Subtype.ext (by funext p; simp [pull]) }
      let eDom : {q : PG2KPt K // q ∉ ({u, v, w} : Finset (PG2KPt K))} ≃
          {q : PG2KPt K // q ∉ ({D u, D v, D w} : Finset (PG2KPt K))} :=
        { toFun := fun ⟨q, hq⟩ => ⟨D q, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq ⊢
            exact ⟨fun h => hq.1 (D.injective h), fun h => hq.2.1 (D.injective h),
              fun h => hq.2.2 (D.injective h)⟩⟩
          invFun := fun ⟨q, hq⟩ => ⟨D.symm q, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq ⊢
            exact ⟨fun h => hq.1 (by rw [← h, Equiv.apply_symm_apply]),
              fun h => hq.2.1 (by rw [← h, Equiv.apply_symm_apply]),
              fun h => hq.2.2 (by rw [← h, Equiv.apply_symm_apply])⟩⟩
          left_inv := fun ⟨q, _⟩ => Subtype.ext (D.symm_apply_apply q)
          right_inv := fun ⟨q, _⟩ => Subtype.ext (D.apply_symm_apply q) }
      let eFun := Equiv.arrowCongr eDom (Equiv.refl S)
      have hcomp : (fun x : {y // y ∈ C_ab} => fun p : {q : PG2KPt K // q ∉ ({u, v, w} : Finset (PG2KPt K))} => x.1 p.1) =
          eFun.symm ∘ (fun x : {y // y ∈ C'} => fun p => x.1 p.1) ∘ eC := by
        funext x ⟨p, hp⟩; simp [eFun, eDom, eC, Equiv.arrowCongr]
      rw [hcomp]
      exact eFun.symm.bijective.comp (hbijD.comp eC.bijective)
    · intro u v w huv hw x₁ hx₁ x₂ hx₂ hag
      rcases Finset.mem_image.mp hx₁ with ⟨z₁, hz₁, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨z₂, hz₂, rfl⟩
      have huvD : D u ≠ D v := fun h => huv (D.injective h)
      have hwD : D w ∉ pg2KLine (D u) (D v) := fun hm => hw (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (det3_diagPerm_zero_iff a b u v w).mp (Finset.mem_filter.mp hm).2⟩)
      refine hC.line_recovery (D u) (D v) (D w) huvD hwD z₁ hz₁ z₂ hz₂ (fun p hp => ?_)
      have hp_not : D.symm p ∉ insert w (pg2KLine u v) := by
        intro hm; apply hp
        rcases Finset.mem_insert.mp hm with heq | hline
        · exact Finset.mem_insert.mpr (Or.inl (by rw [← heq, Equiv.apply_symm_apply]))
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          have h0 : det3 u.1 v.1 (D.symm p).1 = 0 := (Finset.mem_filter.mp hline).2
          have := (det3_diagPerm_zero_iff a b u v (D.symm p)).mpr h0
          simpa only [D, Equiv.apply_symm_apply] using this
      simpa only [pull, Equiv.apply_symm_apply] using hag (D.symm p) hp_not
  -- Show `singleCW hC_ab o v x = pull (singleCW hC o (D v) x)` for every `v`:
  have hsingle_pull : ∀ (v : PG2KPt K) (x : S),
      (singleCW hC_ab o v x).1 = pull (singleCW hC o (D v) x).1 := fun v x => by
    symm
    refine singleCW_eq_of_mem hC_ab o v x (Finset.mem_image.mpr ⟨_, (singleCW hC o (D v) x).2, rfl⟩)
      (fun r hr => ?_)
    have hDr : D r ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr ⊢
      exact ⟨fun h => hr.1 (D.injective (h.trans (diagPerm_ptP1 a b).symm)),
        fun h => hr.2.1 (D.injective (h.trans (diagPerm_ptP2 a b).symm)),
        fun h => hr.2.2 (D.injective (h.trans (diagPerm_ptP3 a b).symm))⟩
    dsimp only [pull]
    rw [singleCW_val hC o (D v) x (D r) hDr]
    by_cases hrv : r = v
    · subst hrv; simp
    · have hDrv : D r ≠ D v := fun h => hrv (D.injective h)
      simp [hrv, hDrv]
  -- Deduce `rawA hC_ab o 1 = rawA hC o a`, `rawB hC_ab o 1 = rawB hC o (a⁻¹ * b)`, `rawC hC_ab o 1 = rawC hC o b`!
  have hrawA_eq : ∀ x, rawA hC_ab o 1 x = rawA hC o a x := fun x => by
    obtain ⟨z, rfl⟩ := (singleCW_bij1 hC o (ptA a) (ptA_notMem a) one_ne_zero).2 x
    dsimp only
    have h1 : (singleCW hC_ab o (ptA 1) z).1 ptP1 = (singleCW hC o (ptA a) z).1 ptP1 := by
      rw [hsingle_pull]; dsimp only [pull]; rw [diagPerm_ptA1, diagPerm_ptP1]
    have h2 : (singleCW hC_ab o (ptA 1) z).1 ptP2 = (singleCW hC o (ptA a) z).1 ptP2 := by
      rw [hsingle_pull]; dsimp only [pull]; rw [diagPerm_ptA1, diagPerm_ptP2]
    calc rawA hC_ab o 1 ((singleCW hC o (ptA a) z).1 ptP1)
        = rawA hC_ab o 1 ((singleCW hC_ab o (ptA 1) z).1 ptP1) := by rw [h1]
      _ = (singleCW hC_ab o (ptA 1) z).1 ptP2 := rawA_apply hC_ab o 1 z
      _ = (singleCW hC o (ptA a) z).1 ptP2 := h2
      _ = rawA hC o a ((singleCW hC o (ptA a) z).1 ptP1) := (rawA_apply hC o a z).symm
  have hrawC_eq : ∀ x, rawC hC_ab o 1 x = rawC hC o b x := fun x => by
    obtain ⟨z, rfl⟩ := (singleCW_bij1 hC o (ptC b) (ptC_notMem b) one_ne_zero).2 x
    dsimp only
    have h1 : (singleCW hC_ab o (ptC 1) z).1 ptP1 = (singleCW hC o (ptC b) z).1 ptP1 := by
      rw [hsingle_pull]; dsimp only [pull]; rw [diagPerm_ptC1, diagPerm_ptP1]
    have h3 : (singleCW hC_ab o (ptC 1) z).1 ptP3 = (singleCW hC o (ptC b) z).1 ptP3 := by
      rw [hsingle_pull]; dsimp only [pull]; rw [diagPerm_ptC1, diagPerm_ptP3]
    calc rawC hC_ab o 1 ((singleCW hC o (ptC b) z).1 ptP1)
        = rawC hC_ab o 1 ((singleCW hC_ab o (ptC 1) z).1 ptP1) := by rw [h1]
      _ = (singleCW hC_ab o (ptC 1) z).1 ptP3 := rawC_apply hC_ab o 1 z
      _ = (singleCW hC o (ptC b) z).1 ptP3 := h3
      _ = rawC hC o b ((singleCW hC o (ptC b) z).1 ptP1) := (rawC_apply hC o b z).symm
  have hrawB_eq : ∀ x, rawB hC_ab o 1 x = rawB hC o (a⁻¹ * b) x := fun x => by
    obtain ⟨z, rfl⟩ := (singleCW_bij3 hC o (ptB (a⁻¹ * b)) (ptB_notMem (a⁻¹ * b)) (a⁻¹ * b).ne_zero).2 x
    dsimp only
    have h3 : (singleCW hC_ab o (ptB 1) z).1 ptP3 = (singleCW hC o (ptB (a⁻¹ * b)) z).1 ptP3 := by
      rw [hsingle_pull]; dsimp only [pull]; rw [diagPerm_ptB1, diagPerm_ptP3]
    have h2 : (singleCW hC_ab o (ptB 1) z).1 ptP2 = (singleCW hC o (ptB (a⁻¹ * b)) z).1 ptP2 := by
      rw [hsingle_pull]; dsimp only [pull]; rw [diagPerm_ptB1, diagPerm_ptP2]
    calc rawB hC_ab o 1 ((singleCW hC o (ptB (a⁻¹ * b)) z).1 ptP3)
        = rawB hC_ab o 1 ((singleCW hC_ab o (ptB 1) z).1 ptP3) := by rw [h3]
      _ = (singleCW hC_ab o (ptB 1) z).1 ptP2 := rawB_apply hC_ab o 1 z
      _ = (singleCW hC o (ptB (a⁻¹ * b)) z).1 ptP2 := h2
      _ = rawB hC o (a⁻¹ * b) ((singleCW hC o (ptB (a⁻¹ * b)) z).1 ptP3) := (rawB_apply hC o (a⁻¹ * b) z).symm
  have hid := pg2K_raw_identity_one hC_ab o s
  rwa [hrawA_eq, hrawC_eq, hrawB_eq] at hid

/-- **Universal `PG(2, K)*` Field-Action Theorem:**
Every `PG2KCodeSpec K C'` over a finite nonempty alphabet `S` canonically induces an exponent-2
`AddCommGroup S` and a multiplicative group action `α : Kˣ →* Equiv.Perm S` fixing `0`,
fixed-point-free on `S \ {0}`, and satisfying `α u x = x + α t x` whenever `(u : K) = 1 + (t : K)`. -/
theorem pg2K_code_forces_field_action
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {C' : Finset (PG2KPt K → S)} (hC : PG2KCodeSpec K C') :
    ∃ (inst : AddCommGroup S) (α : Kˣ →* Equiv.Perm S),
      (∀ x : S, inst.add x x = inst.zero) ∧
      (∀ t : Kˣ, α t inst.zero = inst.zero) ∧
      (∀ t : Kˣ, t ≠ 1 → ∀ x : S, α t x = x ↔ x = inst.zero) ∧
      (∀ t u : Kˣ, (u : K) = 1 + (t : K) → ∀ x : S, α u x = inst.add x (α t x)) := by
  let o : S := Classical.arbitrary S
  rcases pg2K_fano_core hC o with
    ⟨inst, eP1, eP2, eP3, _, hchar2, heP1_zero, heP2_zero, _, hgaugeA1, hgaugeC1, hgaugeB1, hfano_cw⟩
  let αFun : Kˣ → Equiv.Perm S := fun t => eP1.symm.trans ((rawA hC o t).trans eP2)
  let γFun : Kˣ → Equiv.Perm S := fun t => eP1.symm.trans ((rawC hC o t).trans eP3)
  -- Lemma 1: `α t = γ t` (from `diagPerm t t`!)
  have hαγ : ∀ t : Kˣ, ∀ x : S, αFun t x = γFun t x := fun t x => by
    dsimp only [αFun, γFun, Equiv.trans_apply]
    have hid := pg2K_raw_identity_diag hC o t t (eP1.symm x)
    rw [inv_mul_cancel] at hid
    rw [hid, hgaugeB1]
  -- Lemma 2: `α 1 = 1` and `α (a * t) = α a * α t` (from `diagPerm (a * t) t` and `diagPerm a 1`!)
  have hα_one : αFun 1 = 1 := by
    ext x; dsimp only [αFun, Equiv.trans_apply, Equiv.Perm.one_apply]
    rw [hgaugeA1, Equiv.apply_symm_apply]
  have hα_mul : ∀ a t : Kˣ, αFun (a * t) = αFun a * αFun t := fun a t => by
    ext x
    change eP2 (rawA hC o (a * t) (eP1.symm x)) =
      eP2 (rawA hC o a (eP1.symm (eP2 (rawA hC o t (eP1.symm x)))))
    have h1 := pg2K_raw_identity_diag hC o (a * t) t (eP1.symm x)
    have hinv : (a * t)⁻¹ * t = a⁻¹ := by
      rw [mul_inv, mul_assoc, inv_mul_cancel, mul_one]
    rw [hinv] at h1
    let y := eP1.symm (γFun t x)
    have h2 := pg2K_raw_identity_diag hC o a 1 y
    rw [mul_one] at h2
    have hC1_y : rawC hC o 1 y = rawC hC o t (eP1.symm x) := by
      apply eP3.injective
      rw [hgaugeC1]
      dsimp only [y, γFun, Equiv.trans_apply]
      rw [Equiv.apply_symm_apply]
    rw [hC1_y] at h2
    have hraw_eq : rawA hC o (a * t) (eP1.symm x) = rawA hC o a y := h1.trans h2.symm
    rw [hraw_eq]
    have hy_eq : y = eP1.symm (αFun t x) := by
      dsimp only [y]; rw [hαγ t x]
    rw [hy_eq]; rfl
  let α : Kˣ →* Equiv.Perm S :=
    { toFun := αFun
      map_one' := hα_one
      map_mul' := hα_mul }
  -- Lemma 3: `α t 0 = 0`!
  have hα0 : ∀ t : Kˣ, α t inst.zero = inst.zero := fun t => by
    change eP2 (rawA hC o t (eP1.symm inst.zero)) = inst.zero
    have h1 : eP1.symm inst.zero = (singleCW hC o (ptA t) o).1 ptP1 := by
      apply eP1.injective
      rw [Equiv.apply_symm_apply, singleCW_zero_eq hC o (ptA t) ptQ4, heP1_zero]
    rw [h1, rawA_apply hC o t o, singleCW_zero_eq hC o (ptA t) ptQ4, heP2_zero]
  -- Lemma 4: Frobenius-complement affine identity `α u x = x + α t x` whenever `(u : K) = 1 + (t : K)`!
  have haffine : ∀ t u : Kˣ, (u : K) = 1 + (t : K) → ∀ x : S,
      α u x = inst.add x (α t x) := fun t u htu x => by
    obtain ⟨zP, hzP⟩ := (singleCW_bij1 hC o (ptP t u) (ptP_notMem t u) one_ne_zero).2 (eP1.symm x)
    dsimp only at hzP
    let cP := singleCW hC o (ptP t u) zP
    have hcP1 : eP1 (cP.1 ptP1) = x := by
      dsimp only [cP]; rw [hzP, Equiv.apply_symm_apply]
    -- Step A: `line(ptP3, ptA t)` hits `ptP t u` ⇒ `eP2 (cP ptP2) = α t x`!
    obtain ⟨zA, hzA⟩ := (singleCW_bij1 hC o (ptA t) (ptA_notMem t) one_ne_zero).2 (cP.1 ptP1)
    dsimp only at hzA
    let cA := singleCW hC o (ptA t) zA
    have hcP2_eq : cP.1 ptP2 = cA.1 ptP2 := by
      have hlineA : ∀ r : PG2KPt K, r ∈ pg2KLine ptP3 (ptA t) ↔ r.1.2.1 = (t : K) * r.1.1 := fun r => by
        rw [pg2KLine, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, det3, dot3, cross3, ptP3, ptA]
        have hrew2 : 0 * ((t : K) * r.1.2.2 + 0 * r.1.2.1) + 0 * (0 * r.1.1 + 1 * r.1.2.2) +
            1 * (1 * r.1.2.1 + (t : K) * r.1.1) = r.1.2.1 + (t : K) * r.1.1 := by ring
        rw [hrew2, char2_add_eq_zero_iff]
      refine hC.line_recovery ptP3 (ptA t) ptP2
        (pg2K_ne_of_val (by simp [ptP3, ptA]))
        (by rw [hlineA]; simp [ptP2]) _ cP.2 _ cA.2 (fun r hr => ?_)
      by_cases hrp1 : r = ptP1
      · subst hrp1; exact hzA.symm
      · have hne : r.1.2.1 ≠ (t : K) * r.1.1 := fun h => hr (Finset.mem_insert_of_mem ((hlineA r).mpr h))
        have hr123 : r ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr ⊢
          exact ⟨hrp1, hr.1, fun h => hne (by simp [h, ptP3])⟩
        have hrA : r ≠ ptA t := fun h => hne (by simp [h, ptA])
        have hrP : r ≠ ptP t u := fun h => hne (by simp [h, ptP])
        rw [singleCW_val hC o (ptP t u) zP r hr123, singleCW_val hC o (ptA t) zA r hr123]
        simp [hrP, hrA]
    have hcP2 : eP2 (cP.1 ptP2) = α t x := by
      rw [hcP2_eq]; dsimp only [cA]; rw [← rawA_apply hC o t zA, hzA]
      change eP2 (rawA hC o t (cP.1 ptP1)) = eP2 (rawA hC o t (eP1.symm x))
      rw [← hcP1, Equiv.symm_apply_apply]
    -- Step B: `line(ptP2, ptC u)` hits `ptP t u` ⇒ `eP3 (cP ptP3) = γ u x = α u x`!
    obtain ⟨zC, hzC⟩ := (singleCW_bij1 hC o (ptC u) (ptC_notMem u) one_ne_zero).2 (cP.1 ptP1)
    dsimp only at hzC
    let cC := singleCW hC o (ptC u) zC
    have hcP3_eq : cP.1 ptP3 = cC.1 ptP3 := by
      have hlineC : ∀ r : PG2KPt K, r ∈ pg2KLine ptP2 (ptC u) ↔ r.1.2.2 = (u : K) * r.1.1 := fun r => by
        rw [pg2KLine, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, det3, dot3, cross3, ptP2, ptC]
        have hrew : 0 * (0 * r.1.2.2 + (u : K) * r.1.2.1) + 1 * ((u : K) * r.1.1 + 1 * r.1.2.2) +
            0 * (1 * r.1.2.1 + 0 * r.1.1) = r.1.2.2 + (u : K) * r.1.1 := by ring
        rw [hrew, char2_add_eq_zero_iff]
      refine hC.line_recovery ptP2 (ptC u) ptP3
        (pg2K_ne_of_val (by simp [ptP2, ptC]))
        (by rw [hlineC]; simp [ptP3]) _ cP.2 _ cC.2 (fun r hr => ?_)
      by_cases hrp1 : r = ptP1
      · subst hrp1; exact hzC.symm
      · have hne : r.1.2.2 ≠ (u : K) * r.1.1 := fun h => hr (Finset.mem_insert_of_mem ((hlineC r).mpr h))
        have hr123 : r ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr ⊢
          exact ⟨hrp1, fun h => hne (by simp [h, ptP2]), hr.1⟩
        have hrC : r ≠ ptC u := fun h => hne (by simp [h, ptC])
        have hrP : r ≠ ptP t u := fun h => hne (by simp [h, ptP])
        rw [singleCW_val hC o (ptP t u) zP r hr123, singleCW_val hC o (ptC u) zC r hr123]
        simp [hrP, hrC]
    have hcP3 : eP3 (cP.1 ptP3) = α u x := by
      rw [hcP3_eq]; dsimp only [cC]; rw [← rawC_apply hC o u zC, hzC]
      change eP3 (rawC hC o u (cP.1 ptP1)) = αFun u x
      rw [hαγ u x]
      change eP3 (rawC hC o u (cP.1 ptP1)) = eP3 (rawC hC o u (eP1.symm x))
      rw [← hcP1, Equiv.symm_apply_apply]
    -- Step C: `line(ptQ1, ptQ2)` hits `ptP t u` (since `1 + t + u = 0`) ⇒ compare `cP` with `fano_cw x (α t x)`!
    rcases hfano_cw x (α t x) with ⟨cF, hcF_mem, hcF1, hcF2, hcF3, hcF_out⟩
    have hcPF3 : cP.1 ptP3 = cF ptP3 := by
      have hlineQ : ∀ r : PG2KPt K, r ∈ pg2KLine ptQ1 ptQ2 ↔ r.1.1 + r.1.2.1 + r.1.2.2 = 0 := fun r => by
        rw [pg2KLine, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, det3, dot3, cross3, ptQ1, ptQ2]
        have hrew : 0 * (0 * r.1.2.2 + 1 * r.1.2.1) + 1 * (1 * r.1.1 + 1 * r.1.2.2) +
            1 * (1 * r.1.2.1 + 0 * r.1.1) = r.1.1 + r.1.2.1 + r.1.2.2 := by ring
        rw [hrew]
      refine hC.line_recovery ptQ1 ptQ2 ptP3 (pg2K_ne_of_val (by simp [ptQ1, ptQ2]))
        (by rw [hlineQ]; simp [ptP3]) _ cP.2 _ hcF_mem (fun r hr => ?_)
      by_cases hrp1 : r = ptP1
      · subst hrp1; exact eP1.injective (hcP1.trans hcF1.symm)
      · by_cases hrp2 : r = ptP2
        · subst hrp2; exact eP2.injective (hcP2.trans hcF2.symm)
        · have hsum_ne : r.1.1 + r.1.2.1 + r.1.2.2 ≠ 0 :=
            fun h => hr (Finset.mem_insert_of_mem ((hlineQ r).mpr h))
          have hr123 : r ∉ ({ptP1, ptP2, ptP3} : Finset (PG2KPt K)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr ⊢
            exact ⟨hrp1, hrp2, hr.1⟩
          have hrq1 : r ≠ ptQ1 := fun h => hsum_ne (by simp [h, ptQ1, char2_add_self])
          have hrq2 : r ≠ ptQ2 := fun h => hsum_ne (by simp [h, ptQ2, char2_add_self])
          have hrP : r ≠ ptP t u := fun h => hsum_ne (by
            simp only [h, ptP, htu]; exact char2_eq_of_sub (c := 1 + (t : K)) (by ring))
          have hr_out : r ∉ ({ptP1, ptP2, ptP3, ptQ1, ptQ2} : Finset (PG2KPt K)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr ⊢
            exact ⟨hrp1, hrp2, hr.1, hrq1, hrq2⟩
          rw [singleCW_val hC o (ptP t u) zP r hr123, hcF_out r hr_out]
          simp [hrP]
    rw [← hcP3, hcPF3, hcF3]
  -- Lemma 5: Fixed-point-free on `S \ {0}` (immediate from `haffine` + `char2`!)
  have hfpf : ∀ t : Kˣ, t ≠ 1 → ∀ x : S, α t x = x ↔ x = inst.zero := fun t ht x => by
    constructor
    · intro hfix
      have h1t : 1 + (t : K) ≠ 0 := by
        intro h0; apply ht; apply Units.ext
        exact ((char2_add_eq_zero_iff 1 (t : K)).mp h0).symm
      let u : Kˣ := Units.mk0 (1 + (t : K)) h1t
      have hu : α u x = inst.zero := by
        rw [haffine t u rfl x, hfix, hchar2 x]
      exact (α u).injective (hu.trans (hα0 u).symm)
    · rintro rfl; exact hα0 t
  exact ⟨inst, α, hchar2, hα0, hfpf, haffine⟩

/-- **Headline Theorem 3 (Pure-Graph Emergent Exponent-2 Group and Fixed-Point-Free `Kˣ`-Action):**
For EVERY characteristic-2 finite field `K` with `4 ≤ |K|` and bare finite nonempty alphabet `S`,
every optimal nonlinear recoverable code `C` on `ag3Graph K` (`|C| = |S|^{|K|^3 - 4}`) canonically
forces an exponent-2 `AddCommGroup S` and a multiplicative group action `α : Kˣ →* Equiv.Perm S`
fixing `0`, fixed-point-free on `S \ {0}` (hence faithful whenever `2 ≤ |S|`), and satisfying
`α u x = x + α t x` whenever `(u : K) = 1 + (t : K)`. -/
theorem ag3Graph_optimal_code_forces_field_action
    (K : Type*) [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (hK4 : 4 ≤ Fintype.card K)
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (C : Finset (AG3Pt K → S))
    (hrec : IsRecoverableCode (ag3Graph K) C)
    (hcard : C.card = (Fintype.card S) ^ ((Fintype.card K) ^ 3 - 4)) :
    ∃ (inst : AddCommGroup S) (α : Kˣ →* Equiv.Perm S),
      (∀ x : S, inst.add x x = inst.zero) ∧
      (∀ t : Kˣ, α t inst.zero = inst.zero) ∧
      (∀ t : Kˣ, t ≠ 1 → ∀ x : S, α t x = x ↔ x = inst.zero) ∧
      (2 ≤ Fintype.card S → Function.Injective α) ∧
      (∀ t u : Kˣ, (u : K) = 1 + (t : K) → ∀ x : S, α u x = inst.add x (α t x)) := by
  by_cases hS2 : 2 ≤ Fintype.card S
  · rcases ag3K_optimal_code_extracts_pg2K_all hK4 hS2 C hrec hcard with ⟨C', hC'⟩
    rcases pg2K_code_forces_field_action hC' with ⟨inst, α, hch2, hα0, hfpf, haff⟩
    have hfaith : 2 ≤ Fintype.card S → Function.Injective α := fun h2 t₁ t₂ heq => by
      by_contra hne
      have hex : ∃ x : S, x ≠ inst.zero := by
        by_contra hall; push Not at hall
        have hle : Fintype.card S ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => (hall a).trans (hall b).symm)
        omega
      rcases hex with ⟨x, hx0⟩
      have ht_ne : t₂⁻¹ * t₁ ≠ 1 := fun h => hne (by
        have := congrArg (t₂ * ·) h; rwa [← mul_assoc, mul_inv_cancel, one_mul, mul_one] at this)
      have hfix : α (t₂⁻¹ * t₁) x = x := by
        rw [map_mul, map_inv, Equiv.Perm.mul_apply, heq, ← Equiv.Perm.mul_apply, inv_mul_cancel]
        rfl
      exact hx0 ((hfpf (t₂⁻¹ * t₁) ht_ne x).mp hfix)
    exact ⟨inst, α, hch2, hα0, hfpf, hfaith, haff⟩
  · -- Singleton alphabet `|S| = 1`: trivial subsingleton group and trivial action!
    have hS1 : Fintype.card S ≤ 1 := by omega
    haveI : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hS1
    let o : S := Classical.arbitrary S
    let inst : AddCommGroup S :=
      { add := fun _ _ => o
        add_assoc := fun _ _ _ => Subsingleton.elim _ _
        zero := o
        zero_add := fun _ => Subsingleton.elim _ _
        add_zero := fun _ => Subsingleton.elim _ _
        nsmul := fun _ _ => o
        nsmul_zero := fun _ => Subsingleton.elim _ _
        nsmul_succ := fun _ _ => Subsingleton.elim _ _
        neg := fun _ => o
        zsmul := fun _ _ => o
        zsmul_zero' := fun _ => Subsingleton.elim _ _
        zsmul_succ' := fun _ _ => Subsingleton.elim _ _
        zsmul_neg' := fun _ _ => Subsingleton.elim _ _
        neg_add_cancel := fun _ => Subsingleton.elim _ _
        add_comm := fun _ _ => Subsingleton.elim _ _ }
    refine ⟨inst, 1, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
      fun _ _ x => ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
      fun h2 => absurd h2 hS2, fun _ _ _ _ => Subsingleton.elim _ _⟩

/-- Every finite abelian group of exponent `2` has cardinality a power of `2`. -/
private lemma card_eq_two_pow_of_char2
    {S : Type*} [Fintype S] (inst : AddCommGroup S) (hch2 : ∀ x : S, inst.add x x = inst.zero) :
    ∃ m : ℕ, Fintype.card S = 2 ^ m := by
  letI : AddCommGroup S := inst
  have hprime_dvd : ∀ p : ℕ, Nat.Prime p → p ∣ Fintype.card S → p = 2 := by
    intro p hp hdvd
    haveI : Fact (Nat.Prime p) := ⟨hp⟩
    rcases exists_prime_addOrderOf_dvd_card p hdvd with ⟨x, hx⟩
    have h2x : 2 • x = 0 := by rw [two_nsmul]; exact hch2 x
    have hpdvd2 : p ∣ 2 := by rw [← hx]; exact addOrderOf_dvd_of_nsmul_eq_zero h2x
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpdvd2
  -- Write `Fintype.card S` as `2 ^ m * k` with `¬ 2 ∣ k`, then `k = 1`!
  have hpos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨0⟩
  let m := (Fintype.card S).factorization 2
  have hpow_dvd : 2 ^ m ∣ Fintype.card S := Nat.ordProj_dvd (Fintype.card S) 2
  rcases hpow_dvd with ⟨k, hk⟩
  have hk_pos : 0 < k := by
    by_contra h0; push Not at h0
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk; omega
  have hk1 : k = 1 := by
    by_contra hne1
    let p := k.minFac
    have hp : Nat.Prime p := Nat.minFac_prime hne1
    have hpk : p ∣ k := Nat.minFac_dvd k
    have hpS : p ∣ Fintype.card S := by rw [hk]; exact dvd_mul_of_dvd_right hpk _
    have hp2 : p = 2 := hprime_dvd p hp hpS
    have h2k : 2 ∣ k := hp2 ▸ hpk
    have h2m1 : 2 ^ (m + 1) ∣ Fintype.card S := by
      rcases h2k with ⟨j, rfl⟩
      refine ⟨j, ?_⟩; rw [hk, pow_succ]; ring
    have hle : m + 1 ≤ m := by
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos.ne').mp h2m1
    omega
  exact ⟨m, by rw [hk, hk1, mul_one]⟩

/-- Number-theoretic divisibility: for `r ≥ 1`, `(2^r - 1) ∣ (2^m - 1) → r ∣ m`. -/
private lemma dvd_of_pow_two_sub_one_dvd {r m : ℕ} (hr : 1 ≤ r) (hd : (2 ^ r - 1) ∣ (2 ^ m - 1)) :
    r ∣ m := by
  let q := m / r
  let rem := m % r
  have hm_eq : m = r * q + rem := (Nat.div_add_mod m r).symm
  have hrem_lt : rem < r := Nat.mod_lt m (by omega)
  have h2r_ge : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  have h2m_ge : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
  have h2rem_ge : 1 ≤ 2 ^ rem := Nat.one_le_pow rem 2 (by omega)
  have hmod_r : 2 ^ r ≡ 1 [MOD (2 ^ r - 1)] := by
    rw [Nat.ModEq]
    have hsplit : 2 ^ r = (2 ^ r - 1) + 1 := (Nat.sub_add_cancel h2r_ge).symm
    conv_lhs => arg 1; rw [hsplit]
    rw [Nat.add_mod_left]
  have hmod_m : 2 ^ m ≡ 2 ^ rem [MOD (2 ^ r - 1)] := by
    rw [hm_eq, pow_add, pow_mul]
    have h1 : (2 ^ r) ^ q ≡ 1 ^ q [MOD (2 ^ r - 1)] := hmod_r.pow q
    rw [one_pow] at h1
    simpa only [one_mul] using h1.mul_right (2 ^ rem)
  have hmod_m1 : 2 ^ m ≡ 1 [MOD (2 ^ r - 1)] := by
    rcases hd with ⟨t, ht⟩
    have h2 : 2 ^ m = (2 ^ r - 1) * t + 1 := by omega
    rw [Nat.ModEq, h2, Nat.mul_add_mod_self_left]
  have hmod_rem : 2 ^ rem ≡ 1 [MOD (2 ^ r - 1)] := hmod_m.symm.trans hmod_m1
  have hlt : 2 ^ rem < 2 ^ r := Nat.pow_lt_pow_right (by omega) hrem_lt
  have hrem_eq : 2 ^ rem - 1 = 0 := by
    have hmod_sub : (2 ^ r - 1) ∣ (2 ^ rem - 1) := by
      have := (Nat.modEq_iff_dvd' h2rem_ge).mp hmod_rem.symm
      exact this
    rcases hmod_sub with ⟨k, hk⟩
    have hlt' : 2 ^ rem - 1 < 2 ^ r - 1 := by omega
    have hk0 : k = 0 := by
      by_contra hk_ne
      have : 2 ^ r - 1 ≤ (2 ^ r - 1) * k := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk_ne)
      omega
    rw [hk, hk0, mul_zero]
  have hrem0 : rem = 0 := by
    by_contra hne
    have hge2 : 2 ≤ 2 ^ rem := by
      have : 1 ≤ rem := by omega
      exact le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) this)
    omega
  exact Nat.dvd_of_mod_eq_zero hrem0

/-- Orbit-stabilizer divisibility for a free action of a finite group `G` on a finite set `X`:
`Fintype.card G ∣ Fintype.card X`. -/
private lemma card_group_dvd_of_free_action
    {G X : Type*} [Group G] [Fintype G] [Fintype X] [DecidableEq X]
    (α : G →* Equiv.Perm X)
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : X, α g x ≠ x) :
    Fintype.card G ∣ Fintype.card X := by
  classical
  letI : MulAction G X :=
    { smul := fun g x => α g x
      one_smul := fun x => by change α 1 x = x; simp
      mul_smul := fun g₁ g₂ x => by change α (g₁ * g₂) x = α g₁ (α g₂ x); simp }
  let orb (x : X) : Finset X := Finset.univ.image (fun g : G => α g x)
  have horb_card : ∀ x : X, (orb x).card = Fintype.card G := fun x => by
    dsimp only [orb]
    rw [Finset.card_image_of_injective]
    · exact Finset.card_univ
    · intro g₁ g₂ heq
      dsimp only at heq
      by_contra hne
      have hne1 : g₂⁻¹ * g₁ ≠ 1 := fun h => hne (by
        have := congrArg (g₂ * ·) h; rwa [← mul_assoc, mul_inv_cancel, one_mul, mul_one] at this)
      apply hfree (g₂⁻¹ * g₁) hne1 x
      rw [map_mul, map_inv, Equiv.Perm.mul_apply, heq, ← Equiv.Perm.mul_apply, inv_mul_cancel]
      rfl
  -- Partition `X` into disjoint orbits via `Finset.univ.image orb`:
  let orbs : Finset (Finset X) := Finset.univ.image orb
  have hdisj : Set.PairwiseDisjoint (orbs : Set (Finset X)) id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rcases Finset.mem_image.mp hO₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨x₂, _, rfl⟩
    refine Finset.disjoint_left.mpr (fun y hy₁ hy₂ => hne ?_)
    rcases Finset.mem_image.mp hy₁ with ⟨g₁, _, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨g₂, _, hg2⟩
    ext z; simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨g * g₁⁻¹ * g₂, ?_⟩
      calc α (g * g₁⁻¹ * g₂) x₂ = α (g * g₁⁻¹) (α g₂ x₂) := by rw [map_mul, Equiv.Perm.mul_apply]
        _ = α (g * g₁⁻¹) (α g₁ x₁) := by rw [hg2]
        _ = α g x₁ := by rw [← Equiv.Perm.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
    · rintro ⟨g, rfl⟩
      refine ⟨g * g₂⁻¹ * g₁, ?_⟩
      calc α (g * g₂⁻¹ * g₁) x₁ = α (g * g₂⁻¹) (α g₁ x₁) := by rw [map_mul, Equiv.Perm.mul_apply]
        _ = α (g * g₂⁻¹) (α g₂ x₂) := by rw [← hg2]
        _ = α g x₂ := by rw [← Equiv.Perm.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
  have hcover : orbs.biUnion id = Finset.univ := by
    ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    refine ⟨orb x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩,
      Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩⟩
  have hcardX : Fintype.card X = orbs.card * Fintype.card G := by
    rw [← Finset.card_univ, ← hcover, Finset.card_biUnion hdisj]
    have hsum : ∑ O ∈ orbs, O.card = ∑ _O ∈ orbs, Fintype.card G := by
      refine Finset.sum_congr rfl fun O hO => ?_
      rcases Finset.mem_image.mp hO with ⟨x, _, rfl⟩
      exact horb_card x
    simp only [id_eq]
    rw [hsum, Finset.sum_const, smul_eq_mul]
  exact ⟨orbs.card, by rw [hcardX, mul_comm]⟩

/-- **Headline Theorem 4 (Exact Infinite-Family Power Quantization):**
For EVERY characteristic-2 finite field `K` with `4 ≤ |K|` and EVERY finite nonempty alphabet `S`,
an optimal (possibly nonlinear) recoverable code of size `|S|^{|K|^3 - 4}` on `ag3Graph K` exists
**if and only if** `∃ d : ℕ, Fintype.card S = (Fintype.card K) ^ d`. -/
theorem ag3Graph_optimal_code_exists_iff_pow
    (K : Type*) [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (hK4 : 4 ≤ Fintype.card K)
    (S : Type*) [Fintype S] [DecidableEq S] [Nonempty S] :
    (∃ C : Finset (AG3Pt K → S),
      IsRecoverableCode (ag3Graph K) C ∧
      C.card = (Fintype.card S) ^ ((Fintype.card K) ^ 3 - 4)) ↔
    ∃ d : ℕ, Fintype.card S = (Fintype.card K) ^ d := by
  constructor
  · rintro ⟨C, hrec, hcard⟩
    rcases ag3Graph_optimal_code_forces_field_action K hK4 C hrec hcard with
      ⟨inst, α, hch2, hα0, hfpf, _, _⟩
    rcases card_eq_two_pow_of_char2 inst hch2 with ⟨m, hm⟩
    rcases FiniteField.card K 2 with ⟨r, _, hKcard⟩
    have hr1 : 1 ≤ (r : ℕ) := r.pos
    -- Restrict `α` to a free action of `Kˣ` on `{x : S // x ≠ inst.zero}`:
    let S0 := {x : S // x ≠ inst.zero}
    let β : Kˣ →* Equiv.Perm S0 :=
      { toFun := fun t =>
          { toFun := fun ⟨x, hx⟩ => ⟨α t x, fun h0 => hx ((α t).injective (h0.trans (hα0 t).symm))⟩
            invFun := fun ⟨x, hx⟩ => ⟨(α t).symm x, fun h0 => hx (by
              have := congrArg (α t) h0; rwa [Equiv.apply_symm_apply, hα0 t] at this)⟩
            left_inv := fun ⟨x, _⟩ => Subtype.ext ((α t).symm_apply_apply x)
            right_inv := fun ⟨x, _⟩ => Subtype.ext ((α t).apply_symm_apply x) }
        map_one' := by ext ⟨x, _⟩; simp
        map_mul' := fun t₁ t₂ => by ext ⟨x, _⟩; simp }
    have hfree : ∀ t : Kˣ, t ≠ 1 → ∀ y : S0, β t y ≠ y := fun t ht ⟨x, hx⟩ heq =>
      hx ((hfpf t ht x).mp (congrArg Subtype.val heq))
    have hdvd_raw : Fintype.card Kˣ ∣ Fintype.card S0 := card_group_dvd_of_free_action β hfree
    have hK_units : Fintype.card Kˣ = 2 ^ (r : ℕ) - 1 := by
      rw [Fintype.card_units, hKcard]
    have hS0_card : Fintype.card S0 = 2 ^ m - 1 := by
      have h1 : Fintype.card {x : S // ¬ x = inst.zero} = Fintype.card S - Fintype.card {x : S // x = inst.zero} :=
        Fintype.card_subtype_compl (fun x : S => x = inst.zero)
      have h2 : Fintype.card {x : S // x = inst.zero} = 1 := Fintype.card_unique
      change Fintype.card {x : S // ¬ x = inst.zero} = 2 ^ m - 1
      omega
    rw [hK_units, hS0_card] at hdvd_raw
    rcases dvd_of_pow_two_sub_one_dvd hr1 hdvd_raw with ⟨d, hd⟩
    refine ⟨d, ?_⟩
    rw [hm, hd, pow_mul, hKcard]
  · rintro ⟨d, hd⟩
    rcases (ag3Graph_card_le_and_attainment.{_, 0} K).2 d with ⟨C0, hrec0, hcard0⟩
    have hcard_eq : Fintype.card (Fin d → K) = Fintype.card S := by
      rw [Fintype.card_fun, Fintype.card_fin, hd]
    let e : (Fin d → K) ≃ S := Fintype.equivOfCardEq hcard_eq
    let push : (AG3Pt K → (Fin d → K)) → (AG3Pt K → S) := fun c v => e (c v)
    have hpush_inj : Function.Injective push := fun c₁ c₂ hEq => by
      funext v; exact e.injective (congrFun hEq v)
    refine ⟨C0.image push, ?_, ?_⟩
    · intro v c₁ hc₁ c₂ hc₂ hnb
      rcases Finset.mem_image.mp hc₁ with ⟨d₁, hd₁, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨d₂, hd₂, rfl⟩
      exact congrArg e (hrec0 v d₁ hd₁ d₂ hd₂ (fun u hadj => e.injective (hnb u hadj)))
    · rw [Finset.card_image_of_injective _ hpush_inj, hcard0, hcard_eq]

/-- **Headline Theorem 5 (Arbitrary-Period Same-Prime-Power Oscillation):**
For **EVERY** integer `r ≥ 2`, there exists an unlabeled simple undirected `(8^r - 4^r - 1)`-regular
graph `G` on `8^r` vertices (witnessed explicitly by `ag3Graph (GaloisField 2 r)`, with universal
ceiling `|C| ≤ |S|^{8^r - 4}` from `ag3Graph_card_le_and_attainment`) such that for **EVERY** `k : ℕ`,
a nonlinear recoverable code of size `(2^k)^(8^r - 4)` over `Fin (2^k)` exists **if and only if**
`r ∣ k`. -/
theorem universal_binary_graph_arbitrary_period_oscillation (r : ℕ) (hr : 2 ≤ r) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = 8 ^ r ∧
      (∀ v : V, G.degree v = 8 ^ r - 4 ^ r - 1) ∧
      (∀ k : ℕ,
        (∃ C : Finset (V → Fin (2 ^ k)),
          IsRecoverableCode G C ∧ C.card = (2 ^ k) ^ (8 ^ r - 4)) ↔ r ∣ k) := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 r
  have hnc : Nat.card K = 2 ^ r := GaloisField.card 2 r (by omega)
  have hfin : Finite K := Nat.finite_of_card_ne_zero (by rw [hnc]; positivity)
  letI : Fintype K := Fintype.ofFinite K
  have hKcard : Fintype.card K = 2 ^ r := by rw [Fintype.card_eq_nat_card, hnc]
  have hK4 : 4 ≤ Fintype.card K := by
    rw [hKcard]
    exact le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hr)
  have hq3 : (Fintype.card K) ^ 3 = 8 ^ r := by
    rw [hKcard, ← pow_mul, mul_comm r 3, pow_mul]; norm_num
  have hq2 : (Fintype.card K) ^ 2 = 4 ^ r := by
    rw [hKcard, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
  obtain ⟨hVcard, hdeg⟩ := ag3Graph_card_and_regular K
  refine ⟨AG3Pt K, inferInstance, inferInstance, ag3Graph K, inferInstance,
    by rw [hVcard, hq3], fun v => by rw [hdeg v, hq3, hq2], fun k => ?_⟩
  have hne : Nonempty (Fin (2 ^ k)) := ⟨⟨0, pow_pos (by omega) k⟩⟩
  have hiff := ag3Graph_optimal_code_exists_iff_pow K hK4 (Fin (2 ^ k))
  rw [hq3] at hiff
  simp only [Fintype.card_fin, hKcard] at hiff
  rw [hiff]
  constructor
  · rintro ⟨d, hd⟩
    rw [← pow_mul] at hd
    exact ⟨d, Nat.pow_right_injective (by omega : 1 < 2) hd⟩
  · rintro ⟨d, rfl⟩
    exact ⟨d, by rw [← pow_mul]⟩

end UniversalFieldRigidity

/-!
## Section 5: Sharp `q = 3` 24-Cell Obstruction Boundary (`pg33_noniso_24cell_obstruction`)

For odd characteristic `q = 3`, the natural non-orthogonality analogue is the 24-vertex,
14-regular graph `pg33NonIsoGraph = Orth^c(PG(3, ZMod 3)_noniso)` on the 24 projective
non-isotropic points of `PG(3, 𝔽₃)`. Every recoverable code satisfies `C.card ≤ |S|^20`.
However, lifting coordinates via `ZMod 3 → {-1, 0, 1} ⊂ ℤ` (which preserves orthogonality
**exactly** because `PG(3, 𝔽₃)_noniso` has no weight-3 points, corresponding projectively
to the 24-cell / `F₄` root system in `ℤ⁴` with diagonal norms in `{1, 2, 4}`) yields an
explicit linear recoverable code of exact size `m^20` over `ZMod m` for **EVERY** odd
positive integer `m` (`1, 3, 5, 7, 9, 11, ...`). Thus `q = 3` fails finite-field rigidity
and the characteristic-2 threshold `4 ≤ |K|` is sharp.
-/

section PG33Obstruction

/-- Raw standard dot product on `(ZMod 3)⁴`. -/
def pg33DotRaw (u v : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) : ZMod 3 :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

/-- Canonical projective non-isotropic point representatives of `PG(3, ZMod 3)`:
first nonzero coordinate equal to `1`, and non-isotropic (`v · v ≠ 0`). -/
def IsPG33NonIsoRep (v : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) : Prop :=
  (v.1 = 1 ∨ (v.1 = 0 ∧ v.2.1 = 1) ∨ (v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2.1 = 1) ∨
    (v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2.1 = 0 ∧ v.2.2.2 = 1)) ∧
  pg33DotRaw v v ≠ 0

instance instDecidablePredIsPG33NonIsoRep : DecidablePred IsPG33NonIsoRep := fun v => by
  unfold IsPG33NonIsoRep; infer_instance

/-- The 24 canonical non-isotropic projective points of `PG(3, ZMod 3)`. -/
abbrev PG33NonIsoPt := {v : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 // IsPG33NonIsoRep v}

/-- The simple undirected non-orthogonality graph `Orth^c(PG(3, ZMod 3)_noniso)`. -/
def pg33NonIsoGraph : SimpleGraph PG33NonIsoPt where
  Adj u v := u ≠ v ∧ pg33DotRaw u.1 v.1 ≠ 0
  symm := ⟨fun u v h => ⟨h.1.symm, by
    have hcomm : pg33DotRaw v.1 u.1 = pg33DotRaw u.1 v.1 := by unfold pg33DotRaw; ring
    rw [hcomm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelPG33NonIsoGraph : DecidableRel pg33NonIsoGraph.Adj := fun u v => by
  unfold pg33NonIsoGraph; dsimp only; infer_instance

/-- Explicit enumeration of the 24 non-isotropic projective points of `PG(3, ZMod 3)`
(4 weight-1, 12 weight-2, 8 weight-4). -/
private def pg33List : List (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :=
  [ (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
    (1, 1, 0, 0), (1, 2, 0, 0), (1, 0, 1, 0), (1, 0, 2, 0),
    (1, 0, 0, 1), (1, 0, 0, 2), (0, 1, 1, 0), (0, 1, 2, 0),
    (0, 1, 0, 1), (0, 1, 0, 2), (0, 0, 1, 1), (0, 0, 1, 2),
    (1, 1, 1, 1), (1, 1, 1, 2), (1, 1, 2, 1), (1, 1, 2, 2),
    (1, 2, 1, 1), (1, 2, 1, 2), (1, 2, 2, 1), (1, 2, 2, 2) ]

private lemma pg33List_nodup : pg33List.Nodup := by decide
private lemma pg33List_length : pg33List.length = 24 := by decide
private lemma mem_pg33List_iff :
    ∀ v : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3, v ∈ pg33List ↔ IsPG33NonIsoRep v := by decide
private lemma pg33List_deg :
    ∀ v ∈ pg33List, (pg33List.filter (fun u => decide (u ≠ v ∧ pg33DotRaw u v ≠ 0))).length = 14 := by
  decide

private lemma card_PG33NonIsoPt : Fintype.card PG33NonIsoPt = 24 := by
  rw [Fintype.card_subtype]
  have hfilt : Finset.univ.filter IsPG33NonIsoRep = pg33List.toFinset := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    exact (mem_pg33List_iff v).symm
  rw [hfilt, List.toFinset_card_of_nodup pg33List_nodup, pg33List_length]

private lemma pg33NonIsoGraph_regular (v : PG33NonIsoPt) : pg33NonIsoGraph.degree v = 14 := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
  have h1 : (Finset.univ.filter (fun u : PG33NonIsoPt => pg33NonIsoGraph.Adj v u)).card =
      (Finset.univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 =>
        IsPG33NonIsoRep u ∧ u ≠ v.1 ∧ pg33DotRaw u v.1 ≠ 0)).card := by
    refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hcomm : pg33DotRaw u.1 v.1 = pg33DotRaw v.1 u.1 := by unfold pg33DotRaw; ring
      exact ⟨u.2, fun heq => hu.1 (Subtype.ext heq.symm), by rw [hcomm]; exact hu.2⟩
    · intro u₁ _ u₂ _ h; exact Subtype.ext h
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨⟨u, hu.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hcomm : pg33DotRaw v.1 u = pg33DotRaw u v.1 := by unfold pg33DotRaw; ring
      exact ⟨fun heq => hu.2.1 (congrArg Subtype.val heq).symm, by rw [hcomm]; exact hu.2.2⟩
  have h2 : Finset.univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 =>
        IsPG33NonIsoRep u ∧ u ≠ v.1 ∧ pg33DotRaw u v.1 ≠ 0) =
      (pg33List.filter (fun u => decide (u ≠ v.1 ∧ pg33DotRaw u v.1 ≠ 0))).toFinset := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq, mem_pg33List_iff]
  have h0 : (pg33NonIsoGraph.neighborSet v).toFinset =
      Finset.univ.filter (fun u : PG33NonIsoPt => pg33NonIsoGraph.Adj v u) := by
    ext u; simp [SimpleGraph.mem_neighborSet]
  rw [h0, h1, h2, List.toFinset_card_of_nodup (pg33List_nodup.filter _)]
  exact pg33List_deg v.1 ((mem_pg33List_iff v.1).mpr v.2)

/-- Balanced signed lift `ZMod 3 → {-1, 0, 1} ⊂ ℤ`. -/
def z3ToInt (x : ZMod 3) : ℤ :=
  if x = 0 then 0 else if x = 1 then 1 else -1

private lemma z3ToInt_cast (x : ZMod 3) : (z3ToInt x : ZMod 3) = x := by
  revert x; decide

private lemma z3ToInt_sq (x : ZMod 3) : z3ToInt x * z3ToInt x = if x = 0 then 0 else 1 := by
  revert x; decide

private lemma z3ToInt_mul_bounds_left (x y : ZMod 3) :
    -(if x = 0 then (0 : ℤ) else 1) ≤ z3ToInt x * z3ToInt y ∧
    z3ToInt x * z3ToInt y ≤ (if x = 0 then (0 : ℤ) else 1) := by
  revert x y; decide

private lemma z3ToInt_mul_bounds_right (x y : ZMod 3) :
    -(if y = 0 then (0 : ℤ) else 1) ≤ z3ToInt x * z3ToInt y ∧
    z3ToInt x * z3ToInt y ≤ (if y = 0 then (0 : ℤ) else 1) := by
  revert x y; decide

private lemma z3ToInt_mul_odd (x y : ZMod 3) (hx : x ≠ 0) (hy : y ≠ 0) :
    z3ToInt x * z3ToInt y = 1 ∨ z3ToInt x * z3ToInt y = -1 := by
  revert x y hx hy; decide

/-- Projective 24-cell integer lift `PG33NonIsoPt → (Fin 4 → ℤ)` mapping each
non-isotropic point of `PG(3, ZMod 3)` to its `{-1, 0, 1}⁴` coordinate vector. -/
def lift24 (v : PG33NonIsoPt) : Fin 4 → ℤ :=
  ![z3ToInt v.1.1, z3ToInt v.1.2.1, z3ToInt v.1.2.2.1, z3ToInt v.1.2.2.2]

/-- Integer dot product on `Fin 4 → ℤ`. -/
def dotZ4 (a b : Fin 4 → ℤ) : ℤ := ∑ k : Fin 4, a k * b k

private lemma dotZ4_cast_zmod3 (u v : PG33NonIsoPt) :
    (dotZ4 (lift24 u) (lift24 v) : ZMod 3) = pg33DotRaw u.1 v.1 := by
  unfold dotZ4 lift24 pg33DotRaw
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_add, Int.cast_mul, z3ToInt_cast]

private lemma lift24_diag_eq (v : PG33NonIsoPt) :
    dotZ4 (lift24 v) (lift24 v) =
      (if v.1.1 = 0 then (0 : ℤ) else 1) + (if v.1.2.1 = 0 then 0 else 1) +
      (if v.1.2.2.1 = 0 then 0 else 1) + (if v.1.2.2.2 = 0 then 0 else 1) := by
  unfold dotZ4 lift24
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, z3ToInt_sq]

private lemma lift24_diag (v : PG33NonIsoPt) :
    dotZ4 (lift24 v) (lift24 v) = 1 ∨ dotZ4 (lift24 v) (lift24 v) = 2 ∨
    dotZ4 (lift24 v) (lift24 v) = 4 := by
  have hcast : (dotZ4 (lift24 v) (lift24 v) : ZMod 3) ≠ 0 := by
    rw [dotZ4_cast_zmod3]; exact v.2.2
  have hsum := lift24_diag_eq v
  have hlo : 0 ≤ dotZ4 (lift24 v) (lift24 v) := by
    rw [hsum]; split_ifs <;> omega
  have hhi : dotZ4 (lift24 v) (lift24 v) ≤ 4 := by
    rw [hsum]; split_ifs <;> omega
  have hne0 : dotZ4 (lift24 v) (lift24 v) ≠ 0 := by
    intro h0; rw [h0] at hcast; exact hcast (by norm_num)
  have hne3 : dotZ4 (lift24 v) (lift24 v) ≠ 3 := by
    intro h3; rw [h3] at hcast; exact hcast (by decide)
  omega

private lemma lift24_diag_eq_four_coords (v : PG33NonIsoPt) (h4 : dotZ4 (lift24 v) (lift24 v) = 4) :
    v.1.1 ≠ 0 ∧ v.1.2.1 ≠ 0 ∧ v.1.2.2.1 ≠ 0 ∧ v.1.2.2.2 ≠ 0 := by
  have hsum := lift24_diag_eq v
  rw [h4] at hsum
  have hb (x : ZMod 3) : (if x = 0 then (0 : ℤ) else 1) ≤ 1 := by split_ifs <;> omega
  have b0 := hb v.1.1; have b1 := hb v.1.2.1; have b2 := hb v.1.2.2.1; have b3 := hb v.1.2.2.2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [h] at hsum <;> omega

/-- **Exact 24-Cell Orthogonality Isomorphism:** Two points of `PG(3, ZMod 3)_noniso` are
orthogonal in `𝔽₃⁴` if and only if their `lift24` vectors are orthogonal in `ℤ⁴`. -/
private lemma lift24_orth_iff (u v : PG33NonIsoPt) :
    dotZ4 (lift24 u) (lift24 v) = 0 ↔ pg33DotRaw u.1 v.1 = 0 := by
  constructor
  · intro h0
    rw [← dotZ4_cast_zmod3 u v, h0, Int.cast_zero]
  · intro h0
    have hmod : (dotZ4 (lift24 u) (lift24 v) : ZMod 3) = 0 := by
      rw [dotZ4_cast_zmod3 u v, h0]
    have hdvd : (3 : ℤ) ∣ dotZ4 (lift24 u) (lift24 v) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hmod
    have hexp : dotZ4 (lift24 u) (lift24 v) =
        z3ToInt u.1.1 * z3ToInt v.1.1 + z3ToInt u.1.2.1 * z3ToInt v.1.2.1 +
        z3ToInt u.1.2.2.1 * z3ToInt v.1.2.2.1 + z3ToInt u.1.2.2.2 * z3ToInt v.1.2.2.2 := by
      unfold dotZ4 lift24; rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hl0 := z3ToInt_mul_bounds_left u.1.1 v.1.1
    have hl1 := z3ToInt_mul_bounds_left u.1.2.1 v.1.2.1
    have hl2 := z3ToInt_mul_bounds_left u.1.2.2.1 v.1.2.2.1
    have hl3 := z3ToInt_mul_bounds_left u.1.2.2.2 v.1.2.2.2
    have hr0 := z3ToInt_mul_bounds_right u.1.1 v.1.1
    have hr1 := z3ToInt_mul_bounds_right u.1.2.1 v.1.2.1
    have hr2 := z3ToInt_mul_bounds_right u.1.2.2.1 v.1.2.2.1
    have hr3 := z3ToInt_mul_bounds_right u.1.2.2.2 v.1.2.2.2
    have hsu := lift24_diag_eq u
    have hsv := lift24_diag_eq v
    have hdu := lift24_diag u
    have hdv := lift24_diag v
    have hbound_u : -(dotZ4 (lift24 u) (lift24 u)) ≤ dotZ4 (lift24 u) (lift24 v) ∧
        dotZ4 (lift24 u) (lift24 v) ≤ dotZ4 (lift24 u) (lift24 u) := by omega
    have hbound_v : -(dotZ4 (lift24 v) (lift24 v)) ≤ dotZ4 (lift24 u) (lift24 v) ∧
        dotZ4 (lift24 u) (lift24 v) ≤ dotZ4 (lift24 v) (lift24 v) := by omega
    rcases hdvd with ⟨k, hk⟩
    have hcases : dotZ4 (lift24 u) (lift24 v) = 0 ∨
        (dotZ4 (lift24 u) (lift24 v) = 3 ∨ dotZ4 (lift24 u) (lift24 v) = -3) := by
      rcases hdu with h1 | h2 | h4 <;> omega
    rcases hcases with h | hpm3
    · exact h
    · exfalso
      have hu4 : dotZ4 (lift24 u) (lift24 u) = 4 := by
        rcases hdu with h1 | h2 | h4 <;> rcases hpm3 with h3 | hm3 <;> omega
      have hv4 : dotZ4 (lift24 v) (lift24 v) = 4 := by
        rcases hdv with h1 | h2 | h4 <;> rcases hpm3 with h3 | hm3 <;> omega
      have hnz_u := lift24_diag_eq_four_coords u hu4
      have hnz_v := lift24_diag_eq_four_coords v hv4
      rcases z3ToInt_mul_odd _ _ hnz_u.1 hnz_v.1 with p0 | p0 <;>
      rcases z3ToInt_mul_odd _ _ hnz_u.2.1 hnz_v.2.1 with p1 | p1 <;>
      rcases z3ToInt_mul_odd _ _ hnz_u.2.2.1 hnz_v.2.2.1 with p2 | p2 <;>
      rcases z3ToInt_mul_odd _ _ hnz_u.2.2.2 hnz_v.2.2.2 with p3 | p3 <;>
      rcases hpm3 with h3 | hm3 <;> omega

/-- The four standard orthogonal basis vertices in `PG(3, ZMod 3)_noniso`. -/
private def pg33Basis : Fin 4 → PG33NonIsoPt
  | 0 => ⟨(1, 0, 0, 0), by decide⟩
  | 1 => ⟨(0, 1, 0, 0), by decide⟩
  | 2 => ⟨(0, 0, 1, 0), by decide⟩
  | 3 => ⟨(0, 0, 0, 1), by decide⟩

private lemma pg33Basis_inj : Function.Injective pg33Basis := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [pg33Basis]

private lemma pg33Basis_indep (i j : Fin 4) : ¬ pg33NonIsoGraph.Adj (pg33Basis i) (pg33Basis j) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma lift24_pg33Basis (i j : Fin 4) : lift24 (pg33Basis i) j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

/-- **Headline Theorem 6 (Sharp `q = 3` 24-Cell Obstruction Boundary):**
For the odd-characteristic `q = 3` analogue `pg33NonIsoGraph = Orth^c(PG(3, ZMod 3)_noniso)`:
1. It is a `14`-regular simple undirected graph on `24` vertices;
2. Every (possibly nonlinear) recoverable code over any finite alphabet `S` satisfies
   `C.card ≤ (Fintype.card S) ^ 20`;
3. Yet via the exact `ℤ⁴` 24-cell lift (`lift24`), `pg33NonIsoGraph` attains an optimal
   recoverable code of size `m ^ 20` over `ZMod m` for **EVERY** odd positive integer `m`
   (including every odd prime `3, 5, 7, 11, ...`), proving `q = 3` fails finite-field
   rigidity and `4 ≤ |K|` is sharp. -/
theorem pg33_noniso_24cell_obstruction :
    Fintype.card PG33NonIsoPt = 24 ∧
    (∀ v : PG33NonIsoPt, pg33NonIsoGraph.degree v = 14) ∧
    (∀ (S : Type*) [Fintype S] [DecidableEq S] (C : Finset (PG33NonIsoPt → S)),
      IsRecoverableCode pg33NonIsoGraph C → C.card ≤ (Fintype.card S) ^ 20) ∧
    (∀ (m : ℕ) [NeZero m], Odd m →
      ∃ C : Finset (PG33NonIsoPt → ZMod m),
        IsRecoverableCode pg33NonIsoGraph C ∧ C.card = m ^ 20) := by
  let B : Finset PG33NonIsoPt := Finset.univ.image pg33Basis
  have hB_card : B.card = 4 := by
    rw [Finset.card_image_of_injective _ pg33Basis_inj, Finset.card_fin]
  let U : Finset PG33NonIsoPt := Finset.univ \ B
  have hU_card : U.card = 20 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_PG33NonIsoPt, hB_card]
  refine ⟨card_PG33NonIsoPt, pg33NonIsoGraph_regular, ?_, ?_⟩
  · -- Universal nonlinear ceiling `C.card ≤ |S|^20`:
    intro S _ _ C hrec
    let proj : (PG33NonIsoPt → S) → (U → S) := fun c u => c u.1
    have hproj_inj : Set.InjOn proj (C : Set (PG33NonIsoPt → S)) := by
      intro c₁ hc₁ c₂ hc₂ hEq
      funext v
      by_cases hv : v ∈ U
      · exact congrFun hEq ⟨v, hv⟩
      · have hvB : v ∈ B := by
          simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hv; exact hv
        rcases Finset.mem_image.mp hvB with ⟨i, _, rfl⟩
        refine hrec (pg33Basis i) c₁ hc₁ c₂ hc₂ (fun u hadj => ?_)
        have huU : u ∈ U := by
          simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and]
          intro huB
          rcases Finset.mem_image.mp huB with ⟨j, _, rfl⟩
          exact pg33Basis_indep j i hadj
        exact congrFun hEq ⟨u, huU⟩
    calc C.card = (C.image proj).card := (Finset.card_image_of_injOn hproj_inj).symm
      _ ≤ Fintype.card (U → S) := Finset.card_le_univ _
      _ = (Fintype.card S) ^ 20 := by rw [Fintype.card_fun, Fintype.card_coe, hU_card]
  · -- Universal odd-modulus attainment over `ZMod m` for EVERY odd `m`:
    intro m _ hm
    have h2cop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
    have h2unit : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr h2cop
    have h4unit : IsUnit (4 : ZMod m) := by
      have h4eq : (4 : ZMod m) = (2 : ZMod m) * (2 : ZMod m) := by norm_num
      rw [h4eq]; exact h2unit.mul h2unit
    let enc : (U → ZMod m) → (PG33NonIsoPt → ZMod m) := fun f v =>
      if hv : v ∈ U then f ⟨v, hv⟩
      else if v = pg33Basis 0 then - ∑ u : U, (lift24 u.1 0 : ZMod m) * f u
      else if v = pg33Basis 1 then - ∑ u : U, (lift24 u.1 1 : ZMod m) * f u
      else if v = pg33Basis 2 then - ∑ u : U, (lift24 u.1 2 : ZMod m) * f u
      else - ∑ u : U, (lift24 u.1 3 : ZMod m) * f u
    have henc_U : ∀ f (u : U), enc f u.1 = f u := fun f u => by
      simp only [enc, u.2, ↓reduceDIte]
    have henc_B : ∀ f (k : Fin 4), enc f (pg33Basis k) = - ∑ u : U, (lift24 u.1 k : ZMod m) * f u := by
      intro f k
      have hnotU : pg33Basis k ∉ U := by
        simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
      simp only [enc, hnotU, ↓reduceDIte]
      fin_cases k
      · simp
      · have h10 : pg33Basis 1 ≠ pg33Basis 0 := fun h => by have := pg33Basis_inj h; omega
        simp [h10]
      · have h20 : pg33Basis 2 ≠ pg33Basis 0 := fun h => by have := pg33Basis_inj h; omega
        have h21 : pg33Basis 2 ≠ pg33Basis 1 := fun h => by have := pg33Basis_inj h; omega
        simp [h20, h21]
      · have h30 : pg33Basis 3 ≠ pg33Basis 0 := fun h => by have := pg33Basis_inj h; omega
        have h31 : pg33Basis 3 ≠ pg33Basis 1 := fun h => by have := pg33Basis_inj h; omega
        have h32 : pg33Basis 3 ≠ pg33Basis 2 := fun h => by have := pg33Basis_inj h; omega
        simp [h30, h31, h32]
    have hparity : ∀ f (k : Fin 4), ∑ v : PG33NonIsoPt, (lift24 v k : ZMod m) * enc f v = 0 := by
      intro f k
      have hdisj : Disjoint B U := Finset.disjoint_sdiff
      have hunion : B ∪ U = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ B)
      rw [← hunion, Finset.sum_union hdisj]
      have hsumB : ∑ v ∈ B, (lift24 v k : ZMod m) * enc f v = enc f (pg33Basis k) := by
        rw [Finset.sum_image (fun i _ j _ h => pg33Basis_inj h)]
        rw [Finset.sum_eq_single k]
        · rw [lift24_pg33Basis k k]; simp
        · intro j _ hjk
          simp [lift24_pg33Basis j k, hjk]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      have hsumU : ∑ v ∈ U, (lift24 v k : ZMod m) * enc f v =
          ∑ u : U, (lift24 u.1 k : ZMod m) * f u := by
        rw [← Finset.sum_coe_sort U]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [henc_U f u]
      rw [hsumB, hsumU, henc_B f k, neg_add_cancel]
    have henc_inj : Function.Injective enc := fun f₁ f₂ hEq => by
      funext u
      have := congrFun hEq u.1
      rwa [henc_U f₁ u, henc_U f₂ u] at this
    refine ⟨Finset.univ.image enc, ?_, ?_⟩
    · intro w c₁ hc₁ c₂ hc₂ hnb
      rcases Finset.mem_image.mp hc₁ with ⟨f₁, _, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨f₂, _, rfl⟩
      have htot : ∑ v : PG33NonIsoPt,
          ((dotZ4 (lift24 w) (lift24 v) : ℤ) : ZMod m) * (enc f₁ v - enc f₂ v) = 0 := by
        have h0 : ∑ k : Fin 4, (lift24 w k : ZMod m) *
            (∑ v : PG33NonIsoPt, (lift24 v k : ZMod m) * (enc f₁ v - enc f₂ v)) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hsub : ∑ v : PG33NonIsoPt, (lift24 v k : ZMod m) * (enc f₁ v - enc f₂ v) = 0 := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, hparity f₁ k, hparity f₂ k, sub_self]
          rw [hsub, mul_zero]
        rw [← h0]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        unfold dotZ4
        rw [Int.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Int.cast_mul]; ring
      have hsingle : ((dotZ4 (lift24 w) (lift24 w) : ℤ) : ZMod m) * (enc f₁ w - enc f₂ w) = 0 := by
        rw [← htot, Finset.sum_eq_single w]
        · intro v _ hvw
          by_cases hdot : pg33DotRaw w.1 v.1 = 0
          · have hdz : dotZ4 (lift24 w) (lift24 v) = 0 := (lift24_orth_iff w v).mpr hdot
            rw [hdz, Int.cast_zero, zero_mul]
          · have hadj : pg33NonIsoGraph.Adj w v := ⟨hvw.symm, hdot⟩
            rw [hnb v hadj.symm, sub_self, mul_zero]
        · intro hw; exact (hw (Finset.mem_univ w)).elim
      have hunit : IsUnit ((dotZ4 (lift24 w) (lift24 w) : ℤ) : ZMod m) := by
        rcases lift24_diag w with h1 | h2 | h4
        · rw [h1]; norm_num
        · rw [h2]; simpa using h2unit
        · rw [h4]; simpa using h4unit
      exact sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hsingle)
    · rw [Finset.card_image_of_injective _ henc_inj, Finset.card_univ,
        Fintype.card_fun, Fintype.card_coe, hU_card, ZMod.card m]

end PG33Obstruction

end UniversalBinaryGraphFields
end InformationForcedAlgebra

