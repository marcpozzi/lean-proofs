import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.ZMod.Basic
import MathDiscovery.InformationForcedAlgebra.PureGraphF4Rigidity

/-!
# Universal Odd-Characteristic Pure-Graph Finite-Field Forcing (`G_K^sym = Orthᶜ(PG(2, K) \ C)`)

This module proves the **Universal Odd-Characteristic Pure-Graph Finite-Field Forcing Theorem**
on the `|K|^2`-vertex simple undirected non-orthogonality graph
`symPG2Graph K = Orthᶜ(PG(2, K) \ C)` of the conic complement in `PG(2, K)`:

1. `card_nonIsoPt`: For every odd-characteristic finite field `K` (`ringChar K ≠ 2`),
   `Fintype.card (NonIsoPt K) = (Fintype.card K) ^ 2`.
2. `symPG2Graph_card_le`: Universal nonlinear ceiling `C.card ≤ (Fintype.card S) ^ (|K|^2 - 3)`
   for every locally recoverable code `C` on `symPG2Graph K`.
3. `symPG2Graph_linear_attainment`: Exact linear attainment `|C| = (|K|^d) ^ (|K|^2 - 3)`
   over `Fin d → K` for every `d : ℕ`.
4. `char3_orth_disc_isSquare`: Exact Characteristic-3 Discriminant Collapse identity showing
   Lagrange's orthogonal-triangle quadratic discriminant collapses to `(sq)^2 * (d₀ d₁ d₂) * (-Q v)`.
5. `symPG2_pair_eq_two_char3` and `symPG2_polarLine_insert_eq_three`: Closed-form, zero-LP,
   zero-Weil-bound polymatroid-to-matroid emergence (`h {x, y} = 2` for all char-3 finite fields
   with `9 ≤ |K|`, and `h (insert z (polarLine u)) = 3` for all odd finite fields with `5 ≤ |K|`).
6. `f7minus_forces_addCommGroup`: Nonlinear Non-Fano (`F₇⁻`) abelian group extraction.
7. `symPG2_char3_optimal_code_forces_field_action`: Every optimal nonlinear recoverable code of
   size `|S|^(|K|^2 - 3)` over any char-3 finite field `K` with `9 ≤ |K|` canonically forces an
   exponent-3 `AddCommGroup S`, a fixed-point-free `Kˣ →* Equiv.Perm S` obeying the affine
   identity `α (1 + t) x = x + α t x`, and `∃ d : ℕ, Fintype.card S = (Fintype.card K) ^ d`.
8. `symPG2_char3_optimal_code_exists_iff_pow`: Exact iff characterization `|S| = |K|^d`.
9. `universal_char3_graph_arbitrary_period_oscillation` and `symPG2_81v_separates_9_from_3`:
   For every `r ≥ 2` and `k : ℕ`, optimal nonlinear codes over `Fin (3^k)` on the `9^r`-vertex
   graph `symPG2Graph (GaloisField 3 r)` exist iff `r ∣ k` (separating `q = 9` from `q = 3`
   on `81` vertices).
10. `symPG2_f5_25v_exists_iff_pow_five`: On the 25-vertex graph `symPG2Graph (ZMod 5)`,
    optimal nonlinear recoverable codes of size `|S|^22` exist iff `∃ d : ℕ, Fintype.card S = 5^d`.

All theorems compile strictly under `{propext, Classical.choice, Quot.sound}` (zero `sorry`,
zero `admit`, zero `native_decide`).
-/

namespace AgreementCalculus
namespace UniversalOddGraphFields

open Finset BigOperators
open MathDiscovery.InformationGeometryCore
open MathDiscovery.CausalPolymatroidZigZag
open MathDiscovery.StorageCodeRigidity
open InformationForcedAlgebra.PureGraphF4Rigidity (IsRecoverableCode
  uniformFinDist_det_of_H_eq uniformFinDist_fiber_card_of_H_eq_log_card)

/-! ## Section 1: Odd-Characteristic Finite Fields, `NonIsoPt K`, `symPG2Graph K`, Ceiling & Attainment -/

section OddFieldBasics

lemma two_ne_zero_of_ringChar_ne_two {K : Type*} [Field K] (hchar : ringChar K ≠ 2) :
    (2 : K) ≠ 0 := by
  intro h2
  have hcast : ((2 : ℕ) : K) = 0 := by simpa using h2
  have hdvd : ringChar K ∣ 2 := (ringChar.spec K 2).mp hcast
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
  · have hle : ringChar K ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ ringChar K := hp.two_le
    exact hchar (by omega)
  · rw [h0] at hdvd
    exact absurd (zero_dvd_iff.mp hdvd) (by norm_num)

lemma ringChar_ne_two_of_two_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    ringChar K ≠ 2 := by
  intro h
  apply h2
  have := (ringChar.spec K 2).mpr (by rw [h])
  simpa using this

lemma two_ne_zero_of_char3 {K : Type*} [Field K] [CharP K 3] : (2 : K) ≠ 0 := by
  have hchar : ringChar K = 3 := ringChar.eq K 3
  exact two_ne_zero_of_ringChar_ne_two (by omega)

lemma char3_three_eq_zero {K : Type*} [Field K] [CharP K 3] : (3 : K) = 0 := by
  simpa using (CharP.cast_eq_zero K 3)

private lemma card_filter_add_card_filter_not' {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

instance instDecidableIsSquareFin {K : Type*} [Field K] [Fintype K] [DecidableEq K] (x : K) :
    Decidable (IsSquare x) :=
  decidable_of_iff (∃ r : K, x = r * r) Iff.rfl

/-- Number of nonzero squares in a finite field of odd characteristic: `(q - 1) / 2`. -/
lemma card_nonzero_squares {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) :
    2 * (Finset.univ.filter (fun x : K => x ≠ 0 ∧ IsSquare x)).card = Fintype.card K - 1 := by
  let nz : Finset K := Finset.univ.filter (fun x : K => x ≠ 0)
  let sqs : Finset K := Finset.univ.filter (fun x : K => x ≠ 0 ∧ IsSquare x)
  have hnz_card : nz.card = Fintype.card K - 1 := by
    have : nz = Finset.univ.erase (0 : K) := by ext x; simp [nz]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hmap : nz.image (fun x : K => x * x) = sqs := by
    ext y
    simp only [Finset.mem_image, nz, sqs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mul_ne_zero hx hx, ⟨x, rfl⟩⟩
    · rintro ⟨hy, ⟨x, rfl⟩⟩
      exact ⟨x, fun hx => hy (by simp [hx]), rfl⟩
  have hfib : ∀ y ∈ sqs, (nz.filter (fun x : K => x * x = y)).card = 2 := by
    intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨hy0, ⟨r, rfl⟩⟩
    have hr0 : r ≠ 0 := fun hr => hy0 (by simp [hr])
    have hne : r ≠ -r := by
      intro h
      have : (2 : K) * r = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).elim h2 hr0
    have hset : nz.filter (fun x : K => x * x = r * r) = {r, -r} := by
      ext x
      simp only [Finset.mem_filter, nz, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, hxx⟩
        have hfac : (x - r) * (x + r) = 0 := by linear_combination hxx
        rcases mul_eq_zero.mp hfac with h1 | h2'
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2')
      · rintro (rfl | rfl)
        · exact ⟨hr0, rfl⟩
        · exact ⟨neg_ne_zero.mpr hr0, by ring⟩
    rw [hset, Finset.card_pair hne]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun x : K => x * x) (s := nz) (t := sqs)
    (fun x hx => by rw [← hmap]; exact Finset.mem_image_of_mem _ hx)
  rw [hnz_card] at hsum
  have hsum2 : ∑ y ∈ sqs, (nz.filter (fun x : K => x * x = y)).card = 2 * sqs.card := by
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  change 2 * sqs.card = Fintype.card K - 1
  omega

lemma card_odd_of_ringChar_ne_two {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hchar : ringChar K ≠ 2) : Odd (Fintype.card K) := by
  have h := card_nonzero_squares (two_ne_zero_of_ringChar_ne_two hchar)
  have hpos : 1 ≤ Fintype.card K := Fintype.card_pos_iff.mpr ⟨0⟩
  exact ⟨(Finset.univ.filter (fun x : K => x ≠ 0 ∧ IsSquare x)).card, by omega⟩

/-- Number of all squares (including `0`) in a finite field of odd characteristic: `(q + 1) / 2`. -/
lemma card_all_squares {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) :
    2 * (Finset.univ.filter (fun x : K => IsSquare x)).card = Fintype.card K + 1 := by
  let sq0 : Finset K := Finset.univ.filter (fun x : K => IsSquare x)
  let sqs : Finset K := Finset.univ.filter (fun x : K => x ≠ 0 ∧ IsSquare x)
  have h0_not : (0 : K) ∉ sqs := by simp [sqs]
  have hins : insert (0 : K) sqs = sq0 := by
    ext x
    simp only [Finset.mem_insert, sqs, sq0, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨_, hs⟩)
      · exact ⟨0, by simp⟩
      · exact hs
    · intro hs
      by_cases hx : x = 0
      · exact Or.inl hx
      · exact Or.inr ⟨hx, hs⟩
  have hcard_ins : sq0.card = sqs.card + 1 := by
    rw [← hins, Finset.card_insert_of_notMem h0_not]
  have hnz : 2 * sqs.card = Fintype.card K - 1 := card_nonzero_squares h2
  have hpos : 1 ≤ Fintype.card K := Fintype.card_pos_iff.mpr ⟨0⟩
  change 2 * sq0.card = Fintype.card K + 1
  omega

/-- Product of two non-squares in a finite field of odd characteristic is a square. -/
lemma isSquare_mul_of_not_isSquare {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) {a b : K} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : IsSquare (a * b) := by
  let sqs : Finset K := Finset.univ.filter (fun x : K => x ≠ 0 ∧ IsSquare x)
  let nsqs : Finset K := Finset.univ.filter (fun x : K => x ≠ 0 ∧ ¬ IsSquare x)
  have hdisj : Disjoint sqs nsqs := Finset.disjoint_left.mpr (fun x h1 h2 =>
    (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2)
  have hunion : sqs ∪ nsqs = Finset.univ.erase 0 := by
    ext x; simp only [Finset.mem_union, sqs, nsqs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; by_cases hs : IsSquare x
      · exact Or.inl ⟨hx, hs⟩
      · exact Or.inr ⟨hx, hs⟩
  have htot : sqs.card + nsqs.card = Fintype.card K - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  have hsq2 : 2 * sqs.card = Fintype.card K - 1 := card_nonzero_squares h2
  have heq_card : sqs.card = nsqs.card := by omega
  have hsub : sqs.image (fun s => a * s) ⊆ nsqs := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
    rcases (Finset.mem_filter.mp hs).2 with ⟨hs0, ⟨r, rfl⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero ha0 hs0, ?_⟩
    rintro ⟨u, hu⟩
    apply ha
    have hr0 : r ≠ 0 := fun hr => hs0 (by simp [hr])
    refine ⟨u * r⁻¹, ?_⟩
    have h1 : a * (r * r) = u * u := hu
    field_simp [hr0]
    linear_combination h1
  have hinj : Function.Injective (fun s : K => a * s) := fun x y h => mul_left_cancel₀ ha0 h
  have hcard_im : (sqs.image (fun s => a * s)).card = nsqs.card := by
    rw [Finset.card_image_of_injective _ hinj, heq_card]
  have him_eq : sqs.image (fun s => a * s) = nsqs :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_im.symm)
  have hb_mem : b ∈ sqs.image (fun s => a * s) := by
    rw [him_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0, hb⟩
  rcases Finset.mem_image.mp hb_mem with ⟨s, hs, hEq⟩
  rcases (Finset.mem_filter.mp hs).2 with ⟨_, ⟨r, rfl⟩⟩
  refine ⟨a * r, ?_⟩
  rw [← hEq]; ring

lemma isSquare_mul_iff {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) {a b : K} (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    IsSquare (a * b) ↔ (IsSquare a ↔ IsSquare b) := by
  constructor
  · intro hab
    constructor
    · rintro ⟨r, rfl⟩
      rcases hab with ⟨u, hu⟩
      have hr0 : r ≠ 0 := fun hr => ha0 (by simp [hr])
      refine ⟨u * r⁻¹, ?_⟩
      field_simp [hr0]
      linear_combination hu
    · rintro ⟨r, rfl⟩
      rcases hab with ⟨u, hu⟩
      have hr0 : r ≠ 0 := fun hr => hb0 (by simp [hr])
      refine ⟨u * r⁻¹, ?_⟩
      field_simp [hr0]
      linear_combination hu
  · intro hiff
    by_cases ha : IsSquare a
    · rcases ha with ⟨r, rfl⟩
      rcases hiff.mp ⟨r, rfl⟩ with ⟨s, rfl⟩
      exact ⟨r * s, by ring⟩
    · exact isSquare_mul_of_not_isSquare h2 ha0 hb0 ha (fun hb => ha (hiff.mpr hb))

lemma isSquare_div_iff {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) {a b : K} (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    IsSquare (a / b) ↔ (IsSquare a ↔ IsSquare b) := by
  have hinv : IsSquare b⁻¹ ↔ IsSquare b := by
    constructor
    · rintro ⟨r, hr⟩; refine ⟨r⁻¹, ?_⟩; rw [← mul_inv, ← hr, inv_inv]
    · rintro ⟨r, rfl⟩; refine ⟨r⁻¹, ?_⟩; rw [mul_inv]
  rw [div_eq_mul_inv, isSquare_mul_iff h2 ha0 (inv_ne_zero hb0), hinv]

lemma isSquare_mul_sq_iff {K : Type*} [Field K] {a c : K} (hc : c ≠ 0) :
    IsSquare (c * c * a) ↔ IsSquare a := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r * c⁻¹, ?_⟩
    field_simp [hc]
    linear_combination hr
  · rintro ⟨r, rfl⟩
    exact ⟨c * r, by ring⟩

/-- Every diagonal ternary form `a x² + b y² + c = 0` (`a, b ≠ 0`) has a solution in any finite
field of odd characteristic (by pigeonhole `(q + 1)/2 + (q + 1)/2 = q + 1 > q`). -/
lemma exists_diag_sum_sq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y : K, a * (x * x) + b * (y * y) + c = 0 := by
  classical
  let sq0 : Finset K := Finset.univ.filter (fun s : K => IsSquare s)
  let A : Finset K := sq0.image (fun s => a * s)
  let B : Finset K := sq0.image (fun s => -c - b * s)
  have hA : A.card = sq0.card := Finset.card_image_of_injective _ (fun x y h => mul_left_cancel₀ ha h)
  have hB : B.card = sq0.card := Finset.card_image_of_injective _ (fun x y h => by
    have : b * x = b * y := by linear_combination -h
    exact mul_left_cancel₀ hb this)
  have h2sq : 2 * sq0.card = Fintype.card K + 1 := card_all_squares h2
  have hlt : Fintype.card K < A.card + B.card := by omega
  have hle_union : (A ∪ B).card ≤ Fintype.card K := Finset.card_le_univ _
  have hinter_pos : 0 < (A ∩ B).card := by
    have hiu := Finset.card_union_add_card_inter A B
    omega
  rcases Finset.card_pos.mp hinter_pos with ⟨z, hz⟩
  rcases Finset.mem_inter.mp hz with ⟨hzA, hzB⟩
  rcases Finset.mem_image.mp hzA with ⟨s₁, hs₁, h1⟩
  rcases Finset.mem_image.mp hzB with ⟨s₂, hs₂, h2'⟩
  rcases (Finset.mem_filter.mp hs₁).2 with ⟨x, rfl⟩
  rcases (Finset.mem_filter.mp hs₂).2 with ⟨y, rfl⟩
  refine ⟨x, y, ?_⟩
  linear_combination h1 - h2'

end OddFieldBasics

/-! ### 3D Vector Algebra and Projective Conic Complement `NonIsoPt K` -/

abbrev Vec3 (K : Type*) := K × K × K

section Vec3Algebra

variable {K : Type*} [Field K]

def vadd (u v : Vec3 K) : Vec3 K := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
def vsub (u v : Vec3 K) : Vec3 K := (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)
def vsmul (c : K) (u : Vec3 K) : Vec3 K := (c * u.1, c * u.2.1, c * u.2.2)

def dot3 (u v : Vec3 K) : K :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def Q3 (u : Vec3 K) : K := dot3 u u

def cross3 (u v : Vec3 K) : Vec3 K :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

def det3 (u v w : Vec3 K) : K := dot3 u (cross3 v w)

lemma dot3_comm (u v : Vec3 K) : dot3 u v = dot3 v u := by
  simp only [dot3]; ring

lemma dot3_vadd_left (u v w : Vec3 K) : dot3 (vadd u v) w = dot3 u w + dot3 v w := by
  simp only [dot3, vadd]; ring

lemma dot3_vadd_right (u v w : Vec3 K) : dot3 u (vadd v w) = dot3 u v + dot3 u w := by
  simp only [dot3, vadd]; ring

lemma dot3_vsub_right (u v w : Vec3 K) : dot3 u (vsub v w) = dot3 u v - dot3 u w := by
  simp only [dot3, vsub]; ring

lemma dot3_vsmul_left (c : K) (u v : Vec3 K) : dot3 (vsmul c u) v = c * dot3 u v := by
  simp only [dot3, vsmul]; ring

lemma dot3_vsmul_right (c : K) (u v : Vec3 K) : dot3 u (vsmul c v) = c * dot3 u v := by
  simp only [dot3, vsmul]; ring

lemma Q3_vsmul (c : K) (u : Vec3 K) : Q3 (vsmul c u) = c * c * Q3 u := by
  simp only [Q3, dot3, vsmul]; ring

lemma Q3_vadd (u v : Vec3 K) : Q3 (vadd u v) = Q3 u + 2 * dot3 u v + Q3 v := by
  simp only [Q3, dot3, vadd]; ring

lemma dot3_cross3_left (u v : Vec3 K) : dot3 u (cross3 u v) = 0 := by
  simp only [dot3, cross3]; ring

lemma dot3_cross3_right (u v : Vec3 K) : dot3 v (cross3 u v) = 0 := by
  simp only [dot3, cross3]; ring

lemma cross3_anticomm (u v : Vec3 K) : cross3 v u = vsmul (-1) (cross3 u v) := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  simp only [cross3, vsmul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

lemma cross3_vsmul_left (c : K) (u v : Vec3 K) : cross3 (vsmul c u) v = vsmul c (cross3 u v) := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  simp only [cross3, vsmul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

lemma cross3_vsmul_right (c : K) (u v : Vec3 K) : cross3 u (vsmul c v) = vsmul c (cross3 u v) := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  simp only [cross3, vsmul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

lemma dot3_cross3_cross3 (a b c d : Vec3 K) :
    dot3 (cross3 a b) (cross3 c d) = dot3 a c * dot3 b d - dot3 a d * dot3 b c := by
  simp only [dot3, cross3]; ring

lemma Q3_cross3 (a b : Vec3 K) : Q3 (cross3 a b) = Q3 a * Q3 b - dot3 a b ^ 2 := by
  simp only [Q3, dot3_cross3_cross3, dot3_comm b a]; ring

lemma Q3_cross3_of_orth {a b : Vec3 K} (h : dot3 a b = 0) :
    Q3 (cross3 a b) = Q3 a * Q3 b := by
  rw [Q3_cross3, h]; ring

lemma det3_cyc (a b c : Vec3 K) : det3 a b c = det3 b c a := by
  simp only [det3, dot3, cross3]; ring

lemma det3_eq_dot3_cross3 (a b c : Vec3 K) : det3 a b c = dot3 (cross3 a b) c := by
  simp only [det3, dot3, cross3]; ring

lemma det3_sq (a b c : Vec3 K) :
    det3 a b c ^ 2 =
      Q3 a * Q3 b * Q3 c + 2 * dot3 a b * dot3 b c * dot3 c a -
      Q3 a * dot3 b c ^ 2 - Q3 b * dot3 c a ^ 2 - Q3 c * dot3 a b ^ 2 := by
  simp only [det3, Q3, dot3, cross3]; ring

lemma det3_sq_of_orth {e0 e1 e2 : Vec3 K}
    (h01 : dot3 e0 e1 = 0) (h02 : dot3 e0 e2 = 0) (h12 : dot3 e1 e2 = 0) :
    det3 e0 e1 e2 ^ 2 = Q3 e0 * Q3 e1 * Q3 e2 := by
  rw [det3_sq, h01, h12, dot3_comm e2 e0, h02]; ring

lemma cross3_cross3 (a b c : Vec3 K) :
    cross3 a (cross3 b c) = vsub (vsmul (dot3 a c) b) (vsmul (dot3 a b) c) := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; rcases c with ⟨c1, c2, c3⟩
  simp only [cross3, vsub, vsmul, dot3, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

lemma vsmul_det3_eq_cramer (e0 e1 e2 v : Vec3 K) :
    vsmul (det3 e0 e1 e2) v =
      vadd (vadd (vsmul (det3 v e1 e2) e0) (vsmul (det3 e0 v e2) e1))
           (vsmul (det3 e0 e1 v) e2) := by
  rcases e0 with ⟨a1, a2, a3⟩; rcases e1 with ⟨b1, b2, b3⟩
  rcases e2 with ⟨c1, c2, c3⟩; rcases v with ⟨v1, v2, v3⟩
  simp only [det3, dot3, cross3, vsmul, vadd, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- Expansion of any vector `v` in an orthogonal basis `(e0, e1, e2)` of non-isotropic vectors. -/
lemma orth_basis_expand {e0 e1 e2 : Vec3 K}
    (h01 : dot3 e0 e1 = 0) (h02 : dot3 e0 e2 = 0) (h12 : dot3 e1 e2 = 0)
    (hq0 : Q3 e0 ≠ 0) (hq1 : Q3 e1 ≠ 0) (hq2 : Q3 e2 ≠ 0) (v : Vec3 K) :
    v = vadd (vadd (vsmul (dot3 v e0 / Q3 e0) e0) (vsmul (dot3 v e1 / Q3 e1) e1))
             (vsmul (dot3 v e2 / Q3 e2) e2) := by
  have hdet_sq := det3_sq_of_orth h01 h02 h12
  have hdet : det3 e0 e1 e2 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hdet_sq
    exact mul_ne_zero (mul_ne_zero hq0 hq1) hq2 hdet_sq.symm
  let w := vadd (vadd (vsmul (dot3 v e0 / Q3 e0) e0) (vsmul (dot3 v e1 / Q3 e1) e1))
                (vsmul (dot3 v e2 / Q3 e2) e2)
  have h0 : dot3 (vsub v w) e0 = 0 := by
    rw [dot3_comm, dot3_vsub_right, dot3_comm e0 v]
    have hw0 : dot3 e0 w = dot3 v e0 := by
      simp only [w, dot3_vadd_right, dot3_vsmul_right, h01, h02]
      change dot3 v e0 / Q3 e0 * Q3 e0 + _ * 0 + _ * 0 = dot3 v e0
      field_simp [hq0]; ring
    rw [hw0, sub_self]
  have h1 : dot3 (vsub v w) e1 = 0 := by
    rw [dot3_comm, dot3_vsub_right, dot3_comm e1 v]
    have hw1 : dot3 e1 w = dot3 v e1 := by
      simp only [w, dot3_vadd_right, dot3_vsmul_right, dot3_comm e1 e0, h01, h12]
      change _ * 0 + dot3 v e1 / Q3 e1 * Q3 e1 + _ * 0 = dot3 v e1
      field_simp [hq1]; ring
    rw [hw1, sub_self]
  have h2 : dot3 (vsub v w) e2 = 0 := by
    rw [dot3_comm, dot3_vsub_right, dot3_comm e2 v]
    have hw2 : dot3 e2 w = dot3 v e2 := by
      simp only [w, dot3_vadd_right, dot3_vsmul_right, dot3_comm e2 e0, h02, dot3_comm e2 e1, h12]
      change _ * 0 + _ * 0 + dot3 v e2 / Q3 e2 * Q3 e2 = dot3 v e2
      field_simp [hq2]; ring
    rw [hw2, sub_self]
  -- Since `vsub v w` is orthogonal to `e0, e1, e2`, its dot product with every vector is 0!
  have hdot_all : ∀ u : Vec3 K, dot3 (vsub v w) u = 0 := fun u => by
    have hu := vsmul_det3_eq_cramer e0 e1 e2 u
    have hlhs : dot3 (vsub v w) (vsmul (det3 e0 e1 e2) u) = det3 e0 e1 e2 * dot3 (vsub v w) u :=
      dot3_vsmul_right _ _ _
    rw [hu, dot3_vadd_right, dot3_vadd_right, dot3_vsmul_right, dot3_vsmul_right,
      dot3_vsmul_right, h0, h1, h2] at hlhs
    simp only [mul_zero, add_zero] at hlhs
    exact (mul_eq_zero.mp hlhs.symm).resolve_left hdet
  have h1' := hdot_all (1, 0, 0)
  have h2' := hdot_all (0, 1, 0)
  have h3' := hdot_all (0, 0, 1)
  simp only [dot3, mul_one, mul_zero, add_zero, zero_add, vsub] at h1' h2' h3'
  exact Prod.ext (sub_eq_zero.mp h1') (Prod.ext (sub_eq_zero.mp h2') (sub_eq_zero.mp h3'))

/-- `cross3 u v = 0` iff `u` and `v` are proportional (when `u ≠ 0`). -/
lemma cross3_eq_zero_iff_smul {u v : Vec3 K} (hu : u ≠ (0, 0, 0)) :
    cross3 u v = (0, 0, 0) ↔ ∃ c : K, v = vsmul c u := by
  constructor
  · intro h
    rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
    simp only [cross3, Prod.mk.injEq] at h
    rcases h with ⟨h1, h2, h3⟩
    by_cases hu1 : u1 ≠ 0
    · refine ⟨v1 * u1⁻¹, ?_⟩
      simp only [vsmul, Prod.mk.injEq]
      refine ⟨by field_simp [hu1], ?_, ?_⟩
      · field_simp [hu1]; linear_combination h3
      · field_simp [hu1]; linear_combination -h2
    · push Not at hu1; subst hu1
      by_cases hu2 : u2 ≠ 0
      · refine ⟨v2 * u2⁻¹, ?_⟩
        simp only [vsmul, Prod.mk.injEq]
        refine ⟨?_, by field_simp [hu2], ?_⟩
        · simp only [mul_zero]; have : u2 * v1 = 0 := by linear_combination -h3
          exact (mul_eq_zero.mp this).resolve_left hu2
        · field_simp [hu2]; linear_combination h1
      · push Not at hu2; subst hu2
        have hu3 : u3 ≠ 0 := fun h30 => hu (by simp [h30])
        refine ⟨v3 * u3⁻¹, ?_⟩
        simp only [vsmul, Prod.mk.injEq]
        refine ⟨?_, ?_, by field_simp [hu3]⟩
        · simp only [mul_zero]; have : u3 * v1 = 0 := by linear_combination h2
          exact (mul_eq_zero.mp this).resolve_left hu3
        · simp only [mul_zero]; have : u3 * v2 = 0 := by linear_combination -h1
          exact (mul_eq_zero.mp this).resolve_left hu3
  · rintro ⟨c, rfl⟩
    rcases u with ⟨u1, u2, u3⟩
    simp only [cross3, vsmul, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩

lemma ne_zero_of_Q3_ne_zero {v : Vec3 K} (hv : Q3 v ≠ 0) : v ≠ (0, 0, 0) := by
  rintro rfl; exact hv (by simp [Q3, dot3])

/-- Canonical projective normalization predicate for `PG(2, K)`. -/
def IsPG2Rep (v : Vec3 K) : Prop :=
  v.1 = 1 ∨ (v.1 = 0 ∧ v.2.1 = 1) ∨ (v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 = 1)

instance instDecidablePredIsPG2Rep [DecidableEq K] : DecidablePred (IsPG2Rep (K := K)) :=
  fun v => inferInstanceAs (Decidable (v.1 = 1 ∨ (v.1 = 0 ∧ v.2.1 = 1) ∨ (v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 = 1)))

lemma isPG2Rep_ne_zero {v : Vec3 K} (h : IsPG2Rep v) : v ≠ (0, 0, 0) := by
  rintro rfl
  rcases h with h1 | ⟨_, h2⟩ | ⟨_, _, h3⟩
  · exact zero_ne_one h1
  · exact zero_ne_one h2
  · exact zero_ne_one h3

lemma isPG2Rep_eq_of_smul {u v : Vec3 K} (hu : IsPG2Rep u) (hv : IsPG2Rep v)
    {c : K} (h : v = vsmul c u) : u = v ∧ c = 1 := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  simp only [vsmul, Prod.mk.injEq] at h
  rcases h with ⟨h1, h2, h3⟩
  rcases hu with hu1 | ⟨hu1, hu2⟩ | ⟨hu1, hu2, hu3⟩
  · dsimp only at hu1; subst hu1
    rcases hv with hv1 | ⟨hv1, hv2⟩ | ⟨hv1, hv2, hv3⟩
    · dsimp only at hv1; subst hv1
      have hc1 : c = 1 := by simpa using h1.symm
      subst hc1; exact ⟨by simp [h2, h3], rfl⟩
    · dsimp only at hv1 hv2; subst hv1; subst hv2
      have hc0 : c = 0 := by simpa using h1.symm
      subst hc0; simp at h2
    · dsimp only at hv1 hv2 hv3; subst hv1; subst hv2; subst hv3
      have hc0 : c = 0 := by simpa using h1.symm
      subst hc0; simp at h3
  · dsimp only at hu1 hu2; subst hu1; subst hu2
    rcases hv with hv1 | ⟨hv1, hv2⟩ | ⟨hv1, hv2, hv3⟩
    · dsimp only at hv1; subst hv1; simp at h1
    · dsimp only at hv1 hv2; subst hv1; subst hv2
      have hc1 : c = 1 := by simpa using h2.symm
      subst hc1; exact ⟨by simp [h3], rfl⟩
    · dsimp only at hv1 hv2 hv3; subst hv1; subst hv2; subst hv3
      have hc0 : c = 0 := by simpa using h2.symm
      subst hc0; simp at h3
  · dsimp only at hu1 hu2 hu3; subst hu1; subst hu2; subst hu3
    rcases hv with hv1 | ⟨hv1, hv2⟩ | ⟨hv1, hv2, hv3⟩
    · dsimp only at hv1; subst hv1; simp at h1
    · dsimp only at hv1 hv2; subst hv1; subst hv2; simp at h2
    · dsimp only at hv1 hv2 hv3; subst hv1; subst hv2; subst hv3
      have hc1 : c = 1 := by simpa using h3.symm
      subst hc1; exact ⟨rfl, rfl⟩

/-- Canonical projective normalization map `normVec : K³ → K³`. -/
def normVec [DecidableEq K] (v : Vec3 K) : Vec3 K :=
  if v.1 ≠ 0 then (1, v.1⁻¹ * v.2.1, v.1⁻¹ * v.2.2)
  else if v.2.1 ≠ 0 then (0, 1, v.2.1⁻¹ * v.2.2)
  else if v.2.2 ≠ 0 then (0, 0, 1)
  else (0, 0, 0)

lemma normVec_spec [DecidableEq K] {v : Vec3 K} (hv : v ≠ (0, 0, 0)) :
    IsPG2Rep (normVec v) ∧ ∃ c : K, c ≠ 0 ∧ normVec v = vsmul c v := by
  rcases v with ⟨v1, v2, v3⟩
  by_cases h1 : v1 ≠ 0
  · have hnv : normVec (v1, v2, v3) = (1, v1⁻¹ * v2, v1⁻¹ * v3) := by simp [normVec, h1]
    rw [hnv]
    exact ⟨Or.inl rfl, v1⁻¹, inv_ne_zero h1, by simp [vsmul, inv_mul_cancel₀ h1]⟩
  · push Not at h1; subst h1
    by_cases h2 : v2 ≠ 0
    · have hnv : normVec (0, v2, v3) = (0, 1, v2⁻¹ * v3) := by simp [normVec, h2]
      rw [hnv]
      exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), v2⁻¹, inv_ne_zero h2, by simp [vsmul, inv_mul_cancel₀ h2]⟩
    · push Not at h2; subst h2
      have h3 : v3 ≠ 0 := fun h30 => hv (by simp [h30])
      have hnv : normVec (0, 0, v3) = (0, 0, 1) := by simp [normVec, h3]
      rw [hnv]
      exact ⟨Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), v3⁻¹, inv_ne_zero h3, by simp [vsmul, inv_mul_cancel₀ h3]⟩

lemma normVec_of_isPG2Rep [DecidableEq K] {v : Vec3 K} (h : IsPG2Rep v) : normVec v = v := by
  obtain ⟨hr, c, _, hsm⟩ := normVec_spec (isPG2Rep_ne_zero h)
  exact (isPG2Rep_eq_of_smul h hr hsm).1.symm

lemma normVec_vsmul [DecidableEq K] {c : K} (hc : c ≠ 0) {v : Vec3 K} (hv : v ≠ (0, 0, 0)) :
    normVec (vsmul c v) = normVec v := by
  have hcv : vsmul c v ≠ (0, 0, 0) := by
    intro h0; apply hv
    rcases v with ⟨v1, v2, v3⟩
    simp only [vsmul, Prod.mk.injEq] at h0 ⊢
    exact ⟨(mul_eq_zero.mp h0.1).resolve_left hc, (mul_eq_zero.mp h0.2.1).resolve_left hc,
           (mul_eq_zero.mp h0.2.2).resolve_left hc⟩
  obtain ⟨hr1, c1, hc1, hsm1⟩ := normVec_spec hv
  obtain ⟨hr2, c2, hc2, hsm2⟩ := normVec_spec hcv
  have hsm : normVec (vsmul c v) = vsmul (c2 * c * c1⁻¹) (normVec v) := by
    rw [hsm2, hsm1]
    rcases v with ⟨v1, v2, v3⟩
    simp only [vsmul, Prod.mk.injEq]
    refine ⟨by field_simp [hc1], by field_simp [hc1], by field_simp [hc1]⟩
  exact (isPG2Rep_eq_of_smul hr1 hr2 hsm).1.symm

lemma normVec_eq_iff_cross3_zero [DecidableEq K] {u v : Vec3 K}
    (hu : u ≠ (0, 0, 0)) (hv : v ≠ (0, 0, 0)) :
    normVec u = normVec v ↔ cross3 u v = (0, 0, 0) := by
  obtain ⟨_, c1, hc1, hsm1⟩ := normVec_spec hu
  obtain ⟨_, c2, hc2, hsm2⟩ := normVec_spec hv
  constructor
  · intro heq
    rw [cross3_eq_zero_iff_smul hu]
    refine ⟨c2⁻¹ * c1, ?_⟩
    have h := hsm1.symm.trans (heq.trans hsm2)
    rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
    simp only [vsmul, Prod.mk.injEq] at h ⊢
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hc2]; linear_combination -h.1
    · field_simp [hc2]; linear_combination -h.2.1
    · field_simp [hc2]; linear_combination -h.2.2
  · intro hcr
    rcases (cross3_eq_zero_iff_smul hu).mp hcr with ⟨c, rfl⟩
    have hc : c ≠ 0 := fun hc0 => hv (by subst hc0; simp [vsmul])
    exact (normVec_vsmul hc hu).symm

/-- Projective plane `PG(2, K)` as canonical representatives. -/
abbrev PG2Pt (K : Type*) [Field K] := {v : Vec3 K // IsPG2Rep v}

/-- Non-isotropic projective points `PG(2, K) \ C` (`Q(v) ≠ 0`). -/
abbrev NonIsoPt (K : Type*) [Field K] := {v : Vec3 K // IsPG2Rep v ∧ Q3 v ≠ 0}

/-- Construct a `NonIsoPt K` from any non-isotropic vector `v ∈ K³`. -/
def mkNonIso [DecidableEq K] (v : Vec3 K) (hv : Q3 v ≠ 0) : NonIsoPt K :=
  ⟨normVec v,
   (normVec_spec (ne_zero_of_Q3_ne_zero hv)).1,
   by
     obtain ⟨_, c, hc, hsm⟩ := normVec_spec (ne_zero_of_Q3_ne_zero hv)
     rw [hsm, Q3_vsmul]
     exact mul_ne_zero (mul_ne_zero hc hc) hv⟩

lemma mkNonIso_spec [DecidableEq K] (v : Vec3 K) (hv : Q3 v ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ (mkNonIso v hv).1 = vsmul c v :=
  (normVec_spec (ne_zero_of_Q3_ne_zero hv)).2

lemma mkNonIso_eq_self [DecidableEq K] (u : NonIsoPt K) : mkNonIso u.1 u.2.2 = u := by
  apply Subtype.ext
  exact normVec_of_isPG2Rep u.2.1

lemma mkNonIso_eq_iff [DecidableEq K] {u v : Vec3 K} (hu : Q3 u ≠ 0) (hv : Q3 v ≠ 0) :
    mkNonIso u hu = mkNonIso v hv ↔ cross3 u v = (0, 0, 0) := by
  constructor
  · intro h
    exact (normVec_eq_iff_cross3_zero (ne_zero_of_Q3_ne_zero hu) (ne_zero_of_Q3_ne_zero hv)).mp
      (congrArg Subtype.val h)
  · intro h
    apply Subtype.ext
    exact (normVec_eq_iff_cross3_zero (ne_zero_of_Q3_ne_zero hu) (ne_zero_of_Q3_ne_zero hv)).mpr h

lemma nonIso_eq_iff_cross3_zero {u v : NonIsoPt K} : u = v ↔ cross3 u.1 v.1 = (0, 0, 0) := by
  constructor
  · rintro rfl; simp only [cross3, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  · intro h
    rcases (cross3_eq_zero_iff_smul (isPG2Rep_ne_zero u.2.1)).mp h with ⟨c, hsm⟩
    exact Subtype.ext (isPG2Rep_eq_of_smul u.2.1 v.2.1 hsm).1

lemma dot3_mkNonIso_eq_zero_iff [DecidableEq K] (u : Vec3 K) (hu : Q3 u ≠ 0) (w : Vec3 K) :
    dot3 (mkNonIso u hu).1 w = 0 ↔ dot3 u w = 0 := by
  obtain ⟨c, hc, hsm⟩ := mkNonIso_spec u hu
  rw [hsm, dot3_vsmul_left, mul_eq_zero, or_iff_right hc]

lemma Q3_mkNonIso_isSquare_iff [DecidableEq K] (u : Vec3 K) (hu : Q3 u ≠ 0) :
    IsSquare (-Q3 (mkNonIso u hu).1) ↔ IsSquare (-Q3 u) := by
  obtain ⟨c, hc, hsm⟩ := mkNonIso_spec u hu
  rw [hsm, Q3_vsmul, show -(c * c * Q3 u) = c * c * (-Q3 u) by ring]
  exact isSquare_mul_sq_iff hc

/-- The symmetric non-orthogonality graph `G_K^sym = Orthᶜ(PG(2, K) \ C)`. -/
def symPG2Graph (K : Type*) [Field K] : SimpleGraph (NonIsoPt K) where
  Adj u v := u ≠ v ∧ dot3 u.1 v.1 ≠ 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [dot3_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelSymPG2Graph [DecidableEq K] :
    DecidableRel (symPG2Graph K).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ dot3 u.1 v.1 ≠ 0))

/-- Polar line of `u ∈ NonIsoPt K`: all non-isotropic points orthogonal to `u`. -/
def polarLine [Fintype K] [DecidableEq K] (u : NonIsoPt K) : Finset (NonIsoPt K) :=
  Finset.univ.filter (fun v : NonIsoPt K => dot3 u.1 v.1 = 0)

lemma mem_polarLine_iff [Fintype K] [DecidableEq K] (u v : NonIsoPt K) :
    v ∈ polarLine u ↔ dot3 u.1 v.1 = 0 := by
  simp [polarLine]

lemma self_notMem_polarLine [Fintype K] [DecidableEq K] (u : NonIsoPt K) :
    u ∉ polarLine u := by
  rw [mem_polarLine_iff]; exact u.2.2

lemma not_adj_of_mem_polarLine [Fintype K] [DecidableEq K] {u v : NonIsoPt K}
    (hv : v ∈ polarLine u) : ¬ (symPG2Graph K).Adj u v :=
  fun h => h.2 ((mem_polarLine_iff u v).mp hv)

/-- Interior point: `-Q(u)` is NOT a square (`0` tangents through `u`, polar line passant). -/
def IsInterior (u : NonIsoPt K) : Prop := ¬ IsSquare (-Q3 u.1)

/-- Exterior point: `-Q(u)` IS a square (`2` tangents through `u`, polar line secant). -/
def IsExterior (u : NonIsoPt K) : Prop := IsSquare (-Q3 u.1)

instance instDecidablePredIsExterior [Fintype K] [DecidableEq K] :
    DecidablePred (IsExterior (K := K)) :=
  fun u => instDecidableIsSquareFin (-Q3 u.1)

instance instDecidablePredIsInterior [Fintype K] [DecidableEq K] :
    DecidablePred (IsInterior (K := K)) :=
  fun u => inferInstanceAs (Decidable (¬ IsSquare (-Q3 u.1)))

lemma isInterior_iff_not_isExterior (u : NonIsoPt K) : IsInterior u ↔ ¬ IsExterior u := Iff.rfl

end Vec3Algebra

/-! ### Exact Conic, Non-Isotropic, and Polar-Line Cardinalities -/

section ConicCounting

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

lemma card_PG2Pt : Fintype.card (PG2Pt K) = (Fintype.card K) ^ 2 + Fintype.card K + 1 := by
  let S1 : Finset (Vec3 K) := Finset.univ.image (fun p : K × K => ((1 : K), p.1, p.2))
  let S2 : Finset (Vec3 K) := Finset.univ.image (fun z : K => ((0 : K), (1 : K), z))
  let S3 : Finset (Vec3 K) := {((0 : K), (0 : K), (1 : K))}
  have h12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    rcases Finset.mem_image.mp hv1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨_, _, h⟩
    exact one_ne_zero (congrArg Prod.fst h).symm
  have h13 : Disjoint S1 S3 := Finset.disjoint_left.mpr fun v hv1 hv3 => by
    rcases Finset.mem_image.mp hv1 with ⟨_, _, rfl⟩
    have h := Finset.mem_singleton.mp hv3
    exact one_ne_zero (congrArg Prod.fst h)
  have h23 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun v hv2 hv3 => by
    rcases Finset.mem_image.mp hv2 with ⟨_, _, rfl⟩
    have h := Finset.mem_singleton.mp hv3
    exact one_ne_zero (congrArg (fun x : Vec3 K => x.2.1) h)
  have hfilter : Finset.univ.filter (IsPG2Rep (K := K)) = (S1 ∪ S2) ∪ S3 := by
    ext ⟨x, y, z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsPG2Rep, Finset.mem_union,
      S1, S2, S3, Finset.mem_image, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact Or.inl (Or.inl ⟨(y, z), rfl, rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨z, rfl, rfl, rfl⟩)
      · exact Or.inr ⟨rfl, rfl, rfl⟩
    · rintro ((⟨⟨a, b⟩, rfl, rfl, rfl⟩ | ⟨a, rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  have hS1 : S1.card = (Fintype.card K) ^ 2 := by
    rw [Finset.card_image_of_injective _ (fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2), Finset.card_univ,
      Fintype.card_prod, sq]
  have hS2 : S2.card = Fintype.card K := by
    rw [Finset.card_image_of_injective _ (fun a b h => by simp only [Prod.mk.injEq] at h; exact h.2.2),
      Finset.card_univ]
  rw [Fintype.card_subtype, hfilter, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
    Finset.card_union_of_disjoint h12, hS1, hS2, Finset.card_singleton]

/-- Every non-degenerate diagonal conic `a x² + b y² + c z² = 0` in `PG(2, K)` (`2 ≠ 0`) has
exact cardinality `|K| + 1`, via an explicit stereographic basis `(p₀, w, e)`. -/
lemma card_diagConic (h2 : (2 : K) ≠ 0) {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (Finset.univ.filter (fun p : PG2Pt K =>
      a * p.1.1 ^ 2 + b * p.1.2.1 ^ 2 + c * p.1.2.2 ^ 2 = 0)).card = Fintype.card K + 1 := by
  obtain ⟨x0, y0, hxy⟩ := exists_diag_sum_sq h2 ha hb (c := c)
  have hxy' : a * x0 ^ 2 + b * y0 ^ 2 = -c := by linear_combination hxy
  -- Stereographic basis: `p0 = (x0, y0, 1)`, `w = (x0, y0, -1)`, `e = (-2*b*y0, 2*a*x0, 0)`.
  let p0 : Vec3 K := (x0, y0, 1)
  let w  : Vec3 K := (x0, y0, -1)
  let e  : Vec3 K := (-2 * b * y0, 2 * a * x0, 0)
  have hdet : det3 p0 w e = -4 * c := by
    simp only [det3, dot3, cross3, p0, w, e]
    linear_combination 4 * hxy'
  have hdet_ne : det3 p0 w e ≠ 0 := by
    rw [hdet]
    have h4 : (-4 : K) ≠ 0 := by
      intro h; apply h2
      have : (2 : K) * 2 = 0 := by linear_combination -h
      exact (mul_eq_zero.mp this).elim id id
    exact mul_ne_zero h4 hc
  -- Linear combination `comb α β γ := α•p0 + β•w + γ•e` satisfies:
  --   `a*x^2 + b*y^2 + c*z^2 = -4*c*(α*β + a*b*γ^2)`!
  let comb (α β γ : K) : Vec3 K := vadd (vadd (vsmul α p0) (vsmul β w)) (vsmul γ e)
  have hform : ∀ α β γ : K,
      a * (comb α β γ).1 ^ 2 + b * (comb α β γ).2.1 ^ 2 + c * (comb α β γ).2.2 ^ 2 =
        -4 * c * (α * β + a * b * γ ^ 2) := fun α β γ => by
    simp only [comb, vadd, vsmul, p0, w, e]
    linear_combination (α ^ 2 + 2 * α * β + β ^ 2 + 4 * a * b * γ ^ 2) * hxy'
  have hcomb_ne : ∀ {α β γ : K}, (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) → comb α β γ ≠ (0, 0, 0) := by
    intro α β γ hnz h0
    have hcr := vsmul_det3_eq_cramer p0 w e (comb α β γ)
    -- Compute each determinant directly:
    have hd1 : det3 (comb α β γ) w e = α * det3 p0 w e := by
      simp only [comb, det3, dot3, cross3, vadd, vsmul]; ring
    have hd2 : det3 p0 (comb α β γ) e = β * det3 p0 w e := by
      simp only [comb, det3, dot3, cross3, vadd, vsmul]; ring
    have hd3 : det3 p0 w (comb α β γ) = γ * det3 p0 w e := by
      simp only [comb, det3, dot3, cross3, vadd, vsmul]; ring
    rw [h0] at hd1 hd2 hd3
    have hz1 : α * det3 p0 w e = 0 := by simpa [det3, dot3] using hd1.symm
    have hz2 : β * det3 p0 w e = 0 := by simpa [det3, dot3, cross3] using hd2.symm
    have hz3 : γ * det3 p0 w e = 0 := by simpa [det3, dot3, cross3] using hd3.symm
    rcases hnz with hα | hβ | hγ
    · exact hα ((mul_eq_zero.mp hz1).resolve_right hdet_ne)
    · exact hβ ((mul_eq_zero.mp hz2).resolve_right hdet_ne)
    · exact hγ ((mul_eq_zero.mp hz3).resolve_right hdet_ne)
  -- Explicit bijection from `Option K` to the conic!
  let toPt : Option K → PG2Pt K
    | none => ⟨normVec (comb 0 1 0), (normVec_spec (hcomb_ne (Or.inr (Or.inl one_ne_zero)))).1⟩
    | some γ => ⟨normVec (comb 1 (-(a * b * γ ^ 2)) γ),
                  (normVec_spec (hcomb_ne (Or.inl one_ne_zero))).1⟩
  let Cset : Finset (PG2Pt K) := Finset.univ.filter (fun p : PG2Pt K =>
    a * p.1.1 ^ 2 + b * p.1.2.1 ^ 2 + c * p.1.2.2 ^ 2 = 0)
  have hmem : ∀ o : Option K, toPt o ∈ Cset := by
    intro o
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    cases o with
    | none =>
      obtain ⟨_, s, _, hsm⟩ := normVec_spec (hcomb_ne (Or.inr (Or.inl one_ne_zero)))
      change a * (normVec (comb 0 1 0)).1 ^ 2 + b * (normVec (comb 0 1 0)).2.1 ^ 2 +
        c * (normVec (comb 0 1 0)).2.2 ^ 2 = 0
      rw [hsm]
      have hf := hform 0 1 0
      simp only [vsmul]
      linear_combination s ^ 2 * hf
    | some γ =>
      obtain ⟨_, s, _, hsm⟩ := normVec_spec (hcomb_ne (Or.inl one_ne_zero))
      change a * (normVec (comb 1 (-(a * b * γ ^ 2)) γ)).1 ^ 2 +
        b * (normVec (comb 1 (-(a * b * γ ^ 2)) γ)).2.1 ^ 2 +
        c * (normVec (comb 1 (-(a * b * γ ^ 2)) γ)).2.2 ^ 2 = 0
      rw [hsm]
      have hf := hform 1 (-(a * b * γ ^ 2)) γ
      simp only [vsmul]
      linear_combination s ^ 2 * hf
  have hinj : Function.Injective toPt := by
    intro o1 o2 heq
    have hval : (toPt o1).1 = (toPt o2).1 := congrArg Subtype.val heq
    cases o1 with
    | none =>
      cases o2 with
      | none => rfl
      | some γ =>
        exfalso
        have hcr := (normVec_eq_iff_cross3_zero (hcomb_ne (Or.inr (Or.inl one_ne_zero)))
          (hcomb_ne (Or.inl one_ne_zero))).mp hval
        rcases (cross3_eq_zero_iff_smul (hcomb_ne (Or.inr (Or.inl one_ne_zero)))).mp hcr with ⟨s, hs⟩
        have hd1 : det3 (comb 1 (-(a * b * γ ^ 2)) γ) w e = 1 * det3 p0 w e := by
          simp only [comb, det3, dot3, cross3, vadd, vsmul]; ring
        rw [hs] at hd1
        have hz : det3 (vsmul s (comb 0 1 0)) w e = 0 := by
          simp only [comb, det3, dot3, cross3, vadd, vsmul]; ring
        rw [hz, one_mul] at hd1
        exact hdet_ne hd1.symm
    | some γ1 =>
      cases o2 with
      | none =>
        exfalso
        have hcr := (normVec_eq_iff_cross3_zero (hcomb_ne (Or.inl one_ne_zero))
          (hcomb_ne (Or.inr (Or.inl one_ne_zero)))).mp hval
        rcases (cross3_eq_zero_iff_smul (hcomb_ne (Or.inl one_ne_zero))).mp hcr with ⟨s, hs⟩
        have hd1 : det3 (comb 0 1 0) w e = 0 := by
          simp only [comb, det3, dot3, cross3, vadd, vsmul]; ring
        rw [hs] at hd1
        have hsc : det3 (vsmul s (comb 1 (-(a * b * γ1 ^ 2)) γ1)) w e = s * det3 p0 w e := by
          simp only [comb, det3, dot3, cross3, vadd, vsmul]; ring
        rw [hsc] at hd1
        have hs0 : s = 0 := (mul_eq_zero.mp hd1).resolve_right hdet_ne
        rw [hs0] at hs
        exact hcomb_ne (Or.inr (Or.inl one_ne_zero)) (by simpa [vsmul] using hs)
      | some γ2 =>
        have hcr := (normVec_eq_iff_cross3_zero (hcomb_ne (Or.inl one_ne_zero))
          (hcomb_ne (Or.inl one_ne_zero))).mp hval
        rcases (cross3_eq_zero_iff_smul (hcomb_ne (Or.inl one_ne_zero))).mp hcr with ⟨s, hs⟩
        have hd1 : det3 (comb 1 (-(a * b * γ2 ^ 2)) γ2) w e = det3 p0 w e := by
          simp only [comb, det3, dot3, cross3, vadd, vsmul]; ring
        rw [hs] at hd1
        have hsc1 : det3 (vsmul s (comb 1 (-(a * b * γ1 ^ 2)) γ1)) w e = s * det3 p0 w e := by
          simp only [comb, det3, dot3, cross3, vadd, vsmul]; ring
        rw [hsc1] at hd1
        have hs1 : s = 1 := mul_right_cancel₀ hdet_ne (by linear_combination hd1)
        subst hs1
        have hd3 : det3 p0 w (comb 1 (-(a * b * γ2 ^ 2)) γ2) = γ2 * det3 p0 w e := by
          simp only [comb, det3, dot3, cross3, vadd, vsmul]; ring
        rw [hs] at hd3
        have hsc3 : det3 p0 w (vsmul 1 (comb 1 (-(a * b * γ1 ^ 2)) γ1)) = γ1 * det3 p0 w e := by
          simp only [comb, det3, dot3, cross3, vadd, vsmul]; ring
        rw [hsc3] at hd3
        exact congrArg Option.some (mul_right_cancel₀ hdet_ne hd3)
  have hsurj : ∀ p ∈ Cset, ∃ o : Option K, toPt o = p := by
    intro p hp
    have hq0 : a * p.1.1 ^ 2 + b * p.1.2.1 ^ 2 + c * p.1.2.2 ^ 2 = 0 := (Finset.mem_filter.mp hp).2
    let α := det3 p.1 w e
    let β := det3 p0 p.1 e
    let γ := det3 p0 w p.1
    have hcr : vsmul (det3 p0 w e) p.1 = comb α β γ := vsmul_det3_eq_cramer p0 w e p.1
    have hf : -4 * c * (α * β + a * b * γ ^ 2) = 0 := by
      rw [← hform α β γ, ← hcr]
      simp only [vsmul]
      linear_combination (det3 p0 w e) ^ 2 * hq0
    have h4c : (-4 * c : K) ≠ 0 := by
      rw [← hdet]; exact hdet_ne
    have hrel : α * β + a * b * γ ^ 2 = 0 := (mul_eq_zero.mp hf).resolve_left h4c
    by_cases hα : α = 0
    · have hγ0 : γ = 0 := by
        rw [hα, zero_mul, zero_add] at hrel
        have hγ2 : γ ^ 2 = 0 := (mul_eq_zero.mp hrel).resolve_left (mul_ne_zero ha hb)
        exact eq_zero_of_pow_eq_zero hγ2
      have hβ0 : β ≠ 0 := by
        intro hβ
        have : vsmul (det3 p0 w e) p.1 = (0, 0, 0) := by
          rw [hcr, hα, hβ, hγ0]; simp [comb, vsmul, vadd]
        apply isPG2Rep_ne_zero p.2
        rcases p with ⟨⟨p1, p2, p3⟩, _⟩
        simp only [vsmul, Prod.mk.injEq] at this ⊢
        exact ⟨(mul_eq_zero.mp this.1).resolve_left hdet_ne,
               (mul_eq_zero.mp this.2.1).resolve_left hdet_ne,
               (mul_eq_zero.mp this.2.2).resolve_left hdet_ne⟩
      refine ⟨none, Subtype.ext ?_⟩
      change normVec (comb 0 1 0) = p.1
      have hcomb_eq : comb α β γ = vsmul β (comb 0 1 0) := by
        rw [hα, hγ0]; simp [comb, vsmul, vadd]
      rw [← normVec_of_isPG2Rep p.2, ← normVec_vsmul hdet_ne (isPG2Rep_ne_zero p.2),
        hcr, hcomb_eq, normVec_vsmul hβ0 (hcomb_ne (Or.inr (Or.inl one_ne_zero)))]
    · let g := α⁻¹ * γ
      have hβ_eq : β = -(a * b * g ^ 2) * α := by
        dsimp only [g]
        have h1 : α * β = -(a * b * γ ^ 2) := by linear_combination hrel
        have h2' : -(a * b * (α⁻¹ * γ) ^ 2) * α = -(a * b * γ ^ 2) * α⁻¹ := by
          field_simp [hα]
        rw [h2']; field_simp [hα]; linear_combination h1
      refine ⟨some g, Subtype.ext ?_⟩
      change normVec (comb 1 (-(a * b * g ^ 2)) g) = p.1
      have hcomb_eq : comb α β γ = vsmul α (comb 1 (-(a * b * g ^ 2)) g) := by
        have hγ_eq : γ = α * g := by simp [g, mul_inv_cancel_left₀ hα]
        rw [hβ_eq, hγ_eq]
        rcases p0 with ⟨p1, p2, p3⟩; rcases w with ⟨w1, w2, w3⟩; rcases e with ⟨e1, e2, e3⟩
        simp only [comb, vadd, vsmul, Prod.mk.injEq]
        exact ⟨by ring, by ring, by ring⟩
      rw [← normVec_of_isPG2Rep p.2, ← normVec_vsmul hdet_ne (isPG2Rep_ne_zero p.2),
        hcr, hcomb_eq, normVec_vsmul hα (hcomb_ne (Or.inl one_ne_zero))]
  have him : Finset.univ.image toPt = Cset := by
    ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨o, ho⟩ => ho ▸ hmem o, hsurj p⟩
  change Cset.card = Fintype.card K + 1
  rw [← him, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_option]

/-- **Headline Theorem 1 (`card_nonIsoPt`):**
For every odd-characteristic finite field `K` (`ringChar K ≠ 2`), the non-isotropic conic
complement `NonIsoPt K = PG(2, K) \ C` has exact cardinality `(Fintype.card K) ^ 2`. -/
theorem card_nonIsoPt
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hchar : ringChar K ≠ 2) :
    Fintype.card (NonIsoPt K) = (Fintype.card K) ^ 2 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let iso : Finset (PG2Pt K) := Finset.univ.filter (fun p : PG2Pt K => Q3 p.1 = 0)
  let noniso : Finset (PG2Pt K) := Finset.univ.filter (fun p : PG2Pt K => Q3 p.1 ≠ 0)
  have hiso : iso.card = Fintype.card K + 1 := by
    rw [← card_diagConic (K := K) h2 one_ne_zero one_ne_zero one_ne_zero]
    congr 1; ext p
    dsimp only [iso]
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Q3, dot3, one_mul, sq]
  have hdisj : Disjoint iso noniso := Finset.disjoint_left.mpr fun p h1 h2 =>
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : iso ∪ noniso = Finset.univ := by
    ext p; simp only [Finset.mem_union, iso, noniso, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact em _
  have hsum : iso.card + noniso.card = (Fintype.card K) ^ 2 + Fintype.card K + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_PG2Pt]
  have hequiv : NonIsoPt K ≃ {p : PG2Pt K // Q3 p.1 ≠ 0} :=
    { toFun := fun ⟨v, h1, h2⟩ => ⟨⟨v, h1⟩, h2⟩
      invFun := fun ⟨⟨v, h1⟩, h2⟩ => ⟨v, h1, h2⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  rw [Fintype.card_congr hequiv, Fintype.card_subtype]
  change noniso.card = (Fintype.card K) ^ 2
  omega

omit [Fintype K] in
/-- Every non-isotropic point `u` admits an orthogonal basis `(u, e1, e2)` of non-isotropic vectors
(since `u^\perp` is a 2D non-degenerate subspace containing at least one non-isotropic vector). -/
lemma exists_orth_basis_of_nonIso (h2 : (2 : K) ≠ 0) (u : NonIsoPt K) :
    ∃ e1 e2 : NonIsoPt K,
      dot3 u.1 e1.1 = 0 ∧ dot3 u.1 e2.1 = 0 ∧ dot3 e1.1 e2.1 = 0 := by
  -- Pick two vectors spanning `u^\perp`; at least one linear combination is non-isotropic!
  rcases u with ⟨⟨u1, u2, u3⟩, hu_rep, hu_q⟩
  -- Pick a vector `a ≠ 0` orthogonal to `u`!
  have hex_orth : ∃ a : Vec3 K, dot3 (u1, u2, u3) a = 0 ∧ Q3 a ≠ 0 := by
    have h1 : ∃ a b : Vec3 K, dot3 (u1, u2, u3) a = 0 ∧ dot3 (u1, u2, u3) b = 0 ∧
        cross3 a b ≠ (0, 0, 0) := by
      rcases hu_rep with h1 | ⟨h1, h2'⟩ | ⟨h1, h2', h3⟩
      · dsimp only at h1; subst h1
        refine ⟨(-u2, 1, 0), (-u3, 0, 1), by simp [dot3], by simp [dot3], ?_⟩
        intro hcr
        have h1' := congrArg Prod.fst hcr
        simp [cross3] at h1'
      · dsimp only at h1 h2'; subst h1; subst h2'
        refine ⟨(1, 0, 0), (0, -u3, 1), by simp [dot3], by simp [dot3], ?_⟩
        intro hcr
        have h2'' := congrArg (fun v : Vec3 K => v.2.1) hcr
        simp [cross3] at h2''
      · dsimp only at h1 h2' h3; subst h1; subst h2'; subst h3
        refine ⟨(1, 0, 0), (0, 1, 0), by simp [dot3], by simp [dot3], ?_⟩
        intro hcr
        have h3' := congrArg (fun v : Vec3 K => v.2.2) hcr
        simp [cross3] at h3'
    rcases h1 with ⟨a, b, ha, hb, hcr⟩
    by_cases hqa : Q3 a ≠ 0
    · exact ⟨a, ha, hqa⟩
    · push Not at hqa
      by_cases hqb : Q3 b ≠ 0
      · exact ⟨b, hb, hqb⟩
      · push Not at hqb
        refine ⟨vadd a b, by rw [dot3_vadd_right, ha, hb, add_zero], ?_⟩
        rw [Q3_vadd, hqa, hqb, zero_add, add_zero]
        intro h0
        have hab : dot3 a b = 0 := (mul_eq_zero.mp h0).resolve_left h2
        -- Then `a × b` is proportional to `u`, yet `Q3 (a × b) = Q3 a * Q3 b - (a·b)^2 = 0`!
        have hqcr : Q3 (cross3 a b) = 0 := by rw [Q3_cross3, hqa, hqb, hab]; ring
        -- Since `a ⊥ u` and `b ⊥ u`, `u` is proportional to `a × b`!
        have hcu : cross3 (cross3 a b) (u1, u2, u3) = (0, 0, 0) := by
          rw [cross3_anticomm, cross3_cross3, hb, ha]
          simp [vsmul, vsub]
        rcases (cross3_eq_zero_iff_smul hcr).mp hcu with ⟨c, hc⟩
        apply hu_q
        rw [hc, Q3_vsmul, hqcr, mul_zero]
  rcases hex_orth with ⟨a, ha, hqa⟩
  let e1 := mkNonIso a hqa
  have h1 : dot3 (u1, u2, u3) e1.1 = 0 := by
    rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact ha
  have hq2 : Q3 (cross3 (u1, u2, u3) e1.1) ≠ 0 := by
    rw [Q3_cross3_of_orth h1]
    exact mul_ne_zero hu_q e1.2.2
  let e2 := mkNonIso (cross3 (u1, u2, u3) e1.1) hq2
  refine ⟨e1, e2, h1, ?_, ?_⟩
  · rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_left _ _
  · rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_right _ _

/-- Exact count of isotropic, exterior, and interior points on the polar line `u^\perp` of ANY
`u ∈ NonIsoPt K`:
- If `IsInterior u`: `|polarLine u| = q + 1`, `N_ext = (q + 1)/2`, `N_int = (q + 1)/2`.
- If `IsExterior u`: `|polarLine u| = q - 1`, `N_ext = (q - 1)/2`, `N_int = (q - 1)/2`. -/
lemma polarLine_counts (h2 : (2 : K) ≠ 0) (u : NonIsoPt K) :
    (IsInterior u →
      (polarLine u).card = Fintype.card K + 1 ∧
      2 * ((polarLine u).filter (fun v => IsExterior v)).card = Fintype.card K + 1 ∧
      2 * ((polarLine u).filter (fun v => IsInterior v)).card = Fintype.card K + 1) ∧
    (IsExterior u →
      (polarLine u).card = Fintype.card K - 1 ∧
      2 * ((polarLine u).filter (fun v => IsExterior v)).card = Fintype.card K - 1 ∧
      2 * ((polarLine u).filter (fun v => IsInterior v)).card = Fintype.card K - 1) := by
  classical
  obtain ⟨e1, e2, hu1, hu2, h12⟩ := exists_orth_basis_of_nonIso h2 u
  set d0 := Q3 u.1
  set d1 := Q3 e1.1
  set d2 := Q3 e2.1
  have hd0 : d0 ≠ 0 := u.2.2
  have hd1 : d1 ≠ 0 := e1.2.2
  have hd2 : d2 ≠ 0 := e2.2.2
  have hdet_sq : IsSquare (d0 * d1 * d2) :=
    ⟨det3 u.1 e1.1 e2.1, (det3_sq_of_orth hu1 hu2 h12).symm.trans (sq _)⟩
  -- `-d0` is a square iff `-d1 * d2` is a square iff `-(d1 / d2)` is a square!
  have hsq_equiv : IsSquare (-d0) ↔ IsSquare (-(d1 / d2)) := by
    have hmul : (-d0) * (-(d1 / d2)) = (d0 * d1 * d2) * (d2⁻¹ * d2⁻¹) := by field_simp [hd2]
    have hsq_rhs : IsSquare ((d0 * d1 * d2) * (d2⁻¹ * d2⁻¹)) := by
      rcases hdet_sq with ⟨r, hr⟩
      exact ⟨r * d2⁻¹, by rw [hr]; ring⟩
    have h1 := (isSquare_mul_iff h2 (neg_ne_zero.mpr hd0) (neg_ne_zero.mpr (div_ne_zero hd1 hd2))).mp
      (hmul ▸ hsq_rhs)
    exact h1
  -- Parameterize ALL `q + 1` projective points of `u^\perp` by `Option K`:
  -- `none ↦ e2`, `some t ↦ normVec (e1 + t • e2)`!
  let vOf : Option K → Vec3 K
    | none => e2.1
    | some t => vadd e1.1 (vsmul t e2.1)
  have hvOf_orth : ∀ o : Option K, dot3 u.1 (vOf o) = 0 := by
    intro o; cases o with
    | none => exact hu2
    | some t => dsimp only [vOf]; rw [dot3_vadd_right, dot3_vsmul_right, hu1, hu2]; ring
  have hvOf_Q : ∀ o : Option K, Q3 (vOf o) = match o with | none => d2 | some t => d1 + d2 * t ^ 2 := by
    intro o; cases o with
    | none => rfl
    | some t =>
      simp only [vOf, Q3_vadd, dot3_vsmul_right, h12, Q3_vsmul]
      change d1 + 2 * (t * 0) + t * t * d2 = d1 + d2 * t ^ 2; ring
  have hvOf_ne : ∀ o : Option K, vOf o ≠ (0, 0, 0) := by
    intro o; cases o with
    | none => exact isPG2Rep_ne_zero e2.2.1
    | some t =>
      intro h0
      have hd := congrArg (dot3 e1.1) h0
      rw [dot3_vadd_right, dot3_vsmul_right, h12] at hd
      simp only [dot3, mul_zero, add_zero] at hd
      exact hd1 (by simpa [d1, Q3, dot3] using hd)
  -- `normVec (vOf o)` is injective and surjects onto `{p : PG2Pt K // dot3 u.1 p.1 = 0}`!
  have hvOf_inj : ∀ o1 o2 : Option K, normVec (vOf o1) = normVec (vOf o2) → o1 = o2 := by
    intro o1 o2 heq
    have hcr := (normVec_eq_iff_cross3_zero (hvOf_ne o1) (hvOf_ne o2)).mp heq
    rcases (cross3_eq_zero_iff_smul (hvOf_ne o1)).mp hcr with ⟨c, hc⟩
    cases o1 with
    | none =>
      cases o2 with
      | none => rfl
      | some t =>
        exfalso
        have hdot := congrArg (dot3 e1.1) hc
        rw [dot3_vadd_right, dot3_vsmul_right, dot3_vsmul_right, h12] at hdot
        simp only [mul_zero, add_zero] at hdot
        exact hd1 hdot
    | some t1 =>
      cases o2 with
      | none =>
        exfalso
        have hdot := congrArg (dot3 e1.1) hc
        rw [dot3_vsmul_right, dot3_vadd_right, dot3_vsmul_right, h12] at hdot
        simp only [mul_zero, add_zero] at hdot
        have hc0 : c = 0 := (mul_eq_zero.mp hdot.symm).resolve_right hd1
        rw [hc0] at hc
        exact isPG2Rep_ne_zero e2.2.1 (by simpa [vsmul] using hc)
      | some t2 =>
        have hdot1 := congrArg (dot3 e1.1) hc
        dsimp only [vOf] at hdot1
        rw [dot3_vadd_right, dot3_vsmul_right, dot3_vsmul_right, dot3_vadd_right,
          dot3_vsmul_right, h12] at hdot1
        simp only [mul_zero, add_zero] at hdot1
        have hc1 : c = 1 := mul_right_cancel₀ hd1 (by
          change c * dot3 e1.1 e1.1 = 1 * dot3 e1.1 e1.1; linear_combination -hdot1)
        subst hc1
        have hdot2 := congrArg (dot3 e2.1) hc
        dsimp only [vOf] at hdot2
        rw [dot3_vadd_right, dot3_vsmul_right, dot3_vsmul_right, dot3_vadd_right,
          dot3_vsmul_right, dot3_comm e2.1 e1.1, h12] at hdot2
        simp only [zero_add, one_mul] at hdot2
        exact congrArg Option.some (mul_right_cancel₀ hd2 hdot2.symm)
  have hvOf_surj : ∀ p : NonIsoPt K, p ∈ polarLine u → ∃ o : Option K, normVec (vOf o) = p.1 := by
    intro p hp
    have hup : dot3 u.1 p.1 = 0 := (mem_polarLine_iff u p).mp hp
    have hexp := orth_basis_expand hu1 hu2 h12 hd0 hd1 hd2 p.1
    rw [dot3_comm p.1 u.1, hup, zero_div] at hexp
    set c1 := dot3 p.1 e1.1 / d1
    set c2 := dot3 p.1 e2.1 / d2
    have hp_eq : p.1 = vadd (vsmul c1 e1.1) (vsmul c2 e2.1) := by
      rw [hexp]; simp [vsmul, vadd]
    by_cases hc1 : c1 = 0
    · have hc2 : c2 ≠ 0 := fun hc2 => isPG2Rep_ne_zero p.2.1 (by rw [hp_eq, hc1, hc2]; simp [vsmul, vadd])
      refine ⟨none, ?_⟩
      rw [← normVec_of_isPG2Rep p.2.1, hp_eq, hc1]
      have : vadd (vsmul (0 : K) e1.1) (vsmul c2 e2.1) = vsmul c2 e2.1 := by simp [vsmul, vadd]
      rw [this, normVec_vsmul hc2 (isPG2Rep_ne_zero e2.2.1)]
    · refine ⟨some (c1⁻¹ * c2), ?_⟩
      rw [← normVec_of_isPG2Rep p.2.1, hp_eq]
      have hsc : vadd (vsmul c1 e1.1) (vsmul c2 e2.1) = vsmul c1 (vOf (some (c1⁻¹ * c2))) := by
        rcases e1 with ⟨⟨a1, a2, a3⟩, _, _⟩; rcases e2 with ⟨⟨b1, b2, b3⟩, _, _⟩
        simp only [vOf, vadd, vsmul, Prod.mk.injEq]
        refine ⟨by field_simp [hc1], by field_simp [hc1], by field_simp [hc1]⟩
      rw [hsc, normVec_vsmul hc1 (hvOf_ne (some (c1⁻¹ * c2)))]
  -- Map `S_good := {o : Option K | Q3 (vOf o) ≠ 0}` bijectively to `polarLine u`!
  let S_good : Finset (Option K) := Finset.univ.filter (fun o : Option K => Q3 (vOf o) ≠ 0)
  let S_iso : Finset (Option K) := Finset.univ.filter (fun o : Option K => Q3 (vOf o) = 0)
  let S_ext : Finset (Option K) := Finset.univ.filter (fun o : Option K => Q3 (vOf o) ≠ 0 ∧ IsSquare (-Q3 (vOf o)))
  let S_int : Finset (Option K) := Finset.univ.filter (fun o : Option K => Q3 (vOf o) ≠ 0 ∧ ¬ IsSquare (-Q3 (vOf o)))
  have hcard_good : (polarLine u).card = S_good.card := by
    refine Finset.card_bij (fun p _ => Classical.choose (hvOf_surj p (by assumption))) ?_ ?_ ?_
    · intro p hp
      have hspec := Classical.choose_spec (hvOf_surj p hp)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hq => ?_⟩
      obtain ⟨_, c, _, hsm⟩ := normVec_spec (hvOf_ne _)
      have : Q3 p.1 = 0 := by rw [← hspec, hsm, Q3_vsmul, hq, mul_zero]
      exact p.2.2 this
    · intro p1 hp1 p2 hp2 hEq
      have h1 := Classical.choose_spec (hvOf_surj p1 hp1)
      have h2' := Classical.choose_spec (hvOf_surj p2 hp2)
      exact Subtype.ext (by rw [← h1, hEq, h2'])
    · intro o ho
      have hqo : Q3 (vOf o) ≠ 0 := (Finset.mem_filter.mp ho).2
      let p := mkNonIso (vOf o) hqo
      have hp : p ∈ polarLine u := by
        rw [mem_polarLine_iff, dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]
        exact hvOf_orth o
      refine ⟨p, hp, ?_⟩
      exact hvOf_inj _ _ (Classical.choose_spec (hvOf_surj p hp))
  have hcard_ext : ((polarLine u).filter (fun v => IsExterior v)).card = S_ext.card := by
    refine Finset.card_bij (fun p hp => Classical.choose (hvOf_surj p (Finset.mem_filter.mp hp).1)) ?_ ?_ ?_
    · intro p hp
      have hpL := (Finset.mem_filter.mp hp).1
      have hpE : IsSquare (-Q3 p.1) := (Finset.mem_filter.mp hp).2
      have hspec := Classical.choose_spec (hvOf_surj p hpL)
      obtain ⟨_, c, hc, hsm⟩ := normVec_spec (hvOf_ne _)
      have hqo : Q3 (vOf (Classical.choose (hvOf_surj p hpL))) ≠ 0 := fun hq =>
        p.2.2 (by rw [← hspec, hsm, Q3_vsmul, hq, mul_zero])
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqo, ?_⟩
      rw [← hspec, hsm, Q3_vsmul, show -(c * c * Q3 (vOf _)) = c * c * (-Q3 (vOf _)) by ring] at hpE
      exact (isSquare_mul_sq_iff hc).mp hpE
    · intro p1 hp1 p2 hp2 hEq
      have h1 := Classical.choose_spec (hvOf_surj p1 (Finset.mem_filter.mp hp1).1)
      have h2' := Classical.choose_spec (hvOf_surj p2 (Finset.mem_filter.mp hp2).1)
      exact Subtype.ext (by rw [← h1, hEq, h2'])
    · intro o ho
      rcases (Finset.mem_filter.mp ho).2 with ⟨hqo, hsqo⟩
      let p := mkNonIso (vOf o) hqo
      have hpL : p ∈ polarLine u := by
        rw [mem_polarLine_iff, dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]
        exact hvOf_orth o
      have hpE : IsExterior p := (Q3_mkNonIso_isSquare_iff (vOf o) hqo).mpr hsqo
      refine ⟨p, Finset.mem_filter.mpr ⟨hpL, hpE⟩, ?_⟩
      exact hvOf_inj _ _ (Classical.choose_spec (hvOf_surj p hpL))
  have hpart_ext_int : ((polarLine u).filter (fun v => IsExterior v)).card +
      ((polarLine u).filter (fun v => IsInterior v)).card = (polarLine u).card := by
    have h := card_filter_add_card_filter_not' (polarLine u) IsExterior
    have hsub : (polarLine u).filter (fun v => IsInterior v) = (polarLine u).filter (fun v => ¬ IsExterior v) := by
      ext v; rw [Finset.mem_filter, Finset.mem_filter]; rfl
    rw [hsub]; exact h
  -- Now relate `2 * S_ext.card + S_iso.card` to `card_diagConic (d1, d2, 1) = q + 1`!
  have hconic := card_diagConic (K := K) h2 hd1 hd2 one_ne_zero
  -- Partition `C = {p : PG2Pt K | d1*x² + d2*y² + z² = 0}` into `z = 0` (`S_iso`) and `z ≠ 0` (`2 * S_ext`)!
  let Ccon : Finset (PG2Pt K) := Finset.univ.filter (fun p : PG2Pt K =>
    d1 * p.1.1 ^ 2 + d2 * p.1.2.1 ^ 2 + 1 * p.1.2.2 ^ 2 = 0)
  let C0 : Finset (PG2Pt K) := Ccon.filter (fun p : PG2Pt K => p.1.2.2 = 0)
  let C1 : Finset (PG2Pt K) := Ccon.filter (fun p : PG2Pt K => p.1.2.2 ≠ 0)
  have hCsplit : C0.card + C1.card = Fintype.card K + 1 := by
    rw [← hconic]
    exact card_filter_add_card_filter_not' Ccon (fun p : PG2Pt K => p.1.2.2 = 0)
  -- Bijection `S_iso ≃ C0`: `o ↦ [x : y : 0]` where `none ↦ (0, 1, 0)` (impossible since `d2 ≠ 0`), `some t ↦ (1, t, 0)`!
  have hC0_card : C0.card = S_iso.card := by
    refine Finset.card_bij (fun p _ => some p.1.2.1) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpC, hpz⟩
      have hq : d1 * p.1.1 ^ 2 + d2 * p.1.2.1 ^ 2 = 0 := by
        have := (Finset.mem_filter.mp hpC).2; rw [hpz] at this; linear_combination this
      have hp1 : p.1.1 = 1 := by
        rcases p.2 with h1 | ⟨h1, h2'⟩ | ⟨h1, _, h3⟩
        · exact h1
        · exfalso; rw [h1, h2'] at hq; simp at hq; exact hd2 hq
        · exfalso; exact one_ne_zero (h3.symm.trans hpz)
      rw [hp1] at hq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hvOf_Q (some p.1.2.1)]; linear_combination hq
    · intro p1 hp1 p2 hp2 hEq
      have hy : p1.1.2.1 = p2.1.2.1 := Option.some.inj hEq
      have hz1 : p1.1.2.2 = 0 := (Finset.mem_filter.mp hp1).2
      have hz2 : p2.1.2.2 = 0 := (Finset.mem_filter.mp hp2).2
      have h1_1 : p1.1.1 = 1 := by
        have hq := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
        rcases p1.2 with h | ⟨h1, h2'⟩ | ⟨_, _, h3⟩
        · exact h
        · exfalso; rw [h1, h2', hz1] at hq; simp at hq; exact hd2 hq
        · exfalso; exact one_ne_zero (h3.symm.trans hz1)
      have h2_1 : p2.1.1 = 1 := by
        have hq := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2
        rcases p2.2 with h | ⟨h1, h2'⟩ | ⟨_, _, h3⟩
        · exact h
        · exfalso; rw [h1, h2', hz2] at hq; simp at hq; exact hd2 hq
        · exfalso; exact one_ne_zero (h3.symm.trans hz2)
      apply Subtype.ext
      rcases p1 with ⟨⟨a1, b1, c1⟩, _⟩; rcases p2 with ⟨⟨a2, b2, c2⟩, _⟩
      simp only [Prod.mk.injEq] at h1_1 h2_1 hy hz1 hz2 ⊢
      exact ⟨h1_1.trans h2_1.symm, hy, hz1.trans hz2.symm⟩
    · intro o ho
      have hqo : Q3 (vOf o) = 0 := (Finset.mem_filter.mp ho).2
      cases o with
      | none => exfalso; rw [hvOf_Q none] at hqo; exact hd2 hqo
      | some t =>
        rw [hvOf_Q (some t)] at hqo
        refine ⟨⟨(1, t, 0), Or.inl rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩, rfl⟩
        linear_combination hqo
  -- `C1` maps 2-to-1 onto `S_ext` via `(x, y, z) ↦ if x = 0 then none else some (x⁻¹ * y)`!
  have hC1_card : C1.card = 2 * S_ext.card := by
    let proj : PG2Pt K → Option K := fun p => if p.1.1 = 0 then none else some (p.1.1⁻¹ * p.1.2.1)
    have hmaps : ∀ p ∈ C1, proj p ∈ S_ext := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpC, hpz⟩
      have hq : d1 * p.1.1 ^ 2 + d2 * p.1.2.1 ^ 2 + p.1.2.2 ^ 2 = 0 := by
        have := (Finset.mem_filter.mp hpC).2; linear_combination this
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases hx : p.1.1 = 0
      · simp only [proj, hx, ↓reduceIte, hvOf_Q]
        refine ⟨hd2, ?_⟩
        rw [hx] at hq
        have hy0 : p.1.2.1 ≠ 0 := fun hy => hpz (eq_zero_of_pow_eq_zero (n := 2) (by rw [hy] at hq; linear_combination hq))
        refine ⟨p.1.2.2 * p.1.2.1⁻¹, ?_⟩
        field_simp [hy0]; linear_combination -hq
      · simp only [proj, hx, ↓reduceIte, hvOf_Q]
        have hval : -(d1 + d2 * (p.1.1⁻¹ * p.1.2.1) ^ 2) = (p.1.2.2 * p.1.1⁻¹) * (p.1.2.2 * p.1.1⁻¹) := by
          field_simp [hx]; linear_combination -hq
        refine ⟨?_, ⟨p.1.2.2 * p.1.1⁻¹, hval⟩⟩
        intro h0
        have hsq0 : (p.1.2.2 * p.1.1⁻¹) * (p.1.2.2 * p.1.1⁻¹) = 0 := by rw [← hval, h0, neg_zero]
        exact mul_ne_zero hpz (inv_ne_zero hx) ((mul_eq_zero.mp hsq0).elim id id)
    have hfib : ∀ o ∈ S_ext, (C1.filter (fun p => proj p = o)).card = 2 := by
      intro o ho
      rcases (Finset.mem_filter.mp ho).2 with ⟨hqo, ⟨r, hr⟩⟩
      have hr0 : r ≠ 0 := fun hr0 => hqo (by rw [hr0, mul_zero] at hr; exact neg_eq_zero.mp hr)
      have hr_ne : r ≠ -r := fun h => (mul_eq_zero.mp (show (2 : K) * r = 0 by linear_combination h)).elim h2 hr0
      cases o with
      | none =>
        rw [hvOf_Q none] at hr
        dsimp only at hr
        let pA : PG2Pt K := ⟨(0, 1, r), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        let pB : PG2Pt K := ⟨(0, 1, -r), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        have hAB : pA ≠ pB := fun h => hr_ne (congrArg (fun p : PG2Pt K => p.1.2.2) h)
        have hset : C1.filter (fun p => proj p = none) = {pA, pB} := by
          ext p
          simp only [Finset.mem_filter, C1, Ccon, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hq, hpz⟩, hpr⟩
            have hx0 : p.1.1 = 0 := by
              by_contra hx; simp [proj, hx] at hpr
            have hy1 : p.1.2.1 = 1 := by
              rcases p.2 with h1 | ⟨_, h2'⟩ | ⟨_, h2', h3⟩
              · exact absurd (hx0.symm.trans h1) zero_ne_one
              · exact h2'
              · exfalso; rw [hx0, h2', h3] at hq; simp at hq
            have hz_sq : p.1.2.2 ^ 2 = r ^ 2 := by
              rw [hx0, hy1] at hq; linear_combination hq + hr
            have hfac : (p.1.2.2 - r) * (p.1.2.2 + r) = 0 := by linear_combination hz_sq
            rcases mul_eq_zero.mp hfac with h1 | h2'
            · refine Or.inl (Subtype.ext ?_)
              rcases p with ⟨⟨a, b, c⟩, _⟩; simp only [pA, Prod.mk.injEq] at hx0 hy1 h1 ⊢
              exact ⟨hx0, hy1, sub_eq_zero.mp h1⟩
            · refine Or.inr (Subtype.ext ?_)
              rcases p with ⟨⟨a, b, c⟩, _⟩; simp only [pB, Prod.mk.injEq] at hx0 hy1 h2' ⊢
              exact ⟨hx0, hy1, eq_neg_of_add_eq_zero_left h2'⟩
          · rintro (rfl | rfl)
            · exact ⟨⟨by simp only [pA]; linear_combination -hr, hr0⟩, by simp [proj, pA]⟩
            · exact ⟨⟨by simp only [pB]; linear_combination -hr, neg_ne_zero.mpr hr0⟩, by simp [proj, pB]⟩
        rw [hset, Finset.card_pair hAB]
      | some t =>
        rw [hvOf_Q (some t)] at hr
        dsimp only at hr
        let pA : PG2Pt K := ⟨(1, t, r), Or.inl rfl⟩
        let pB : PG2Pt K := ⟨(1, t, -r), Or.inl rfl⟩
        have hAB : pA ≠ pB := fun h => hr_ne (congrArg (fun p : PG2Pt K => p.1.2.2) h)
        have hset : C1.filter (fun p => proj p = some t) = {pA, pB} := by
          ext p
          simp only [Finset.mem_filter, C1, Ccon, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hq, _⟩, hpr⟩
            have hx_ne : p.1.1 ≠ 0 := by intro hx; simp [proj, hx] at hpr
            have hx1 : p.1.1 = 1 := by
              rcases p.2 with h1 | ⟨h1, _⟩ | ⟨h1, _, _⟩
              · exact h1
              · exact absurd h1 hx_ne
              · exact absurd h1 hx_ne
            have hyt : p.1.2.1 = t := by
              simp only [proj, hx1, one_ne_zero, ↓reduceIte, inv_one, one_mul, Option.some.injEq] at hpr
              exact hpr
            have hz_sq : p.1.2.2 ^ 2 = r ^ 2 := by
              rw [hx1, hyt] at hq; linear_combination hq + hr
            have hfac : (p.1.2.2 - r) * (p.1.2.2 + r) = 0 := by linear_combination hz_sq
            rcases mul_eq_zero.mp hfac with h1 | h2'
            · refine Or.inl (Subtype.ext ?_)
              rcases p with ⟨⟨a, b, c⟩, _⟩; simp only [pA, Prod.mk.injEq] at hx1 hyt h1 ⊢
              exact ⟨hx1, hyt, sub_eq_zero.mp h1⟩
            · refine Or.inr (Subtype.ext ?_)
              rcases p with ⟨⟨a, b, c⟩, _⟩; simp only [pB, Prod.mk.injEq] at hx1 hyt h2' ⊢
              exact ⟨hx1, hyt, eq_neg_of_add_eq_zero_left h2'⟩
          · rintro (rfl | rfl)
            · exact ⟨⟨by simp only [pA]; linear_combination -hr, hr0⟩, by simp [proj, pA]⟩
            · exact ⟨⟨by simp only [pB]; linear_combination -hr, neg_ne_zero.mpr hr0⟩, by simp [proj, pB]⟩
        rw [hset, Finset.card_pair hAB]
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hS_split : S_iso.card + S_good.card = Fintype.card K + 1 := by
    have h := card_filter_add_card_filter_not' (Finset.univ : Finset (Option K))
      (fun o : Option K => Q3 (vOf o) = 0)
    simpa [S_iso, S_good, Fintype.card_option] using h
  -- Compute `S_iso.card` explicitly: `0` if `IsInterior u`, `2` if `IsExterior u`!
  have hSiso_int : IsInterior u → S_iso.card = 0 := by
    intro hint
    apply Finset.card_eq_zero.mpr
    ext o
    simp only [S_iso, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    cases o with
    | none => rw [hvOf_Q none]; exact hd2
    | some t =>
      rw [hvOf_Q (some t)]; intro h0
      apply hint
      rw [hsq_equiv]
      refine ⟨t, ?_⟩
      field_simp [hd2]; linear_combination -h0
  have hSiso_ext : IsExterior u → S_iso.card = 2 := by
    intro hext
    rcases hsq_equiv.mp hext with ⟨r, hr⟩
    have hr0 : r ≠ 0 := fun hr0 => by
      rw [hr0, mul_zero] at hr
      exact neg_ne_zero.mpr (div_ne_zero hd1 hd2) hr
    have hr_ne : r ≠ -r := fun h => (mul_eq_zero.mp (show (2 : K) * r = 0 by linear_combination h)).elim h2 hr0
    have hset : S_iso = {some r, some (-r)} := by
      ext o
      simp only [S_iso, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      cases o with
      | none => simp [hvOf_Q, hd2]
      | some t =>
        simp only [hvOf_Q, Option.some.injEq]
        have heq : d1 + d2 * t ^ 2 = d2 * ((t - r) * (t + r)) := by
          have hr' : d1 = -d2 * (r * r) := by field_simp [hd2] at hr; linear_combination -hr
          rw [hr']; ring
        rw [heq, mul_eq_zero, or_iff_right hd2, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
    rw [hset, Finset.card_pair (fun h => hr_ne (Option.some.inj h))]
  constructor
  · intro hint
    have hi0 := hSiso_int hint
    omega
  · intro hext
    have hi2 := hSiso_ext hext
    omega

/-- Global count of interior and exterior points in `NonIsoPt K` (`2 * |Int| = q * (q - 1)`). -/
lemma card_interior_global (h2 : (2 : K) ≠ 0) :
    2 * (Finset.univ.filter (fun u : NonIsoPt K => IsInterior u)).card =
      Fintype.card K * (Fintype.card K - 1) := by
  classical
  -- Double count pairs `(u, v)` with `u ∈ NonIsoPt K`, `v ∈ polarLine u`, `IsInterior v`!
  -- Actually simpler: double count `{(u, v) : u ⊥ v}` where BOTH are non-isotropic!
  -- Sum over all `u`: `|Int|*(q+1) + |Ext|*(q-1)`, and also `|Int| + |Ext| = q^2`!
  -- Wait: double counting `(u, v)` gives `|Int|(q+1) + |Ext|(q-1) = ...` — we need an asymmetric count!
  -- Double count `{(u, v) | u ∈ Int, v ∈ polarLine u, v ∈ Ext}` vs `{(u, v) | v ∈ Ext, u ∈ polarLine v, u ∈ Int}`!
  -- LHS = `|Int| * (q + 1)/2`, RHS = `|Ext| * (q - 1)/2`!!
  -- Since `|Int| + |Ext| = q^2`, `|Int|*(q+1) = (q^2 - |Int|)*(q-1)` ⟹ `2*q*|Int| = q^2*(q-1)` ⟹ `2*|Int| = q*(q-1)`!!
  let I : Finset (NonIsoPt K) := Finset.univ.filter (fun u => IsInterior u)
  let E : Finset (NonIsoPt K) := Finset.univ.filter (fun u => IsExterior u)
  have hIE : I.card + E.card = (Fintype.card K) ^ 2 := by
    have h := card_filter_add_card_filter_not' (Finset.univ : Finset (NonIsoPt K)) IsExterior
    have htot := card_nonIsoPt K (ringChar_ne_two_of_two_ne_zero h2)
    rw [Finset.card_univ, htot] at h
    have hI : I = Finset.univ.filter (fun u : NonIsoPt K => ¬ IsExterior u) := by
      ext u; dsimp only [I]; rw [Finset.mem_filter, Finset.mem_filter]; rfl
    have hE : E = Finset.univ.filter IsExterior := by
      ext u; dsimp only [E]; rw [Finset.mem_filter]
    rw [hI, hE, add_comm]; exact h
  let pairs1 := I.biUnion (fun u => ((polarLine u).filter IsExterior).image (fun v => (u, v)))
  let pairs2 := E.biUnion (fun v => ((polarLine v).filter IsInterior).image (fun u => (u, v)))
  have hpeq : pairs1 = pairs2 := by
    ext ⟨u, v⟩
    simp only [pairs1, pairs2, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      I, E, Finset.mem_univ, true_and, mem_polarLine_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨u', hu', v', ⟨huv, hv'⟩, rfl, rfl⟩
      exact ⟨v', hv', u', ⟨by rwa [dot3_comm], hu'⟩, rfl, rfl⟩
    · rintro ⟨v', hv', u', ⟨hvu, hu'⟩, rfl, rfl⟩
      exact ⟨u', hu', v', ⟨by rwa [dot3_comm], hv'⟩, rfl, rfl⟩
  have hcard1 : 2 * pairs1.card = I.card * (Fintype.card K + 1) := by
    have hdisj : Set.PairwiseDisjoint (I : Set (NonIsoPt K))
        (fun u => ((polarLine u).filter IsExterior).image (fun v => (u, v))) := by
      intro u1 _ u2 _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => hne ?_
      rcases Finset.mem_image.mp hp1 with ⟨v1, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨v2, _, h⟩
      exact (congrArg Prod.fst h).symm
    rw [Finset.card_biUnion hdisj, Finset.mul_sum]
    have hterm : ∀ u ∈ I, 2 * (((polarLine u).filter IsExterior).image (fun v => (u, v))).card =
        Fintype.card K + 1 := fun u hu => by
      rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)]
      exact ((polarLine_counts h2 u).1 (Finset.mem_filter.mp hu).2).2.1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hcard2 : 2 * pairs2.card = E.card * (Fintype.card K - 1) := by
    have hdisj : Set.PairwiseDisjoint (E : Set (NonIsoPt K))
        (fun v => ((polarLine v).filter IsInterior).image (fun u => (u, v))) := by
      intro v1 _ v2 _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => hne ?_
      rcases Finset.mem_image.mp hp1 with ⟨u1, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨u2, _, h⟩
      exact (congrArg Prod.snd h).symm
    rw [Finset.card_biUnion hdisj, Finset.mul_sum]
    have hterm : ∀ v ∈ E, 2 * (((polarLine v).filter IsInterior).image (fun u => (u, v))).card =
        Fintype.card K - 1 := fun v hv => by
      rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
      exact ((polarLine_counts h2 v).2 (Finset.mem_filter.mp hv).2).2.2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hbal : I.card * (Fintype.card K + 1) = E.card * (Fintype.card K - 1) := by
    rw [← hcard1, hpeq, hcard2]
  have hq_pos : 1 ≤ Fintype.card K := Fintype.card_pos_iff.mpr ⟨0⟩
  have hmul : 2 * I.card * Fintype.card K = (Fintype.card K * (Fintype.card K - 1)) * Fintype.card K := by
    have h1 : I.card * (Fintype.card K + 1) + I.card * (Fintype.card K - 1) =
        (I.card + E.card) * (Fintype.card K - 1) := by rw [hbal]; ring
    have h2' : Fintype.card K + 1 + (Fintype.card K - 1) = 2 * Fintype.card K := by omega
    have h3 : I.card * (Fintype.card K + 1) + I.card * (Fintype.card K - 1) =
        I.card * (2 * Fintype.card K) := by rw [← mul_add, h2']
    rw [h3, hIE] at h1
    calc 2 * I.card * Fintype.card K = I.card * (2 * Fintype.card K) := by ring
      _ = (Fintype.card K) ^ 2 * (Fintype.card K - 1) := h1
      _ = (Fintype.card K * (Fintype.card K - 1)) * Fintype.card K := by ring
  exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

end ConicCounting

/-! ### Universal Nonlinear Ceiling & Linear Attainment on `symPG2Graph K` -/

section CeilingAndAttainment

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

private def stdE1 : NonIsoPt K := ⟨(1, 0, 0), Or.inl rfl, by simp [Q3, dot3]⟩
private def stdE2 : NonIsoPt K := ⟨(0, 1, 0), Or.inr (Or.inl ⟨rfl, rfl⟩), by simp [Q3, dot3]⟩
private def stdE3 : NonIsoPt K := ⟨(0, 0, 1), Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), by simp [Q3, dot3]⟩

private def stdBasis3 : Finset (NonIsoPt K) := {stdE1 K, stdE2 K, stdE3 K}

omit [Fintype K] in
private lemma card_stdBasis3 : (stdBasis3 K).card = 3 := by
  have h12 : stdE1 K ≠ stdE2 K := fun h => one_ne_zero (congrArg (fun p : NonIsoPt K => p.1.1) h)
  have h13 : stdE1 K ≠ stdE3 K := fun h => one_ne_zero (congrArg (fun p : NonIsoPt K => p.1.1) h)
  have h23 : stdE2 K ≠ stdE3 K := fun h => one_ne_zero (congrArg (fun p : NonIsoPt K => p.1.2.1) h)
  simp [stdBasis3, h12, h13, h23]

/-- **Headline Theorem 2 (`symPG2Graph_card_le`):**
For every odd-characteristic finite field `K` (`ringChar K ≠ 2`), every finite alphabet `S`, and
every (possibly nonlinear) locally recoverable code `C` on `symPG2Graph K`,
`C.card ≤ (Fintype.card S) ^ ((Fintype.card K) ^ 2 - 3)`. -/
theorem symPG2Graph_card_le
    (hchar : ringChar K ≠ 2)
    {S : Type*} [Fintype S] [DecidableEq S]
    (C : Finset (NonIsoPt K → S))
    (hrec : IsRecoverableCode (symPG2Graph K) C) :
    C.card ≤ (Fintype.card S) ^ ((Fintype.card K) ^ 2 - 3) := by
  let B : Finset (NonIsoPt K) := stdBasis3 K
  let U : Finset (NonIsoPt K) := Finset.univ \ B
  have hinj : Set.InjOn (fun c : NonIsoPt K → S => fun u : U => c u.1) (C : Set (NonIsoPt K → S)) := by
    intro c₁ hc₁ c₂ hc₂ hEq
    have hagU : ∀ u ∈ U, c₁ u = c₂ u := fun u hu => congrFun hEq ⟨u, hu⟩
    have hnb_sub : ∀ b ∈ B, ∀ u : NonIsoPt K, (symPG2Graph K).Adj b u → u ∈ U := by
      intro b hb u hadj
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huB => ?_⟩
      simp only [B, stdBasis3, Finset.mem_insert, Finset.mem_singleton] at hb huB
      rcases hb with rfl | rfl | rfl <;> rcases huB with rfl | rfl | rfl
      all_goals
        first
        | exact hadj.1 rfl
        | (apply hadj.2; simp [stdE1, stdE2, stdE3, dot3])
    have hagB : ∀ b ∈ B, c₁ b = c₂ b := fun b hb =>
      hrec b c₁ hc₁ c₂ hc₂ (fun u hadj => hagU u (hnb_sub b hb u hadj.symm))
    funext v
    by_cases hv : v ∈ B
    · exact hagB v hv
    · exact hagU v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
  calc C.card
      = (C.image (fun c : NonIsoPt K → S => fun u : U => c u.1)).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (U → S) := Finset.card_le_univ _
    _ = (Fintype.card S) ^ U.card := by rw [Fintype.card_fun, Fintype.card_coe]
    _ = (Fintype.card S) ^ ((Fintype.card K) ^ 2 - 3) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            card_nonIsoPt K hchar, card_stdBasis3 K]

/-- **Headline Theorem 3 (`symPG2Graph_linear_attainment`):**
For every odd-characteristic finite field `K` (`ringChar K ≠ 2`) and every `d : ℕ`, there exists a
linear locally recoverable code `C` over `Fin d → K` on `symPG2Graph K` attaining the exact ceiling
`C.card = (Fintype.card (Fin d → K)) ^ ((Fintype.card K) ^ 2 - 3)`. -/
theorem symPG2Graph_linear_attainment
    (hchar : ringChar K ≠ 2) (d : ℕ) :
    ∃ C : Finset (NonIsoPt K → (Fin d → K)),
      IsRecoverableCode (symPG2Graph K) C ∧
      C.card = (Fintype.card (Fin d → K)) ^ ((Fintype.card K) ^ 2 - 3) := by
  let B : Finset (NonIsoPt K) := stdBasis3 K
  let U : Finset (NonIsoPt K) := Finset.univ \ B
  let enc : (U → (Fin d → K)) → (NonIsoPt K → (Fin d → K)) := fun f v i =>
    if hv : v ∈ U then f ⟨v, hv⟩ i
    else if v = stdE1 K then -(∑ u : U, u.1.1.1 * f u i)
    else if v = stdE2 K then -(∑ u : U, u.1.1.2.1 * f u i)
    else -(∑ u : U, u.1.1.2.2 * f u i)
  have henc_inj : Function.Injective enc := by
    intro f₁ f₂ hEq
    funext ⟨u, hu⟩ i
    have := congrFun (congrFun hEq u) i
    simpa only [enc, hu, ↓reduceDIte] using this
  let C : Finset (NonIsoPt K → (Fin d → K)) := Finset.univ.image enc
  have hcardC : C.card = (Fintype.card (Fin d → K)) ^ ((Fintype.card K) ^ 2 - 3) := by
    rw [Finset.card_image_of_injective _ henc_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      card_nonIsoPt K hchar, card_stdBasis3 K]
  have h12 : stdE1 K ≠ stdE2 K := fun h => one_ne_zero (congrArg (fun p : NonIsoPt K => p.1.1) h)
  have h13 : stdE1 K ≠ stdE3 K := fun h => one_ne_zero (congrArg (fun p : NonIsoPt K => p.1.1) h)
  have h23 : stdE2 K ≠ stdE3 K := fun h => one_ne_zero (congrArg (fun p : NonIsoPt K => p.1.2.1) h)
  have hnotU : ∀ b ∈ B, b ∉ U := fun b hb hu => (Finset.mem_sdiff.mp hu).2 hb
  have he1_notU : stdE1 K ∉ U := hnotU _ (by simp [B, stdBasis3])
  have he2_notU : stdE2 K ∉ U := hnotU _ (by simp [B, stdBasis3])
  have he3_notU : stdE3 K ∉ U := hnotU _ (by simp [B, stdBasis3])
  have hsum_split : ∀ (g : NonIsoPt K → K),
      ∑ v : NonIsoPt K, g v = g (stdE1 K) + g (stdE2 K) + g (stdE3 K) + ∑ u : U, g u.1 := by
    intro g
    have hunion : (Finset.univ : Finset (NonIsoPt K)) = B ∪ U := by
      ext v; simp only [Finset.mem_union, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact ⟨fun _ => em (v ∈ B), fun _ => trivial⟩
    have hB : ∑ v ∈ B, g v = g (stdE1 K) + g (stdE2 K) + g (stdE3 K) := by
      simp only [B, stdBasis3, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        h12, h13, h23, or_self, not_false_eq_true, Finset.sum_singleton]
      ring
    rw [hunion, Finset.sum_union disjoint_sdiff_self_right, hB, ← Finset.sum_coe_sort U g]
  have hparity : ∀ (f : U → (Fin d → K)) (w : NonIsoPt K) (i : Fin d),
      ∑ v : NonIsoPt K, dot3 w.1 v.1 * enc f v i = 0 := by
    intro f w i
    have hp1 : ∑ v : NonIsoPt K, v.1.1 * enc f v i = 0 := by
      rw [hsum_split]
      have hv1 : enc f (stdE1 K) i = -(∑ u : U, u.1.1.1 * f u i) := by simp [enc, he1_notU]
      have hU : ∑ u : U, u.1.1.1 * enc f u.1 i = ∑ u : U, u.1.1.1 * f u i :=
        Finset.sum_congr rfl fun u _ => by simp [enc, u.2]
      rw [hv1, hU]; simp [stdE1, stdE2, stdE3]
    have hp2 : ∑ v : NonIsoPt K, v.1.2.1 * enc f v i = 0 := by
      rw [hsum_split]
      have hv2 : enc f (stdE2 K) i = -(∑ u : U, u.1.1.2.1 * f u i) := by
        simp [enc, he2_notU, h12.symm]
      have hU : ∑ u : U, u.1.1.2.1 * enc f u.1 i = ∑ u : U, u.1.1.2.1 * f u i :=
        Finset.sum_congr rfl fun u _ => by simp [enc, u.2]
      rw [hv2, hU]; simp [stdE1, stdE2, stdE3]
    have hp3 : ∑ v : NonIsoPt K, v.1.2.2 * enc f v i = 0 := by
      rw [hsum_split]
      have hv3 : enc f (stdE3 K) i = -(∑ u : U, u.1.1.2.2 * f u i) := by
        simp [enc, he3_notU, h13.symm, h23.symm]
      have hU : ∑ u : U, u.1.1.2.2 * enc f u.1 i = ∑ u : U, u.1.1.2.2 * f u i :=
        Finset.sum_congr rfl fun u _ => by simp [enc, u.2]
      rw [hv3, hU]; simp [stdE1, stdE2, stdE3]
    have hlin : ∑ v : NonIsoPt K, dot3 w.1 v.1 * enc f v i =
        w.1.1 * (∑ v : NonIsoPt K, v.1.1 * enc f v i) +
        w.1.2.1 * (∑ v : NonIsoPt K, v.1.2.1 * enc f v i) +
        w.1.2.2 * (∑ v : NonIsoPt K, v.1.2.2 * enc f v i) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by simp only [dot3]; ring
    rw [hlin, hp1, hp2, hp3]; simp
  refine ⟨C, ?_, hcardC⟩
  intro w c₁ hc₁ c₂ hc₂ hnb
  rcases Finset.mem_image.mp hc₁ with ⟨f₁, _, rfl⟩
  rcases Finset.mem_image.mp hc₂ with ⟨f₂, _, rfl⟩
  funext i
  have h1 := hparity f₁ w i
  have h2 := hparity f₂ w i
  have hdiff : ∑ v : NonIsoPt K, dot3 w.1 v.1 * (enc f₁ v i - enc f₂ v i) = 0 := by
    have : ∑ v : NonIsoPt K, dot3 w.1 v.1 * (enc f₁ v i - enc f₂ v i) =
        (∑ v : NonIsoPt K, dot3 w.1 v.1 * enc f₁ v i) - (∑ v : NonIsoPt K, dot3 w.1 v.1 * enc f₂ v i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => mul_sub _ _ _
    rw [this, h1, h2, sub_self]
  have hsingle : ∑ v : NonIsoPt K, dot3 w.1 v.1 * (enc f₁ v i - enc f₂ v i) =
      Q3 w.1 * (enc f₁ w i - enc f₂ w i) := by
    refine Finset.sum_eq_single w (fun v _ hvw => ?_) (fun h => absurd (Finset.mem_univ w) h)
    by_cases hdot : dot3 w.1 v.1 = 0
    · rw [hdot, zero_mul]
    · have hEq := congrFun (hnb v ⟨hvw, by rwa [dot3_comm]⟩) i
      rw [hEq, sub_self, mul_zero]
  rw [hsingle] at hdiff
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left w.2.2)

end CeilingAndAttainment

/-! ## Section 2: Closed-Form Zero-LP Polymatroid-to-Matroid Emergence -/

section DualPolymatroid

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Normalized dual polymatroid axioms induced by an optimal nonlinear code of size `|S|^(q² - 3)`
on `symPG2Graph K`. -/
structure IsSymPG2DualPoly (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (h : Finset (NonIsoPt K) → ℝ) : Prop where
  poly : IsPolymatroid h
  univ_eq : h Finset.univ = 3
  marg : ∀ (v : NonIsoPt K) (A : Finset (NonIsoPt K)),
    v ∉ A → (∀ u ∈ A, ¬ (symPG2Graph K).Adj v u) → h (insert v A) - h A = 1

lemma IsSymPG2DualPoly.le_three {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    (A : Finset (NonIsoPt K)) : h A ≤ 3 :=
  hh.univ_eq ▸ hh.poly.mono (Finset.subset_univ A)

lemma IsSymPG2DualPoly.singleton_eq_one {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    (v : NonIsoPt K) : h {v} = 1 := by
  have hm := hh.marg v ∅ (Finset.notMem_empty v) (fun _ hu => absurd hu (Finset.notMem_empty _))
  rw [hh.poly.empty_eq, sub_zero] at hm
  exact hm

lemma IsSymPG2DualPoly.insert_le_add_one {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    (v : NonIsoPt K) (A : Finset (NonIsoPt K)) : h (insert v A) ≤ h A + 1 := by
  have hs := hh.poly.submod A {v}
  have hu : A ∪ {v} = insert v A := by ext x; simp
  have hnn := hh.poly.nonneg (A ∩ {v})
  have hv1 := hh.singleton_eq_one v
  rw [hu] at hs
  linarith

lemma IsSymPG2DualPoly.le_card {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    (A : Finset (NonIsoPt K)) : h A ≤ (A.card : ℝ) := by
  induction A using Finset.induction with
  | empty => simp [hh.poly.empty_eq]
  | @insert v S hv ih =>
    rw [Finset.card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
    linarith [hh.insert_le_add_one v S]

lemma IsSymPG2DualPoly.marg_of_subset_polarLine {h : Finset (NonIsoPt K) → ℝ}
    (hh : IsSymPG2DualPoly K h) {v : NonIsoPt K} {A : Finset (NonIsoPt K)}
    (hsub : A ⊆ polarLine v) : h (insert v A) = h A + 1 := by
  have hvA : v ∉ A := fun hm => self_notMem_polarLine v (hsub hm)
  have hm := hh.marg v A hvA (fun u hu => not_adj_of_mem_polarLine (hsub hu))
  linarith

lemma IsSymPG2DualPoly.orth_pair_eq_two {h : Finset (NonIsoPt K) → ℝ}
    (hh : IsSymPG2DualPoly K h) {a b : NonIsoPt K} (hab : dot3 a.1 b.1 = 0) :
    h {a, b} = 2 := by
  have hsub : ({b} : Finset (NonIsoPt K)) ⊆ polarLine a := by
    intro x hx; rw [Finset.mem_singleton.mp hx, mem_polarLine_iff]; exact hab
  have hm := hh.marg_of_subset_polarLine hsub
  rw [hh.singleton_eq_one b] at hm
  linarith

lemma IsSymPG2DualPoly.orth_triple_eq_three {h : Finset (NonIsoPt K) → ℝ}
    (hh : IsSymPG2DualPoly K h) {a b c : NonIsoPt K}
    (hab : dot3 a.1 b.1 = 0) (hac : dot3 a.1 c.1 = 0) (hbc : dot3 b.1 c.1 = 0) :
    h {a, b, c} = 3 := by
  have hsub : ({b, c} : Finset (NonIsoPt K)) ⊆ polarLine a := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (mem_polarLine_iff a _).mpr hab
    · exact (mem_polarLine_iff a _).mpr hac
  have hm := hh.marg_of_subset_polarLine hsub
  rw [hh.orth_pair_eq_two hbc] at hm
  linarith

/-- **Pillar 1:** Every polar line `polarLine u` has exact dual rank `2`. -/
lemma IsSymPG2DualPoly.polarLine_eq_two {h : Finset (NonIsoPt K) → ℝ}
    (hh : IsSymPG2DualPoly K h) (h2 : (2 : K) ≠ 0) (u : NonIsoPt K) :
    h (polarLine u) = 2 := by
  have hle : h (polarLine u) ≤ 2 := by
    have hm := hh.marg_of_subset_polarLine (Finset.Subset.refl (polarLine u))
    linarith [hh.le_three (insert u (polarLine u))]
  obtain ⟨e1, e2, hu1, hu2, h12⟩ := exists_orth_basis_of_nonIso h2 u
  have hsub : ({e1, e2} : Finset (NonIsoPt K)) ⊆ polarLine u := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (mem_polarLine_iff u _).mpr hu1
    · exact (mem_polarLine_iff u _).mpr hu2
  have hge : 2 ≤ h (polarLine u) := by
    linarith [hh.orth_pair_eq_two h12, hh.poly.mono hsub]
  linarith

/-- **Zero-Cost Polar-Line Absorption:** Whenever `A` contains two points `a, b` with `h {a, b} = 2`
lying on `polarLine c`, absorbing all of `polarLine c` into `A` incurs zero rank cost! -/
lemma IsSymPG2DualPoly.zero_cost_absorb_of_pair {h : Finset (NonIsoPt K) → ℝ}
    (hh : IsSymPG2DualPoly K h) (h2 : (2 : K) ≠ 0) {A : Finset (NonIsoPt K)}
    {a b c : NonIsoPt K} (haA : a ∈ A) (hbA : b ∈ A)
    (hac : dot3 c.1 a.1 = 0) (hbc : dot3 c.1 b.1 = 0) (hab2 : h {a, b} = 2) :
    h (A ∪ polarLine c) ≤ h A := by
  have hsub : ({a, b} : Finset (NonIsoPt K)) ⊆ A ∩ polarLine c := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨haA, (mem_polarLine_iff c _).mpr hac⟩
    · exact Finset.mem_inter.mpr ⟨hbA, (mem_polarLine_iff c _).mpr hbc⟩
  have hsm := hh.poly.submod A (polarLine c)
  have hmono := hh.poly.mono hsub
  have hc2 := hh.polarLine_eq_two h2 c
  linarith

/-- Zero-cost absorption from an orthogonal pair `a ⊥ b` inside `A`. -/
lemma IsSymPG2DualPoly.zero_cost_absorb_orth {h : Finset (NonIsoPt K) → ℝ}
    (hh : IsSymPG2DualPoly K h) (h2 : (2 : K) ≠ 0) {A : Finset (NonIsoPt K)}
    {a b c : NonIsoPt K} (haA : a ∈ A) (hbA : b ∈ A)
    (hab : dot3 a.1 b.1 = 0) (hac : dot3 c.1 a.1 = 0) (hbc : dot3 c.1 b.1 = 0) :
    h (A ∪ polarLine c) ≤ h A :=
  hh.zero_cost_absorb_of_pair h2 haA hbA hac hbc (hh.orth_pair_eq_two hab)

/-- Base step for pair separation: if `x ∈ polarLine u`, then
`h (insert y (polarLine u)) ≤ 1 + h {x, y}`! -/
lemma IsSymPG2DualPoly.insert_polarLine_le_pair {h : Finset (NonIsoPt K) → ℝ}
    (hh : IsSymPG2DualPoly K h) (h2 : (2 : K) ≠ 0) {x y u : NonIsoPt K}
    (hxu : dot3 u.1 x.1 = 0) :
    h (insert y (polarLine u)) ≤ 1 + h {x, y} := by
  have hsm := hh.poly.submod (polarLine u) {x, y}
  have hun : polarLine u ∪ {x, y} = insert y (polarLine u) := by
    ext p; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hp | rfl | rfl)
      · exact Or.inr hp
      · exact Or.inr ((mem_polarLine_iff u _).mpr hxu)
      · exact Or.inl rfl
    · rintro (rfl | hp)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl hp
  have hx_inter : ({x} : Finset (NonIsoPt K)) ⊆ polarLine u ∩ {x, y} := by
    intro p hp; rw [Finset.mem_singleton.mp hp]
    exact Finset.mem_inter.mpr ⟨(mem_polarLine_iff u x).mpr hxu, Finset.mem_insert_self _ _⟩
  have h1 := hh.poly.mono hx_inter
  rw [hh.singleton_eq_one x] at h1
  rw [hun, hh.polarLine_eq_two h2 u] at hsm
  linarith

/-- General 2-line absorption criterion for `h {x, y} = 2`:
given `x ∈ P_u`, `y ∈ P_v`, `w ∈ P_u ∩ P_v`, `w ⊥ y`, if some zero-cost absorbed extension
`S ⊇ P_u ∪ P_v` with `h S ≤ h (insert y (P_u))` contains an orthogonal triangle `{t1, t2, t3}`,
then `h {x, y} = 2`! -/
lemma IsSymPG2DualPoly.pair_eq_two_of_tri_bound {h : Finset (NonIsoPt K) → ℝ}
    (hh : IsSymPG2DualPoly K h) (h2 : (2 : K) ≠ 0) {x y u : NonIsoPt K}
    (hxu : dot3 u.1 x.1 = 0) {S : Finset (NonIsoPt K)}
    (hS : h S ≤ h (insert y (polarLine u)))
    {t1 t2 t3 : NonIsoPt K} (ht1 : t1 ∈ S) (ht2 : t2 ∈ S) (ht3 : t3 ∈ S)
    (h12 : dot3 t1.1 t2.1 = 0) (h13 : dot3 t1.1 t3.1 = 0) (h23 : dot3 t2.1 t3.1 = 0) :
    h {x, y} = 2 := by
  have hsub : ({t1, t2, t3} : Finset (NonIsoPt K)) ⊆ S := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hge3 : 3 ≤ h S := by
    linarith [hh.orth_triple_eq_three h12 h13 h23, hh.poly.mono hsub]
  have hle2 : h {x, y} ≤ 2 := by
    have := hh.le_card ({x, y} : Finset (NonIsoPt K))
    have hc : ({x, y} : Finset (NonIsoPt K)).card ≤ 2 := Finset.card_le_two
    have hc' : (({x, y} : Finset (NonIsoPt K)).card : ℝ) ≤ 2 := by exact_mod_cast hc
    linarith
  have hbase := hh.insert_polarLine_le_pair h2 (y := y) hxu
  linarith

/-- At most 2 points `w` on a polar line `polarLine y` can satisfy `Q3 (cross3 x.1 w.1) = 0`
whenever `x ∉ polarLine y`. -/
lemma card_bad_cross3_on_polarLine_le_two (h2 : (2 : K) ≠ 0) {x y : NonIsoPt K}
    (hxy : dot3 x.1 y.1 ≠ 0) :
    ((polarLine y).filter (fun w : NonIsoPt K => Q3 (cross3 x.1 w.1) = 0)).card ≤ 2 := by
  -- Map `w ↦ normVec (cross3 x.1 w.1)` injectively into `{p : PG2Pt K | dot3 x.1 p.1 = 0 ∧ Q3 p.1 = 0}`!
  let bad := (polarLine y).filter (fun w : NonIsoPt K => Q3 (cross3 x.1 w.1) = 0)
  let isoX : Finset (PG2Pt K) := Finset.univ.filter (fun p : PG2Pt K => dot3 x.1 p.1 = 0 ∧ Q3 p.1 = 0)
  have hcr_ne : ∀ w ∈ polarLine y, cross3 x.1 w.1 ≠ (0, 0, 0) := by
    intro w hw h0
    have hxw : x = w := nonIso_eq_iff_cross3_zero.mpr h0
    subst hxw
    exact hxy (by rw [dot3_comm]; exact (mem_polarLine_iff y x).mp hw)
  -- `isoX.card ≤ 2` directly from `polarLine_counts` (actually `isoX.card + (polarLine x).card = q + 1`)!
  have hisoX_le : isoX.card ≤ 2 := by
    -- All points on `x^\perp` in `PG2Pt K` number `q + 1`, and `(polarLine x).card ≥ q - 1`!
    let lineX : Finset (PG2Pt K) := Finset.univ.filter (fun p : PG2Pt K => dot3 x.1 p.1 = 0)
    have hlineX_card : lineX.card = Fintype.card K + 1 := by
      -- Map `lineX` bijectively to `Option K` via an orthogonal basis `(x, e1, e2)`!
      obtain ⟨e1, e2, hx1, hx2, h12⟩ := exists_orth_basis_of_nonIso h2 x
      let vOf : Option K → Vec3 K
        | none => e2.1
        | some t => vadd e1.1 (vsmul t e2.1)
      have hvOf_ne : ∀ o : Option K, vOf o ≠ (0, 0, 0) := by
        intro o; cases o with
        | none => exact isPG2Rep_ne_zero e2.2.1
        | some t =>
          intro h0
          have hd := congrArg (dot3 e1.1) h0
          rw [dot3_vadd_right, dot3_vsmul_right, h12] at hd
          simp only [dot3, mul_zero, add_zero] at hd
          exact e1.2.2 (by simpa [Q3, dot3] using hd)
      let f : Option K → PG2Pt K := fun o => ⟨normVec (vOf o), (normVec_spec (hvOf_ne o)).1⟩
      have hf_mem : ∀ o : Option K, f o ∈ lineX := by
        intro o
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        obtain ⟨_, c, _, hsm⟩ := normVec_spec (hvOf_ne o)
        change dot3 x.1 (normVec (vOf o)) = 0
        rw [hsm, dot3_vsmul_right]
        cases o with
        | none => rw [hx2, mul_zero]
        | some t => dsimp only [vOf]; rw [dot3_vadd_right, dot3_vsmul_right, hx1, hx2]; ring
      have hf_inj : Function.Injective f := by
        intro o1 o2 heq
        have hcr := (normVec_eq_iff_cross3_zero (hvOf_ne o1) (hvOf_ne o2)).mp (congrArg Subtype.val heq)
        rcases (cross3_eq_zero_iff_smul (hvOf_ne o1)).mp hcr with ⟨c, hc⟩
        cases o1 with
        | none =>
          cases o2 with
          | none => rfl
          | some t =>
            exfalso; have hd := congrArg (dot3 e1.1) hc
            dsimp only [vOf] at hd
            rw [dot3_vadd_right, dot3_vsmul_right, dot3_vsmul_right, h12] at hd
            simp only [mul_zero, add_zero] at hd; exact e1.2.2 hd
        | some t1 =>
          cases o2 with
          | none =>
            exfalso; have hd := congrArg (dot3 e1.1) hc
            dsimp only [vOf] at hd
            rw [dot3_vsmul_right, dot3_vadd_right, dot3_vsmul_right, h12] at hd
            simp only [mul_zero, add_zero] at hd
            have hc0 : c = 0 := (mul_eq_zero.mp hd.symm).resolve_right e1.2.2
            rw [hc0] at hc; exact isPG2Rep_ne_zero e2.2.1 (by simpa [vsmul] using hc)
          | some t2 =>
            have hd1 := congrArg (dot3 e1.1) hc
            dsimp only [vOf] at hd1
            rw [dot3_vadd_right, dot3_vsmul_right, dot3_vsmul_right, dot3_vadd_right,
              dot3_vsmul_right, h12] at hd1
            simp only [mul_zero, add_zero] at hd1
            have hc1 : c = 1 := mul_right_cancel₀ e1.2.2 (by
              change c * dot3 e1.1 e1.1 = 1 * dot3 e1.1 e1.1; linear_combination -hd1)
            subst hc1
            have hd2 := congrArg (dot3 e2.1) hc
            dsimp only [vOf] at hd2
            rw [dot3_vadd_right, dot3_vsmul_right, dot3_vsmul_right, dot3_vadd_right,
              dot3_vsmul_right, dot3_comm e2.1 e1.1, h12] at hd2
            simp only [zero_add, one_mul] at hd2
            exact congrArg Option.some (mul_right_cancel₀ e2.2.2 hd2.symm)
      have hf_surj : ∀ p ∈ lineX, ∃ o : Option K, f o = p := by
        intro p hp
        have hxp : dot3 x.1 p.1 = 0 := (Finset.mem_filter.mp hp).2
        have hexp := orth_basis_expand hx1 hx2 h12 x.2.2 e1.2.2 e2.2.2 p.1
        rw [dot3_comm p.1 x.1, hxp, zero_div] at hexp
        set c1 := dot3 p.1 e1.1 / Q3 e1.1
        set c2 := dot3 p.1 e2.1 / Q3 e2.1
        have hp_eq : p.1 = vadd (vsmul c1 e1.1) (vsmul c2 e2.1) := by rw [hexp]; simp [vsmul, vadd]
        by_cases hc1 : c1 = 0
        · have hc2 : c2 ≠ 0 := fun hc2 => isPG2Rep_ne_zero p.2 (by rw [hp_eq, hc1, hc2]; simp [vsmul, vadd])
          refine ⟨none, Subtype.ext ?_⟩
          change normVec e2.1 = p.1
          rw [← normVec_of_isPG2Rep p.2, hp_eq, hc1]
          have : vadd (vsmul (0 : K) e1.1) (vsmul c2 e2.1) = vsmul c2 e2.1 := by simp [vsmul, vadd]
          rw [this, normVec_vsmul hc2 (isPG2Rep_ne_zero e2.2.1)]
        · refine ⟨some (c1⁻¹ * c2), Subtype.ext ?_⟩
          change normVec (vOf (some (c1⁻¹ * c2))) = p.1
          rw [← normVec_of_isPG2Rep p.2, hp_eq]
          have hsc : vadd (vsmul c1 e1.1) (vsmul c2 e2.1) = vsmul c1 (vOf (some (c1⁻¹ * c2))) := by
            rcases e1 with ⟨⟨a1, a2, a3⟩, _, _⟩; rcases e2 with ⟨⟨b1, b2, b3⟩, _, _⟩
            simp only [vOf, vadd, vsmul, Prod.mk.injEq]
            exact ⟨by field_simp [hc1], by field_simp [hc1], by field_simp [hc1]⟩
          rw [hsc, normVec_vsmul hc1 (hvOf_ne (some (c1⁻¹ * c2)))]
      have him : Finset.univ.image f = lineX := by
        ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨o, ho⟩ => ho ▸ hf_mem o, hf_surj p⟩
      rw [← him, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_option]
    let nonisoX : Finset (PG2Pt K) := lineX.filter (fun p : PG2Pt K => Q3 p.1 ≠ 0)
    have hsplit : (lineX.filter (fun p : PG2Pt K => Q3 p.1 = 0)).card + nonisoX.card = Fintype.card K + 1 := by
      rw [← hlineX_card]
      exact card_filter_add_card_filter_not' lineX (fun p : PG2Pt K => Q3 p.1 = 0)
    have hiso_eq : isoX = lineX.filter (fun p : PG2Pt K => Q3 p.1 = 0) := by
      ext p; simp [isoX, lineX]
    have hnoniso_eq : nonisoX.card = (polarLine x).card := by
      refine Finset.card_bij (fun p hp => ⟨p.1, p.2, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_
      · intro p hp; rw [mem_polarLine_iff]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      · intro p1 _ p2 _ h; exact Subtype.ext (congrArg (fun u : NonIsoPt K => u.1) h)
      · intro u hu
        refine ⟨⟨u.1, u.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (mem_polarLine_iff x u).mp hu⟩, u.2.2⟩, rfl⟩
    have hge : Fintype.card K - 1 ≤ (polarLine x).card := by
      by_cases hxE : IsExterior x
      · rw [((polarLine_counts h2 x).2 hxE).1]
      · rw [((polarLine_counts h2 x).1 hxE).1]; omega
    have hq1 : 1 ≤ Fintype.card K := Fintype.card_pos_iff.mpr ⟨0⟩
    rw [hiso_eq]; omega
  -- Now inject `bad` into `isoX` via `w ↦ ⟨normVec (cross3 x.1 w.1), ...⟩`!
  have hle : bad.card ≤ isoX.card := by
    refine Finset.card_le_card_of_injOn
      (fun w : NonIsoPt K =>
        if h : cross3 x.1 w.1 ≠ (0, 0, 0) then ⟨normVec (cross3 x.1 w.1), (normVec_spec h).1⟩
        else ⟨x.1, x.2.1⟩) ?_ ?_
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwL, hwQ⟩
      have hne := hcr_ne w hwL
      dsimp only
      split_ifs
      obtain ⟨_, c, _, hsm⟩ := normVec_spec hne
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · change dot3 x.1 (normVec (cross3 x.1 w.1)) = 0
        rw [hsm, dot3_vsmul_right, dot3_cross3_left, mul_zero]
      · change Q3 (normVec (cross3 x.1 w.1)) = 0
        rw [hsm, Q3_vsmul, hwQ, mul_zero]
    · intro w1 hw1 w2 hw2 hEq
      have hw1L := (Finset.mem_filter.mp hw1).1
      have hw2L := (Finset.mem_filter.mp hw2).1
      have hne1 := hcr_ne w1 hw1L
      have hne2 := hcr_ne w2 hw2L
      dsimp only at hEq
      split_ifs at hEq
      have hcr_eq : cross3 (cross3 x.1 w1.1) (cross3 x.1 w2.1) = (0, 0, 0) :=
        (normVec_eq_iff_cross3_zero hne1 hne2).mp (congrArg Subtype.val hEq)
      -- `cross3 (x × w1) (x × w2) = (det3 x w1 w2) • x`!
      have hid : cross3 (cross3 x.1 w1.1) (cross3 x.1 w2.1) = vsmul (det3 x.1 w1.1 w2.1) x.1 := by
        rcases x.1 with ⟨x1, x2, x3⟩; rcases w1.1 with ⟨a1, a2, a3⟩; rcases w2.1 with ⟨b1, b2, b3⟩
        simp only [cross3, det3, dot3, vsmul, Prod.mk.injEq]
        exact ⟨by ring, by ring, by ring⟩
      rw [hid] at hcr_eq
      have hdet0 : det3 x.1 w1.1 w2.1 = 0 := by
        by_contra hd
        apply isPG2Rep_ne_zero x.2.1
        rcases x with ⟨⟨x1, x2, x3⟩, _, _⟩
        simp only [vsmul, Prod.mk.injEq] at hcr_eq ⊢
        exact ⟨(mul_eq_zero.mp hcr_eq.1).resolve_left hd,
               (mul_eq_zero.mp hcr_eq.2.1).resolve_left hd,
               (mul_eq_zero.mp hcr_eq.2.2).resolve_left hd⟩
      -- `cross3 w1 w2` is orthogonal to `w1, w2`, hence proportional to `y` (if nonzero)!
      by_contra hne12
      have hcr12 : cross3 w1.1 w2.1 ≠ (0, 0, 0) := fun h0 => hne12 (nonIso_eq_iff_cross3_zero.mpr h0)
      have hcy : cross3 (cross3 w1.1 w2.1) y.1 = (0, 0, 0) := by
        rw [cross3_anticomm, cross3_cross3, (mem_polarLine_iff y w2).mp hw2L,
          (mem_polarLine_iff y w1).mp hw1L]
        simp [vsmul, vsub]
      rcases (cross3_eq_zero_iff_smul hcr12).mp hcy with ⟨c, hc⟩
      have hc0 : c ≠ 0 := fun hc0 => isPG2Rep_ne_zero y.2.1 (by rw [hc, hc0]; simp [vsmul])
      apply hxy
      rw [hc, dot3_vsmul_right, show dot3 x.1 (cross3 w1.1 w2.1) = det3 x.1 w1.1 w2.1 from rfl,
        hdet0, mul_zero]
  exact le_trans hle hisoX_le

/-! ### Characteristic-3 Discriminant Collapse (`char3_orth_disc_isSquare`) -/

section Char3DiscriminantCollapse

/-- Diagonal bilinear form in an orthogonal basis with norms `(d0, d1, d2)`. -/
def diagDot {K : Type*} [Field K] (d0 d1 d2 : K) (a b : Vec3 K) : K :=
  d0 * a.1 * b.1 + d1 * a.2.1 * b.2.1 + d2 * a.2.2 * b.2.2

/-- Explicit vector `b(t) ∈ P_v` orthogonal to `a(t) = e1 + t • e2` in orthogonal basis `(e0, e1, e2)`. -/
def orthBVec {K : Type*} [Field K] (d0 d1 d2 lam t : K) : Vec3 K :=
  (lam * d1 * d2 * t, -d0 * d2 * t, d0 * d1)

/-- Explicit vector `c(t) = a(t) × b(t)` (scaled) in orthogonal basis `(e0, e1, e2)`. -/
def orthCVec {K : Type*} [Field K] (d1 d2 lam t : K) : Vec3 K :=
  (d1 + d2 * t ^ 2, lam * d2 * t ^ 2, -lam * d1 * t)

/-- Leading quadratic coefficient `A` of `(t₁ × c₁) · (t₁ × c₂) = A α² + B α β + C β²`. -/
def orthQuadA {K : Type*} [Field K] (d0 d1 d2 lam t : K) : K :=
  let s := -d1 / (d2 * t)
  diagDot d0 d1 d2 (orthBVec d0 d1 d2 lam t) (orthBVec d0 d1 d2 lam t) *
  diagDot d0 d1 d2 (orthCVec d1 d2 lam t) (orthCVec d1 d2 lam s)

/-- Middle quadratic coefficient `B` of `(t₁ × c₁) · (t₁ × c₂) = A α² + B α β + C β²`. -/
def orthQuadB {K : Type*} [Field K] (d0 d1 d2 lam t : K) : K :=
  let s := -d1 / (d2 * t)
  2 * diagDot d0 d1 d2 (orthBVec d0 d1 d2 lam t) (orthBVec d0 d1 d2 lam s) *
      diagDot d0 d1 d2 (orthCVec d1 d2 lam t) (orthCVec d1 d2 lam s) -
  diagDot d0 d1 d2 (orthBVec d0 d1 d2 lam s) (orthCVec d1 d2 lam t) *
  diagDot d0 d1 d2 (orthBVec d0 d1 d2 lam t) (orthCVec d1 d2 lam s)

/-- Trailing quadratic coefficient `C` of `(t₁ × c₁) · (t₁ × c₂) = A α² + B α β + C β²`. -/
def orthQuadC {K : Type*} [Field K] (d0 d1 d2 lam t : K) : K :=
  let s := -d1 / (d2 * t)
  diagDot d0 d1 d2 (orthBVec d0 d1 d2 lam s) (orthBVec d0 d1 d2 lam s) *
  diagDot d0 d1 d2 (orthCVec d1 d2 lam t) (orthCVec d1 d2 lam s)

/-- **Exact Characteristic-3 Discriminant Collapse Identity:**
In characteristic `3`, the discriminant `B² - 4 A C` of the orthogonal-triangle quadratic
collapses to a pure square multiple of `(d0 * d1 * d2) * (-(d0 + d1 * lam²))`. -/
lemma char3_orth_disc_eq {K : Type*} [Field K] [CharP K 3]
    {d0 d1 d2 lam t : K} (hd2 : d2 ≠ 0) (ht : t ≠ 0) :
    orthQuadB d0 d1 d2 lam t ^ 2 - 4 * orthQuadA d0 d1 d2 lam t * orthQuadC d0 d1 d2 lam t =
      (d0 ^ 2 * d1 ^ 2 * (d1 + d2 * t ^ 2) ^ 3 / (d2 * t ^ 3)) ^ 2 *
        (d0 * d1 * d2) * (-(d0 + d1 * lam ^ 2)) := by
  have h3 : (3 : K) = 0 := char3_three_eq_zero
  unfold orthQuadA orthQuadB orthQuadC diagDot orthBVec orthCVec
  field_simp [hd2, ht]
  linear_combination
    -(d0 ^ 4 * d1 ^ 5 * (d1 + d2 * t ^ 2) ^ 4 *
      (d0 ^ 2 * d1 ^ 2 + 2 * d0 ^ 2 * d1 * d2 * t ^ 2 + d0 ^ 2 * d2 ^ 2 * t ^ 4 +
       d0 * d1 ^ 3 * lam ^ 2 + 2 * d0 * d1 ^ 2 * d2 * lam ^ 2 * t ^ 2 +
       d0 * d1 * d2 ^ 2 * lam ^ 2 * t ^ 4 + d1 ^ 3 * d2 * lam ^ 4 * t ^ 2)) * h3

/-- **Headline Theorem 4 (`char3_orth_disc_isSquare`):**
In any field `K` of characteristic `3`, whenever `d0 * d1 * d2` is a square (as holds for any
orthogonal basis of `K³`) and `-(d0 + d1 * lam²)` is a square (i.e. `v = e0 + lam • e1` is
exterior), the orthogonal-triangle discriminant `B² - 4 A C` is ALWAYS a square in `K`! -/
theorem char3_orth_disc_isSquare
    {K : Type*} [Field K] [CharP K 3]
    {d0 d1 d2 lam t : K}
    (hd2 : d2 ≠ 0) (ht : t ≠ 0)
    (hdet_sq : IsSquare (d0 * d1 * d2))
    (hv_ext : IsSquare (-(d0 + d1 * lam ^ 2))) :
    IsSquare (orthQuadB d0 d1 d2 lam t ^ 2 - 4 * orthQuadA d0 d1 d2 lam t * orthQuadC d0 d1 d2 lam t) := by
  rw [char3_orth_disc_eq hd2 ht]
  rcases hdet_sq with ⟨r, hr⟩
  rcases hv_ext with ⟨s, hs⟩
  refine ⟨(d0 ^ 2 * d1 ^ 2 * (d1 + d2 * t ^ 2) ^ 3 / (d2 * t ^ 3)) * r * s, ?_⟩
  rw [hr, hs]; ring

/-- Closed-form orthogonal-triangle witness from any good `t ∈ Kˣ` in characteristic `3`:
given `u, w, v` with `x ∈ P_u`, `y ∈ P_v`, `w ∈ P_u ∩ P_v`, `w ⊥ y`, `v` exterior, `u ∦ v`,
if `t ∈ Kˣ` avoids the 4 bad polynomials (`f1, f2, f3, f4 ≠ 0`), then `h {x, y} = 2`! -/
private lemma pair_eq_two_of_good_t_char3
    {K : Type*} [Field K] [CharP K 3] [Fintype K] [DecidableEq K]
    {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    {x y u v w : NonIsoPt K}
    (hxu : dot3 u.1 x.1 = 0) (hyv : dot3 v.1 y.1 = 0)
    (huw : dot3 u.1 w.1 = 0) (hvw : dot3 v.1 w.1 = 0) (hyw : dot3 y.1 w.1 = 0)
    (_huv_ne : dot3 u.1 v.1 ≠ 0) (hv_ext : IsExterior v)
    (e1 : NonIsoPt K) (he1_u : dot3 u.1 e1.1 = 0) (he1_w : dot3 w.1 e1.1 = 0)
    {lam t : K} (hlam : lam ≠ 0) (ht : t ≠ 0)
    (hv_comb : ∃ sc : K, sc ≠ 0 ∧ v.1 = vsmul sc (vadd u.1 (vsmul lam e1.1)))
    (hf1 : Q3 e1.1 + Q3 w.1 * t ^ 2 ≠ 0)
    (hf2 : Q3 u.1 * Q3 e1.1 + (Q3 u.1 + Q3 e1.1 * lam ^ 2) * Q3 w.1 * t ^ 2 ≠ 0)
    (hf3 : (Q3 u.1 + Q3 e1.1 * lam ^ 2) * Q3 e1.1 + Q3 u.1 * Q3 w.1 * t ^ 2 ≠ 0)
    (hf4 : Q3 u.1 * (Q3 e1.1 + Q3 w.1 * t ^ 2) ^ 2 + Q3 e1.1 ^ 2 * Q3 w.1 * lam ^ 2 * t ^ 2 ≠ 0) :
    h {x, y} = 2 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_char3
  set d0 := Q3 u.1
  set d1 := Q3 e1.1
  set d2 := Q3 w.1
  have hd0 : d0 ≠ 0 := u.2.2
  have hd1 : d1 ≠ 0 := e1.2.2
  have hd2 : d2 ≠ 0 := w.2.2
  have hQv_ne : d0 + d1 * lam ^ 2 ≠ 0 := by
    rcases hv_comb with ⟨sc, hsc, hv_eq⟩
    intro h0; apply v.2.2
    rw [hv_eq, Q3_vsmul, Q3_vadd, dot3_vsmul_right, he1_u, Q3_vsmul]
    change sc * sc * (d0 + 2 * (lam * 0) + lam * lam * d1) = 0
    linear_combination sc * sc * h0
  have hv_ext' : IsSquare (-(d0 + d1 * lam ^ 2)) := by
    rcases hv_comb with ⟨sc, hsc, hv_eq⟩
    have hqv : Q3 v.1 = sc * sc * (d0 + d1 * lam ^ 2) := by
      rw [hv_eq, Q3_vsmul, Q3_vadd, dot3_vsmul_right, he1_u, Q3_vsmul]
      change sc * sc * (d0 + 2 * (lam * 0) + lam * lam * d1) = _; ring
    have he : IsSquare (-Q3 v.1) := hv_ext
    rw [hqv, show -(sc * sc * (d0 + d1 * lam ^ 2)) = sc * sc * (-(d0 + d1 * lam ^ 2)) by ring] at he
    exact (isSquare_mul_sq_iff hsc).mp he
  have hdet_sq : IsSquare (d0 * d1 * d2) :=
    ⟨det3 u.1 e1.1 w.1, by rw [← sq]; exact (det3_sq_of_orth he1_u huw (by rw [dot3_comm]; exact he1_w)).symm⟩
  -- Embed coordinate triples `(x0, x1, x2)` into `Vec3 K` via `emb (x0, x1, x2) = x0•u + x1•e1 + x2•w`!
  let emb : Vec3 K → Vec3 K := fun p => vadd (vadd (vsmul p.1 u.1) (vsmul p.2.1 e1.1)) (vsmul p.2.2 w.1)
  have hemb_dot : ∀ p q : Vec3 K, dot3 (emb p) (emb q) = diagDot d0 d1 d2 p q := fun p q => by
    simp only [emb, diagDot, dot3_vadd_left, dot3_vadd_right, dot3_vsmul_left, dot3_vsmul_right,
      he1_u, huw, he1_w, dot3_comm e1.1 u.1, dot3_comm w.1 u.1, dot3_comm e1.1 w.1,
      d0, d1, d2, Q3]
    ring
  have hemb_Q : ∀ p : Vec3 K, Q3 (emb p) = diagDot d0 d1 d2 p p := fun p => hemb_dot p p
  have hv_dot_emb : ∀ p : Vec3 K, dot3 v.1 (emb p) = 0 ↔ diagDot d0 d1 d2 (1, lam, 0) p = 0 := fun p => by
    rcases hv_comb with ⟨sc, hsc, hv_eq⟩
    have hv_emb : v.1 = vsmul sc (emb (1, lam, 0)) := by
      rw [hv_eq]; simp [emb, vadd, vsmul]
    rw [hv_emb, dot3_vsmul_left, hemb_dot, mul_eq_zero, or_iff_right hsc]
  have hu_dot_emb : ∀ p : Vec3 K, dot3 u.1 (emb p) = 0 ↔ diagDot d0 d1 d2 (1, 0, 0) p = 0 := fun p => by
    have hu_emb : u.1 = emb (1, 0, 0) := by simp [emb, vadd, vsmul]
    conv_lhs => rw [hu_emb]
    rw [hemb_dot]
  -- Define `s := -d1 / (d2 * t)` and the coordinate vectors `a1, a2, b1, b2, c1, c2`!
  set s := -d1 / (d2 * t)
  have hs_ne : s ≠ 0 := div_ne_zero (neg_ne_zero.mpr hd1) (mul_ne_zero hd2 ht)
  let a1v : Vec3 K := (0, 1, t)
  let a2v : Vec3 K := (0, 1, s)
  let b1v : Vec3 K := orthBVec d0 d1 d2 lam t
  let b2v : Vec3 K := orthBVec d0 d1 d2 lam s
  let c1v : Vec3 K := orthCVec d1 d2 lam t
  let c2v : Vec3 K := orthCVec d1 d2 lam s
  -- Verify all norms are nonzero:
  have hqa1 : Q3 (emb a1v) ≠ 0 := by
    rw [hemb_Q]; simp only [diagDot, a1v]
    convert hf1 using 1; ring
  have hqa2 : Q3 (emb a2v) ≠ 0 := by
    rw [hemb_Q]; simp only [diagDot, a2v, s]
    have hval : d0 * 0 * 0 + d1 * 1 * 1 + d2 * (-d1 / (d2 * t)) * (-d1 / (d2 * t)) =
        d1 * (d1 + d2 * t ^ 2) / (d2 * t ^ 2) := by field_simp [hd2, ht]; ring
    rw [hval]
    exact div_ne_zero (mul_ne_zero hd1 hf1) (mul_ne_zero hd2 (pow_ne_zero 2 ht))
  have hqb1 : Q3 (emb b1v) ≠ 0 := by
    rw [hemb_Q]; simp only [diagDot, b1v, orthBVec]
    have hval : d0 * (lam * d1 * d2 * t) * (lam * d1 * d2 * t) +
        d1 * (-d0 * d2 * t) * (-d0 * d2 * t) + d2 * (d0 * d1) * (d0 * d1) =
        d0 * d1 * d2 * (d0 * d1 + (d0 + d1 * lam ^ 2) * d2 * t ^ 2) := by ring
    rw [hval]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd0 hd1) hd2) hf2
  have hqb2 : Q3 (emb b2v) ≠ 0 := by
    rw [hemb_Q]; simp only [diagDot, b2v, orthBVec, s]
    have hval : d0 * (lam * d1 * d2 * (-d1 / (d2 * t))) * (lam * d1 * d2 * (-d1 / (d2 * t))) +
        d1 * (-d0 * d2 * (-d1 / (d2 * t))) * (-d0 * d2 * (-d1 / (d2 * t))) + d2 * (d0 * d1) * (d0 * d1) =
        d0 * d1 ^ 2 * ((d0 + d1 * lam ^ 2) * d1 + d0 * d2 * t ^ 2) / t ^ 2 := by
      field_simp [hd2, ht]; ring
    rw [hval]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hd0 (pow_ne_zero 2 hd1)) hf3) (pow_ne_zero 2 ht)
  have hqc1 : Q3 (emb c1v) ≠ 0 := by
    rw [hemb_Q]; simp only [diagDot, c1v, orthCVec]
    have hval : d0 * (d1 + d2 * t ^ 2) * (d1 + d2 * t ^ 2) +
        d1 * (lam * d2 * t ^ 2) * (lam * d2 * t ^ 2) + d2 * (-lam * d1 * t) * (-lam * d1 * t) =
        (d1 + d2 * t ^ 2) * (d0 * d1 + (d0 + d1 * lam ^ 2) * d2 * t ^ 2) := by ring
    rw [hval]; exact mul_ne_zero hf1 hf2
  have hqc2 : Q3 (emb c2v) ≠ 0 := by
    rw [hemb_Q]; simp only [diagDot, c2v, orthCVec, s]
    have hval : d0 * (d1 + d2 * (-d1 / (d2 * t)) ^ 2) * (d1 + d2 * (-d1 / (d2 * t)) ^ 2) +
        d1 * (lam * d2 * (-d1 / (d2 * t)) ^ 2) * (lam * d2 * (-d1 / (d2 * t)) ^ 2) +
        d2 * (-lam * d1 * (-d1 / (d2 * t))) * (-lam * d1 * (-d1 / (d2 * t))) =
        d1 ^ 2 * (d1 + d2 * t ^ 2) * ((d0 + d1 * lam ^ 2) * d1 + d0 * d2 * t ^ 2) / (d2 ^ 2 * t ^ 4) := by
      field_simp [hd2, ht]; ring
    rw [hval]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd1) hf1) hf3)
      (mul_ne_zero (pow_ne_zero 2 hd2) (pow_ne_zero 4 ht))
  -- Build the `NonIsoPt K` points `a1, a2, b1, b2, c1, c2`!
  let a1 := mkNonIso (emb a1v) hqa1
  let a2 := mkNonIso (emb a2v) hqa2
  let b1 := mkNonIso (emb b1v) hqb1
  let b2 := mkNonIso (emb b2v) hqb2
  let c1 := mkNonIso (emb c1v) hqc1
  let c2 := mkNonIso (emb c2v) hqc2
  -- Orthogonality relations:
  have ha1_u : dot3 u.1 a1.1 = 0 := by
    rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm, hu_dot_emb]; simp [diagDot, a1v]
  have ha2_u : dot3 u.1 a2.1 = 0 := by
    rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm, hu_dot_emb]; simp [diagDot, a2v]
  have hb1_v : dot3 v.1 b1.1 = 0 := by
    rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm, hv_dot_emb]; simp [diagDot, b1v, orthBVec]; ring
  have hb2_v : dot3 v.1 b2.1 = 0 := by
    rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm, hv_dot_emb]; simp [diagDot, b2v, orthBVec]; ring
  have ha1_b1 : dot3 a1.1 b1.1 = 0 := by
    obtain ⟨s1, hs1, h1⟩ := mkNonIso_spec (emb a1v) hqa1
    obtain ⟨s2, hs2, h2'⟩ := mkNonIso_spec (emb b1v) hqb1
    rw [h1, h2', dot3_vsmul_left, dot3_vsmul_right, hemb_dot]
    simp only [diagDot, a1v, b1v, orthBVec]; ring
  have ha2_b2 : dot3 a2.1 b2.1 = 0 := by
    obtain ⟨s1, hs1, h1⟩ := mkNonIso_spec (emb a2v) hqa2
    obtain ⟨s2, hs2, h2'⟩ := mkNonIso_spec (emb b2v) hqb2
    rw [h1, h2', dot3_vsmul_left, dot3_vsmul_right, hemb_dot]
    simp only [diagDot, a2v, b2v, orthBVec]; ring
  have hc1_a1 : dot3 c1.1 a1.1 = 0 := by
    obtain ⟨s1, _, h1⟩ := mkNonIso_spec (emb c1v) hqc1
    obtain ⟨s2, _, h2'⟩ := mkNonIso_spec (emb a1v) hqa1
    rw [h1, h2', dot3_vsmul_left, dot3_vsmul_right, hemb_dot]
    simp only [diagDot, c1v, a1v, orthCVec]; ring
  have hc1_b1 : dot3 c1.1 b1.1 = 0 := by
    obtain ⟨s1, _, h1⟩ := mkNonIso_spec (emb c1v) hqc1
    obtain ⟨s2, _, h2'⟩ := mkNonIso_spec (emb b1v) hqb1
    rw [h1, h2', dot3_vsmul_left, dot3_vsmul_right, hemb_dot]
    simp only [diagDot, c1v, b1v, orthCVec, orthBVec]; ring
  have hc2_a2 : dot3 c2.1 a2.1 = 0 := by
    obtain ⟨s1, _, h1⟩ := mkNonIso_spec (emb c2v) hqc2
    obtain ⟨s2, _, h2'⟩ := mkNonIso_spec (emb a2v) hqa2
    rw [h1, h2', dot3_vsmul_left, dot3_vsmul_right, hemb_dot]
    simp only [diagDot, c2v, a2v, orthCVec]; ring
  have hc2_b2 : dot3 c2.1 b2.1 = 0 := by
    obtain ⟨s1, _, h1⟩ := mkNonIso_spec (emb c2v) hqc2
    obtain ⟨s2, _, h2'⟩ := mkNonIso_spec (emb b2v) hqb2
    rw [h1, h2', dot3_vsmul_left, dot3_vsmul_right, hemb_dot]
    simp only [diagDot, c2v, b2v, orthCVec, orthBVec]; ring
  -- Now solve `A α² + B α β + C β² = 0` using `char3_orth_disc_isSquare`!
  set A := orthQuadA d0 d1 d2 lam t
  set B := orthQuadB d0 d1 d2 lam t
  set C := orthQuadC d0 d1 d2 lam t
  have hdisc := char3_orth_disc_isSquare (d0 := d0) (d1 := d1) (d2 := d2) (lam := lam) (t := t)
    hd2 ht hdet_sq hv_ext'
  rcases hdisc with ⟨δ, hδ⟩
  -- Set `α := -B + δ`, `β := 2 * A`!
  have hc1c2_ne : diagDot d0 d1 d2 c1v c2v ≠ 0 := by
    simp only [diagDot, c1v, c2v, orthCVec, s]
    have hval : d0 * (d1 + d2 * t ^ 2) * (d1 + d2 * (-d1 / (d2 * t)) ^ 2) +
        d1 * (lam * d2 * t ^ 2) * (lam * d2 * (-d1 / (d2 * t)) ^ 2) +
        d2 * (-lam * d1 * t) * (-lam * d1 * (-d1 / (d2 * t))) =
        d0 * d1 * (d1 + d2 * t ^ 2) ^ 2 / (d2 * t ^ 2) := by
      field_simp [hd2, ht]; ring
    rw [hval]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hd0 hd1) (pow_ne_zero 2 hf1))
      (mul_ne_zero hd2 (pow_ne_zero 2 ht))
  have hb1c2_ne : diagDot d0 d1 d2 b1v c2v ≠ 0 := by
    simp only [diagDot, b1v, c2v, orthBVec, orthCVec, s]
    have hval : d0 * (lam * d1 * d2 * t) * (d1 + d2 * (-d1 / (d2 * t)) ^ 2) +
        d1 * (-d0 * d2 * t) * (lam * d2 * (-d1 / (d2 * t)) ^ 2) +
        d2 * (d0 * d1) * (-lam * d1 * (-d1 / (d2 * t))) =
        d0 * d1 ^ 2 * lam * (d1 + d2 * t ^ 2) / t := by
      field_simp [hd2, ht]; ring
    rw [hval]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd0 (pow_ne_zero 2 hd1)) hlam) hf1) ht
  have hb2c1_ne : diagDot d0 d1 d2 b2v c1v ≠ 0 := by
    simp only [diagDot, b2v, c1v, orthBVec, orthCVec, s]
    have hval : d0 * (lam * d1 * d2 * (-d1 / (d2 * t))) * (d1 + d2 * t ^ 2) +
        d1 * (-d0 * d2 * (-d1 / (d2 * t))) * (lam * d2 * t ^ 2) +
        d2 * (d0 * d1) * (-lam * d1 * t) =
        -(d0 * d1 ^ 2 * lam * (d1 + d2 * t ^ 2)) / t := by
      field_simp [hd2, ht]; ring
    rw [hval]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hd0 (pow_ne_zero 2 hd1)) hlam) hf1)) ht
  have hA_ne : A ≠ 0 := by
    change diagDot d0 d1 d2 b1v b1v * diagDot d0 d1 d2 c1v c2v ≠ 0
    exact mul_ne_zero (by rwa [← hemb_Q]) hc1c2_ne
  have hC_ne : C ≠ 0 := by
    change diagDot d0 d1 d2 b2v b2v * diagDot d0 d1 d2 c1v c2v ≠ 0
    exact mul_ne_zero (by rwa [← hemb_Q]) hc1c2_ne
  let α : K := -B + δ
  let β : K := 2 * A
  have hquad : A * α ^ 2 + B * α * β + C * β ^ 2 = 0 := by
    dsimp only [α, β]
    linear_combination -A * hδ
  have hβ_ne : β ≠ 0 := mul_ne_zero h2 hA_ne
  have hα_ne : α ≠ 0 := by
    intro hα0
    rw [hα0] at hquad
    have : C * β ^ 2 = 0 := by linear_combination hquad
    exact mul_ne_zero hC_ne (pow_ne_zero 2 hβ_ne) this
  -- Build `t1 = α • b1 + β • b2`, `t2 = t1 × c1`, `t3 = t1 × c2` in `Vec3 K`!
  let t1_coord : Vec3 K := vadd (vsmul α b1v) (vsmul β b2v)
  let t1_raw : Vec3 K := emb t1_coord
  let t2_raw : Vec3 K := cross3 t1_raw (emb c1v)
  let t3_raw : Vec3 K := cross3 t1_raw (emb c2v)
  have ht1_dot_c1 : dot3 t1_raw (emb c1v) = β * diagDot d0 d1 d2 b2v c1v := by
    rw [hemb_dot]
    have h0 : diagDot d0 d1 d2 b1v c1v = 0 := by
      simp only [diagDot, b1v, c1v, orthBVec, orthCVec]; ring
    simp only [t1_coord, diagDot, vadd, vsmul] at h0 ⊢
    linear_combination α * h0
  have ht1_dot_c2 : dot3 t1_raw (emb c2v) = α * diagDot d0 d1 d2 b1v c2v := by
    rw [hemb_dot]
    have h0 : diagDot d0 d1 d2 b2v c2v = 0 := by
      simp only [diagDot, b2v, c2v, orthBVec, orthCVec]; ring
    simp only [t1_coord, diagDot, vadd, vsmul] at h0 ⊢
    linear_combination β * h0
  have ht2_dot_t3 : dot3 t2_raw t3_raw = 0 := by
    rw [dot3_cross3_cross3, dot3_comm (emb c1v) t1_raw, ht1_dot_c1, ht1_dot_c2]
    change Q3 t1_raw * dot3 (emb c1v) (emb c2v) - (α * diagDot d0 d1 d2 b1v c2v) * (β * diagDot d0 d1 d2 b2v c1v) = 0
    rw [hemb_Q, hemb_dot]
    have hqt1 : diagDot d0 d1 d2 t1_coord t1_coord =
        α ^ 2 * diagDot d0 d1 d2 b1v b1v + 2 * α * β * diagDot d0 d1 d2 b1v b2v +
        β ^ 2 * diagDot d0 d1 d2 b2v b2v := by
      simp only [t1_coord, diagDot, vadd, vsmul]; ring
    rw [hqt1]
    have hquad' : A * α ^ 2 + B * α * β + C * β ^ 2 = 0 := hquad
    unfold A B C orthQuadA orthQuadB orthQuadC at hquad'
    linear_combination hquad'
  have hqt1_ne : Q3 t1_raw ≠ 0 := by
    intro h0
    rw [dot3_cross3_cross3, dot3_comm (emb c1v) t1_raw, ht1_dot_c1, ht1_dot_c2] at ht2_dot_t3
    change Q3 t1_raw * dot3 (emb c1v) (emb c2v) - _ = 0 at ht2_dot_t3
    rw [h0, zero_mul, zero_sub, neg_eq_zero] at ht2_dot_t3
    exact mul_ne_zero (mul_ne_zero hα_ne hb1c2_ne) (mul_ne_zero hβ_ne hb2c1_ne) ht2_dot_t3
  have hqt2_ne : Q3 t2_raw ≠ 0 := by
    intro h0
    rw [Q3_cross3, ht1_dot_c1] at h0
    -- Multiply by `c1·c2` and eliminate `Q3 t1_raw * (c1·c2) = (t1·c1)*(t1·c2)`:
    have hrel : Q3 t1_raw * dot3 (emb c1v) (emb c2v) =
        (α * diagDot d0 d1 d2 b1v c2v) * (β * diagDot d0 d1 d2 b2v c1v) := by
      rw [dot3_cross3_cross3, dot3_comm (emb c1v) t1_raw, ht1_dot_c1, ht1_dot_c2] at ht2_dot_t3
      change Q3 t1_raw * dot3 (emb c1v) (emb c2v) - _ = 0 at ht2_dot_t3
      linear_combination ht2_dot_t3
    have hlin : (α * diagDot d0 d1 d2 b1v c2v) * Q3 (emb c1v) =
        (β * diagDot d0 d1 d2 b2v c1v) * diagDot d0 d1 d2 c1v c2v := by
      have hmul : Q3 t1_raw * dot3 (emb c1v) (emb c2v) * Q3 (emb c1v) =
          (β * diagDot d0 d1 d2 b2v c1v) ^ 2 * dot3 (emb c1v) (emb c2v) := by
        linear_combination (dot3 (emb c1v) (emb c2v)) * h0
      rw [hrel, hemb_dot] at hmul
      have hfac : (β * diagDot d0 d1 d2 b2v c1v) *
          ((α * diagDot d0 d1 d2 b1v c2v) * Q3 (emb c1v) -
           (β * diagDot d0 d1 d2 b2v c1v) * diagDot d0 d1 d2 c1v c2v) = 0 := by
        linear_combination hmul
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hβ_ne hb2c1_ne))
    -- Substitute `α = k * al0, β = k * be0` into `A α² + B α β + C β² = 0`!
    set al0 := diagDot d0 d1 d2 b2v c1v * diagDot d0 d1 d2 c1v c2v
    set be0 := diagDot d0 d1 d2 b1v c2v * diagDot d0 d1 d2 c1v c1v
    have hbe0_ne : be0 ≠ 0 := mul_ne_zero hb1c2_ne (by rwa [← hemb_Q])
    have hrat : α * be0 = β * al0 := by
      dsimp only [al0, be0]; rw [hemb_Q] at hlin; linear_combination hlin
    have hres0 : A * al0 ^ 2 + B * al0 * be0 + C * be0 ^ 2 = 0 := by
      have hmul : β ^ 2 * (A * al0 ^ 2 + B * al0 * be0 + C * be0 ^ 2) =
          be0 ^ 2 * (A * α ^ 2 + B * α * β + C * β ^ 2) := by
        linear_combination -(A * (α * be0 + β * al0) + B * β * be0) * hrat
      rw [hquad, mul_zero] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hβ_ne)
    -- Exact polynomial factorization of the resultant (verified in SymPy):
    have hres_fac : A * al0 ^ 2 + B * al0 * be0 + C * be0 ^ 2 =
        d0 ^ 4 * d1 ^ 7 * lam ^ 2 * (d1 + d2 * t ^ 2) ^ 6 *
        (d0 * d1 + (d0 + d1 * lam ^ 2) * d2 * t ^ 2) ^ 2 *
        (d0 * (d1 + d2 * t ^ 2) ^ 2 + d1 ^ 2 * d2 * lam ^ 2 * t ^ 2) / (d2 ^ 2 * t ^ 8) := by
      unfold A B C al0 be0 orthQuadA orthQuadB orthQuadC diagDot b1v b2v c1v c2v orthBVec orthCVec
      simp only [s]
      field_simp [hd2, ht]; ring
    rw [hres_fac] at hres0
    have hnum_ne : d0 ^ 4 * d1 ^ 7 * lam ^ 2 * (d1 + d2 * t ^ 2) ^ 6 *
        (d0 * d1 + (d0 + d1 * lam ^ 2) * d2 * t ^ 2) ^ 2 *
        (d0 * (d1 + d2 * t ^ 2) ^ 2 + d1 ^ 2 * d2 * lam ^ 2 * t ^ 2) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (pow_ne_zero 4 hd0) (pow_ne_zero 7 hd1)) (pow_ne_zero 2 hlam))
        (pow_ne_zero 6 hf1)) (pow_ne_zero 2 hf2)) hf4
    exact div_ne_zero hnum_ne (mul_ne_zero (pow_ne_zero 2 hd2) (pow_ne_zero 8 ht)) hres0
  have hqt3_ne : Q3 t3_raw ≠ 0 := by
    intro h0
    rw [Q3_cross3, ht1_dot_c2] at h0
    have hrel : Q3 t1_raw * dot3 (emb c1v) (emb c2v) =
        (α * diagDot d0 d1 d2 b1v c2v) * (β * diagDot d0 d1 d2 b2v c1v) := by
      rw [dot3_cross3_cross3, dot3_comm (emb c1v) t1_raw, ht1_dot_c1, ht1_dot_c2] at ht2_dot_t3
      change Q3 t1_raw * dot3 (emb c1v) (emb c2v) - _ = 0 at ht2_dot_t3
      linear_combination ht2_dot_t3
    have hlin : (β * diagDot d0 d1 d2 b2v c1v) * Q3 (emb c2v) =
        (α * diagDot d0 d1 d2 b1v c2v) * diagDot d0 d1 d2 c1v c2v := by
      have hmul : Q3 t1_raw * dot3 (emb c1v) (emb c2v) * Q3 (emb c2v) =
          (α * diagDot d0 d1 d2 b1v c2v) ^ 2 * dot3 (emb c1v) (emb c2v) := by
        linear_combination (dot3 (emb c1v) (emb c2v)) * h0
      rw [hrel, hemb_dot] at hmul
      have hfac : (α * diagDot d0 d1 d2 b1v c2v) *
          ((β * diagDot d0 d1 d2 b2v c1v) * Q3 (emb c2v) -
           (α * diagDot d0 d1 d2 b1v c2v) * diagDot d0 d1 d2 c1v c2v) = 0 := by
        linear_combination hmul
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hα_ne hb1c2_ne))
    set al1 := diagDot d0 d1 d2 b2v c1v * diagDot d0 d1 d2 c2v c2v
    set be1 := diagDot d0 d1 d2 b1v c2v * diagDot d0 d1 d2 c1v c2v
    have hrat : α * be1 = β * al1 := by
      dsimp only [al1, be1]; rw [hemb_Q] at hlin; linear_combination -hlin
    have hres0 : A * al1 ^ 2 + B * al1 * be1 + C * be1 ^ 2 = 0 := by
      have hmul : β ^ 2 * (A * al1 ^ 2 + B * al1 * be1 + C * be1 ^ 2) =
          be1 ^ 2 * (A * α ^ 2 + B * α * β + C * β ^ 2) := by
        linear_combination -(A * (α * be1 + β * al1) + B * β * be1) * hrat
      rw [hquad, mul_zero] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hβ_ne)
    have hres_fac : A * al1 ^ 2 + B * al1 * be1 + C * be1 ^ 2 =
        d0 ^ 4 * d1 ^ 9 * lam ^ 2 * (d1 + d2 * t ^ 2) ^ 6 *
        ((d0 + d1 * lam ^ 2) * d1 + d0 * d2 * t ^ 2) ^ 2 *
        (d0 * (d1 + d2 * t ^ 2) ^ 2 + d1 ^ 2 * d2 * lam ^ 2 * t ^ 2) / (d2 ^ 4 * t ^ 12) := by
      unfold A B C al1 be1 orthQuadA orthQuadB orthQuadC diagDot b1v b2v c1v c2v orthBVec orthCVec
      simp only [s]
      field_simp [hd2, ht]; ring
    rw [hres_fac] at hres0
    have hnum_ne : d0 ^ 4 * d1 ^ 9 * lam ^ 2 * (d1 + d2 * t ^ 2) ^ 6 *
        ((d0 + d1 * lam ^ 2) * d1 + d0 * d2 * t ^ 2) ^ 2 *
        (d0 * (d1 + d2 * t ^ 2) ^ 2 + d1 ^ 2 * d2 * lam ^ 2 * t ^ 2) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (pow_ne_zero 4 hd0) (pow_ne_zero 9 hd1)) (pow_ne_zero 2 hlam))
        (pow_ne_zero 6 hf1)) (pow_ne_zero 2 hf3)) hf4
    exact div_ne_zero hnum_ne (mul_ne_zero (pow_ne_zero 4 hd2) (pow_ne_zero 12 ht)) hres0
  -- Wrap `{t1, t2, t3}` into `NonIsoPt K` and absorb `P_v, P_c1, P_c2` at zero cost!
  let t1 := mkNonIso t1_raw hqt1_ne
  let t2 := mkNonIso t2_raw hqt2_ne
  let t3 := mkNonIso t3_raw hqt3_ne
  let S0 : Finset (NonIsoPt K) := insert y (polarLine u)
  let S1 : Finset (NonIsoPt K) := S0 ∪ polarLine v
  let S2 : Finset (NonIsoPt K) := S1 ∪ polarLine c1
  let S3 : Finset (NonIsoPt K) := S2 ∪ polarLine c2
  have hS1 : h S1 ≤ h S0 := hh.zero_cost_absorb_orth h2
    (Finset.mem_insert_self y (polarLine u))
    (Finset.mem_insert_of_mem ((mem_polarLine_iff u w).mpr huw))
    hyw hyv hvw
  have hS2 : h S2 ≤ h S1 := hh.zero_cost_absorb_orth h2
    (Finset.mem_union_left _ (Finset.mem_insert_of_mem ((mem_polarLine_iff u a1).mpr ha1_u)))
    (Finset.mem_union_right _ ((mem_polarLine_iff v b1).mpr hb1_v))
    ha1_b1 hc1_a1 hc1_b1
  have hS3 : h S3 ≤ h S2 := hh.zero_cost_absorb_orth h2
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem ((mem_polarLine_iff u a2).mpr ha2_u))))
    (Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_polarLine_iff v b2).mpr hb2_v)))
    ha2_b2 hc2_a2 hc2_b2
  have ht1_in : t1 ∈ S3 := by
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
    rw [mem_polarLine_iff, dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm, hv_dot_emb]
    simp only [t1_coord, diagDot, vadd, vsmul, b1v, b2v, orthBVec]; ring
  have ht2_in : t2 ∈ S3 := by
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    rw [mem_polarLine_iff]
    obtain ⟨sc1, _, hc1s⟩ := mkNonIso_spec (emb c1v) hqc1
    obtain ⟨st2, _, ht2s⟩ := mkNonIso_spec t2_raw hqt2_ne
    rw [hc1s, ht2s, dot3_vsmul_left, dot3_vsmul_right, dot3_cross3_right, mul_zero, mul_zero]
  have ht3_in : t3 ∈ S3 := by
    refine Finset.mem_union_right _ ?_
    rw [mem_polarLine_iff]
    obtain ⟨sc2, _, hc2s⟩ := mkNonIso_spec (emb c2v) hqc2
    obtain ⟨st3, _, ht3s⟩ := mkNonIso_spec t3_raw hqt3_ne
    rw [hc2s, ht3s, dot3_vsmul_left, dot3_vsmul_right, dot3_cross3_right, mul_zero, mul_zero]
  have ht12 : dot3 t1.1 t2.1 = 0 := by
    obtain ⟨s1, _, h1⟩ := mkNonIso_spec t1_raw hqt1_ne
    obtain ⟨s2, _, h2'⟩ := mkNonIso_spec t2_raw hqt2_ne
    rw [h1, h2', dot3_vsmul_left, dot3_vsmul_right, dot3_cross3_left, mul_zero, mul_zero]
  have ht13 : dot3 t1.1 t3.1 = 0 := by
    obtain ⟨s1, _, h1⟩ := mkNonIso_spec t1_raw hqt1_ne
    obtain ⟨s2, _, h2'⟩ := mkNonIso_spec t3_raw hqt3_ne
    rw [h1, h2', dot3_vsmul_left, dot3_vsmul_right, dot3_cross3_left, mul_zero, mul_zero]
  have ht23 : dot3 t2.1 t3.1 = 0 := by
    obtain ⟨s1, _, h1⟩ := mkNonIso_spec t2_raw hqt2_ne
    obtain ⟨s2, _, h2'⟩ := mkNonIso_spec t3_raw hqt3_ne
    rw [h1, h2', dot3_vsmul_left, dot3_vsmul_right, ht2_dot_t3, mul_zero, mul_zero]
  exact hh.pair_eq_two_of_tri_bound h2 hxu (by linarith) ht1_in ht2_in ht3_in ht12 ht13 ht23

/-- Count of roots of a nonzero linear polynomial `a * T + b = 0` in any `Finset K` is `≤ 1`. -/
private lemma card_linear_roots_le_one {K : Type*} [Field K] [DecidableEq K]
    (S : Finset K) {a b : K} (ha : a ≠ 0) :
    (S.filter (fun T : K => a * T + b = 0)).card ≤ 1 := by
  have hsub : S.filter (fun T : K => a * T + b = 0) ⊆ {-(b / a)} := by
    intro T hT
    rw [Finset.mem_singleton]
    have h0 := (Finset.mem_filter.mp hT).2
    field_simp [ha]; linear_combination h0
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-- Count of roots of a quadratic polynomial `a * T^2 + b * T + c = 0` (`a ≠ 0`) in any
`Finset K` is `≤ 2`. -/
private lemma card_quad_roots_le_two {K : Type*} [Field K] [DecidableEq K]
    (S : Finset K) {a b c : K} (ha : a ≠ 0) :
    (S.filter (fun T : K => a * T ^ 2 + b * T + c = 0)).card ≤ 2 := by
  let R := S.filter (fun T : K => a * T ^ 2 + b * T + c = 0)
  by_cases hne : R.Nonempty
  · rcases hne with ⟨r1, hr1⟩
    have h1 : a * r1 ^ 2 + b * r1 + c = 0 := (Finset.mem_filter.mp hr1).2
    have hsub : R ⊆ {r1, -(b / a) - r1} := by
      intro r hr
      have h2 : a * r ^ 2 + b * r + c = 0 := (Finset.mem_filter.mp hr).2
      have hfac : (r - r1) * (a * (r + r1) + b) = 0 := by linear_combination h2 - h1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · right; field_simp [ha]; linear_combination h
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  · change R.card ≤ 2; rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Helper: given any exterior `v ∈ P_y` with `x ∦ v`, `w = y × v`, `u = x × w` non-isotropic:
if either `13 ≤ |K|` OR `¬ IsSquare (Q3 (cross3 u.1 w.1) * Q3 v.1)` (and `9 ≤ |K|`),
then `h {x, y} = 2`! -/
private lemma pair_eq_two_of_ext_v_char3
    {K : Type*} [Field K] [CharP K 3] [Fintype K] [DecidableEq K]
    {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    {x y v : NonIsoPt K} (_hxy : dot3 x.1 y.1 ≠ 0)
    (hyv : dot3 v.1 y.1 = 0) (hxv : dot3 x.1 v.1 ≠ 0) (hv_ext : IsExterior v)
    (hu_q : Q3 (cross3 x.1 (cross3 y.1 v.1)) ≠ 0)
    (hbranch : 13 ≤ Fintype.card K ∨
      (9 ≤ Fintype.card K ∧ ¬ IsSquare (Q3 (cross3 (cross3 x.1 (cross3 y.1 v.1)) (cross3 y.1 v.1)) * Q3 v.1))) :
    h {x, y} = 2 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_char3
  have hw_q : Q3 (cross3 y.1 v.1) ≠ 0 := by
    rw [Q3_cross3_of_orth (by rw [dot3_comm]; exact hyv)]
    exact mul_ne_zero y.2.2 v.2.2
  let w := mkNonIso (cross3 y.1 v.1) hw_q
  have hu_q' : Q3 (cross3 x.1 w.1) ≠ 0 := by
    obtain ⟨cw, hcw, hw_sm⟩ := mkNonIso_spec (cross3 y.1 v.1) hw_q
    rw [hw_sm, cross3_vsmul_right, Q3_vsmul]
    exact mul_ne_zero (mul_ne_zero hcw hcw) hu_q
  let u := mkNonIso (cross3 x.1 w.1) hu_q'
  have hxu : dot3 u.1 x.1 = 0 := by
    rw [dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_left _ _
  have huw : dot3 u.1 w.1 = 0 := by
    rw [dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_right _ _
  have hyw : dot3 y.1 w.1 = 0 := by
    rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_left _ _
  have hvw : dot3 v.1 w.1 = 0 := by
    rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_right _ _
  by_cases huv : dot3 u.1 v.1 = 0
  · let S1 := insert y (polarLine u) ∪ polarLine v
    have hS1 : h S1 ≤ h (insert y (polarLine u)) :=
      hh.zero_cost_absorb_orth h2 (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem ((mem_polarLine_iff u w).mpr huw)) hyw hyv hvw
    exact hh.pair_eq_two_of_tri_bound h2 hxu hS1
      (Finset.mem_union_left _ (Finset.mem_insert_of_mem ((mem_polarLine_iff u v).mpr huv)))
      (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      (Finset.mem_union_left _ (Finset.mem_insert_of_mem ((mem_polarLine_iff u w).mpr huw)))
      hyv hvw hyw
  · -- `u ∦ v`: build orthogonal basis `(u, e1 = u × w, w)`!
    have he1_q : Q3 (cross3 u.1 w.1) ≠ 0 := by
      rw [Q3_cross3_of_orth huw]; exact mul_ne_zero u.2.2 w.2.2
    let e1 := mkNonIso (cross3 u.1 w.1) he1_q
    have he1_u : dot3 u.1 e1.1 = 0 := by
      rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_left _ _
    have he1_w : dot3 w.1 e1.1 = 0 := by
      rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_right _ _
    have hv_exp := orth_basis_expand he1_u huw (by rw [dot3_comm]; exact he1_w) u.2.2 e1.2.2 w.2.2 v.1
    rw [hvw, zero_div] at hv_exp
    set c0 := dot3 v.1 u.1 / Q3 u.1
    set c1 := dot3 v.1 e1.1 / Q3 e1.1
    have hc0 : c0 ≠ 0 := div_ne_zero (by rwa [dot3_comm]) u.2.2
    have hc1 : c1 ≠ 0 := by
      intro hc10
      have hv_eq : v.1 = vsmul c0 u.1 := by rw [hv_exp, hc10]; simp [vsmul, vadd]
      apply hxv
      rw [hv_eq, dot3_vsmul_right, dot3_comm x.1 u.1, hxu, mul_zero]
    set lam := c0⁻¹ * c1
    have hlam : lam ≠ 0 := mul_ne_zero (inv_ne_zero hc0) hc1
    have hv_comb : ∃ sc : K, sc ≠ 0 ∧ v.1 = vsmul sc (vadd u.1 (vsmul lam e1.1)) := by
      refine ⟨c0, hc0, ?_⟩
      rw [hv_exp]
      rcases u.1 with ⟨u1, u2, u3⟩; rcases e1.1 with ⟨e11, e12, e13⟩
      simp only [lam, vadd, vsmul, zero_mul, add_zero, Prod.mk.injEq]
      exact ⟨by field_simp [hc0], by field_simp [hc0], by field_simp [hc0]⟩
    set d0 := Q3 u.1
    set d1 := Q3 e1.1
    set d2 := Q3 w.1
    have hd0 : d0 ≠ 0 := u.2.2
    have hd1 : d1 ≠ 0 := e1.2.2
    have hd2 : d2 ≠ 0 := w.2.2
    have hQv_ne : d0 + d1 * lam ^ 2 ≠ 0 := by
      rcases hv_comb with ⟨sc, hsc, hv_eq⟩
      intro h0; apply v.2.2
      rw [hv_eq, Q3_vsmul, Q3_vadd, dot3_vsmul_right, he1_u, Q3_vsmul]
      change sc * sc * (d0 + 2 * (lam * 0) + lam * lam * d1) = 0
      linear_combination sc * sc * h0
    -- Pigeonhole over `sqs = {T : K | T ≠ 0 ∧ IsSquare T}`!
    let sqs : Finset K := Finset.univ.filter (fun T : K => T ≠ 0 ∧ IsSquare T)
    have hsqs_card : 2 * sqs.card = Fintype.card K - 1 := card_nonzero_squares h2
    let B1 := sqs.filter (fun T : K => d1 + d2 * T = 0)
    let B2 := sqs.filter (fun T : K => d0 * d1 + (d0 + d1 * lam ^ 2) * d2 * T = 0)
    let B3 := sqs.filter (fun T : K => (d0 + d1 * lam ^ 2) * d1 + d0 * d2 * T = 0)
    let B4 := sqs.filter (fun T : K => d0 * (d1 + d2 * T) ^ 2 + d1 ^ 2 * d2 * lam ^ 2 * T = 0)
    have hB1 : B1.card ≤ 1 := by
      convert card_linear_roots_le_one sqs (a := d2) (b := d1) hd2 using 2
      ext T; simp only [B1, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2'⟩ <;> exact ⟨h1, by linear_combination h2'⟩
    have hB2 : B2.card ≤ 1 := by
      convert card_linear_roots_le_one sqs (a := (d0 + d1 * lam ^ 2) * d2) (b := d0 * d1)
        (mul_ne_zero hQv_ne hd2) using 2
      ext T; simp only [B2, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2'⟩ <;> exact ⟨h1, by linear_combination h2'⟩
    have hB3 : B3.card ≤ 1 := by
      convert card_linear_roots_le_one sqs (a := d0 * d2) (b := (d0 + d1 * lam ^ 2) * d1)
        (mul_ne_zero hd0 hd2) using 2
      ext T; simp only [B3, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2'⟩ <;> exact ⟨h1, by linear_combination h2'⟩
    have hlt : ((B1 ∪ B2) ∪ (B3 ∪ B4)).card < sqs.card := by
      rcases hbranch with h13 | ⟨h9, hnsq⟩
      · have hB4 : B4.card ≤ 2 := by
          convert card_quad_roots_le_two sqs (a := d0 * d2 ^ 2)
            (b := (2 * d0 + d1 * lam ^ 2) * d1 * d2) (c := d0 * d1 ^ 2)
            (mul_ne_zero hd0 (pow_ne_zero 2 hd2)) using 2
          ext T; simp only [B4, Finset.mem_filter]
          constructor <;> rintro ⟨h1, h2'⟩ <;> exact ⟨h1, by linear_combination h2'⟩
        have hle : ((B1 ∪ B2) ∪ (B3 ∪ B4)).card ≤ B1.card + B2.card + B3.card + B4.card := by
          calc ((B1 ∪ B2) ∪ (B3 ∪ B4)).card ≤ (B1 ∪ B2).card + (B3 ∪ B4).card := Finset.card_union_le _ _
            _ ≤ (B1.card + B2.card) + (B3.card + B4.card) := Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
            _ = B1.card + B2.card + B3.card + B4.card := by omega
        omega
      · -- When `¬ IsSquare (d1 * Q3 v)`, the char-3 discriminant of `B4` is a non-square, so `B4 = ∅`!
        have hnsq' : ¬ IsSquare (d1 * (d0 + d1 * lam ^ 2)) := by
          intro hsq
          apply hnsq
          -- Relate `d1 = Q3 e1.1` to `Q3 (cross3 (cross3 x (y × v)) (y × v))` and `d0 + d1*lam^2` to `Q3 v.1`!
          obtain ⟨cw, hcw, hw_sm⟩ := mkNonIso_spec (cross3 y.1 v.1) hw_q
          obtain ⟨cu, hcu, hu_sm⟩ := mkNonIso_spec (cross3 x.1 w.1) hu_q'
          obtain ⟨ce1, hce1, he1_sm⟩ := mkNonIso_spec (cross3 u.1 w.1) he1_q
          rcases hv_comb with ⟨sc, hsc, hv_eq⟩
          have hqv : Q3 v.1 = sc * sc * (d0 + d1 * lam ^ 2) := by
            rw [hv_eq, Q3_vsmul, Q3_vadd, dot3_vsmul_right, he1_u, Q3_vsmul]
            change sc * sc * (d0 + 2 * (lam * 0) + lam * lam * d1) = _; ring
          have he1_rel : Q3 e1.1 = (ce1 * cu * cw ^ 2) * (ce1 * cu * cw ^ 2) *
              Q3 (cross3 (cross3 x.1 (cross3 y.1 v.1)) (cross3 y.1 v.1)) := by
            rw [he1_sm, Q3_vsmul, hu_sm, cross3_vsmul_left, Q3_vsmul, hw_sm, cross3_vsmul_right,
              cross3_vsmul_right, cross3_vsmul_left, Q3_vsmul, Q3_vsmul]
            ring
          have hnz_fac : ce1 * cu * cw ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero hce1 hcu) (pow_ne_zero 2 hcw)
          rcases hsq with ⟨r, hr⟩
          refine ⟨sc * (ce1 * cu * cw ^ 2)⁻¹ * r, ?_⟩
          apply mul_left_cancel₀ (pow_ne_zero 2 hnz_fac)
          have hinv : (ce1 * cu * cw ^ 2) * (ce1 * cu * cw ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hnz_fac
          have hrhs : (ce1 * cu * cw ^ 2) ^ 2 *
              (sc * (ce1 * cu * cw ^ 2)⁻¹ * r * (sc * (ce1 * cu * cw ^ 2)⁻¹ * r)) = sc ^ 2 * r ^ 2 := by
            calc _ = ((ce1 * cu * cw ^ 2) * (ce1 * cu * cw ^ 2)⁻¹) ^ 2 * (sc ^ 2 * r ^ 2) := by ring
              _ = 1 ^ 2 * (sc ^ 2 * r ^ 2) := by rw [hinv]
              _ = sc ^ 2 * r ^ 2 := by ring
          rw [hrhs, hqv]
          have h1 : d1 * (d0 + d1 * lam ^ 2) = (ce1 * cu * cw ^ 2) ^ 2 *
              Q3 (cross3 (cross3 x.1 (cross3 y.1 v.1)) (cross3 y.1 v.1)) * (d0 + d1 * lam ^ 2) := by
            change Q3 e1.1 * (d0 + d1 * lam ^ 2) = _; rw [he1_rel]; ring
          linear_combination -sc ^ 2 * h1 + sc ^ 2 * hr
        have hB4 : B4.card = 0 := by
          apply Finset.card_eq_zero.mpr
          ext T
          simp only [B4, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ h0
          apply hnsq'
          have h3 : (3 : K) = 0 := char3_three_eq_zero
          have hcomp : (2 * d0 * d2 ^ 2 * T + (2 * d0 + d1 * lam ^ 2) * d1 * d2) ^ 2 =
              (d1 * d2 * lam) ^ 2 * (d1 * (d0 + d1 * lam ^ 2)) := by
            linear_combination 4 * d0 * d2 ^ 2 * h0 + (d1 ^ 3 * d2 ^ 2 * lam ^ 2 * d0) * h3
          have hnz : d1 * d2 * lam ≠ 0 := mul_ne_zero (mul_ne_zero hd1 hd2) hlam
          set num := 2 * d0 * d2 ^ 2 * T + (2 * d0 + d1 * lam ^ 2) * d1 * d2
          refine ⟨num * (d1 * d2 * lam)⁻¹, ?_⟩
          apply mul_left_cancel₀ (pow_ne_zero 2 hnz)
          have hinv : (d1 * d2 * lam) * (d1 * d2 * lam)⁻¹ = 1 := mul_inv_cancel₀ hnz
          calc (d1 * d2 * lam) ^ 2 * (d1 * (d0 + d1 * lam ^ 2))
              = num ^ 2 := hcomp.symm
            _ = 1 ^ 2 * num ^ 2 := by ring
            _ = ((d1 * d2 * lam) * (d1 * d2 * lam)⁻¹) ^ 2 * num ^ 2 := by rw [hinv]
            _ = (d1 * d2 * lam) ^ 2 * (num * (d1 * d2 * lam)⁻¹ * (num * (d1 * d2 * lam)⁻¹)) := by ring
        have hle : ((B1 ∪ B2) ∪ (B3 ∪ B4)).card ≤ B1.card + B2.card + B3.card + B4.card := by
          calc ((B1 ∪ B2) ∪ (B3 ∪ B4)).card ≤ (B1 ∪ B2).card + (B3 ∪ B4).card := Finset.card_union_le _ _
            _ ≤ (B1.card + B2.card) + (B3.card + B4.card) := Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
            _ = B1.card + B2.card + B3.card + B4.card := by omega
        omega
    -- Pick `T ∈ sqs \ ((B1 ∪ B2) ∪ (B3 ∪ B4))`!
    have hsub_all : (B1 ∪ B2) ∪ (B3 ∪ B4) ⊆ sqs := by
      refine Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hdiff_ne : (sqs \ ((B1 ∪ B2) ∪ (B3 ∪ B4))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub2 : sqs ⊆ (B1 ∪ B2) ∪ (B3 ∪ B4) := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle2 := Finset.card_le_card hsub2
      omega
    rcases hdiff_ne with ⟨T, hT⟩
    rcases Finset.mem_sdiff.mp hT with ⟨hT_sq, hT_not⟩
    rcases (Finset.mem_filter.mp hT_sq).2 with ⟨hT0, ⟨t, ht_eq⟩⟩
    have ht : t ≠ 0 := fun ht0 => hT0 (by rw [ht_eq, ht0, mul_zero])
    have ht2 : t ^ 2 = T := by rw [sq, ht_eq]
    have hnot1 : T ∉ B1 := fun hm => hT_not (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
    have hnot2 : T ∉ B2 := fun hm => hT_not (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
    have hnot3 : T ∉ B3 := fun hm => hT_not (Finset.mem_union_right _ (Finset.mem_union_left _ hm))
    have hnot4 : T ∉ B4 := fun hm => hT_not (Finset.mem_union_right _ (Finset.mem_union_right _ hm))
    have hf1 : d1 + d2 * t ^ 2 ≠ 0 := by
      rw [ht2]; intro h0; exact hnot1 (Finset.mem_filter.mpr ⟨hT_sq, h0⟩)
    have hf2 : d0 * d1 + (d0 + d1 * lam ^ 2) * d2 * t ^ 2 ≠ 0 := by
      rw [ht2]; intro h0; exact hnot2 (Finset.mem_filter.mpr ⟨hT_sq, h0⟩)
    have hf3 : (d0 + d1 * lam ^ 2) * d1 + d0 * d2 * t ^ 2 ≠ 0 := by
      rw [ht2]; intro h0; exact hnot3 (Finset.mem_filter.mpr ⟨hT_sq, h0⟩)
    have hf4 : d0 * (d1 + d2 * t ^ 2) ^ 2 + d1 ^ 2 * d2 * lam ^ 2 * t ^ 2 ≠ 0 := by
      rw [ht2]; intro h0; exact hnot4 (Finset.mem_filter.mpr ⟨hT_sq, h0⟩)
    exact pair_eq_two_of_good_t_char3 hh hxu hyv huw hvw hyw huv hv_ext e1 he1_u he1_w hlam ht
      hv_comb hf1 hf2 hf3 hf4

/-- Complete classification of elements and squares in ANY finite field `K` of characteristic `3`
with `Fintype.card K = 9`: there exists `i : K` with `i * i = -1`, every element is `a + b * i`
with `a, b ∈ {0, 1, -1}`, nonzero squares are `{1, -1, i, -i}`, and non-squares are `{±1 ± i}`. -/
private lemma char3_card9_structure {K : Type*} [Field K] [CharP K 3] [Fintype K] [DecidableEq K]
    (hK9 : Fintype.card K = 9) :
    ∃ i : K, i * i = -1 ∧
      (∀ z : K, z = 0 ∨ z = 1 ∨ z = -1 ∨ z = i ∨ z = -i ∨
        z = 1 + i ∨ z = 1 - i ∨ z = -1 + i ∨ z = -1 - i) ∧
      (∀ z : K, (z ≠ 0 ∧ IsSquare z) ↔ (z = 1 ∨ z = -1 ∨ z = i ∨ z = -i)) ∧
      (∀ z : K, (¬ IsSquare z) ↔ (z = 1 + i ∨ z = 1 - i ∨ z = -1 + i ∨ z = -1 - i)) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_char3
  have h3 : (3 : K) = 0 := char3_three_eq_zero
  -- Step 1: Every `z ≠ 0` satisfies `z ^ 8 = 1` (Lagrange on `Kˣ`, `|Kˣ| = 8`)!
  have hpow8 : ∀ z : K, z ≠ 0 → z ^ 8 = 1 := fun z hz => by
    let u : Kˣ := Units.mk0 z hz
    have hcard_u : Fintype.card Kˣ = 8 := by rw [Fintype.card_units, hK9]
    have h1 := pow_card_eq_one (x := u)
    rw [hcard_u] at h1
    exact congrArg Units.val h1
  -- Step 2: There exists a non-square `g ≠ 0`; since `|sqs| = 4` and every square satisfies `s^4 = 1`,
  -- `g^4 ≠ 1` (because `X^4 - 1` has at most 4 roots, all already used by the 4 squares!), so `g^4 = -1`!
  let sqs : Finset K := Finset.univ.filter (fun z : K => z ≠ 0 ∧ IsSquare z)
  have hsqs_card : sqs.card = 4 := by
    have h : 2 * sqs.card = Fintype.card K - 1 := card_nonzero_squares (K := K) h2; omega
  have hsq_pow4 : ∀ s ∈ sqs, s ^ 4 = 1 := by
    intro s hs
    rcases (Finset.mem_filter.mp hs).2 with ⟨hs0, ⟨r, rfl⟩⟩
    have hr0 : r ≠ 0 := fun hr => hs0 (by simp [hr])
    have : (r * r) ^ 4 = r ^ 8 := by ring
    rw [this]; exact hpow8 r hr0
  -- Find `g ≠ 0` with `¬ IsSquare g`!
  have hnsq_ex : ∃ g : K, g ≠ 0 ∧ ¬ IsSquare g := by
    let nz := Finset.univ.erase (0 : K)
    have hnz_card : nz.card = 8 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hK9]
    have hdiff : (nz \ sqs).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      omega
    rcases hdiff with ⟨g, hg⟩
    rcases Finset.mem_sdiff.mp hg with ⟨hgnz, hgnot⟩
    have hg0 : g ≠ 0 := (Finset.mem_erase.mp hgnz).1
    exact ⟨g, hg0, fun hs => hgnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg0, hs⟩)⟩
  -- Wait: how do we know `g ^ 4 = -1` (not `1`)? Show `Finset.univ.filter (fun z : K => z ^ 4 = 1)` has card ≤ 4!
  have hroots4 : (Finset.univ.filter (fun z : K => z ^ 4 = 1)).card ≤ 4 := by
    -- `z^4 = 1` iff `z^2 = 1` or `z^2 = -1`, each quadratic has ≤ 2 roots!
    let R1 := Finset.univ.filter (fun z : K => z ^ 2 - 1 = 0)
    let R2 := Finset.univ.filter (fun z : K => z ^ 2 + 1 = 0)
    have hsub : Finset.univ.filter (fun z : K => z ^ 4 = 1) ⊆ R1 ∪ R2 := by
      intro z hz
      have h4 : z ^ 4 = 1 := (Finset.mem_filter.mp hz).2
      have hfac : (z ^ 2 - 1) * (z ^ 2 + 1) = 0 := by linear_combination h4
      rcases mul_eq_zero.mp hfac with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hR1 : R1.card ≤ 2 := by
      convert card_quad_roots_le_two (Finset.univ : Finset K) (a := 1) (b := 0) (c := -1) one_ne_zero using 2
      ext z; simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro h <;> linear_combination h
    have hR2 : R2.card ≤ 2 := by
      convert card_quad_roots_le_two (Finset.univ : Finset K) (a := 1) (b := 0) (c := 1) one_ne_zero using 2
      ext z; simp only [R2, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro h <;> linear_combination h
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
  have hroots_eq : Finset.univ.filter (fun z : K => z ^ 4 = 1) = sqs := by
    have hsub : sqs ⊆ Finset.univ.filter (fun z : K => z ^ 4 = 1) := fun s hs =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq_pow4 s hs⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  rcases hnsq_ex with ⟨g, hg0, hg_nsq⟩
  have hg4_ne1 : g ^ 4 ≠ 1 := by
    intro h1
    have hmem : g ∈ sqs := by rw [← hroots_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    exact hg_nsq (Finset.mem_filter.mp hmem).2.2
  have hg4_neg1 : g ^ 4 = -1 := by
    have h8 := hpow8 g hg0
    have hfac : (g ^ 4 - 1) * (g ^ 4 + 1) = 0 := by linear_combination h8
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (sub_eq_zero.mp h) hg4_ne1
    · linear_combination h
  let i : K := g ^ 2
  have hi2 : i * i = -1 := by dsimp only [i]; linear_combination hg4_neg1
  -- Show the 9 elements `{0, 1, -1, i, -i, 1+i, 1-i, -1+i, -1-i}` are pairwise distinct, hence exhaust `K`!
  have h1m1 : (1 : K) ≠ -1 := fun h => h2 (by linear_combination h)
  have hi_ne0 : i ≠ 0 := fun h0 => zero_ne_one (by linear_combination -hi2 + i * h0)
  have hi_ne1 : i ≠ 1 := fun h1 => h2 (by linear_combination hi2 - (i + 1) * h1)
  have hi_nem1 : i ≠ -1 := fun h1 => h2 (by linear_combination hi2 - (i - 1) * h1)
  have hlin_indep : ∀ a b : K, (a = 0 ∨ a = 1 ∨ a = -1) → (b = 0 ∨ b = 1 ∨ b = -1) →
      a + b * i = 0 → a = 0 ∧ b = 0 := by
    intro a b ha hb hab
    rcases hb with rfl | rfl | rfl
    · simp at hab; exact ⟨hab, rfl⟩
    · exfalso; rcases ha with rfl | rfl | rfl
      · exact hi_ne0 (by linear_combination hab)
      · exact hi_nem1 (by linear_combination hab)
      · exact hi_ne1 (by linear_combination hab)
    · exfalso; rcases ha with rfl | rfl | rfl
      · exact hi_ne0 (by linear_combination -hab)
      · exact hi_ne1 (by linear_combination -hab)
      · exact hi_nem1 (by linear_combination -hab)
  -- Build an injection from `Fin 3 × Fin 3` to `K` via `(a, b) ↦ (a : K) + (b : K) * i`!
  let coeff : Fin 3 → K := fun j => match j with | 0 => 0 | 1 => 1 | 2 => -1
  have hcoeff_sub : ∀ x y : Fin 3, coeff x - coeff y = 0 ∨ coeff x - coeff y = 1 ∨ coeff x - coeff y = -1 := by
    intro x y; fin_cases x <;> fin_cases y <;> dsimp only [coeff]
    · left; ring
    · right; right; ring
    · right; left; ring
    · right; left; ring
    · left; ring
    · right; right; linear_combination h3
    · right; right; ring
    · right; left; linear_combination -h3
    · left; ring
  have hcoeff_inj : Function.Injective coeff := by
    intro x y h
    fin_cases x <;> fin_cases y <;> dsimp only [coeff] at h ⊢
    · exact absurd h zero_ne_one
    · exact absurd h (fun h0 => zero_ne_one (by linear_combination -h0))
    · exact absurd h.symm zero_ne_one
    · exact absurd h h1m1
    · exact absurd h (fun h0 => zero_ne_one (by linear_combination h0))
    · exact absurd h.symm h1m1
  let pairMap : Fin 3 × Fin 3 → K := fun p => coeff p.1 + coeff p.2 * i
  have hpair_inj : Function.Injective pairMap := by
    intro p q hEq
    have hdiff : (coeff p.1 - coeff q.1) + (coeff p.2 - coeff q.2) * i = 0 := by
      dsimp only [pairMap] at hEq; linear_combination hEq
    obtain ⟨h1, h2'⟩ := hlin_indep _ _ (hcoeff_sub p.1 q.1) (hcoeff_sub p.2 q.2) hdiff
    exact Prod.ext (hcoeff_inj (sub_eq_zero.mp h1)) (hcoeff_inj (sub_eq_zero.mp h2'))
  have hpair_surj : Function.Surjective pairMap :=
    ((Fintype.bijective_iff_injective_and_card pairMap).mpr ⟨hpair_inj, by simp [hK9]⟩).2
  have hall : ∀ z : K, z = 0 ∨ z = 1 ∨ z = -1 ∨ z = i ∨ z = -i ∨
      z = 1 + i ∨ z = 1 - i ∨ z = -1 + i ∨ z = -1 - i := fun z => by
    rcases hpair_surj z with ⟨⟨a, b⟩, rfl⟩
    fin_cases a <;> fin_cases b <;> dsimp only [pairMap, coeff]
    · left; ring
    · right; right; right; left; ring
    · right; right; right; right; left; ring
    · right; left; ring
    · right; right; right; right; right; left; ring
    · right; right; right; right; right; right; left; ring
    · right; right; left; ring
    · right; right; right; right; right; right; right; left; ring
    · right; right; right; right; right; right; right; right; ring
  have hsq_mem : ∀ z : K, (z = 1 ∨ z = -1 ∨ z = i ∨ z = -i) → (z ≠ 0 ∧ IsSquare z) := by
    intro z hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨one_ne_zero, ⟨1, by ring⟩⟩
    · exact ⟨neg_ne_zero.mpr one_ne_zero, ⟨i, by grind⟩⟩
    · exact ⟨hi_ne0, ⟨1 - i, by grind⟩⟩
    · exact ⟨neg_ne_zero.mpr hi_ne0, ⟨1 + i, by grind⟩⟩
  have hsq_iff : ∀ z : K, (z ≠ 0 ∧ IsSquare z) ↔ (z = 1 ∨ z = -1 ∨ z = i ∨ z = -i) := by
    intro z
    constructor
    · intro hz
      have h4 : z ^ 4 = 1 := hsq_pow4 z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
      have hfac : (z - 1) * (z + 1) * (z - i) * (z + i) = 0 := by grind
      rcases mul_eq_zero.mp hfac with h123 | h4'
      · rcases mul_eq_zero.mp h123 with h12 | h3'
        · rcases mul_eq_zero.mp h12 with h1' | h2'
          · exact Or.inl (sub_eq_zero.mp h1')
          · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h2'))
        · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3')))
      · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h4')))
    · exact hsq_mem z
  have hnsq_iff : ∀ z : K, (¬ IsSquare z) ↔ (z = 1 + i ∨ z = 1 - i ∨ z = -1 + i ∨ z = -1 - i) := by
    intro z
    constructor
    · intro hnsq
      rcases hall z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd ⟨0, by ring⟩ hnsq
      · exact absurd (hsq_mem 1 (Or.inl rfl)).2 hnsq
      · exact absurd (hsq_mem (-1) (Or.inr (Or.inl rfl))).2 hnsq
      · exact absurd (hsq_mem i (Or.inr (Or.inr (Or.inl rfl)))).2 hnsq
      · exact absurd (hsq_mem (-i) (Or.inr (Or.inr (Or.inr rfl)))).2 hnsq
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · intro hz hsq
      have hz0 : z ≠ 0 := by
        rcases hz with rfl | rfl | rfl | rfl
        · intro h; exact one_ne_zero (hlin_indep 1 1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (by linear_combination h)).1
        · intro h; exact one_ne_zero (hlin_indep 1 (-1) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by linear_combination h)).1
        · intro h; exact neg_ne_zero.mpr one_ne_zero (hlin_indep (-1) 1 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (by linear_combination h)).1
        · intro h; exact neg_ne_zero.mpr one_ne_zero (hlin_indep (-1) (-1) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) (by linear_combination h)).1
      have h4 : z ^ 4 = 1 := hsq_pow4 z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0, hsq⟩)
      have h4_neg : z ^ 4 = -1 := by
        rcases hz with rfl | rfl | rfl | rfl <;> grind
      exact h1m1 (h4.symm.trans h4_neg)
  exact ⟨i, hi2, hall, hsq_iff, hnsq_iff⟩

/-- Helper for 3-ineq (`c1 ⊥ c2`) witnesses in an orthogonal basis `(e0, e1, e2)` with diagonal
norms `(d0, d1, d2)`: absorbs `P_v, P_c1, P_c2` and extracts orthogonal triangle `{c1, c2, c1 × c2}`! -/
private lemma pair_eq_two_of_3ineq_basis
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0)
    {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    {x y : NonIsoPt K}
    {e0 e1 e2 : Vec3 K} {d0 d1 d2 : K}
    (h01 : dot3 e0 e1 = 0) (h02 : dot3 e0 e2 = 0) (h12 : dot3 e1 e2 = 0)
    (hq0 : Q3 e0 = d0) (hq1 : Q3 e1 = d1) (hq2 : Q3 e2 = d2)
    (xv yv uv vv wv a1v b1v c1v a2v b2v c2v : Vec3 K)
    (hx_eq : ∃ s : K, s ≠ 0 ∧ x.1 = vsmul s (vadd (vadd (vsmul xv.1 e0) (vsmul xv.2.1 e1)) (vsmul xv.2.2 e2)))
    (hy_eq : ∃ s : K, s ≠ 0 ∧ y.1 = vsmul s (vadd (vadd (vsmul yv.1 e0) (vsmul yv.2.1 e1)) (vsmul yv.2.2 e2)))
    (hqu : diagDot d0 d1 d2 uv uv ≠ 0) (hqv : diagDot d0 d1 d2 vv vv ≠ 0)
    (hqw : diagDot d0 d1 d2 wv wv ≠ 0) (hqa1 : diagDot d0 d1 d2 a1v a1v ≠ 0)
    (hqb1 : diagDot d0 d1 d2 b1v b1v ≠ 0) (hqc1 : diagDot d0 d1 d2 c1v c1v ≠ 0)
    (hqa2 : diagDot d0 d1 d2 a2v a2v ≠ 0) (hqb2 : diagDot d0 d1 d2 b2v b2v ≠ 0)
    (hqc2 : diagDot d0 d1 d2 c2v c2v ≠ 0)
    (hxu : diagDot d0 d1 d2 uv xv = 0) (hyv : diagDot d0 d1 d2 vv yv = 0)
    (huw : diagDot d0 d1 d2 uv wv = 0) (hvw : diagDot d0 d1 d2 vv wv = 0)
    (hyw : diagDot d0 d1 d2 yv wv = 0)
    (ha1u : diagDot d0 d1 d2 uv a1v = 0) (hb1v : diagDot d0 d1 d2 vv b1v = 0)
    (ha1b1 : diagDot d0 d1 d2 a1v b1v = 0) (hc1a1 : diagDot d0 d1 d2 c1v a1v = 0)
    (hc1b1 : diagDot d0 d1 d2 c1v b1v = 0)
    (ha2u : diagDot d0 d1 d2 uv a2v = 0) (hb2v : diagDot d0 d1 d2 vv b2v = 0)
    (ha2b2 : diagDot d0 d1 d2 a2v b2v = 0) (hc2a2 : diagDot d0 d1 d2 c2v a2v = 0)
    (hc2b2 : diagDot d0 d1 d2 c2v b2v = 0)
    (hc1c2 : diagDot d0 d1 d2 c1v c2v = 0) :
    h {x, y} = 2 := by
  let emb : Vec3 K → Vec3 K := fun p => vadd (vadd (vsmul p.1 e0) (vsmul p.2.1 e1)) (vsmul p.2.2 e2)
  have hemb_dot : ∀ p q : Vec3 K, dot3 (emb p) (emb q) = diagDot d0 d1 d2 p q := fun p q => by
    simp only [emb, diagDot, dot3_vadd_left, dot3_vadd_right, dot3_vsmul_left, dot3_vsmul_right,
      h01, h02, h12, dot3_comm e1 e0, dot3_comm e2 e0, dot3_comm e2 e1]
    have h0' : dot3 e0 e0 = d0 := hq0
    have h1' : dot3 e1 e1 = d1 := hq1
    have h2' : dot3 e2 e2 = d2 := hq2
    rw [h0', h1', h2']; ring
  have hemb_Q : ∀ p : Vec3 K, Q3 (emb p) = diagDot d0 d1 d2 p p := fun p => hemb_dot p p
  let mk (p : Vec3 K) (hp : diagDot d0 d1 d2 p p ≠ 0) : NonIsoPt K :=
    mkNonIso (emb p) (by rwa [hemb_Q])
  have hdot_mk : ∀ {p q : Vec3 K} (hp : diagDot d0 d1 d2 p p ≠ 0) (hq : diagDot d0 d1 d2 q q ≠ 0),
      diagDot d0 d1 d2 p q = 0 → dot3 (mk p hp).1 (mk q hq).1 = 0 := fun {p q} hp hq h0 => by
    obtain ⟨s1, _, h1⟩ := mkNonIso_spec (emb p) (by rwa [hemb_Q])
    obtain ⟨s2, _, h2'⟩ := mkNonIso_spec (emb q) (by rwa [hemb_Q])
    rw [h1, h2', dot3_vsmul_left, dot3_vsmul_right, hemb_dot, h0, mul_zero, mul_zero]
  let u := mk uv hqu
  let v := mk vv hqv
  let w := mk wv hqw
  let a1 := mk a1v hqa1
  let b1 := mk b1v hqb1
  let c1 := mk c1v hqc1
  let a2 := mk a2v hqa2
  let b2 := mk b2v hqb2
  let c2 := mk c2v hqc2
  have hxu' : dot3 u.1 x.1 = 0 := by
    obtain ⟨su, _, hu_sm⟩ := mkNonIso_spec (emb uv) (by rwa [hemb_Q])
    rcases hx_eq with ⟨sx, _, hx_sm⟩
    rw [hu_sm, hx_sm, dot3_vsmul_left, dot3_vsmul_right, hemb_dot, hxu, mul_zero, mul_zero]
  have hyv' : dot3 v.1 y.1 = 0 := by
    obtain ⟨sv, _, hv_sm⟩ := mkNonIso_spec (emb vv) (by rwa [hemb_Q])
    rcases hy_eq with ⟨sy, _, hy_sm⟩
    rw [hv_sm, hy_sm, dot3_vsmul_left, dot3_vsmul_right, hemb_dot, hyv, mul_zero, mul_zero]
  have hyw' : dot3 y.1 w.1 = 0 := by
    obtain ⟨sw, _, hw_sm⟩ := mkNonIso_spec (emb wv) (by rwa [hemb_Q])
    rcases hy_eq with ⟨sy, _, hy_sm⟩
    rw [hy_sm, hw_sm, dot3_vsmul_left, dot3_vsmul_right, hemb_dot, hyw, mul_zero, mul_zero]
  let S0 := insert y (polarLine u)
  let S1 := S0 ∪ polarLine v
  let S2 := S1 ∪ polarLine c1
  let S3 := S2 ∪ polarLine c2
  have hS1 : h S1 ≤ h S0 := hh.zero_cost_absorb_orth h2 (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem ((mem_polarLine_iff u w).mpr (hdot_mk hqu hqw huw)))
    hyw' hyv' (hdot_mk hqv hqw hvw)
  have hS2 : h S2 ≤ h S1 := hh.zero_cost_absorb_orth h2
    (Finset.mem_union_left _ (Finset.mem_insert_of_mem ((mem_polarLine_iff u a1).mpr (hdot_mk hqu hqa1 ha1u))))
    (Finset.mem_union_right _ ((mem_polarLine_iff v b1).mpr (hdot_mk hqv hqb1 hb1v)))
    (hdot_mk hqa1 hqb1 ha1b1) (hdot_mk hqc1 hqa1 hc1a1) (hdot_mk hqc1 hqb1 hc1b1)
  have hS3 : h S3 ≤ h S2 := hh.zero_cost_absorb_orth h2
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem ((mem_polarLine_iff u a2).mpr (hdot_mk hqu hqa2 ha2u)))))
    (Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_polarLine_iff v b2).mpr (hdot_mk hqv hqb2 hb2v))))
    (hdot_mk hqa2 hqb2 ha2b2) (hdot_mk hqc2 hqa2 hc2a2) (hdot_mk hqc2 hqb2 hc2b2)
  have hc12 : dot3 c1.1 c2.1 = 0 := hdot_mk hqc1 hqc2 hc1c2
  have hc3_q : Q3 (cross3 c1.1 c2.1) ≠ 0 := by
    rw [Q3_cross3_of_orth hc12]; exact mul_ne_zero c1.2.2 c2.2.2
  let c3 := mkNonIso (cross3 c1.1 c2.1) hc3_q
  have hc13 : dot3 c1.1 c3.1 = 0 := by
    rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_left _ _
  have hc23 : dot3 c2.1 c3.1 = 0 := by
    rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_right _ _
  exact hh.pair_eq_two_of_tri_bound h2 hxu' (by linarith)
    (Finset.mem_union_right _ ((mem_polarLine_iff c2 c1).mpr (by rw [dot3_comm]; exact hc12)))
    (Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_polarLine_iff c1 c2).mpr hc12)))
    (Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_polarLine_iff c1 c3).mpr hc13)))
    hc12 hc13 hc23

/-- Standalone Orbit (B1) witness in `𝔽_9` (`diag(1, 1, 1)`, `x = (1,0,0), y = (1,1,0)`). -/
private lemma symPG2_card9_orbitB1
    {K : Type*} [Field K] [CharP K 3] [Fintype K] [DecidableEq K]
    {i : K} (hi2 : i * i = -1) (hi_ne0 : i ≠ 0) (hi_p1 : 1 + i ≠ 0) (hi_m1 : 1 - i ≠ 0)
    {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    {x y : NonIsoPt K} {f0 f1 f2 : Vec3 K}
    (hf01 : dot3 f0 f1 = 0) (hf02 : dot3 f0 f2 = 0) (hf12 : dot3 f1 f2 = 0)
    (hqf0 : Q3 f0 = 1) (hqf1 : Q3 f1 = 1) (hqf2 : Q3 f2 = 1)
    (hx_eq : ∃ s : K, s ≠ 0 ∧ x.1 = vsmul s (vadd (vadd (vsmul 1 f0) (vsmul 0 f1)) (vsmul 0 f2)))
    (hy_eq : ∃ s : K, s ≠ 0 ∧ y.1 = vsmul s (vadd (vadd (vsmul 1 f0) (vsmul 1 f1)) (vsmul 0 f2))) :
    h {x, y} = 2 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_char3
  have h3 : (3 : K) = 0 := char3_three_eq_zero
  refine pair_eq_two_of_3ineq_basis h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
    (1, 0, 0) (1, 1, 0) (0, 1, 1 + i) (1, -1, 1 + i) (1 + i, -(1 + i), 1)
    (1, 0, 0) (0, -(1 + i), -1) (0, 1, -(1 + i))
    (1, 1 + i, -1) (-(1 + i), 1 - i, 1 - i) (-i, -i, 1 + i)
    hx_eq hy_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [diagDot]; grind

/-- Standalone Orbit (B2) witness in `𝔽_9` (`diag(1+i, 1+i, 1)`, `x = (1,0,0), y = (1,1,0)`). -/
private lemma symPG2_card9_orbitB2
    {K : Type*} [Field K] [CharP K 3] [Fintype K] [DecidableEq K]
    {i : K} (hi2 : i * i = -1) (hi_ne0 : i ≠ 0) (hi_p1 : 1 + i ≠ 0) (hu1_ne : -1 + i ≠ 0)
    {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    {x y : NonIsoPt K} {f0 f1 f2 : Vec3 K}
    (hf01 : dot3 f0 f1 = 0) (hf02 : dot3 f0 f2 = 0) (hf12 : dot3 f1 f2 = 0)
    (hqf0 : Q3 f0 = 1 + i) (hqf1 : Q3 f1 = 1 + i) (hqf2 : Q3 f2 = 1)
    (hx_eq : ∃ s : K, s ≠ 0 ∧ x.1 = vsmul s (vadd (vadd (vsmul 1 f0) (vsmul 0 f1)) (vsmul 0 f2)))
    (hy_eq : ∃ s : K, s ≠ 0 ∧ y.1 = vsmul s (vadd (vadd (vsmul 1 f0) (vsmul 1 f1)) (vsmul 0 f2))) :
    h {x, y} = 2 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_char3
  have h3 : (3 : K) = 0 := char3_three_eq_zero
  refine pair_eq_two_of_3ineq_basis h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
    (1, 0, 0) (1, 1, 0) (0, 1, 0) (1, -1, 0) (0, 0, 1)
    (1, 0, 1) (1, 1, -(1 + i)) (1, 1 - i, -(1 + i))
    (1, 0, -1) (1, 1, 1 + i) (1, 1 - i, 1 + i)
    hx_eq hy_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [diagDot]; grind

/-- Standalone helper for `card K = 9`: any candidate `wv ∈ P_y` giving exterior `v = y × wv`
with `x ∦ v` and `¬ IsSquare (Q3 x - (x·wv)^2 / Q3 wv)` implies `h {x, y} = 2`! -/
private lemma symPG2_card9_try_w
    {K : Type*} [Field K] [CharP K 3] [Fintype K] [DecidableEq K]
    (hK9 : Fintype.card K = 9)
    {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    {x y : NonIsoPt K} (hxy : dot3 x.1 y.1 ≠ 0)
    (wv : Vec3 K) (hyw : dot3 y.1 wv = 0) (hqw : Q3 wv ≠ 0)
    (hqw_sq : IsSquare (Q3 wv / Q3 y.1)) (hxv_raw : dot3 x.1 (cross3 y.1 wv) ≠ 0)
    (hphi_nsq : ¬ IsSquare (Q3 x.1 - dot3 x.1 wv ^ 2 / Q3 wv)) :
    h {x, y} = 2 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_char3
  obtain ⟨i, hi2, _, _, _⟩ := char3_card9_structure hK9
  have hneg_sq : ∀ z : K, IsSquare (-z) ↔ IsSquare z := fun z => by
    constructor
    · rintro ⟨r, hr⟩; exact ⟨i * r, by linear_combination -hr - r ^ 2 * hi2⟩
    · rintro ⟨r, hr⟩; exact ⟨i * r, by linear_combination -hr - r ^ 2 * hi2⟩
  have hqv_raw : Q3 (cross3 y.1 wv) ≠ 0 := by
    rw [Q3_cross3_of_orth hyw]; exact mul_ne_zero y.2.2 hqw
  let v := mkNonIso (cross3 y.1 wv) hqv_raw
  have hyv : dot3 v.1 y.1 = 0 := by
    rw [dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_left _ _
  have hxv : dot3 x.1 v.1 ≠ 0 := by
    rw [dot3_comm]
    intro h0
    have h1 := (dot3_mkNonIso_eq_zero_iff (cross3 y.1 wv) hqv_raw x.1).mp h0
    rw [dot3_comm] at h1
    exact hxv_raw h1
  have hv_ext : IsExterior v := by
    rw [IsExterior, Q3_mkNonIso_isSquare_iff, hneg_sq, Q3_cross3_of_orth hyw]
    rw [isSquare_mul_iff h2 y.2.2 hqw]
    exact (isSquare_div_iff h2 hqw y.2.2).mp hqw_sq |>.symm
  obtain ⟨cv, hcv, hv_sm⟩ := mkNonIso_spec (cross3 y.1 wv) hqv_raw
  have hyxv : cross3 y.1 v.1 = vsmul (-(cv * Q3 y.1)) wv := by
    rw [hv_sm, cross3_vsmul_right, cross3_cross3, hyw]
    rcases wv with ⟨a, b, c⟩
    simp only [vsmul, vsub, zero_mul, zero_sub, Prod.mk.injEq]
    exact ⟨by change cv * -(Q3 y.1 * a) = _; ring,
           by change cv * -(Q3 y.1 * b) = _; ring,
           by change cv * -(Q3 y.1 * c) = _; ring⟩
  set sc := -(cv * Q3 y.1)
  have hsc : sc ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hcv y.2.2)
  have hphi_ne : Q3 x.1 - dot3 x.1 wv ^ 2 / Q3 wv ≠ 0 := fun h0 =>
    hphi_nsq (by rw [h0]; exact ⟨0, by ring⟩)
  have hu_q_w : Q3 (cross3 x.1 wv) ≠ 0 := by
    rw [Q3_cross3]
    intro h0; apply hphi_ne
    field_simp [hqw]; linear_combination h0
  have hu_q : Q3 (cross3 x.1 (cross3 y.1 v.1)) ≠ 0 := by
    rw [hyxv, cross3_vsmul_right, Q3_vsmul]
    exact mul_ne_zero (mul_ne_zero hsc hsc) hu_q_w
  have hnsq_prod : ¬ IsSquare (Q3 (cross3 (cross3 x.1 (cross3 y.1 v.1)) (cross3 y.1 v.1)) * Q3 v.1) := by
    have hqv_sq : IsSquare (Q3 v.1) := (hneg_sq _).mp hv_ext
    intro hsq
    have hsq1 : IsSquare (Q3 (cross3 (cross3 x.1 (cross3 y.1 v.1)) (cross3 y.1 v.1))) := by
      have hnz1 : Q3 (cross3 (cross3 x.1 (cross3 y.1 v.1)) (cross3 y.1 v.1)) ≠ 0 := by
        rw [Q3_cross3_of_orth (by rw [dot3_comm]; exact dot3_cross3_right _ _)]
        refine mul_ne_zero hu_q ?_
        rw [hyxv, Q3_vsmul]; exact mul_ne_zero (mul_ne_zero hsc hsc) hqw
      exact ((isSquare_mul_iff h2 hnz1 v.2.2).mp hsq).mpr hqv_sq
    have hsc4 : Q3 (cross3 (cross3 x.1 (cross3 y.1 v.1)) (cross3 y.1 v.1)) =
        (sc * sc) * (sc * sc) * (Q3 (cross3 x.1 wv) * Q3 wv) := by
      rw [hyxv, cross3_vsmul_right, cross3_vsmul_right, cross3_vsmul_left, Q3_vsmul, Q3_vsmul,
        Q3_cross3_of_orth (by rw [dot3_comm]; exact dot3_cross3_right _ _)]
      ring
    rw [hsc4] at hsq1
    have hsq2 : IsSquare (Q3 (cross3 x.1 wv) * Q3 wv) :=
      (isSquare_mul_sq_iff (mul_ne_zero hsc hsc)).mp hsq1
    have hphi_eq : Q3 (cross3 x.1 wv) * Q3 wv = (Q3 wv * Q3 wv) * (Q3 x.1 - dot3 x.1 wv ^ 2 / Q3 wv) := by
      rw [Q3_cross3]; field_simp [hqw]
    rw [hphi_eq] at hsq2
    exact hphi_nsq ((isSquare_mul_sq_iff hqw).mp hsq2)
  exact pair_eq_two_of_ext_v_char3 hh hxy hyv hxv hv_ext hu_q (Or.inr ⟨by omega, hnsq_prod⟩)

/-- Closed-form algebraic proof of `h {x, y} = 2` for `Fintype.card K = 9`, `[CharP K 3]`
(zero `native_decide`, zero `Fin 9` enumeration — purely algebraic via `char3_card9_structure`!). -/
private lemma symPG2_pair_eq_two_card9
    {K : Type*} [Field K] [CharP K 3] [Fintype K] [DecidableEq K]
    (hK9 : Fintype.card K = 9)
    {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    {x y : NonIsoPt K} (hxy_ne : x ≠ y) (hxy : dot3 x.1 y.1 ≠ 0) :
    h {x, y} = 2 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_char3
  have h3 : (3 : K) = 0 := char3_three_eq_zero
  obtain ⟨i, hi2, hall, hsq_iff, hnsq_iff⟩ := char3_card9_structure hK9
  have hi_ne0 : i ≠ 0 := fun h0 => zero_ne_one (by linear_combination -hi2 + i * h0)
  have hi_p1 : (1 : K) + i ≠ 0 := fun h0 => by
    have hsq : IsSquare (0 : K) := ⟨0, by ring⟩
    rw [← h0] at hsq
    exact (hnsq_iff (1 + i)).mpr (Or.inl rfl) hsq
  have hi_m1 : (1 : K) - i ≠ 0 := fun h0 => by
    have hsq : IsSquare (0 : K) := ⟨0, by ring⟩
    rw [← h0] at hsq
    exact (hnsq_iff (1 - i)).mpr (Or.inr (Or.inl rfl)) hsq
  have hneg_sq : ∀ z : K, IsSquare (-z) ↔ IsSquare z := fun z => by
    constructor
    · rintro ⟨r, hr⟩; exact ⟨i * r, by linear_combination -hr - r ^ 2 * hi2⟩
    · rintro ⟨r, hr⟩; exact ⟨i * r, by linear_combination -hr - r ^ 2 * hi2⟩
  have try_w := symPG2_card9_try_w hK9 hh hxy
  -- Split on whether `w0 := cross3 x.1 y.1` is non-isotropic!
  by_cases hqw0 : Q3 (cross3 x.1 y.1) ≠ 0
  · -- Non-isotropic `w0 = x × y`: work in orthogonal basis `(y, e1 = y × w0, w0)`!
    let w0 := cross3 x.1 y.1
    have hyw0 : dot3 y.1 w0 = 0 := dot3_cross3_right _ _
    have hxw0 : dot3 x.1 w0 = 0 := dot3_cross3_left _ _
    let e1 := cross3 y.1 w0
    have hqe1 : Q3 e1 ≠ 0 := by rw [Q3_cross3_of_orth hyw0]; exact mul_ne_zero y.2.2 hqw0
    have hye1 : dot3 y.1 e1 = 0 := dot3_cross3_left _ _
    have hw0e1 : dot3 w0 e1 = 0 := dot3_cross3_right _ _
    have hx_exp := orth_basis_expand hye1 hyw0 (by rw [dot3_comm]; exact hw0e1) y.2.2 hqe1 hqw0 x.1
    rw [hxw0, zero_div] at hx_exp
    set a := dot3 x.1 y.1 / Q3 y.1
    set b := dot3 x.1 e1 / Q3 e1
    have ha : a ≠ 0 := div_ne_zero hxy y.2.2
    have hb : b ≠ 0 := by
      intro hb0
      have hx_sm : x.1 = vsmul a y.1 := by rw [hx_exp, hb0]; simp [vsmul, vadd]
      exact hxy_ne (Subtype.ext (isPG2Rep_eq_of_smul y.2.1 x.2.1 hx_sm).1.symm)
    set A := a ^ 2 * Q3 y.1
    have hA_eq : A = dot3 x.1 y.1 ^ 2 / Q3 y.1 := by dsimp only [A, a]; field_simp [y.2.2]
    have hA_ne : A ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) y.2.2
    have hQx_split : Q3 x.1 = A + b ^ 2 * Q3 e1 := by
      conv_lhs => rw [hx_exp]
      simp only [Q3, dot3_vadd_left, dot3_vadd_right, dot3_vsmul_left, dot3_vsmul_right,
        hye1, hyw0, hw0e1, dot3_comm e1 y.1, dot3_comm w0 y.1, dot3_comm e1 w0, A]
      ring
    have hqw0_rel : Q3 w0 = Q3 y.1 * (Q3 x.1 - A) := by
      dsimp only [w0]; rw [Q3_cross3, hA_eq]; field_simp [y.2.2]
    -- Helper: test `w(t) = e1 + t • w0` (`t ≠ 0`)!
    have try_t : ∀ t : K, t ≠ 0 →
        Q3 y.1 + t ^ 2 ≠ 0 →
        IsSquare (Q3 w0 * (1 + t ^ 2 / Q3 y.1)) →
        ¬ IsSquare ((A + Q3 x.1 * (t ^ 2 / Q3 y.1)) / (1 + t ^ 2 / Q3 y.1)) →
        h {x, y} = 2 := by
      intro t ht hden hsq_w hnsq_phi
      let wt := vadd e1 (vsmul t w0)
      have hywt : dot3 y.1 wt = 0 := by rw [dot3_vadd_right, dot3_vsmul_right, hye1, hyw0]; ring
      have hqwt : Q3 wt = Q3 w0 * (Q3 y.1 + t ^ 2) := by
        rw [Q3_vadd, dot3_vsmul_right, dot3_comm e1 w0, hw0e1, Q3_vsmul]
        have hqe1' : Q3 e1 = Q3 y.1 * Q3 w0 := Q3_cross3_of_orth hyw0
        rw [hqe1']; ring
      have hqwt_ne : Q3 wt ≠ 0 := by rw [hqwt]; exact mul_ne_zero hqw0 hden
      have hdiv_sq : IsSquare (Q3 wt / Q3 y.1) := by
        rw [hqwt]
        convert hsq_w using 1; field_simp [y.2.2]
      have hxv_ne : dot3 x.1 (cross3 y.1 wt) ≠ 0 := by
        -- `y × wt = y × (e1 + t w0) = -(Q3 y) w0 + t e1`, so `x · (y × wt) = t * (x · e1) = t * b * Q3 e1 ≠ 0`!
        have hyx : cross3 y.1 wt = vadd (vsmul (-Q3 y.1) w0) (vsmul t e1) := by
          dsimp only [wt, e1]
          rw [show cross3 y.1 (vadd (cross3 y.1 w0) (vsmul t w0)) =
              vadd (cross3 y.1 (cross3 y.1 w0)) (vsmul t (cross3 y.1 w0)) by
                rcases y.1 with ⟨y1, y2, y3⟩; rcases w0 with ⟨w1, w2, w3⟩
                simp only [cross3, vadd, vsmul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩]
          rw [cross3_cross3, hyw0]
          rcases w0 with ⟨w1, w2, w3⟩; rcases cross3 y.1 (w1, w2, w3) with ⟨e11, e12, e13⟩
          simp only [vadd, vsub, vsmul, zero_mul, zero_sub, Prod.mk.injEq]
          exact ⟨by change -(Q3 y.1 * w1) + _ = _; ring,
                 by change -(Q3 y.1 * w2) + _ = _; ring,
                 by change -(Q3 y.1 * w3) + _ = _; ring⟩
        rw [hyx, dot3_vadd_right, dot3_vsmul_right, dot3_vsmul_right, hxw0, mul_zero, zero_add]
        have hxe1 : dot3 x.1 e1 = b * Q3 e1 := by dsimp only [b]; field_simp [hqe1]
        rw [hxe1]; exact mul_ne_zero ht (mul_ne_zero hb hqe1)
      have hphi_eq : Q3 x.1 - dot3 x.1 wt ^ 2 / Q3 wt =
          (A + Q3 x.1 * (t ^ 2 / Q3 y.1)) / (1 + t ^ 2 / Q3 y.1) := by
        have hxwt : dot3 x.1 wt = b * Q3 e1 := by
          dsimp only [wt]; rw [dot3_vadd_right, dot3_vsmul_right, hxw0, mul_zero, add_zero]
          dsimp only [b]; field_simp [hqe1]
        have hqe1' : Q3 e1 = Q3 y.1 * Q3 w0 := Q3_cross3_of_orth hyw0
        have h1u : 1 + t ^ 2 / Q3 y.1 ≠ 0 := by
          rw [show 1 + t ^ 2 / Q3 y.1 = (Q3 y.1 + t ^ 2) / Q3 y.1 by field_simp [y.2.2]]
          exact div_ne_zero hden y.2.2
        rw [hxwt, hqwt, hQx_split, hqe1']
        field_simp [y.2.2, hqw0, hden, h1u]; ring
      rw [← hphi_eq] at hnsq_phi
      exact try_w wt hywt hqwt_ne hdiv_sq hxv_ne hnsq_phi
    -- Also helper: test `w = w0`! (Only needs `Q3 w0 / Q3 y` square AND `¬ IsSquare (Q3 x)`!)
    have try_w0 : IsSquare (Q3 w0 / Q3 y.1) → ¬ IsSquare (Q3 x.1) → h {x, y} = 2 := by
      intro hdiv hqx_nsq
      have hxv_ne : dot3 x.1 (cross3 y.1 w0) ≠ 0 := by
        change dot3 x.1 e1 ≠ 0
        have : dot3 x.1 e1 = b * Q3 e1 := by dsimp only [b]; field_simp [hqe1]
        rw [this]; exact mul_ne_zero hb hqe1
      have hphi : Q3 x.1 - dot3 x.1 w0 ^ 2 / Q3 w0 = Q3 x.1 := by rw [hxw0]; ring
      exact try_w w0 hyw0 hqw0 hdiv hxv_ne (by rwa [hphi])
    -- Helper: pick `t : K` with `t ^ 2 / Q3 y = u` whenever `IsSquare (u * Q3 y)` and `u ≠ 0`!
    have try_u : ∀ u : K, u ≠ 0 → IsSquare (u * Q3 y.1) → 1 + u ≠ 0 →
        IsSquare (Q3 w0 * (1 + u)) → ¬ IsSquare ((A + Q3 x.1 * u) / (1 + u)) → h {x, y} = 2 := by
      intro u hu hsq h1u hsqw hnsq
      rcases hsq with ⟨t, ht_eq⟩
      have ht : t ≠ 0 := fun h0 => mul_ne_zero hu y.2.2 (by rw [ht_eq, h0, mul_zero])
      have htu : t ^ 2 / Q3 y.1 = u := by rw [sq, ← ht_eq]; field_simp [y.2.2]
      have hden : Q3 y.1 + t ^ 2 ≠ 0 := by
        rw [sq, ← ht_eq]; intro h0; apply h1u
        have : Q3 y.1 * (1 + u) = 0 := by linear_combination h0
        exact (mul_eq_zero.mp this).resolve_left y.2.2
      exact try_t t ht hden (by rwa [htu]) (by rwa [htu])
    -- Now the 4 clean square-class cases of `(IsSquare (Q3 y.1), IsSquare (Q3 w0))`!
    by_cases hqy_sq : IsSquare (Q3 y.1)
    · by_cases hqw0_sq : IsSquare (Q3 w0)
      · -- Subcase 1: `Q(y) ∈ S`, `Q(w0) ∈ S`!
        by_cases hqx_sq : IsSquare (Q3 x.1)
        · -- `Q(x) ∈ S`, `Q(y) ∈ S`, `Q(w0) ∈ S`, `A ∈ S`, `A ≠ Q(x)`.
          -- Test `u = 1` (`1 + 1 = -1 ∈ S`!): `phi(1) = -(A + Q(x))`!
          have hA_sq : IsSquare A := by
            dsimp only [A]; rcases hqy_sq with ⟨ry, hry⟩; exact ⟨a * ry, by rw [hry]; ring⟩
          by_cases hAx : A + Q3 x.1 = 0
          · -- **ORBIT (B1):** `Q(x), Q(y), Q(w0) ∈ S` and `A = -Q(x)`!
            -- Build orthonormal basis `(e0', e1', e2')` with `Q = 1, 1, 1` and `x = [e0']`, `y = [e0' + e1']`!
            rcases hqx_sq with ⟨rx, hrx⟩
            rcases hqw0_sq with ⟨rw0, hrw0⟩
            have hrx0 : rx ≠ 0 := fun h => x.2.2 (by rw [hrx, h, mul_zero])
            have hrw0_0 : rw0 ≠ 0 := fun h => hqw0 (by rw [hrw0, h, mul_zero])
            let f0 := vsmul rx⁻¹ x.1
            let f2 := vsmul rw0⁻¹ w0
            let f1_raw := cross3 f0 f2
            have hqf0 : Q3 f0 = 1 := by rw [Q3_vsmul, hrx]; field_simp [hrx0]
            have hqf2 : Q3 f2 = 1 := by rw [Q3_vsmul, hrw0]; field_simp [hrw0_0]
            have hf02 : dot3 f0 f2 = 0 := by rw [dot3_vsmul_left, dot3_vsmul_right, hxw0, mul_zero, mul_zero]
            have hqf1r : Q3 f1_raw = 1 := by rw [Q3_cross3_of_orth hf02, hqf0, hqf2, mul_one]
            have hf01r : dot3 f0 f1_raw = 0 := dot3_cross3_left _ _
            have hf12r : dot3 f1_raw f2 = 0 := by rw [dot3_comm]; exact dot3_cross3_right _ _
            -- Express `y.1 = p0•f0 + p1•f1_raw` (`dot3 y f2 = 0`); check `p0^2 = p1^2`!
            have hyf2 : dot3 y.1 f2 = 0 := by rw [dot3_vsmul_right, hyw0, mul_zero]
            have hy_exp := orth_basis_expand hf01r hf02 hf12r (by rw [hqf0]; exact one_ne_zero)
              (by rw [hqf1r]; exact one_ne_zero) (by rw [hqf2]; exact one_ne_zero) y.1
            rw [hyf2, zero_div, hqf0, hqf1r, div_one, div_one] at hy_exp
            set p0 := dot3 y.1 f0
            set p1 := dot3 y.1 f1_raw
            have hp0 : p0 ≠ 0 := by
              dsimp only [p0, f0]; rw [dot3_vsmul_right, dot3_comm]; exact mul_ne_zero (inv_ne_zero hrx0) hxy
            have hp_sq : p0 ^ 2 = p1 ^ 2 := by
              have hqy_p : Q3 y.1 = p0 ^ 2 + p1 ^ 2 := by
                conv_lhs => rw [hy_exp]
                simp only [Q3, dot3_vadd_left, dot3_vadd_right, dot3_vsmul_left, dot3_vsmul_right,
                  hf01r, hf02, hf12r, dot3_comm f1_raw f0, dot3_comm f2 f0, dot3_comm f2 f1_raw]
                have h0' : dot3 f0 f0 = 1 := hqf0
                have h1' : dot3 f1_raw f1_raw = 1 := hqf1r
                rw [h0', h1']; ring
              have hp0_sq : p0 ^ 2 = A * Q3 y.1 / Q3 x.1 := by
                dsimp only [p0, f0]; rw [dot3_vsmul_right, dot3_comm y.1 x.1, hA_eq, hrx]
                field_simp [hrx0, y.2.2]
              have hrel : p0 ^ 2 = -Q3 y.1 := by
                rw [hp0_sq]; field_simp [x.2.2]; linear_combination Q3 y.1 * hAx
              grind
            have hsign : p1 = p0 ∨ p1 = -p0 := by
              have hfac : (p1 - p0) * (p1 + p0) = 0 := by linear_combination -hp_sq
              rcases mul_eq_zero.mp hfac with h | h
              · exact Or.inl (sub_eq_zero.mp h)
              · exact Or.inr (eq_neg_of_add_eq_zero_left h)
            let sgn : K := if p1 = p0 then 1 else -1
            let f1 := vsmul sgn f1_raw
            have hsgn2 : sgn * sgn = 1 := by by_cases h : p1 = p0 <;> simp [sgn, h]
            have hqf1 : Q3 f1 = 1 := by rw [Q3_vsmul, hsgn2, hqf1r, one_mul]
            have hf01 : dot3 f0 f1 = 0 := by rw [dot3_vsmul_right, hf01r, mul_zero]
            have hf12 : dot3 f1 f2 = 0 := by rw [dot3_vsmul_left, hf12r, mul_zero]
            have hy_f : y.1 = vsmul p0 (vadd (vadd (vsmul 1 f0) (vsmul 1 f1)) (vsmul 0 f2)) := by
              rw [hy_exp]
              by_cases hs : p1 = p0
              · rw [hs]; dsimp only [f1, sgn]; split_ifs
                rcases f0 with ⟨a0, b0, c0⟩; rcases f1_raw with ⟨a1, b1, c1⟩; rcases f2 with ⟨a2, b2, c2⟩
                simp only [vadd, vsmul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
              · have hp1' : p1 = -p0 := hsign.resolve_left hs
                dsimp only [f1, sgn]; split_ifs
                rw [hp1']; rcases f0 with ⟨a0, b0, c0⟩; rcases f1_raw with ⟨a1, b1, c1⟩; rcases f2 with ⟨a2, b2, c2⟩
                simp only [vadd, vsmul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
            have hx_f : x.1 = vsmul rx (vadd (vadd (vsmul 1 f0) (vsmul 0 f1)) (vsmul 0 f2)) := by
              simp only [f0, vadd, vsmul, zero_mul, add_zero, one_mul]
              exact Prod.ext (by field_simp [hrx0]) (Prod.ext (by field_simp [hrx0]) (by field_simp [hrx0]))
            exact symPG2_card9_orbitB1 hi2 hi_ne0 hi_p1 hi_m1 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
              ⟨rx, hrx0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          · -- `A + Q(x) ≠ 0`, `A ∈ S`, `Q(x) ∈ S`, `A ≠ Q(x)` ⟹ `A + Q(x) ∈ N`! Use `u = 1`!
            have h11 : (1 : K) + 1 = -1 := by linear_combination h3
            have h11_ne : (1 : K) + 1 ≠ 0 := by rw [h11]; exact neg_ne_zero.mpr one_ne_zero
            have hsqw : IsSquare (Q3 w0 * (1 + 1)) := by
              rw [h11]; exact (isSquare_mul_iff h2 hqw0 (neg_ne_zero.mpr one_ne_zero)).mpr
                ⟨fun _ => (hsq_iff (-1)).mpr (Or.inr (Or.inl rfl)) |>.2, fun _ => hqw0_sq⟩
            have hnsq_phi : ¬ IsSquare ((A + Q3 x.1 * 1) / (1 + 1)) := by
              rw [mul_one, h11, div_neg, div_one, hneg_sq]
              -- Since `A / Q(x) ∈ {1, -1, i, -i}`, and `A ≠ Q(x)` (as `Q(w0) ≠ 0`), and `A ≠ -Q(x)` (`hAx`),
              -- we have `A / Q(x) = ±i`, so `A + Q(x) = Q(x) * (1 ± i) ∈ N`!
              have hrat_sq : IsSquare (A / Q3 x.1) :=
                (isSquare_div_iff h2 hA_ne x.2.2).mpr ⟨fun _ => hqx_sq, fun _ => hA_sq⟩
              have hrat_ne : A / Q3 x.1 ≠ 0 := div_ne_zero hA_ne x.2.2
              have hrat_cases := (hsq_iff (A / Q3 x.1)).mp ⟨hrat_ne, hrat_sq⟩
              have hAqx : A ≠ Q3 x.1 := fun h => hqw0 (by rw [hqw0_rel, h, sub_self, mul_zero])
              have h_eq : A + Q3 x.1 = Q3 x.1 * (A / Q3 x.1 + 1) := by field_simp [x.2.2]
              rw [h_eq]
              rcases hrat_cases with hr | hr | hr | hr
              · exfalso; apply hAqx; field_simp [x.2.2] at hr; exact hr
              · exfalso; apply hAx; field_simp [x.2.2] at hr; linear_combination hr
              · rw [hr, isSquare_mul_iff h2 x.2.2 (by convert hi_p1 using 1; ring)]
                intro hiff; exact (hnsq_iff (1 + i)).mpr (Or.inl rfl) (by convert hiff.mp hqx_sq using 1; ring)
              · rw [hr, isSquare_mul_iff h2 x.2.2 (by convert hi_m1 using 1; ring)]
                intro hiff; exact (hnsq_iff (1 - i)).mpr (Or.inr (Or.inl rfl)) (by convert hiff.mp hqx_sq using 1; ring)
            exact try_u 1 one_ne_zero (by simpa using hqy_sq) h11_ne hsqw hnsq_phi
        · -- `Q(x) ∈ N`: take `w = w0` directly!
          exact try_w0 ((isSquare_div_iff h2 hqw0 y.2.2).mpr ⟨fun _ => hqy_sq, fun _ => hqw0_sq⟩) hqx_sq
      · -- Subcase 2: `Q(y) ∈ S`, `Q(w0) ∈ N`! Test `u = i` and `u = -i`!
        have hA_sq : IsSquare A := by
          dsimp only [A]; rcases hqy_sq with ⟨ry, hry⟩; exact ⟨a * ry, by rw [hry]; ring⟩
        have hsq_uy : ∀ s : K, (s = i ∨ s = -i) → IsSquare (s * Q3 y.1) := by
          intro s hs
          have hs_sq := (hsq_iff s).mpr (by rcases hs with rfl | rfl <;> tauto)
          exact (isSquare_mul_iff h2 hs_sq.1 y.2.2).mpr ⟨fun _ => hqy_sq, fun _ => hs_sq.2⟩
        have hsq_wi : IsSquare (Q3 w0 * (1 + i)) :=
          isSquare_mul_of_not_isSquare h2 hqw0 hi_p1 hqw0_sq ((hnsq_iff (1 + i)).mpr (Or.inl rfl))
        have hsq_wmi : IsSquare (Q3 w0 * (1 + (-i))) := by
          have h1mi : ¬ IsSquare ((1 : K) + (-i)) := by
            rw [show (1 : K) + (-i) = 1 - i by ring]
            exact (hnsq_iff (1 - i)).mpr (Or.inr (Or.inl rfl))
          exact isSquare_mul_of_not_isSquare h2 hqw0 (by convert hi_m1 using 1; ring) hqw0_sq h1mi
        -- Either `A + i * Q(x) ∈ S` (giving `phi(i) ∈ N`) or `A - i * Q(x) ∈ S` (giving `phi(-i) ∈ N`)!
        have hcase_or : (A + Q3 x.1 * i ≠ 0 ∧ IsSquare (A + Q3 x.1 * i)) ∨
            (A + Q3 x.1 * (-i) ≠ 0 ∧ IsSquare (A + Q3 x.1 * (-i))) := by
          -- Factor out `A` (which is in `S`!): check `r := Q(x) / A` across all 8 nonzero elements of `K`!
          have hr_ne : Q3 x.1 / A ≠ 0 := div_ne_zero x.2.2 hA_ne
          have h1_ne : Q3 x.1 / A ≠ 1 := fun h => hqw0 (by
            rw [hqw0_rel]; field_simp [hA_ne] at h; rw [h, sub_self, mul_zero])
          have hm1_ne : Q3 x.1 / A ≠ -1 := fun h => hqw0_sq (by
            rw [hqw0_rel]
            have hqxA : Q3 x.1 = -A := by field_simp [hA_ne] at h; linear_combination h
            rw [hqxA, show -A - A = A by linear_combination -A * h3]
            exact (isSquare_mul_iff h2 y.2.2 hA_ne).mpr ⟨fun _ => hA_sq, fun _ => hqy_sq⟩)
          have hmul_sq : ∀ c : K, (c ≠ 0 ∧ IsSquare c) →
              (A + Q3 x.1 * i = A * c → A + Q3 x.1 * i ≠ 0 ∧ IsSquare (A + Q3 x.1 * i)) := by
            intro c ⟨hc0, hcsq⟩ heq
            rw [heq]; exact ⟨mul_ne_zero hA_ne hc0, (isSquare_mul_iff h2 hA_ne hc0).mpr ⟨fun _ => hcsq, fun _ => hA_sq⟩⟩
          have hmul_sq2 : ∀ c : K, (c ≠ 0 ∧ IsSquare c) →
              (A + Q3 x.1 * (-i) = A * c → A + Q3 x.1 * (-i) ≠ 0 ∧ IsSquare (A + Q3 x.1 * (-i))) := by
            intro c ⟨hc0, hcsq⟩ heq
            rw [heq]; exact ⟨mul_ne_zero hA_ne hc0, (isSquare_mul_iff h2 hA_ne hc0).mpr ⟨fun _ => hcsq, fun _ => hA_sq⟩⟩
          rcases hall (Q3 x.1 / A) with h | h | h | h | h | h | h | h | h
          · exact absurd h hr_ne
          · exact absurd h h1_ne
          · exact absurd h hm1_ne
          · right; refine hmul_sq2 (-1) ((hsq_iff (-1)).mpr (Or.inr (Or.inl rfl))) ?_
            have hqxA : Q3 x.1 = i * A := by field_simp [hA_ne] at h; linear_combination h
            rw [hqxA]; linear_combination -A * hi2 + A * h3
          · left; refine hmul_sq (-1) ((hsq_iff (-1)).mpr (Or.inr (Or.inl rfl))) ?_
            have hqxA : Q3 x.1 = -i * A := by field_simp [hA_ne] at h; linear_combination h
            rw [hqxA]; linear_combination -A * hi2 + A * h3
          · left; refine hmul_sq i ((hsq_iff i).mpr (Or.inr (Or.inr (Or.inl rfl)))) ?_
            have hqxA : Q3 x.1 = (1 + i) * A := by field_simp [hA_ne] at h; linear_combination h
            rw [hqxA]; linear_combination A * hi2
          · right; refine hmul_sq2 (-i) ((hsq_iff (-i)).mpr (Or.inr (Or.inr (Or.inr rfl)))) ?_
            have hqxA : Q3 x.1 = (1 - i) * A := by field_simp [hA_ne] at h; linear_combination h
            rw [hqxA]; linear_combination A * hi2
          · left; refine hmul_sq (-i) ((hsq_iff (-i)).mpr (Or.inr (Or.inr (Or.inr rfl)))) ?_
            have hqxA : Q3 x.1 = (-1 + i) * A := by field_simp [hA_ne] at h; linear_combination h
            rw [hqxA]; linear_combination A * hi2
          · right; refine hmul_sq2 i ((hsq_iff i).mpr (Or.inr (Or.inr (Or.inl rfl)))) ?_
            have hqxA : Q3 x.1 = (-1 - i) * A := by field_simp [hA_ne] at h; linear_combination h
            rw [hqxA]; linear_combination A * hi2
        rcases hcase_or with ⟨h1ne, h1sq⟩ | ⟨h2ne, h2sq⟩
        · refine try_u i hi_ne0 (hsq_uy i (Or.inl rfl)) hi_p1 hsq_wi ?_
          rw [isSquare_div_iff h2 h1ne hi_p1]
          intro hiff; exact (hnsq_iff (1 + i)).mpr (Or.inl rfl) (hiff.mp h1sq)
        · refine try_u (-i) (neg_ne_zero.mpr hi_ne0) (hsq_uy (-i) (Or.inr rfl))
            (by convert hi_m1 using 1; ring) hsq_wmi ?_
          rw [isSquare_div_iff h2 h2ne (by convert hi_m1 using 1; ring)]
          intro hiff
          exact (hnsq_iff (1 - i)).mpr (Or.inr (Or.inl rfl)) (by convert hiff.mp h2sq using 1; ring)
    · -- `Q(y) ∈ N`!
      have hA_nsq : ¬ IsSquare A := by
        intro hsq; apply hqy_sq
        dsimp only [A] at hsq
        rw [sq] at hsq
        exact (isSquare_mul_sq_iff ha).mp hsq
      by_cases hqw0_sq : IsSquare (Q3 w0)
      · -- Subcase 3: `Q(y) ∈ N`, `Q(w0) ∈ S`! Test `u = -1 + i` and `u = -1 - i`!
        have hu1_nsq : ¬ IsSquare ((-1 : K) + i) := (hnsq_iff (-1 + i)).mpr (Or.inr (Or.inr (Or.inl rfl)))
        have hu2_nsq : ¬ IsSquare ((-1 : K) - i) := (hnsq_iff (-1 - i)).mpr (Or.inr (Or.inr (Or.inr rfl)))
        have hu1_ne : (-1 : K) + i ≠ 0 := fun h0 => hu1_nsq (h0 ▸ ⟨0, by ring⟩)
        have hu2_ne : (-1 : K) - i ≠ 0 := fun h0 => hu2_nsq (h0 ▸ ⟨0, by ring⟩)
        have h1u1 : 1 + ((-1 : K) + i) = i := by ring
        have h1u2 : 1 + ((-1 : K) - i) = -i := by ring
        have hsq_u1y : IsSquare (((-1 : K) + i) * Q3 y.1) :=
          isSquare_mul_of_not_isSquare h2 hu1_ne y.2.2 hu1_nsq hqy_sq
        have hsq_u2y : IsSquare (((-1 : K) - i) * Q3 y.1) :=
          isSquare_mul_of_not_isSquare h2 hu2_ne y.2.2 hu2_nsq hqy_sq
        have hsq_w1 : IsSquare (Q3 w0 * (1 + ((-1 : K) + i))) := by
          rw [h1u1]; exact (isSquare_mul_iff h2 hqw0 hi_ne0).mpr
            ⟨fun _ => (hsq_iff i).mpr (Or.inr (Or.inr (Or.inl rfl))) |>.2, fun _ => hqw0_sq⟩
        have hsq_w2 : IsSquare (Q3 w0 * (1 + ((-1 : K) - i))) := by
          rw [h1u2]; exact (isSquare_mul_iff h2 hqw0 (neg_ne_zero.mpr hi_ne0)).mpr
            ⟨fun _ => (hsq_iff (-i)).mpr (Or.inr (Or.inr (Or.inr rfl))) |>.2, fun _ => hqw0_sq⟩
        -- Check `r := Q(x) / A`! Only `r = -1` fails (which is **Orbit (B2)**!).
        by_cases hAx : A + Q3 x.1 = 0
        · -- **ORBIT (B2):** `Q(x) ∈ N`, `Q(y) ∈ N`, `Q(w0) ∈ S`, `A = -Q(x)`!
          -- Note `η := 1 + i ∈ N`, so `Q(x) / η ∈ S`! Pick `rx` with `Q(x) = η * rx^2`!
          set η : K := 1 + i
          have hη_nsq : ¬ IsSquare η := (hnsq_iff (1 + i)).mpr (Or.inl rfl)
          have hqx_nsq : ¬ IsSquare (Q3 x.1) := by
            have : Q3 x.1 = -A := by linear_combination hAx
            rw [this, hneg_sq]; exact hA_nsq
          have hqx_div_sq : IsSquare (Q3 x.1 / η) := by
            rw [isSquare_div_iff h2 x.2.2 hi_p1]; exact ⟨fun h => absurd h hqx_nsq, fun h => absurd h hη_nsq⟩
          rcases hqx_div_sq with ⟨rx, hrx_div⟩
          have hrx : Q3 x.1 = rx * rx * η := by field_simp [hi_p1] at hrx_div; linear_combination hrx_div
          have hrx0 : rx ≠ 0 := fun h => x.2.2 (by rw [hrx, h, zero_mul, zero_mul])
          rcases hqw0_sq with ⟨rw0, hrw0⟩
          have hrw0_0 : rw0 ≠ 0 := fun h => hqw0 (by rw [hrw0, h, mul_zero])
          let f0 := vsmul rx⁻¹ x.1
          let f2 := vsmul rw0⁻¹ w0
          let f1_raw := cross3 f0 f2
          have hqf0 : Q3 f0 = η := by rw [Q3_vsmul, hrx]; field_simp [hrx0]
          have hqf2 : Q3 f2 = 1 := by rw [Q3_vsmul, hrw0]; field_simp [hrw0_0]
          have hf02 : dot3 f0 f2 = 0 := by rw [dot3_vsmul_left, dot3_vsmul_right, hxw0, mul_zero, mul_zero]
          have hqf1r : Q3 f1_raw = η := by rw [Q3_cross3_of_orth hf02, hqf0, hqf2, mul_one]
          have hf01r : dot3 f0 f1_raw = 0 := dot3_cross3_left _ _
          have hf12r : dot3 f1_raw f2 = 0 := by rw [dot3_comm]; exact dot3_cross3_right _ _
          have hyf2 : dot3 y.1 f2 = 0 := by rw [dot3_vsmul_right, hyw0, mul_zero]
          have hy_exp := orth_basis_expand hf01r hf02 hf12r (by rw [hqf0]; exact hi_p1)
            (by rw [hqf1r]; exact hi_p1) (by rw [hqf2]; exact one_ne_zero) y.1
          rw [hyf2, zero_div, hqf0, hqf1r] at hy_exp
          set p0 := dot3 y.1 f0 / η
          set p1 := dot3 y.1 f1_raw / η
          have hp0 : p0 ≠ 0 := by
            dsimp only [p0, f0]; rw [dot3_vsmul_right, dot3_comm]
            exact div_ne_zero (mul_ne_zero (inv_ne_zero hrx0) hxy) hi_p1
          have hp_sq : p0 ^ 2 = p1 ^ 2 := by
            have hqy_p : Q3 y.1 = η * (p0 ^ 2 + p1 ^ 2) := by
              conv_lhs => rw [hy_exp]
              simp only [Q3, dot3_vadd_left, dot3_vadd_right, dot3_vsmul_left, dot3_vsmul_right,
                hf01r, hf02, hf12r, dot3_comm f1_raw f0, dot3_comm f2 f0, dot3_comm f2 f1_raw]
              have h0' : dot3 f0 f0 = η := hqf0
              have h1' : dot3 f1_raw f1_raw = η := hqf1r
              rw [h0', h1']; ring
            have hp0_sq : η * p0 ^ 2 = A * Q3 y.1 / Q3 x.1 := by
              dsimp only [p0, f0]; rw [dot3_vsmul_right, dot3_comm y.1 x.1, hA_eq, hrx]
              field_simp [hrx0, hi_p1, y.2.2]
            have hrel : η * p0 ^ 2 = -Q3 y.1 := by
              rw [hp0_sq]; field_simp [x.2.2]; linear_combination Q3 y.1 * hAx
            have hmul : η * (p0 ^ 2 - p1 ^ 2) = 0 := by grind
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hi_p1)
          have hsign : p1 = p0 ∨ p1 = -p0 := by
            have hfac : (p1 - p0) * (p1 + p0) = 0 := by linear_combination -hp_sq
            rcases mul_eq_zero.mp hfac with h | h
            · exact Or.inl (sub_eq_zero.mp h)
            · exact Or.inr (eq_neg_of_add_eq_zero_left h)
          let sgn : K := if p1 = p0 then 1 else -1
          let f1 := vsmul sgn f1_raw
          have hsgn2 : sgn * sgn = 1 := by by_cases h : p1 = p0 <;> simp [sgn, h]
          have hqf1 : Q3 f1 = η := by rw [Q3_vsmul, hsgn2, hqf1r, one_mul]
          have hf01 : dot3 f0 f1 = 0 := by rw [dot3_vsmul_right, hf01r, mul_zero]
          have hf12 : dot3 f1 f2 = 0 := by rw [dot3_vsmul_left, hf12r, mul_zero]
          have hy_f : y.1 = vsmul p0 (vadd (vadd (vsmul 1 f0) (vsmul 1 f1)) (vsmul 0 f2)) := by
            rw [hy_exp]
            by_cases hs : p1 = p0
            · rw [hs]; dsimp only [f1, sgn]; split_ifs
              rcases f0 with ⟨a0, b0, c0⟩; rcases f1_raw with ⟨a1, b1, c1⟩; rcases f2 with ⟨a2, b2, c2⟩
              simp only [vadd, vsmul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
            · have hp1' : p1 = -p0 := hsign.resolve_left hs
              dsimp only [f1, sgn]; split_ifs
              rw [hp1']; rcases f0 with ⟨a0, b0, c0⟩; rcases f1_raw with ⟨a1, b1, c1⟩; rcases f2 with ⟨a2, b2, c2⟩
              simp only [vadd, vsmul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
          have hx_f : x.1 = vsmul rx (vadd (vadd (vsmul 1 f0) (vsmul 0 f1)) (vsmul 0 f2)) := by
            simp only [f0, vadd, vsmul, zero_mul, add_zero, one_mul]
            exact Prod.ext (by field_simp [hrx0]) (Prod.ext (by field_simp [hrx0]) (by field_simp [hrx0]))
          exact symPG2_card9_orbitB2 hi2 hi_ne0 hi_p1 hu1_ne hh hf01 hf02 hf12 hqf0 hqf1 hqf2
            ⟨rx, hrx0, hx_f⟩ ⟨p0, hp0, hy_f⟩
        · -- `A + Q(x) ≠ 0` in Subcase 3: test `u1 = -1 + i` and `u2 = -1 - i`!
          have hr_ne : Q3 x.1 / A ≠ 0 := div_ne_zero x.2.2 hA_ne
          have h1_ne : Q3 x.1 / A ≠ 1 := fun h => hqw0 (by
            rw [hqw0_rel]; field_simp [hA_ne] at h; rw [h, sub_self, mul_zero])
          have hm1_ne : Q3 x.1 / A ≠ -1 := fun h => hAx (by field_simp [hA_ne] at h; linear_combination h)
          have h_nsq_prod : ∀ c : K, (c ≠ 0 ∧ IsSquare c) → ∀ z : K, z = A * c → ¬ IsSquare z := by
            intro c ⟨hc0, hcsq⟩ z hz hsq; rw [hz] at hsq
            exact hA_nsq (((isSquare_mul_iff h2 hA_ne hc0).mp hsq).mpr hcsq)
          have hcase_or : ¬ IsSquare (A + Q3 x.1 * (-1 + i)) ∨ ¬ IsSquare (A + Q3 x.1 * (-1 - i)) := by
            rcases hall (Q3 x.1 / A) with h | h | h | h | h | h | h | h | h
            · exact absurd h hr_ne
            · exact absurd h h1_ne
            · exact absurd h hm1_ne
            · left; refine h_nsq_prod (-i) ((hsq_iff (-i)).mpr (Or.inr (Or.inr (Or.inr rfl)))) _ ?_
              have hqxA : Q3 x.1 = i * A := by field_simp [hA_ne] at h; linear_combination h
              rw [hqxA]; linear_combination A * hi2
            · right; refine h_nsq_prod i ((hsq_iff i).mpr (Or.inr (Or.inr (Or.inl rfl)))) _ ?_
              have hqxA : Q3 x.1 = -i * A := by field_simp [hA_ne] at h; linear_combination h
              rw [hqxA]; linear_combination A * hi2
            · left; refine h_nsq_prod (-1) ((hsq_iff (-1)).mpr (Or.inr (Or.inl rfl))) _ ?_
              have hqxA : Q3 x.1 = (1 + i) * A := by field_simp [hA_ne] at h; linear_combination h
              rw [hqxA]; linear_combination A * hi2
            · right; refine h_nsq_prod (-1) ((hsq_iff (-1)).mpr (Or.inr (Or.inl rfl))) _ ?_
              have hqxA : Q3 x.1 = (1 - i) * A := by field_simp [hA_ne] at h; linear_combination h
              rw [hqxA]; linear_combination A * hi2
            · exfalso
              have hqxA : Q3 x.1 = (-1 + i) * A := by field_simp [hA_ne] at h; linear_combination h
              have hqw0_eq : Q3 w0 = (Q3 y.1 * A) * (1 + i) := by
                rw [hqw0_rel, hqxA]; linear_combination -Q3 y.1 * A * h3
              have hAy_sq : IsSquare (Q3 y.1 * A) :=
                isSquare_mul_of_not_isSquare h2 y.2.2 hA_ne hqy_sq hA_nsq
              rw [hqw0_eq] at hqw0_sq
              exact (hnsq_iff (1 + i)).mpr (Or.inl rfl)
                (((isSquare_mul_iff h2 (mul_ne_zero y.2.2 hA_ne) hi_p1).mp hqw0_sq).mp hAy_sq)
            · exfalso
              have hqxA : Q3 x.1 = (-1 - i) * A := by field_simp [hA_ne] at h; linear_combination h
              have hqw0_eq : Q3 w0 = (Q3 y.1 * A) * (1 - i) := by
                rw [hqw0_rel, hqxA]; linear_combination -Q3 y.1 * A * h3
              have hAy_sq : IsSquare (Q3 y.1 * A) :=
                isSquare_mul_of_not_isSquare h2 y.2.2 hA_ne hqy_sq hA_nsq
              rw [hqw0_eq] at hqw0_sq
              exact (hnsq_iff (1 - i)).mpr (Or.inr (Or.inl rfl))
                (((isSquare_mul_iff h2 (mul_ne_zero y.2.2 hA_ne) hi_m1).mp hqw0_sq).mp hAy_sq)
          rcases hcase_or with hnsq1 | hnsq2
          · refine try_u (-1 + i) hu1_ne hsq_u1y (by rw [h1u1]; exact hi_ne0) hsq_w1 ?_
            rw [h1u1]
            have hne1 : A + Q3 x.1 * (-1 + i) ≠ 0 := fun h0 => hnsq1 (by rw [h0]; exact ⟨0, by ring⟩)
            rw [isSquare_div_iff h2 hne1 hi_ne0]
            intro hiff; exact hnsq1 (hiff.mpr ((hsq_iff i).mpr (Or.inr (Or.inr (Or.inl rfl)))).2)
          · refine try_u (-1 - i) hu2_ne hsq_u2y (by rw [h1u2]; exact neg_ne_zero.mpr hi_ne0) hsq_w2 ?_
            rw [h1u2]
            have hne2 : A + Q3 x.1 * (-1 - i) ≠ 0 := fun h0 => hnsq2 (by rw [h0]; exact ⟨0, by ring⟩)
            rw [isSquare_div_iff h2 hne2 (neg_ne_zero.mpr hi_ne0)]
            intro hiff; exact hnsq2 (hiff.mpr ((hsq_iff (-i)).mpr (Or.inr (Or.inr (Or.inr rfl)))).2)
      · -- Subcase 4: `Q(y) ∈ N`, `Q(w0) ∈ N`!
        by_cases hqx_sq : IsSquare (Q3 x.1)
        · -- `Q(x) ∈ S`: test `u = 1 + i` and `u = 1 - i`!
          have h1u1 : 1 + ((1 : K) + i) = -1 + i := by linear_combination h3
          have h1u2 : 1 + ((1 : K) - i) = -1 - i := by linear_combination h3
          have hu1_nsq : ¬ IsSquare ((1 : K) + i) := (hnsq_iff (1 + i)).mpr (Or.inl rfl)
          have hu2_nsq : ¬ IsSquare ((1 : K) - i) := (hnsq_iff (1 - i)).mpr (Or.inr (Or.inl rfl))
          have h1u1_nsq : ¬ IsSquare (1 + ((1 : K) + i)) := by rw [h1u1]; exact (hnsq_iff (-1 + i)).mpr (Or.inr (Or.inr (Or.inl rfl)))
          have h1u2_nsq : ¬ IsSquare (1 + ((1 : K) - i)) := by rw [h1u2]; exact (hnsq_iff (-1 - i)).mpr (Or.inr (Or.inr (Or.inr rfl)))
          have h1u1_ne : 1 + ((1 : K) + i) ≠ 0 := fun h0 => h1u1_nsq (h0 ▸ ⟨0, by ring⟩)
          have h1u2_ne : 1 + ((1 : K) - i) ≠ 0 := fun h0 => h1u2_nsq (h0 ▸ ⟨0, by ring⟩)
          have hsq_u1y : IsSquare (((1 : K) + i) * Q3 y.1) := isSquare_mul_of_not_isSquare h2 hi_p1 y.2.2 hu1_nsq hqy_sq
          have hsq_u2y : IsSquare (((1 : K) - i) * Q3 y.1) := isSquare_mul_of_not_isSquare h2 hi_m1 y.2.2 hu2_nsq hqy_sq
          have hsq_w1 : IsSquare (Q3 w0 * (1 + ((1 : K) + i))) := isSquare_mul_of_not_isSquare h2 hqw0 h1u1_ne hqw0_sq h1u1_nsq
          have hsq_w2 : IsSquare (Q3 w0 * (1 + ((1 : K) - i))) := isSquare_mul_of_not_isSquare h2 hqw0 h1u2_ne hqw0_sq h1u2_nsq
          -- Since `r := A / Q(x) ∈ N`, either `r + (1 + i) ∈ S` or `r + (1 - i) ∈ S`!
          have hr_nsq : ¬ IsSquare (A / Q3 x.1) := by
            rw [isSquare_div_iff h2 hA_ne x.2.2]; exact fun hiff => hA_nsq (hiff.mpr hqx_sq)
          have hmul_sq : ∀ c : K, (c ≠ 0 ∧ IsSquare c) → ∀ z : K, z = Q3 x.1 * c → z ≠ 0 ∧ IsSquare z := by
            intro c ⟨hc0, hcsq⟩ z hz; rw [hz]
            exact ⟨mul_ne_zero x.2.2 hc0, (isSquare_mul_iff h2 x.2.2 hc0).mpr ⟨fun _ => hcsq, fun _ => hqx_sq⟩⟩
          have hcase_or : (A + Q3 x.1 * (1 + i) ≠ 0 ∧ IsSquare (A + Q3 x.1 * (1 + i))) ∨
              (A + Q3 x.1 * (1 - i) ≠ 0 ∧ IsSquare (A + Q3 x.1 * (1 - i))) := by
            rcases (hnsq_iff (A / Q3 x.1)).mp hr_nsq with h | h | h | h
            · right; refine hmul_sq (-1) ((hsq_iff (-1)).mpr (Or.inr (Or.inl rfl))) _ ?_
              have hA_x : A = (1 + i) * Q3 x.1 := by field_simp [x.2.2] at h; linear_combination h
              rw [hA_x]; linear_combination Q3 x.1 * h3
            · left; refine hmul_sq (-1) ((hsq_iff (-1)).mpr (Or.inr (Or.inl rfl))) _ ?_
              have hA_x : A = (1 - i) * Q3 x.1 := by field_simp [x.2.2] at h; linear_combination h
              rw [hA_x]; linear_combination Q3 x.1 * h3
            · left; refine hmul_sq (-i) ((hsq_iff (-i)).mpr (Or.inr (Or.inr (Or.inr rfl)))) _ ?_
              have hA_x : A = (-1 + i) * Q3 x.1 := by field_simp [x.2.2] at h; linear_combination h
              rw [hA_x]; linear_combination i * Q3 x.1 * h3
            · right; refine hmul_sq i ((hsq_iff i).mpr (Or.inr (Or.inr (Or.inl rfl)))) _ ?_
              have hA_x : A = (-1 - i) * Q3 x.1 := by field_simp [x.2.2] at h; linear_combination h
              rw [hA_x]; linear_combination -i * Q3 x.1 * h3
          rcases hcase_or with ⟨h1ne, h1sq⟩ | ⟨h2ne, h2sq⟩
          · refine try_u (1 + i) hi_p1 hsq_u1y h1u1_ne hsq_w1 ?_
            rw [isSquare_div_iff h2 h1ne h1u1_ne]; intro hiff; exact h1u1_nsq (hiff.mp h1sq)
          · refine try_u (1 - i) hi_m1 hsq_u2y h1u2_ne hsq_w2 ?_
            rw [isSquare_div_iff h2 h2ne h1u2_ne]; intro hiff; exact h1u2_nsq (hiff.mp h2sq)
        · -- `Q(x) ∈ N`: take `w = w0` directly!
          exact try_w0 ((isSquare_div_iff h2 hqw0 y.2.2).mpr ⟨fun h => absurd h hqw0_sq, fun h => absurd h hqy_sq⟩) hqx_sq
  · -- Subcase 5: `Q3 (cross3 x.1 y.1) = 0` (`x × y` isotropic)!
    push Not at hqw0
    have hxy_sq : dot3 x.1 y.1 ^ 2 = Q3 x.1 * Q3 y.1 := by
      have := Q3_cross3 x.1 y.1; rw [hqw0] at this; linear_combination this
    have hy_ext : IsExterior y := by
      by_contra hy_int
      obtain ⟨e1, e2, hy1, hy2, h12⟩ := exists_orth_basis_of_nonIso h2 y
      have hcr_ne : cross3 x.1 y.1 ≠ (0, 0, 0) := fun h0 => hxy_ne (nonIso_eq_iff_cross3_zero.mpr h0)
      have hexp := orth_basis_expand hy1 hy2 h12 y.2.2 e1.2.2 e2.2.2 (cross3 x.1 y.1)
      rw [dot3_comm _ y.1, dot3_cross3_right, zero_div] at hexp
      set c1 := dot3 (cross3 x.1 y.1) e1.1 / Q3 e1.1
      set c2 := dot3 (cross3 x.1 y.1) e2.1 / Q3 e2.1
      have hq_c : c1 ^ 2 * Q3 e1.1 + c2 ^ 2 * Q3 e2.1 = 0 := by
        have h1 : Q3 (cross3 x.1 y.1) = c1 ^ 2 * Q3 e1.1 + c2 ^ 2 * Q3 e2.1 := by
          conv_lhs => rw [hexp]
          simp only [Q3, dot3_vadd_left, dot3_vadd_right, dot3_vsmul_left, dot3_vsmul_right,
            hy1, hy2, h12, dot3_comm e1.1 y.1, dot3_comm e2.1 y.1, dot3_comm e2.1 e1.1]
          ring
        rw [← h1]; exact hqw0
      have hc2 : c2 ≠ 0 := by
        intro hc20
        have hc10 : c1 = 0 := eq_zero_of_pow_eq_zero (n := 2)
          ((mul_eq_zero.mp (by rw [hc20] at hq_c; linear_combination hq_c)).resolve_right e1.2.2)
        have hxy0 : cross3 x.1 y.1 = (0, 0, 0) := by rw [hexp, hc10, hc20]; simp [vsmul, vadd]
        exact hcr_ne hxy0
      have hdet_sq : IsSquare (Q3 y.1 * Q3 e1.1 * Q3 e2.1) :=
        ⟨det3 y.1 e1.1 e2.1, by rw [← sq]; exact (det3_sq_of_orth hy1 hy2 h12).symm⟩
      apply hy_int
      have hprod : (-Q3 y.1) * (c2 * Q3 e2.1) ^ 2 = (Q3 y.1 * Q3 e1.1 * Q3 e2.1) * c1 ^ 2 := by
        linear_combination -Q3 y.1 * Q3 e2.1 * hq_c
      rcases hdet_sq with ⟨r, hr⟩
      refine ⟨r * c1 * (c2 * Q3 e2.1)⁻¹, ?_⟩
      have hnz : c2 * Q3 e2.1 ≠ 0 := mul_ne_zero hc2 e2.2.2
      have hinv : (c2 * Q3 e2.1) * (c2 * Q3 e2.1)⁻¹ = 1 := mul_inv_cancel₀ hnz
      apply mul_left_cancel₀ (pow_ne_zero 2 hnz)
      rw [hr] at hprod
      calc (c2 * Q3 e2.1) ^ 2 * (-Q3 y.1)
          = r * r * c1 ^ 2 := by linear_combination hprod
        _ = 1 ^ 2 * (r * r * c1 ^ 2) := by ring
        _ = ((c2 * Q3 e2.1) * (c2 * Q3 e2.1)⁻¹) ^ 2 * (r * r * c1 ^ 2) := by rw [hinv]
        _ = (c2 * Q3 e2.1) ^ 2 * (r * c1 * (c2 * Q3 e2.1)⁻¹ * (r * c1 * (c2 * Q3 e2.1)⁻¹)) := by ring
    -- Now pick an exterior `w1 ∈ polarLine y` (exists since `N_ext(y) = (9-1)/2 = 4 > 0`)!
    have hqy_sq : IsSquare (Q3 y.1) := (hneg_sq _).mp hy_ext
    have hqx_sq : IsSquare (Q3 x.1) := by
      have : IsSquare (Q3 x.1 * Q3 y.1) := ⟨dot3 x.1 y.1, by rw [← sq, hxy_sq]⟩
      exact ((isSquare_mul_iff h2 x.2.2 y.2.2).mp this).mpr hqy_sq
    have hex_w1 : ((polarLine y).filter (fun w => IsExterior w)).Nonempty := by
      apply Finset.card_pos.mp
      have hcnt := ((polarLine_counts h2 y).2 hy_ext).2.1; omega
    rcases hex_w1 with ⟨w1, hw1⟩
    rcases Finset.mem_filter.mp hw1 with ⟨hw1L, hw1E⟩
    have hyw1 : dot3 y.1 w1.1 = 0 := (mem_polarLine_iff y w1).mp hw1L
    have hqw1_sq : IsSquare (Q3 w1.1) := (hneg_sq _).mp hw1E
    let w2 := cross3 y.1 w1.1
    have hqw2 : Q3 w2 = Q3 y.1 * Q3 w1.1 := Q3_cross3_of_orth hyw1
    have hyw2 : dot3 y.1 w2 = 0 := dot3_cross3_left _ _
    have hw12 : dot3 w1.1 w2 = 0 := dot3_cross3_right _ _
    rcases (isSquare_div_iff h2 y.2.2 w1.2.2).mpr ⟨fun _ => hqw1_sq, fun _ => hqy_sq⟩ with ⟨r1, hr1⟩
    rcases hqw1_sq with ⟨r2, hr2⟩
    have hr1_ne : r1 ≠ 0 := fun h0 => div_ne_zero y.2.2 w1.2.2 (by rw [hr1, h0, mul_zero])
    have hr2_ne : r2 ≠ 0 := fun h0 => w1.2.2 (by rw [hr2, h0, mul_zero])
    let e1 := vsmul r1 w1.1
    let e2 := vsmul r2⁻¹ w2
    have hqe1 : Q3 e1 = Q3 y.1 := by rw [Q3_vsmul, ← hr1]; field_simp [w1.2.2]
    have hqe2 : Q3 e2 = Q3 y.1 := by rw [Q3_vsmul, hqw2, hr2]; field_simp [hr2_ne]
    have hye1 : dot3 y.1 e1 = 0 := by rw [dot3_vsmul_right, hyw1, mul_zero]
    have hye2 : dot3 y.1 e2 = 0 := by rw [dot3_vsmul_right, hyw2, mul_zero]
    have he12 : dot3 e1 e2 = 0 := by rw [dot3_vsmul_left, dot3_vsmul_right, hw12, mul_zero, mul_zero]
    -- Also `cross3 y.1 e1 = (r1 * r2) • e2` and `cross3 y.1 e2 = -(Q3 y.1 / (r1 * r2)) • e1`!
    have hyxe1 : cross3 y.1 e1 = vsmul (r1 * r2) e2 := by
      dsimp only [e1, e2, w2]; rw [cross3_vsmul_right]
      rcases cross3 y.1 w1.1 with ⟨a, b, c⟩
      simp only [vsmul, Prod.mk.injEq]
      exact ⟨by field_simp [hr2_ne], by field_simp [hr2_ne], by field_simp [hr2_ne]⟩
    have hyxe2 : cross3 y.1 e2 = vsmul (-(r1 * r2)) e1 := by
      dsimp only [e1, e2, w2]; rw [cross3_vsmul_right, cross3_cross3, hyw1]
      have hrr : r1 * r1 * (r2 * r2) = Q3 y.1 := by
        rw [← hr1, ← hr2]; field_simp [w1.2.2]
      rcases w1.1 with ⟨a, b, c⟩
      simp only [vsmul, vsub, zero_mul, zero_sub, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · change r2⁻¹ * -(Q3 y.1 * a) = -(r1 * r2) * (r1 * a); rw [← hrr]; field_simp [hr2_ne]
      · change r2⁻¹ * -(Q3 y.1 * b) = -(r1 * r2) * (r1 * b); rw [← hrr]; field_simp [hr2_ne]
      · change r2⁻¹ * -(Q3 y.1 * c) = -(r1 * r2) * (r1 * c); rw [← hrr]; field_simp [hr2_ne]
    have hx_exp := orth_basis_expand hye1 hye2 he12 y.2.2 (by rw [hqe1]; exact y.2.2) (by rw [hqe2]; exact y.2.2) x.1
    rw [hqe1, hqe2] at hx_exp
    set a := dot3 x.1 y.1 / Q3 y.1
    set c1 := dot3 x.1 e1 / Q3 y.1
    set c2 := dot3 x.1 e2 / Q3 y.1
    have ha : a ≠ 0 := div_ne_zero hxy y.2.2
    have hqx_a : Q3 x.1 = a ^ 2 * Q3 y.1 := by dsimp only [a]; field_simp [y.2.2]; linear_combination -hxy_sq
    have hc_sq : c1 ^ 2 + c2 ^ 2 = 0 := by
      have hqx_e : Q3 x.1 = (a ^ 2 + c1 ^ 2 + c2 ^ 2) * Q3 y.1 := by
        conv_lhs => rw [hx_exp]
        simp only [Q3, dot3_vadd_left, dot3_vadd_right, dot3_vsmul_left, dot3_vsmul_right,
          hye1, hye2, he12, dot3_comm e1 y.1, dot3_comm e2 y.1, dot3_comm e2 e1]
        have h1' : dot3 e1 e1 = dot3 y.1 y.1 := hqe1
        have h2' : dot3 e2 e2 = dot3 y.1 y.1 := hqe2
        rw [h1', h2']; ring
      have hmul : (c1 ^ 2 + c2 ^ 2) * Q3 y.1 = 0 := by linear_combination hqx_a - hqx_e
      exact (mul_eq_zero.mp hmul).resolve_right y.2.2
    have hc1 : c1 ≠ 0 := by
      intro hc10
      have hc20 : c2 = 0 := eq_zero_of_pow_eq_zero (n := 2) (by rw [hc10] at hc_sq; linear_combination hc_sq)
      have hx_sm : x.1 = vsmul a y.1 := by rw [hx_exp, hc10, hc20]; simp [vsmul, vadd]
      exact hxy_ne (Subtype.ext (isPG2Rep_eq_of_smul y.2.1 x.2.1 hx_sm).1.symm)
    have hc2_eq : c2 = i * c1 ∨ c2 = -i * c1 := by
      have hfac : (c2 - i * c1) * (c2 + i * c1) = 0 := by linear_combination hc_sq - c1 ^ 2 * hi2
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (by linear_combination h)
    -- Helper: test `w(t) = e1 + t • e2` for `t ∈ {0, 1, -1}`!
    have hi_ne1 : i ≠ 1 := fun h1 => h2 (by linear_combination hi2 - (i + 1) * h1)
    have hi_nem1 : i ≠ -1 := fun h1 => h2 (by linear_combination hi2 - (i - 1) * h1)
    have try_t_sub5 : ∀ t : K, (t = 0 ∨ t = 1 ∨ t = -1) →
        ¬ IsSquare (1 - (c1 + t * c2) ^ 2 / (a ^ 2 * (1 + t ^ 2))) → h {x, y} = 2 := by
      intro t ht_mem hnsq_1r
      let wt := vadd e1 (vsmul t e2)
      have h1t2 : 1 + t ^ 2 ≠ 0 ∧ IsSquare (1 + t ^ 2) := by
        rcases ht_mem with rfl | rfl | rfl
        · exact ⟨by norm_num, ⟨1, by ring⟩⟩
        · exact ⟨by rw [show (1 : K) + 1 ^ 2 = -1 by grind]; exact neg_ne_zero.mpr one_ne_zero,
                 ⟨i, by grind⟩⟩
        · exact ⟨by rw [show (1 : K) + (-1) ^ 2 = -1 by grind]; exact neg_ne_zero.mpr one_ne_zero,
                 ⟨i, by grind⟩⟩
      have hywt : dot3 y.1 wt = 0 := by dsimp only [wt]; rw [dot3_vadd_right, hye1, dot3_vsmul_right, hye2]; ring
      have hqwt : Q3 wt = (1 + t ^ 2) * Q3 y.1 := by
        dsimp only [wt]; rw [Q3_vadd, hqe1, dot3_vsmul_right, he12, Q3_vsmul, hqe2]; ring
      have hqwt_ne : Q3 wt ≠ 0 := by rw [hqwt]; exact mul_ne_zero h1t2.1 y.2.2
      have hdiv_sq : IsSquare (Q3 wt / Q3 y.1) := by
        rw [hqwt, mul_div_cancel_right₀ _ y.2.2]; exact h1t2.2
      have hxv_ne : dot3 x.1 (cross3 y.1 wt) ≠ 0 := by
        have hyx : cross3 y.1 wt = vadd (vsmul (r1 * r2) e2) (vsmul (-(t * (r1 * r2))) e1) := by
          dsimp only [wt]
          rw [show cross3 y.1 (vadd e1 (vsmul t e2)) = vadd (cross3 y.1 e1) (vsmul t (cross3 y.1 e2)) by
            rcases y.1 with ⟨y1, y2, y3⟩; rcases e1 with ⟨a1, a2, a3⟩; rcases e2 with ⟨b1, b2, b3⟩
            simp only [cross3, vadd, vsmul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩]
          rw [hyxe1, hyxe2]
          rcases e1 with ⟨a1, a2, a3⟩; rcases e2 with ⟨b1, b2, b3⟩
          simp only [vadd, vsmul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
        have hxe1 : dot3 x.1 e1 = c1 * Q3 y.1 := by
          dsimp only [c1]; exact (div_mul_cancel₀ _ y.2.2).symm
        have hxe2 : dot3 x.1 e2 = c2 * Q3 y.1 := by
          dsimp only [c2]; exact (div_mul_cancel₀ _ y.2.2).symm
        rw [hyx, dot3_vadd_right, dot3_vsmul_right, hxe2, dot3_vsmul_right, hxe1]
        have hval : r1 * r2 * (c2 * Q3 y.1) + -(t * (r1 * r2)) * (c1 * Q3 y.1) =
            r1 * r2 * Q3 y.1 * (c2 - t * c1) := by ring
        rw [hval]
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero hr1_ne hr2_ne) y.2.2) ?_
        rcases hc2_eq with hc2' | hc2' <;> rw [hc2']
        · have : i * c1 - t * c1 = (i - t) * c1 := by ring
          rw [this]; refine mul_ne_zero ?_ hc1
          rcases ht_mem with rfl | rfl | rfl
          · simpa using hi_ne0
          · exact sub_ne_zero.mpr hi_ne1
          · exact sub_ne_zero.mpr hi_nem1
        · have : -i * c1 - t * c1 = -(i + t) * c1 := by ring
          rw [this]; refine mul_ne_zero (neg_ne_zero.mpr ?_) hc1
          rcases ht_mem with rfl | rfl | rfl
          · simpa using hi_ne0
          · intro h0; exact hi_nem1 (by linear_combination h0)
          · intro h0; exact hi_ne1 (by linear_combination h0)
      have hphi_eq : Q3 x.1 - dot3 x.1 wt ^ 2 / Q3 wt =
          Q3 x.1 * (1 - (c1 + t * c2) ^ 2 / (a ^ 2 * (1 + t ^ 2))) := by
        have hxwt : dot3 x.1 wt = (c1 + t * c2) * Q3 y.1 := by
          have hxe1 : dot3 x.1 e1 = c1 * Q3 y.1 := by
            dsimp only [c1]; exact (div_mul_cancel₀ _ y.2.2).symm
          have hxe2 : dot3 x.1 e2 = c2 * Q3 y.1 := by
            dsimp only [c2]; exact (div_mul_cancel₀ _ y.2.2).symm
          dsimp only [wt]; rw [dot3_vadd_right, hxe1, dot3_vsmul_right, hxe2]; ring
        rw [hxwt, hqwt, hqx_a]
        field_simp [y.2.2, ha, h1t2.1]
      refine try_w wt hywt hqwt_ne hdiv_sq hxv_ne ?_
      rw [hphi_eq]
      have hne_fac : 1 - (c1 + t * c2) ^ 2 / (a ^ 2 * (1 + t ^ 2)) ≠ 0 := fun h0 =>
        hnsq_1r (by rw [h0]; exact ⟨0, by ring⟩)
      rw [isSquare_mul_iff h2 x.2.2 hne_fac]
      exact fun hiff => hnsq_1r (hiff.mp hqx_sq)
    -- Now `s := (c1 / a)^2 ∈ {1, -1, i, -i}`: test `t = 0` (`r = s`) or `t = 1` (`r = ±i * s`)!
    set s := (c1 / a) ^ 2
    have hs_sq : s ≠ 0 ∧ IsSquare s := ⟨pow_ne_zero 2 (div_ne_zero hc1 ha), ⟨c1 / a, by dsimp only [s]; rw [sq]⟩⟩
    have hr0 : (c1 + 0 * c2) ^ 2 / (a ^ 2 * (1 + (0 : K) ^ 2)) = s := by
      dsimp only [s]; rw [div_pow]; ring
    have hr1 : (c1 + 1 * c2) ^ 2 / (a ^ 2 * (1 + (1 : K) ^ 2)) =
        if c2 = i * c1 then i * s else -i * s := by
      have h11 : (1 : K) + 1 ^ 2 = -1 := by linear_combination h3
      rw [h11]
      have hs_eq : s = c1 ^ 2 / a ^ 2 := by dsimp only [s]; rw [div_pow]
      rw [hs_eq]
      split_ifs with h
      · rw [h, show (c1 + 1 * (i * c1)) ^ 2 = -i * c1 ^ 2 by linear_combination c1 ^ 2 * hi2 + c1 ^ 2 * i * h3]
        ring
      · have h' : c2 = -i * c1 := hc2_eq.resolve_left h
        rw [h', show (c1 + 1 * (-i * c1)) ^ 2 = i * c1 ^ 2 by linear_combination c1 ^ 2 * hi2 - c1 ^ 2 * i * h3]
        ring
    rcases (hsq_iff s).mp hs_sq with hs | hs | hs | hs
    · -- `s = 1`: `t = 1` gives `1 - (±i) ∈ {1 - i, 1 + i} ⊂ N`!
      refine try_t_sub5 1 (Or.inr (Or.inl rfl)) ?_
      rw [hr1, hs]
      split_ifs
      · rw [mul_one]; exact (hnsq_iff (1 - i)).mpr (Or.inr (Or.inl rfl))
      · rw [mul_one, show (1 : K) - -i = 1 + i by ring]; exact (hnsq_iff (1 + i)).mpr (Or.inl rfl)
    · -- `s = -1`: `t = 1` gives `1 - (∓i) ∈ {1 + i, 1 - i} ⊂ N`!
      refine try_t_sub5 1 (Or.inr (Or.inl rfl)) ?_
      rw [hr1, hs]
      split_ifs
      · rw [show (1 : K) - i * -1 = 1 + i by ring]; exact (hnsq_iff (1 + i)).mpr (Or.inl rfl)
      · rw [show (1 : K) - -i * -1 = 1 - i by ring]; exact (hnsq_iff (1 - i)).mpr (Or.inr (Or.inl rfl))
    · -- `s = i`: `t = 0` gives `1 - i ∈ N`!
      refine try_t_sub5 0 (Or.inl rfl) ?_
      rw [hr0, hs]; exact (hnsq_iff (1 - i)).mpr (Or.inr (Or.inl rfl))
    · -- `s = -i`: `t = 0` gives `1 + i ∈ N`!
      refine try_t_sub5 0 (Or.inl rfl) ?_
      rw [hr0, hs, show (1 : K) - -i = 1 + i by ring]; exact (hnsq_iff (1 + i)).mpr (Or.inl rfl)

/-- **Headline Theorem 5a (`symPG2_pair_eq_two_char3`):**
For EVERY finite field `K` of characteristic `3` with `9 ≤ Fintype.card K`, EVERY normalized dual
polymatroid `h` on `symPG2Graph K`, and EVERY distinct pair `x ≠ y : NonIsoPt K`, `h {x, y} = 2`. -/
theorem symPG2_pair_eq_two_char3
    {K : Type*} [Field K] [CharP K 3] [Fintype K] [DecidableEq K]
    (hK9 : 9 ≤ Fintype.card K)
    {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    {x y : NonIsoPt K} (hxy_ne : x ≠ y) :
    h {x, y} = 2 := by
  by_cases horth : dot3 x.1 y.1 = 0
  · exact hh.orth_pair_eq_two horth
  · -- Since `|K| = 3^r ≥ 9`, either `|K| = 9` or `|K| ≥ 27 ≥ 13`!
    have h2 : (2 : K) ≠ 0 := two_ne_zero_of_char3
    have h9_or_13 : Fintype.card K = 9 ∨ 13 ≤ Fintype.card K := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      rcases FiniteField.card K 3 with ⟨r, _, hcard⟩
      rw [hcard] at hK9 ⊢
      have hr : 2 ≤ (r : ℕ) := by
        by_contra hlt; push Not at hlt
        have hr1 : (r : ℕ) ≤ 1 := by omega
        have : 3 ^ (r : ℕ) ≤ 3 ^ 1 := Nat.pow_le_pow_right (by omega) hr1
        omega
      by_cases hr2 : (r : ℕ) = 2
      · left; rw [hr2]; norm_num
      · right
        have hr3 : 3 ≤ (r : ℕ) := by omega
        exact le_trans (by norm_num : 13 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by omega) hr3)
    rcases h9_or_13 with h9 | h13
    · exact symPG2_pair_eq_two_card9 h9 hh hxy_ne horth
    · -- `13 ≤ |K|`: pick exterior `v ∈ polarLine y` avoiding `x ⊥ v` (≤ 1) and `Q3 (x × (y × v)) = 0` (≤ 2)!
      let extY := (polarLine y).filter (fun v => IsExterior v)
      have hext_card : 6 ≤ extY.card := by
        dsimp only [extY]
        by_cases hyE : IsExterior y
        · have hcnt := ((polarLine_counts h2 y).2 hyE).2.1; omega
        · have hcnt := ((polarLine_counts h2 y).1 hyE).2.1; omega
      let bad1 := extY.filter (fun v : NonIsoPt K => dot3 x.1 v.1 = 0)
      let bad2 := extY.filter (fun v : NonIsoPt K => Q3 (cross3 x.1 (cross3 y.1 v.1)) = 0)
      have hbad1 : bad1.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun v1 hv1 v2 hv2 => ?_
        have h1L := (Finset.mem_filter.mp (Finset.mem_filter.mp hv1).1).1
        have h2L := (Finset.mem_filter.mp (Finset.mem_filter.mp hv2).1).1
        have h1x : dot3 x.1 v1.1 = 0 := (Finset.mem_filter.mp hv1).2
        have h2x : dot3 x.1 v2.1 = 0 := (Finset.mem_filter.mp hv2).2
        have h1y : dot3 y.1 v1.1 = 0 := (mem_polarLine_iff y v1).mp h1L
        have h2y : dot3 y.1 v2.1 = 0 := (mem_polarLine_iff y v2).mp h2L
        have hcr_ne : cross3 x.1 y.1 ≠ (0, 0, 0) := fun h0 => hxy_ne (nonIso_eq_iff_cross3_zero.mpr h0)
        -- Both `v1, v2` are orthogonal to `x` and `y`, hence proportional to `x × y`!
        have hp1 : cross3 (cross3 x.1 y.1) v1.1 = (0, 0, 0) := by
          rw [cross3_anticomm, cross3_cross3, dot3_comm v1.1 y.1, h1y, dot3_comm v1.1 x.1, h1x]
          simp [vsmul, vsub]
        have hp2 : cross3 (cross3 x.1 y.1) v2.1 = (0, 0, 0) := by
          rw [cross3_anticomm, cross3_cross3, dot3_comm v2.1 y.1, h2y, dot3_comm v2.1 x.1, h2x]
          simp [vsmul, vsub]
        rcases (cross3_eq_zero_iff_smul hcr_ne).mp hp1 with ⟨c1, hc1⟩
        rcases (cross3_eq_zero_iff_smul hcr_ne).mp hp2 with ⟨c2, hc2⟩
        have hc1_ne : c1 ≠ 0 := fun h0 => isPG2Rep_ne_zero v1.2.1 (by rw [hc1, h0]; simp [vsmul])
        have hsm : v2.1 = vsmul (c2 * c1⁻¹) v1.1 := by
          rw [hc1, hc2]; rcases cross3 x.1 y.1 with ⟨a, b, c⟩
          simp only [vsmul, Prod.mk.injEq]
          exact ⟨by field_simp [hc1_ne], by field_simp [hc1_ne], by field_simp [hc1_ne]⟩
        exact Subtype.ext (isPG2Rep_eq_of_smul v1.2.1 v2.2.1 hsm).1
      have hbad2 : bad2.card ≤ 2 := by
        -- Map `v ↦ w = mkNonIso (y × v)` injectively into `{w ∈ polarLine y | Q3 (x × w) = 0}`!
        have hle_badw := card_bad_cross3_on_polarLine_le_two h2 horth
        refine le_trans ?_ hle_badw
        refine Finset.card_le_card_of_injOn
          (fun v : NonIsoPt K =>
            if h : Q3 (cross3 y.1 v.1) ≠ 0 then mkNonIso (cross3 y.1 v.1) h else y) ?_ ?_
        · intro v hv
          have hvL : v ∈ polarLine y := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
          have hyv : dot3 y.1 v.1 = 0 := (mem_polarLine_iff y v).mp hvL
          have hqw : Q3 (cross3 y.1 v.1) ≠ 0 := by rw [Q3_cross3_of_orth hyv]; exact mul_ne_zero y.2.2 v.2.2
          dsimp only; split_ifs
          refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · rw [mem_polarLine_iff, dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_left _ _
          · obtain ⟨cw, _, hw_sm⟩ := mkNonIso_spec (cross3 y.1 v.1) hqw
            rw [hw_sm, cross3_vsmul_right, Q3_vsmul, (Finset.mem_filter.mp hv).2, mul_zero]
        · intro v1 hv1 v2 hv2 hEq
          have hv1L : v1 ∈ polarLine y := (Finset.mem_filter.mp (Finset.mem_filter.mp hv1).1).1
          have hv2L : v2 ∈ polarLine y := (Finset.mem_filter.mp (Finset.mem_filter.mp hv2).1).1
          have hqw1 : Q3 (cross3 y.1 v1.1) ≠ 0 := by
            rw [Q3_cross3_of_orth ((mem_polarLine_iff y v1).mp hv1L)]; exact mul_ne_zero y.2.2 v1.2.2
          have hqw2 : Q3 (cross3 y.1 v2.1) ≠ 0 := by
            rw [Q3_cross3_of_orth ((mem_polarLine_iff y v2).mp hv2L)]; exact mul_ne_zero y.2.2 v2.2.2
          dsimp only at hEq
          split_ifs at hEq
          have hcr := (mkNonIso_eq_iff hqw1 hqw2).mp hEq
          rcases (cross3_eq_zero_iff_smul (ne_zero_of_Q3_ne_zero hqw1)).mp hcr with ⟨c, hc⟩
          have h1 : cross3 y.1 (cross3 y.1 v2.1) = vsmul (-Q3 y.1) v2.1 := by
            rw [cross3_cross3, (mem_polarLine_iff y v2).mp hv2L]
            rcases v2.1 with ⟨a, b, d⟩; simp only [vsub, vsmul, zero_mul, zero_sub, Prod.mk.injEq]
            exact ⟨by change -(Q3 y.1 * a) = _; ring, by change -(Q3 y.1 * b) = _; ring, by change -(Q3 y.1 * d) = _; ring⟩
          have h2' : cross3 y.1 (cross3 y.1 v1.1) = vsmul (-Q3 y.1) v1.1 := by
            rw [cross3_cross3, (mem_polarLine_iff y v1).mp hv1L]
            rcases v1.1 with ⟨a, b, d⟩; simp only [vsub, vsmul, zero_mul, zero_sub, Prod.mk.injEq]
            exact ⟨by change -(Q3 y.1 * a) = _; ring, by change -(Q3 y.1 * b) = _; ring, by change -(Q3 y.1 * d) = _; ring⟩
          have hrel : vsmul (-Q3 y.1) v2.1 = vsmul (c * (-Q3 y.1)) v1.1 := by
            rw [← h1, hc, cross3_vsmul_right, h2']
            rcases v1.1 with ⟨a, b, d⟩; simp only [vsmul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
          have hsm : v2.1 = vsmul c v1.1 := by
            have hny : -Q3 y.1 ≠ 0 := neg_ne_zero.mpr y.2.2
            have hr1 : (-Q3 y.1) * v2.1.1 = c * (-Q3 y.1) * v1.1.1 := congrArg Prod.fst hrel
            have hr2 : (-Q3 y.1) * v2.1.2.1 = c * (-Q3 y.1) * v1.1.2.1 := congrArg (fun p => p.2.1) hrel
            have hr3 : (-Q3 y.1) * v2.1.2.2 = c * (-Q3 y.1) * v1.1.2.2 := congrArg (fun p => p.2.2) hrel
            exact Prod.ext (mul_left_cancel₀ hny (by dsimp only [vsmul]; linear_combination hr1))
              (Prod.ext (mul_left_cancel₀ hny (by dsimp only [vsmul]; linear_combination hr2))
                        (mul_left_cancel₀ hny (by dsimp only [vsmul]; linear_combination hr3)))
          exact Subtype.ext (isPG2Rep_eq_of_smul v1.2.1 v2.2.1 hsm).1
      have hdiff : (extY \ (bad1 ∪ bad2)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        have hun := Finset.card_union_le bad1 bad2
        omega
      rcases hdiff with ⟨v, hv⟩
      rcases Finset.mem_sdiff.mp hv with ⟨hvE, hvNot⟩
      have hvL : v ∈ polarLine y := (Finset.mem_filter.mp hvE).1
      have hvExt : IsExterior v := (Finset.mem_filter.mp hvE).2
      have hxv : dot3 x.1 v.1 ≠ 0 := fun h0 =>
        hvNot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvE, h0⟩))
      have hu_q : Q3 (cross3 x.1 (cross3 y.1 v.1)) ≠ 0 := fun h0 =>
        hvNot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvE, h0⟩))
      exact pair_eq_two_of_ext_v_char3 hh horth (by rw [dot3_comm]; exact (mem_polarLine_iff y v).mp hvL)
        hxv hvExt hu_q (Or.inl h13)

/-- **Headline Theorem 5b (`symPG2_polarLine_insert_eq_three`):**
4-line closed-form proof that for EVERY odd-characteristic finite field `K` with `5 ≤ Fintype.card K`,
once every distinct pair satisfies `h {x, y} = 2`, we have `h (insert z (polarLine u)) = 3` for EVERY
`u, z : NonIsoPt K` with `z ∉ polarLine u`! -/
theorem symPG2_polarLine_insert_eq_three
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hchar : ringChar K ≠ 2) (hK5 : 5 ≤ Fintype.card K)
    {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    (hpairs : ∀ x y : NonIsoPt K, x ≠ y → h {x, y} = 2)
    (u z : NonIsoPt K) (hz : z ∉ polarLine u) :
    h (insert z (polarLine u)) = 3 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  have huz : dot3 z.1 u.1 ≠ 0 := fun h0 => hz ((mem_polarLine_iff u z).mpr (by rwa [dot3_comm]))
  have hPu_card : 4 ≤ (polarLine u).card := by
    by_cases huE : IsExterior u
    · have := ((polarLine_counts h2 u).2 huE).1; omega
    · have := ((polarLine_counts h2 u).1 huE).1; omega
  -- Step 1: Pick `a ∈ polarLine u` such that `v := mkNonIso (z × a)` is non-isotropic (`≤ 2 < 4`)!
  let badA := (polarLine u).filter (fun a : NonIsoPt K => Q3 (cross3 z.1 a.1) = 0)
  have hbadA : badA.card ≤ 2 := card_bad_cross3_on_polarLine_le_two h2 huz
  have hexA : (polarLine u \ badA).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
  rcases hexA with ⟨a, ha⟩
  rcases Finset.mem_sdiff.mp ha with ⟨haU, haGood⟩
  have hqv : Q3 (cross3 z.1 a.1) ≠ 0 := fun h0 => haGood (Finset.mem_filter.mpr ⟨haU, h0⟩)
  let v := mkNonIso (cross3 z.1 a.1) hqv
  have hva : dot3 v.1 a.1 = 0 := by rw [dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_right _ _
  have hvz : dot3 v.1 z.1 = 0 := by rw [dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_left _ _
  have haz_ne : a ≠ z := fun h => hz (h ▸ haU)
  let S0 := insert z (polarLine u)
  let S1 := S0 ∪ polarLine v
  have hS1 : h S1 ≤ h S0 :=
    hh.zero_cost_absorb_of_pair h2 (Finset.mem_insert_of_mem haU) (Finset.mem_insert_self _ _)
      hva hvz (hpairs a z haz_ne)
  -- Check if `u ⊥ v`: if so, `{u, a, u × a} ⊆ S1` is already an orthogonal triangle!
  by_cases huv : dot3 v.1 u.1 = 0
  · have hqa' : Q3 (cross3 u.1 a.1) ≠ 0 := by
      rw [Q3_cross3_of_orth ((mem_polarLine_iff u a).mp haU)]; exact mul_ne_zero u.2.2 a.2.2
    let a' := mkNonIso (cross3 u.1 a.1) hqa'
    have hua' : dot3 u.1 a'.1 = 0 := by
      rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_left _ _
    have haa' : dot3 a.1 a'.1 = 0 := by
      rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_right _ _
    have hsub : ({u, a, a'} : Finset (NonIsoPt K)) ⊆ S1 := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with h | h | h
      · rw [h]; exact Finset.mem_union_right _ ((mem_polarLine_iff v u).mpr huv)
      · rw [h]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem haU)
      · rw [h]; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem ((mem_polarLine_iff u a').mpr hua'))
    have h3 := hh.orth_triple_eq_three ((mem_polarLine_iff u a).mp haU) hua' haa'
    linarith [hh.poly.mono hsub, hh.le_three S0]
  · -- Step 2: `v ∦ u`. Pick `w ∈ polarLine u` avoiding `Q3 (v × w) = 0` (≤ 2) and `det3 u v w = 0` (≤ 1)!
    let badW1 := (polarLine u).filter (fun w : NonIsoPt K => Q3 (cross3 v.1 w.1) = 0)
    let badW2 := (polarLine u).filter (fun w : NonIsoPt K => det3 u.1 v.1 w.1 = 0)
    have hbadW1 : badW1.card ≤ 2 := card_bad_cross3_on_polarLine_le_two h2 huv
    have hbadW2 : badW2.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun w1 hw1 w2 hw2 => ?_
      have h1U : dot3 u.1 w1.1 = 0 := (mem_polarLine_iff u w1).mp (Finset.mem_filter.mp hw1).1
      have h2U : dot3 u.1 w2.1 = 0 := (mem_polarLine_iff u w2).mp (Finset.mem_filter.mp hw2).1
      have h1d : dot3 (cross3 u.1 v.1) w1.1 = 0 := by
        rw [← det3_eq_dot3_cross3]; exact (Finset.mem_filter.mp hw1).2
      have h2d : dot3 (cross3 u.1 v.1) w2.1 = 0 := by
        rw [← det3_eq_dot3_cross3]; exact (Finset.mem_filter.mp hw2).2
      -- `u × v ≠ 0` (since `u ≠ v` because `a ∈ P_u ∩ P_v`, wait: `u = v` would make `dot3 u v = Q3 u ≠ 0`,
      -- wait: COULD `u = v`?! If `u = v`, then `dot3 v z = 0` contradicts `dot3 u z ≠ 0`!!).
      have huv_ne : u ≠ v := fun h => huv (by exfalso; exact huz (by rw [dot3_comm, h]; exact hvz))
      have hcr_ne : cross3 u.1 v.1 ≠ (0, 0, 0) := fun h0 => huv_ne (nonIso_eq_iff_cross3_zero.mpr h0)
      -- Both `w1, w2` are orthogonal to `u` and `u × v` (which are linearly independent since `u ⊥ u × v`, both nonzero)!
      have hu_cr_ne : cross3 u.1 (cross3 u.1 v.1) ≠ (0, 0, 0) := by
        rw [cross3_cross3]
        intro h0
        apply hcr_ne
        have hv_sm : v.1 = vsmul (dot3 u.1 v.1 / Q3 u.1) u.1 := by
          have hqu_ne : Q3 u.1 ≠ 0 := u.2.2
          have h01 : dot3 u.1 v.1 * u.1.1 - Q3 u.1 * v.1.1 = 0 := congrArg Prod.fst h0
          have h02 : dot3 u.1 v.1 * u.1.2.1 - Q3 u.1 * v.1.2.1 = 0 := congrArg (fun p => p.2.1) h0
          have h03 : dot3 u.1 v.1 * u.1.2.2 - Q3 u.1 * v.1.2.2 = 0 := congrArg (fun p => p.2.2) h0
          exact Prod.ext (by dsimp only [vsmul]; field_simp [hqu_ne]; linear_combination -h01)
            (Prod.ext (by dsimp only [vsmul]; field_simp [hqu_ne]; linear_combination -h02)
                      (by dsimp only [vsmul]; field_simp [hqu_ne]; linear_combination -h03))
        exact (cross3_eq_zero_iff_smul (isPG2Rep_ne_zero u.2.1)).mpr ⟨_, hv_sm⟩
      have hp1 : cross3 (cross3 u.1 (cross3 u.1 v.1)) w1.1 = (0, 0, 0) := by
        rw [cross3_anticomm, cross3_cross3, dot3_comm w1.1 (cross3 u.1 v.1), h1d, dot3_comm w1.1 u.1, h1U]
        simp [vsmul, vsub]
      have hp2 : cross3 (cross3 u.1 (cross3 u.1 v.1)) w2.1 = (0, 0, 0) := by
        rw [cross3_anticomm, cross3_cross3, dot3_comm w2.1 (cross3 u.1 v.1), h2d, dot3_comm w2.1 u.1, h2U]
        simp [vsmul, vsub]
      rcases (cross3_eq_zero_iff_smul hu_cr_ne).mp hp1 with ⟨c1, hc1⟩
      rcases (cross3_eq_zero_iff_smul hu_cr_ne).mp hp2 with ⟨c2, hc2⟩
      have hc1_ne : c1 ≠ 0 := fun h0 => isPG2Rep_ne_zero w1.2.1 (by rw [hc1, h0]; simp [vsmul])
      have hsm : w2.1 = vsmul (c2 * c1⁻¹) w1.1 := by
        rw [hc1, hc2]; rcases cross3 u.1 (cross3 u.1 v.1) with ⟨x1, x2, x3⟩
        simp only [vsmul, Prod.mk.injEq]
        exact ⟨by field_simp [hc1_ne], by field_simp [hc1_ne], by field_simp [hc1_ne]⟩
      exact Subtype.ext (isPG2Rep_eq_of_smul w1.2.1 w2.2.1 hsm).1
    have hexW : (polarLine u \ (badW1 ∪ badW2)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      have hun := Finset.card_union_le badW1 badW2
      omega
    rcases hexW with ⟨w, hw⟩
    rcases Finset.mem_sdiff.mp hw with ⟨hwU, hwGood⟩
    have huw : dot3 u.1 w.1 = 0 := (mem_polarLine_iff u w).mp hwU
    have hqb : Q3 (cross3 v.1 w.1) ≠ 0 := fun h0 =>
      hwGood (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwU, h0⟩))
    have hdet_ne : det3 u.1 v.1 w.1 ≠ 0 := fun h0 =>
      hwGood (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwU, h0⟩))
    have hqw' : Q3 (cross3 u.1 w.1) ≠ 0 := by rw [Q3_cross3_of_orth huw]; exact mul_ne_zero u.2.2 w.2.2
    let w' := mkNonIso (cross3 u.1 w.1) hqw'
    let b := mkNonIso (cross3 v.1 w.1) hqb
    have huw' : dot3 u.1 w'.1 = 0 := by
      rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_left _ _
    have hww' : dot3 w.1 w'.1 = 0 := by
      rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_right _ _
    have hvb : dot3 v.1 b.1 = 0 := by
      rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_left _ _
    have hwb : dot3 w.1 b.1 = 0 := by
      rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_right _ _
    have hw'b_ne : w' ≠ b := by
      intro hEq
      have hcr := (mkNonIso_eq_iff hqw' hqb).mp hEq
      -- `cross3 (u × w) (v × w) = (det3 u v w) • w`!
      have hid : cross3 (cross3 u.1 w.1) (cross3 v.1 w.1) = vsmul (det3 u.1 v.1 w.1) w.1 := by
        rcases u.1 with ⟨a1, b1, c1⟩; rcases v.1 with ⟨a2, b2, c2⟩; rcases w.1 with ⟨a3, b3, c3⟩
        simp only [cross3, det3, dot3, vsmul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
      rw [hid] at hcr
      apply isPG2Rep_ne_zero w.2.1
      rcases w with ⟨⟨a3, b3, c3⟩, _, _⟩
      simp only [vsmul, Prod.mk.injEq] at hcr ⊢
      exact ⟨(mul_eq_zero.mp hcr.1).resolve_left hdet_ne,
             (mul_eq_zero.mp hcr.2.1).resolve_left hdet_ne,
             (mul_eq_zero.mp hcr.2.2).resolve_left hdet_ne⟩
    let S2 := S1 ∪ polarLine w
    have hS2 : h S2 ≤ h S1 :=
      hh.zero_cost_absorb_of_pair h2
        (Finset.mem_union_left _ (Finset.mem_insert_of_mem ((mem_polarLine_iff u w').mpr huw')))
        (Finset.mem_union_right _ ((mem_polarLine_iff v b).mpr hvb))
        hww' hwb (hpairs w' b hw'b_ne)
    have hsub : ({u, w, w'} : Finset (NonIsoPt K)) ⊆ S2 := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with h | h | h
      · rw [h]; exact Finset.mem_union_right _ ((mem_polarLine_iff w u).mpr (by rw [dot3_comm]; exact huw))
      · rw [h]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem hwU))
      · rw [h]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem ((mem_polarLine_iff u w').mpr huw')))
    have h3 := hh.orth_triple_eq_three huw huw' hww'
    linarith [hh.poly.mono hsub, hh.le_three S0]

/-! ### Exact Free-Basis Bijection & Polar-Line Recovery (`SymPG2PolarSpec`) -/

/-- Exact projective-code specification extracted from any optimal nonlinear recoverable code `C`
on `symPG2Graph K` whose dual polymatroid separates pairs (`h {x, y} = 2`). -/
structure SymPG2PolarSpec (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {S : Type*} [Fintype S] [DecidableEq S]
    (C : Finset (NonIsoPt K → S)) : Prop where
  card_eq : C.card = (Fintype.card S) ^ ((Fintype.card K) ^ 2 - 3)
  noncollinear_polar_bijective :
    ∀ a b c : NonIsoPt K, det3 a.1 b.1 c.1 ≠ 0 → Q3 (cross3 a.1 b.1) ≠ 0 →
      Function.Bijective
        (fun x : {y // y ∈ C} =>
          fun p : {q : NonIsoPt K // q ∉ ({a, b, c} : Finset (NonIsoPt K))} => x.1 p.1)
  polar_line_recovery :
    ∀ u z : NonIsoPt K, z ∉ polarLine u →
      ∀ x₁ ∈ C, ∀ x₂ ∈ C,
        (∀ p : NonIsoPt K, p ∉ insert z (polarLine u) → x₁ p = x₂ p) → x₁ z = x₂ z

/-- Any optimal recoverable code `C` (`|C| = |S|^(q² - 3)`, `|S| ≥ 2`) on `symPG2Graph K`
whose induced dual polymatroid satisfies `h {x, y} = 2` for all `x ≠ y` obeys `SymPG2PolarSpec K C`! -/
theorem symPG2_optimal_code_to_polarSpec
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hchar : ringChar K ≠ 2) (hK5 : 5 ≤ Fintype.card K)
    {S : Type*} [Fintype S] [DecidableEq S]
    (hS : 2 ≤ Fintype.card S)
    (C : Finset (NonIsoPt K → S))
    (hrec : IsRecoverableCode (symPG2Graph K) C)
    (hcard : C.card = (Fintype.card S) ^ ((Fintype.card K) ^ 2 - 3))
    (hpairs_gen : ∀ h : Finset (NonIsoPt K) → ℝ, IsSymPG2DualPoly K h →
      ∀ x y : NonIsoPt K, x ≠ y → h {x, y} = 2) :
    SymPG2PolarSpec K C := by
  classical
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  set q := Fintype.card K with hq_def
  have hq2_ge : 3 ≤ q ^ 2 := by nlinarith
  have hS_pos : 0 < Fintype.card S := by omega
  have : Nonempty S := Fintype.card_pos_iff.mp hS_pos
  have hC_pos : 0 < C.card := by rw [hcard]; exact pow_pos hS_pos _
  have hC_ne : C.Nonempty := Finset.card_pos.mp hC_pos
  have : Nonempty {c // c ∈ C} := ⟨⟨hC_ne.choose, hC_ne.choose_spec⟩⟩
  let logS : ℝ := Real.log (Fintype.card S : ℝ)
  have hlogS_pos : 0 < logS := by
    apply Real.log_pos; exact_mod_cast (show 1 < Fintype.card S by omega)
  let P : FinDist {c // c ∈ C} := uniformFinDist {c // c ∈ C}
  let X : ∀ _ : NonIsoPt K, {c // c ∈ C} → S := fun v c => c.1 v
  obtain ⟨hf_poly, hf_univ, hf_marg⟩ :=
    dualCodePolymatroid_spec (symPG2Graph K).Adj (fun v => (symPG2Graph K).loopless.irrefl v) C hrec
  let h : Finset (NonIsoPt K) → ℝ := fun A => dualCodePolymatroid C A / logS
  have hC_log : Real.log (C.card : ℝ) = ((q ^ 2 - 3 : ℕ) : ℝ) * logS := by
    rw [hcard, Nat.cast_pow, Real.log_pow]
  have hh : IsSymPG2DualPoly K h :=
    { poly :=
        { empty_eq := by simp [h, hf_poly.empty_eq]
          mono := fun hAB => div_le_div_of_nonneg_right (hf_poly.mono hAB) hlogS_pos.le
          submod := fun A B => by
            dsimp only [h]; rw [← add_div, ← add_div]
            exact div_le_div_of_nonneg_right (hf_poly.submod A B) hlogS_pos.le }
      univ_eq := by
        dsimp only [h]
        rw [hf_univ, card_nonIsoPt K hchar, ← hq_def, hC_log]
        have hsub : ((q ^ 2 : ℕ) : ℝ) - ((q ^ 2 - 3 : ℕ) : ℝ) = 3 := by
          have : ((q ^ 2 - 3 : ℕ) : ℝ) + 3 = ((q ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel hq2_ge
          linarith
        have hnum : ((q ^ 2 : ℕ) : ℝ) * logS - ((q ^ 2 - 3 : ℕ) : ℝ) * logS = 3 * logS := by
          rw [← sub_mul, hsub]
        change (((q ^ 2 : ℕ) : ℝ) * logS - ((q ^ 2 - 3 : ℕ) : ℝ) * logS) / logS = 3
        rw [hnum, mul_div_cancel_right₀ _ hlogS_pos.ne']
      marg := fun v A hv hno => by
        dsimp only [h]
        rw [← sub_div, hf_marg v A hv (fun u hu hadj => hno u hu hadj.symm), div_self hlogS_pos.ne'] }
  have hpairs : ∀ x y : NonIsoPt K, x ≠ y → h {x, y} = 2 := hpairs_gen h hh
  have hP_univ : P.H (restrictX X Finset.univ) = ((q ^ 2 - 3 : ℕ) : ℝ) * logS := by
    have hinj : Function.Injective (restrictX X (Finset.univ : Finset (NonIsoPt K))) := by
      intro c₁ c₂ heq
      apply Subtype.ext; funext v; exact congrFun heq ⟨v, Finset.mem_univ v⟩
    have h1 : P.H (restrictX X Finset.univ) = P.H id := by
      simpa [Function.comp_def] using P.H_comp_injective id (restrictX X Finset.univ) hinj
    have h2' : P.H id = P.ent := by
      simp only [FinDist.H, FinDist.ent, FinDist.map, id_eq]
      refine Finset.sum_congr rfl fun ω _ => by simp
    rw [h1, h2', ent_uniformFinDist, Fintype.card_coe, hC_log]
  have hH_compl : ∀ A : Finset (NonIsoPt K),
      P.H (restrictX X (Finset.univ \ A)) = (((q ^ 2 - 3 : ℕ) : ℝ) - (A.card : ℝ) + h A) * logS := by
    intro A
    have hdef : h A * logS = dualCodePolymatroid C A := div_mul_cancel₀ _ hlogS_pos.ne'
    dsimp only [dualCodePolymatroid] at hdef
    change h A * logS = (A.card : ℝ) * logS + P.H (restrictX X (Finset.univ \ A)) -
      P.H (restrictX X Finset.univ) at hdef
    rw [hP_univ] at hdef
    linarith
  refine ⟨hcard, ?_, ?_⟩
  · -- Part 1: Free-basis bijection for every non-collinear `{a, b, c}` with `Q3 (a × b) ≠ 0`!
    intro a b c hdet hqab
    have hab : a ≠ b := fun h0 => hdet (by rw [h0]; simp only [det3, dot3, cross3]; ring)
    have hac : a ≠ c := fun h0 => hdet (by rw [h0]; simp only [det3, dot3, cross3]; ring)
    have hbc : b ≠ c := fun h0 => hdet (by rw [h0]; simp only [det3, dot3, cross3]; ring)
    let u := mkNonIso (cross3 a.1 b.1) hqab
    have hau : a ∈ polarLine u := by
      rw [mem_polarLine_iff, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_left _ _
    have hbu : b ∈ polarLine u := by
      rw [mem_polarLine_iff, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_right _ _
    have hcu : c ∉ polarLine u := by
      rw [mem_polarLine_iff, dot3_mkNonIso_eq_zero_iff, ← det3_eq_dot3_cross3]; exact hdet
    have h3_ins := symPG2_polarLine_insert_eq_three hchar hK5 hh hpairs u c hcu
    have h3_abc : h {a, b, c} = 3 := by
      have hsm := hh.poly.submod ({a, b, c} : Finset (NonIsoPt K)) (polarLine u)
      have hun : ({a, b, c} : Finset (NonIsoPt K)) ∪ polarLine u = insert c (polarLine u) := by
        ext p; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((rfl | rfl | rfl) | hp)
          · exact Or.inr hau
          · exact Or.inr hbu
          · exact Or.inl rfl
          · exact Or.inr hp
        · rintro (rfl | hp)
          · exact Or.inl (Or.inr (Or.inr rfl))
          · exact Or.inr hp
      have hinter : ({a, b} : Finset (NonIsoPt K)) ⊆ ({a, b, c} : Finset (NonIsoPt K)) ∩ polarLine u := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hau⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hbu⟩
      have hmono := hh.poly.mono hinter
      rw [hpairs a b hab] at hmono
      rw [hun, h3_ins, hh.polarLine_eq_two h2 u] at hsm
      linarith [hh.le_three ({a, b, c} : Finset (NonIsoPt K))]
    let T : Finset (NonIsoPt K) := {a, b, c}
    have hT_card : T.card = 3 := by simp [T, hab, hac, hbc]
    let comp : Finset (NonIsoPt K) := Finset.univ \ T
    have hcomp_card : comp.card = q ^ 2 - 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_nonIsoPt K hchar, hT_card]
    have hH_comp : P.H (restrictX X comp) = Real.log (Fintype.card (∀ _ : comp, S) : ℝ) := by
      have h1 := hH_compl T
      rw [hT_card, h3_abc] at h1
      have hcard_pi : (Fintype.card (∀ _ : comp, S) : ℝ) = (Fintype.card S : ℝ) ^ (q ^ 2 - 3) := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hcomp_card]
        push_cast; rfl
      rw [hcard_pi, Real.log_pow]
      have hrew : ((q ^ 2 - 3 : ℕ) : ℝ) - ((3 : ℕ) : ℝ) + 3 = ((q ^ 2 - 3 : ℕ) : ℝ) := by norm_num
      rw [hrew] at h1; exact h1
    -- Every fiber of `restrictX X comp` has card `|C| / |S|^(q^2 - 3) = 1`, hence bijective!
    have hbij_comp : Function.Bijective (restrictX X comp) := by
      have hsurj : Function.Surjective (restrictX X comp) := fun y => by
        have hfib := uniformFinDist_fiber_card_of_H_eq_log_card (restrictX X comp) hH_comp y
        rw [Fintype.card_coe, hcard, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
          Fintype.card_coe, hcomp_card] at hfib
        have h1 : (Finset.univ.filter (fun ω : {c // c ∈ C} => restrictX X comp ω = y)).card = 1 :=
          mul_right_cancel₀ (pow_ne_zero (q ^ 2 - 3) hS_pos.ne') (by simpa using hfib)
        rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun ω : {c // c ∈ C} => restrictX X comp ω = y)).card) with ⟨ω, hω⟩
        exact ⟨ω, (Finset.mem_filter.mp hω).2⟩
      have hcard_eq : Fintype.card {c // c ∈ C} = Fintype.card (∀ _ : comp, S) := by
        rw [Fintype.card_coe, hcard, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
          Fintype.card_coe, hcomp_card]
      exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard_eq⟩
    let eDom : {q : NonIsoPt K // q ∉ T} ≃ comp :=
      { toFun := fun ⟨p, hp⟩ => ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩⟩
        invFun := fun ⟨p, hp⟩ => ⟨p, (Finset.mem_sdiff.mp hp).2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hcomp_eq : (fun x : {y // y ∈ C} => fun p : {q : NonIsoPt K // q ∉ T} => x.1 p.1) =
        (Equiv.arrowCongr eDom (Equiv.refl S)).symm ∘ restrictX X comp := by
      funext x ⟨p, hp⟩; rfl
    rw [hcomp_eq]
    exact (Equiv.arrowCongr eDom (Equiv.refl S)).symm.bijective.comp hbij_comp
  · -- Part 2: Polar-line recovery via `h (insert z (polarLine u)) - h (polarLine u) = 1`!
    intro u z hz x₁ hx₁ x₂ hx₂ hag
    let L := polarLine u
    let A := Finset.univ \ insert z L
    let B := Finset.univ \ L
    have hB_eq : B = insert z A := by
      ext p; simp only [B, A, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
      constructor
      · intro hpL; by_cases hpz : p = z
        · exact Or.inl hpz
        · exact Or.inr ⟨hpz, hpL⟩
      · rintro (rfl | ⟨_, hpL⟩)
        · exact hz
        · exact hpL
    have hH_eq : P.H (restrictX X A) = P.H (restrictX X B) := by
      rw [hH_compl (insert z L), hH_compl L, Finset.card_insert_of_notMem hz,
        symPG2_polarLine_insert_eq_three hchar hK5 hh hpairs u z hz, hh.polarLine_eq_two h2 u]
      push_cast; ring
    have hpair_eq : P.H (fun ω => (restrictX X A ω, X z ω)) = P.H (restrictX X A) := by
      -- Map `restrictX X B` bijectively to `(restrictX X A, X z)`!
      let eB : (∀ _ : B, S) ≃ ((∀ _ : A, S) × S) :=
        { toFun := fun f => (fun ⟨p, hp⟩ => f ⟨p, by rw [hB_eq]; exact Finset.mem_insert_of_mem hp⟩,
                             f ⟨z, by rw [hB_eq]; exact Finset.mem_insert_self _ _⟩)
          invFun := fun ⟨g, s⟩ ⟨p, hp⟩ =>
            if hpz : p = z then s else g ⟨p, by rw [hB_eq, Finset.mem_insert] at hp; exact hp.resolve_left hpz⟩
          left_inv := fun f => by
            funext ⟨p, hp⟩; dsimp only; split_ifs with hpz
            · subst hpz; rfl
            · rfl
          right_inv := fun ⟨g, s⟩ => by
            ext ⟨p, hp⟩
            · dsimp only
              have hpz : p ≠ z := fun h => (Finset.mem_sdiff.mp hp).2 (Finset.mem_insert.mpr (Or.inl h))
              simp [hpz]
            · simp }
      have hcomp_f : (fun ω => (restrictX X A ω, X z ω)) = eB ∘ restrictX X B := by
        funext ω; rfl
      rw [hcomp_f, P.H_comp_injective (restrictX X B) eB eB.injective, hH_eq]
    have hdet := uniformFinDist_det_of_H_eq (restrictX X A) (X z) hpair_eq
    exact hdet ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ (by funext ⟨p, hp⟩; exact hag p (Finset.mem_sdiff.mp hp).2)

end Char3DiscriminantCollapse

end DualPolymatroid

/-!
==============================================================================
SECTION 3: Double-Interior Passant Super-Frame (`SuperFrame`)
==============================================================================
-/

section SuperFrameSection

/-- Pure algebraic identity: if `u` is interior (`¬ IsSquare (-Q3 u)`), then EVERY nonzero
vector `w` orthogonal to `u` is non-isotropic (`Q3 w ≠ 0`)! -/
private lemma Q3_ne_zero_of_orth_interior {K : Type*} [Field K]
    {u w : Vec3 K} (hu_int : ¬ IsSquare (-Q3 u)) (huw : dot3 u w = 0) (hw : w ≠ (0, 0, 0)) :
    Q3 w ≠ 0 := by
  intro hqw
  apply hu_int
  rcases u with ⟨u1, u2, u3⟩; rcases w with ⟨w1, w2, w3⟩
  have hid1 : (u2 * w3 - u3 * w2) ^ 2 = w1 ^ 2 * (-Q3 (u1, u2, u3)) := by
    simp only [Q3, dot3] at huw hqw ⊢
    linear_combination (u1 * w1 - u2 * w2 - u3 * w3) * huw + (u2 ^ 2 + u3 ^ 2) * hqw
  have hid2 : (u3 * w1 - u1 * w3) ^ 2 = w2 ^ 2 * (-Q3 (u1, u2, u3)) := by
    simp only [Q3, dot3] at huw hqw ⊢
    linear_combination (u2 * w2 - u1 * w1 - u3 * w3) * huw + (u1 ^ 2 + u3 ^ 2) * hqw
  have hid3 : (u1 * w2 - u2 * w1) ^ 2 = w3 ^ 2 * (-Q3 (u1, u2, u3)) := by
    simp only [Q3, dot3] at huw hqw ⊢
    linear_combination (u3 * w3 - u1 * w1 - u2 * w2) * huw + (u1 ^ 2 + u2 ^ 2) * hqw
  by_cases h1 : w1 ≠ 0
  · refine ⟨(u2 * w3 - u3 * w2) * w1⁻¹, ?_⟩
    field_simp [h1]; linear_combination -hid1
  · push Not at h1
    by_cases h2 : w2 ≠ 0
    · refine ⟨(u3 * w1 - u1 * w3) * w2⁻¹, ?_⟩
      field_simp [h2]; linear_combination -hid2
    · push Not at h2
      have h3 : w3 ≠ 0 := fun h3 => hw (by rw [h1, h2, h3])
      refine ⟨(u1 * w2 - u2 * w1) * w3⁻¹, ?_⟩
      field_simp [h3]; linear_combination -hid3

/-- If `u` is interior (`¬ IsSquare (-Q3 u)`), then `Q3 u ≠ 0`. -/
private lemma Q3_ne_zero_of_int {K : Type*} [Field K] {u : Vec3 K} (hu : ¬ IsSquare (-Q3 u)) :
    Q3 u ≠ 0 := fun h0 => hu (by rw [h0, neg_zero]; exact ⟨0, by ring⟩)

/-- Every line through an interior point `u` is a polar line (`Q3 (u × v) ≠ 0` whenever `u × v ≠ 0`). -/
private lemma Q3_cross3_ne_zero_of_interior {K : Type*} [Field K]
    {u v : Vec3 K} (hu_int : ¬ IsSquare (-Q3 u)) (hcr : cross3 u v ≠ (0, 0, 0)) :
    Q3 (cross3 u v) ≠ 0 :=
  Q3_ne_zero_of_orth_interior hu_int (dot3_cross3_left u v) hcr

/-- Every nonzero linear combination on a passant line (`¬ IsSquare (-Q3 (u × v))`) is non-isotropic! -/
private lemma Q3_lincomb_ne_zero_of_passant {K : Type*} [Field K]
    {u v : Vec3 K} (hpass : ¬ IsSquare (-Q3 (cross3 u v)))
    (a b : K) (hab : a ≠ 0 ∨ b ≠ 0) :
    Q3 (vadd (vsmul a u) (vsmul b v)) ≠ 0 := by
  intro hq0
  apply hpass
  by_cases hb : b ≠ 0
  · have hid : (a * Q3 u + b * dot3 u v) ^ 2 - b ^ 2 * (-Q3 (cross3 u v)) =
        Q3 u * Q3 (vadd (vsmul a u) (vsmul b v)) := by
      rw [Q3_cross3, Q3_vadd, dot3_vsmul_left, dot3_vsmul_right, Q3_vsmul, Q3_vsmul]; ring
    rw [hq0, mul_zero] at hid
    refine ⟨(a * Q3 u + b * dot3 u v) * b⁻¹, ?_⟩
    field_simp [hb]; linear_combination -hid
  · push Not at hb
    have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
    rw [hb] at hq0
    have hqu : Q3 u = 0 := by
      rw [Q3_vadd, Q3_vsmul, Q3_vsmul, dot3_vsmul_right] at hq0
      have h1 : a * a * Q3 u = 0 := by linear_combination hq0
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero ha ha)
    rw [Q3_cross3, hqu, zero_mul, zero_sub, neg_neg]
    exact ⟨dot3 u v, by ring⟩

/-- Scaling a vector by a nonzero scalar preserves the interior condition `¬ IsSquare (-Q3 v)`. -/
private lemma not_isSquare_neg_Q3_vsmul {K : Type*} [Field K]
    {c : K} (hc : c ≠ 0) {v : Vec3 K} (hv : ¬ IsSquare (-Q3 v)) :
    ¬ IsSquare (-Q3 (vsmul c v)) := by
  rw [Q3_vsmul, show -(c * c * Q3 v) = (c * c) * (-Q3 v) by ring]
  intro hsq
  exact hv ((isSquare_mul_sq_iff hc).mp hsq)

/-- `det3` of three linear combinations of `(v1, v2, v3)` factors cleanly! -/
private lemma det3_lincomb3 {K : Type*} [Field K] (v1 v2 v3 : Vec3 K)
    (a1 b1 c1 a2 b2 c2 a3 b3 c3 : K) :
    det3 (vadd (vadd (vsmul a1 v1) (vsmul b1 v2)) (vsmul c1 v3))
         (vadd (vadd (vsmul a2 v1) (vsmul b2 v2)) (vsmul c2 v3))
         (vadd (vadd (vsmul a3 v1) (vsmul b3 v2)) (vsmul c3 v3)) =
      det3 (a1, b1, c1) (a2, b2, c2) (a3, b3, c3) * det3 v1 v2 v3 := by
  rcases v1 with ⟨x1, y1, z1⟩; rcases v2 with ⟨x2, y2, z2⟩; rcases v3 with ⟨x3, y3, z3⟩
  simp only [det3, dot3, cross3, vadd, vsmul]; ring

/-- A nontrivial linear combination of a basis `(v1, v2, v3)` with `det3 v1 v2 v3 ≠ 0` is nonzero! -/
private lemma lincomb3_ne_zero_of_det3 {K : Type*} [Field K]
    {v1 v2 v3 : Vec3 K} (hdet : det3 v1 v2 v3 ≠ 0)
    {a b c : K} (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    vadd (vadd (vsmul a v1) (vsmul b v2)) (vsmul c v3) ≠ (0, 0, 0) := by
  intro h0
  have hd1 := congrArg (dot3 (cross3 v2 v3)) h0
  have hd2 := congrArg (dot3 (cross3 v3 v1)) h0
  have hd3 := congrArg (dot3 (cross3 v1 v2)) h0
  have hzero : ∀ v : Vec3 K, dot3 v (0, 0, 0) = 0 := fun v => by simp [dot3]
  rw [hzero, dot3_vadd_right, dot3_vadd_right, dot3_vsmul_right, dot3_vsmul_right, dot3_vsmul_right,
    dot3_comm _ v2, dot3_cross3_left, dot3_comm _ v3, dot3_cross3_right] at hd1
  rw [hzero, dot3_vadd_right, dot3_vadd_right, dot3_vsmul_right, dot3_vsmul_right, dot3_vsmul_right,
    dot3_comm _ v3, dot3_cross3_left, dot3_comm _ v1, dot3_cross3_right] at hd2
  rw [hzero, dot3_vadd_right, dot3_vadd_right, dot3_vsmul_right, dot3_vsmul_right, dot3_vsmul_right,
    dot3_comm _ v1, dot3_cross3_left, dot3_comm _ v2, dot3_cross3_right] at hd3
  have ha_eq : a * det3 v1 v2 v3 = 0 := by
    have : dot3 (cross3 v2 v3) v1 = det3 v1 v2 v3 := by
      rcases v1 with ⟨x1, y1, z1⟩; rcases v2 with ⟨x2, y2, z2⟩; rcases v3 with ⟨x3, y3, z3⟩
      simp only [det3, dot3, cross3]; ring
    rw [this] at hd1; linear_combination hd1
  have hb_eq : b * det3 v1 v2 v3 = 0 := by
    have : dot3 (cross3 v3 v1) v2 = det3 v1 v2 v3 := by
      rcases v1 with ⟨x1, y1, z1⟩; rcases v2 with ⟨x2, y2, z2⟩; rcases v3 with ⟨x3, y3, z3⟩
      simp only [det3, dot3, cross3]; ring
    rw [this] at hd2; linear_combination hd2
  have hc_eq : c * det3 v1 v2 v3 = 0 := by
    have : dot3 (cross3 v1 v2) v3 = det3 v1 v2 v3 := by
      rcases v1 with ⟨x1, y1, z1⟩; rcases v2 with ⟨x2, y2, z2⟩; rcases v3 with ⟨x3, y3, z3⟩
      simp only [det3, dot3, cross3]; ring
    rw [this] at hd3; linear_combination hd3
  rcases habc with ha | hb | hc
  · exact ha ((mul_eq_zero.mp ha_eq).resolve_right hdet)
  · exact hb ((mul_eq_zero.mp hb_eq).resolve_right hdet)
  · exact hc ((mul_eq_zero.mp hc_eq).resolve_right hdet)

/-- Double-interior passant super-frame in `PG(2, K)` (`v1, v2, v3` interior, all 3 sides
`v1×v2, v2×v3, v1×v3` passant, `L_4 = polarLine u4` passant with `u4·v1 = 1, u4·v2 = 1, u4·v3 = -1`,
and `R = v1 + v2 + v3` non-isotropic). -/
structure SuperFrame (K : Type*) [Field K] [Fintype K] [DecidableEq K] where
  v1 : Vec3 K
  v2 : Vec3 K
  v3 : Vec3 K
  u4 : Vec3 K
  hdet : det3 v1 v2 v3 ≠ 0
  hv1_int : ¬ IsSquare (-Q3 v1)
  hv2_int : ¬ IsSquare (-Q3 v2)
  hv3_int : ¬ IsSquare (-Q3 v3)
  hu4_int : ¬ IsSquare (-Q3 u4)
  h12_int : ¬ IsSquare (-Q3 (cross3 v1 v2))
  h23_int : ¬ IsSquare (-Q3 (cross3 v2 v3))
  h13_int : ¬ IsSquare (-Q3 (cross3 v1 v3))
  hu4_v1 : dot3 u4 v1 = 1
  hu4_v2 : dot3 u4 v2 = 1
  hu4_v3 : dot3 u4 v3 = -1
  hR_nz : Q3 (vadd (vadd v1 v2) v3) ≠ 0

namespace SuperFrame

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : SuperFrame K)

/-- Linear combination `a • v1 + b • v2 + c • v3` in frame coordinates. -/
def comb (a b c : K) : Vec3 K :=
  vadd (vadd (vsmul a F.v1) (vsmul b F.v2)) (vsmul c F.v3)

lemma comb_ne_zero {a b c : K} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : F.comb a b c ≠ (0, 0, 0) :=
  lincomb3_ne_zero_of_det3 F.hdet h

lemma det3_comb (a1 b1 c1 a2 b2 c2 a3 b3 c3 : K) :
    det3 (F.comb a1 b1 c1) (F.comb a2 b2 c2) (F.comb a3 b3 c3) =
      det3 (a1, b1, c1) (a2, b2, c2) (a3, b3, c3) * det3 F.v1 F.v2 F.v3 :=
  det3_lincomb3 F.v1 F.v2 F.v3 a1 b1 c1 a2 b2 c2 a3 b3 c3

lemma mkNonIso_comb_eq_iff {a1 b1 c1 a2 b2 c2 : K}
    (h1 : Q3 (F.comb a1 b1 c1) ≠ 0) (h2 : Q3 (F.comb a2 b2 c2) ≠ 0) :
    mkNonIso (F.comb a1 b1 c1) h1 = mkNonIso (F.comb a2 b2 c2) h2 ↔
      cross3 (a1, b1, c1) (a2, b2, c2) = (0, 0, 0) := by
  rw [mkNonIso_eq_iff h1 h2]
  constructor
  · intro hcr
    have h1nz : F.comb a1 b1 c1 ≠ (0, 0, 0) := ne_zero_of_Q3_ne_zero h1
    rcases (cross3_eq_zero_iff_smul h1nz).mp hcr with ⟨s, hs⟩
    have hdiff : F.comb (a2 - s * a1) (b2 - s * b1) (c2 - s * c1) = (0, 0, 0) := by
      have : F.comb (a2 - s * a1) (b2 - s * b1) (c2 - s * c1) =
          vsub (F.comb a2 b2 c2) (vsmul s (F.comb a1 b1 c1)) := by
        rcases F.v1 with ⟨x1, y1, z1⟩; rcases F.v2 with ⟨x2, y2, z2⟩; rcases F.v3 with ⟨x3, y3, z3⟩
        simp only [comb, vadd, vsub, vsmul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
      rw [this, hs]; simp [vsub]
    have ha : a2 = s * a1 := sub_eq_zero.mp (by by_contra hne; exact F.comb_ne_zero (Or.inl hne) hdiff)
    have hb : b2 = s * b1 := sub_eq_zero.mp (by by_contra hne; exact F.comb_ne_zero (Or.inr (Or.inl hne)) hdiff)
    have hc : c2 = s * c1 := sub_eq_zero.mp (by by_contra hne; exact F.comb_ne_zero (Or.inr (Or.inr hne)) hdiff)
    rw [ha, hb, hc]; simp only [cross3, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  · intro hcr
    have h1nz : (a1, b1, c1) ≠ (0, 0, 0) := fun h0 => by
      have ha : a1 = 0 := congrArg Prod.fst h0
      have hb : b1 = 0 := congrArg (fun p => p.2.1) h0
      have hc : c1 = 0 := congrArg (fun p => p.2.2) h0
      apply ne_zero_of_Q3_ne_zero h1
      rw [ha, hb, hc]; simp [comb, vadd, vsmul]
    rcases (cross3_eq_zero_iff_smul h1nz).mp hcr with ⟨s, hs⟩
    have ha : a2 = s * a1 := congrArg Prod.fst hs
    have hb : b2 = s * b1 := congrArg (fun p => p.2.1) hs
    have hc : c2 = s * c1 := congrArg (fun p => p.2.2) hs
    have hsm : F.comb a2 b2 c2 = vsmul s (F.comb a1 b1 c1) := by
      rw [ha, hb, hc]
      rcases F.v1 with ⟨x1, y1, z1⟩; rcases F.v2 with ⟨x2, y2, z2⟩; rcases F.v3 with ⟨x3, y3, z3⟩
      simp only [comb, vadd, vsmul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
    rw [hsm, cross3_vsmul_right, show cross3 (F.comb a1 b1 c1) (F.comb a1 b1 c1) = (0, 0, 0) by
      simp only [cross3, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩,
      show vsmul s (0, 0, 0) = (0, 0, 0) by simp [vsmul]]

lemma det3_mkNonIso_comb_ne_zero {a1 b1 c1 a2 b2 c2 a3 b3 c3 : K}
    (h1 : Q3 (F.comb a1 b1 c1) ≠ 0) (h2 : Q3 (F.comb a2 b2 c2) ≠ 0) (h3 : Q3 (F.comb a3 b3 c3) ≠ 0)
    (hd : det3 (a1, b1, c1) (a2, b2, c2) (a3, b3, c3) ≠ 0) :
    det3 (mkNonIso (F.comb a1 b1 c1) h1).1 (mkNonIso (F.comb a2 b2 c2) h2).1
      (mkNonIso (F.comb a3 b3 c3) h3).1 ≠ 0 := by
  obtain ⟨s1, hs1, hsm1⟩ := mkNonIso_spec (F.comb a1 b1 c1) h1
  obtain ⟨s2, hs2, hsm2⟩ := mkNonIso_spec (F.comb a2 b2 c2) h2
  obtain ⟨s3, hs3, hsm3⟩ := mkNonIso_spec (F.comb a3 b3 c3) h3
  rw [hsm1, hsm2, hsm3]
  have hfac : det3 (vsmul s1 (F.comb a1 b1 c1)) (vsmul s2 (F.comb a2 b2 c2))
      (vsmul s3 (F.comb a3 b3 c3)) =
      s1 * s2 * s3 * det3 (F.comb a1 b1 c1) (F.comb a2 b2 c2) (F.comb a3 b3 c3) := by
    simp only [det3, dot3_vsmul_right, cross3_vsmul_left, cross3_vsmul_right, dot3_vsmul_left]; ring
  rw [hfac, F.det3_comb]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs1 hs2) hs3) (mul_ne_zero hd F.hdet)

lemma Q3_comb_12 {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) : Q3 (F.comb a b 0) ≠ 0 := by
  have heq : F.comb a b 0 = vadd (vsmul a F.v1) (vsmul b F.v2) := by simp [comb, vadd, vsmul]
  rw [heq]; exact Q3_lincomb_ne_zero_of_passant F.h12_int a b hab

lemma Q3_comb_23 {b c : K} (hbc : b ≠ 0 ∨ c ≠ 0) : Q3 (F.comb 0 b c) ≠ 0 := by
  have heq : F.comb 0 b c = vadd (vsmul b F.v2) (vsmul c F.v3) := by simp [comb, vadd, vsmul]
  rw [heq]; exact Q3_lincomb_ne_zero_of_passant F.h23_int b c hbc

lemma Q3_comb_13 {a c : K} (hac : a ≠ 0 ∨ c ≠ 0) : Q3 (F.comb a 0 c) ≠ 0 := by
  have heq : F.comb a 0 c = vadd (vsmul a F.v1) (vsmul c F.v3) := by simp [comb, vadd, vsmul]
  rw [heq]; exact Q3_lincomb_ne_zero_of_passant F.h13_int a c hac

lemma Q3_comb_L4 (a b : K) (hab : a ≠ 0 ∨ b ≠ 0) : Q3 (F.comb a b (a + b)) ≠ 0 := by
  have hu : dot3 F.u4 (F.comb a b (a + b)) = 0 := by
    simp only [comb, dot3_vadd_right, dot3_vsmul_right, F.hu4_v1, F.hu4_v2, F.hu4_v3]; ring
  exact Q3_ne_zero_of_orth_interior F.hu4_int hu (F.comb_ne_zero (by tauto))

/-- Canonical frame points in `NonIsoPt K`. -/
def ptP1 : NonIsoPt K := mkNonIso (F.comb 1 0 0) (F.Q3_comb_12 (Or.inl one_ne_zero))
def ptP2 : NonIsoPt K := mkNonIso (F.comb 0 1 0) (F.Q3_comb_12 (Or.inr one_ne_zero))
def ptP3 : NonIsoPt K := mkNonIso (F.comb 0 0 1) (F.Q3_comb_23 (Or.inr one_ne_zero))
def ptU4 : NonIsoPt K := mkNonIso F.u4 (Q3_ne_zero_of_int F.hu4_int)
def ptA (a : K) : NonIsoPt K := mkNonIso (F.comb 1 a 0) (F.Q3_comb_12 (Or.inl one_ne_zero))
def ptC (b : K) : NonIsoPt K := mkNonIso (F.comb 1 0 b) (F.Q3_comb_13 (Or.inl one_ne_zero))
def ptB (c : K) : NonIsoPt K := mkNonIso (F.comb 0 1 c) (F.Q3_comb_23 (Or.inl one_ne_zero))
abbrev ptQ1 : NonIsoPt K := F.ptB 1
abbrev ptQ2 : NonIsoPt K := F.ptC 1
abbrev ptQ3m : NonIsoPt K := F.ptA (-1)
def ptR : NonIsoPt K := mkNonIso (F.comb 1 1 1) (by
  have : F.comb 1 1 1 = vadd (vadd F.v1 F.v2) F.v3 := by simp [comb, vsmul]
  rw [this]; exact F.hR_nz)
def ptL4 (t : K) : NonIsoPt K := mkNonIso (F.comb 1 t (1 + t)) (F.Q3_comb_L4 1 t (Or.inl one_ne_zero))
def ptR2 (a b : K) (h : Q3 (F.comb 1 a b) ≠ 0) : NonIsoPt K := mkNonIso (F.comb 1 a b) h

lemma ptP1_int : ¬ IsSquare (-Q3 F.ptP1.1) := by
  obtain ⟨s, hs, hsm⟩ := mkNonIso_spec (F.comb 1 0 0) (F.Q3_comb_12 (Or.inl one_ne_zero))
  have hc : F.comb 1 0 0 = F.v1 := by simp [comb, vadd, vsmul]
  change ¬ IsSquare (-Q3 (mkNonIso (F.comb 1 0 0) _).1)
  rw [hsm, hc]; exact not_isSquare_neg_Q3_vsmul hs F.hv1_int

lemma ptP2_int : ¬ IsSquare (-Q3 F.ptP2.1) := by
  obtain ⟨s, hs, hsm⟩ := mkNonIso_spec (F.comb 0 1 0) (F.Q3_comb_12 (Or.inr one_ne_zero))
  have hc : F.comb 0 1 0 = F.v2 := by simp [comb, vadd, vsmul]
  change ¬ IsSquare (-Q3 (mkNonIso (F.comb 0 1 0) _).1)
  rw [hsm, hc]; exact not_isSquare_neg_Q3_vsmul hs F.hv2_int

lemma ptP3_int : ¬ IsSquare (-Q3 F.ptP3.1) := by
  obtain ⟨s, hs, hsm⟩ := mkNonIso_spec (F.comb 0 0 1) (F.Q3_comb_23 (Or.inr one_ne_zero))
  have hc : F.comb 0 0 1 = F.v3 := by simp [comb, vadd, vsmul]
  change ¬ IsSquare (-Q3 (mkNonIso (F.comb 0 0 1) _).1)
  rw [hsm, hc]; exact not_isSquare_neg_Q3_vsmul hs F.hv3_int

lemma Q3_cross3_of_comb_on_L12 {a1 b1 a2 b2 : K}
    (h1 : Q3 (F.comb a1 b1 0) ≠ 0) (h2 : Q3 (F.comb a2 b2 0) ≠ 0) (hne : a1 * b2 - b1 * a2 ≠ 0) :
    Q3 (cross3 (mkNonIso (F.comb a1 b1 0) h1).1 (mkNonIso (F.comb a2 b2 0) h2).1) ≠ 0 := by
  obtain ⟨s1, hs1, hsm1⟩ := mkNonIso_spec (F.comb a1 b1 0) h1
  obtain ⟨s2, hs2, hsm2⟩ := mkNonIso_spec (F.comb a2 b2 0) h2
  rw [hsm1, hsm2, cross3_vsmul_left, cross3_vsmul_right, Q3_vsmul, Q3_vsmul]
  have hcr : cross3 (F.comb a1 b1 0) (F.comb a2 b2 0) = vsmul (a1 * b2 - b1 * a2) (cross3 F.v1 F.v2) := by
    simp only [comb, cross3, vadd, vsmul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  rw [hcr, Q3_vsmul]
  exact mul_ne_zero (mul_ne_zero hs1 hs1) (mul_ne_zero (mul_ne_zero hs2 hs2)
    (mul_ne_zero (mul_ne_zero hne hne) (Q3_ne_zero_of_int F.h12_int)))

lemma Q3_cross3_of_comb_on_L23 {b1 c1 b2 c2 : K}
    (h1 : Q3 (F.comb 0 b1 c1) ≠ 0) (h2 : Q3 (F.comb 0 b2 c2) ≠ 0) (hne : b1 * c2 - c1 * b2 ≠ 0) :
    Q3 (cross3 (mkNonIso (F.comb 0 b1 c1) h1).1 (mkNonIso (F.comb 0 b2 c2) h2).1) ≠ 0 := by
  obtain ⟨s1, hs1, hsm1⟩ := mkNonIso_spec (F.comb 0 b1 c1) h1
  obtain ⟨s2, hs2, hsm2⟩ := mkNonIso_spec (F.comb 0 b2 c2) h2
  rw [hsm1, hsm2, cross3_vsmul_left, cross3_vsmul_right, Q3_vsmul, Q3_vsmul]
  have hcr : cross3 (F.comb 0 b1 c1) (F.comb 0 b2 c2) = vsmul (b1 * c2 - c1 * b2) (cross3 F.v2 F.v3) := by
    simp only [comb, cross3, vadd, vsmul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  rw [hcr, Q3_vsmul]
  exact mul_ne_zero (mul_ne_zero hs1 hs1) (mul_ne_zero (mul_ne_zero hs2 hs2)
    (mul_ne_zero (mul_ne_zero hne hne) (Q3_ne_zero_of_int F.h23_int)))

lemma Q3_cross3_of_comb_on_L13 {a1 c1 a2 c2 : K}
    (h1 : Q3 (F.comb a1 0 c1) ≠ 0) (h2 : Q3 (F.comb a2 0 c2) ≠ 0) (hne : a1 * c2 - c1 * a2 ≠ 0) :
    Q3 (cross3 (mkNonIso (F.comb a1 0 c1) h1).1 (mkNonIso (F.comb a2 0 c2) h2).1) ≠ 0 := by
  obtain ⟨s1, hs1, hsm1⟩ := mkNonIso_spec (F.comb a1 0 c1) h1
  obtain ⟨s2, hs2, hsm2⟩ := mkNonIso_spec (F.comb a2 0 c2) h2
  rw [hsm1, hsm2, cross3_vsmul_left, cross3_vsmul_right, Q3_vsmul, Q3_vsmul]
  have hcr : cross3 (F.comb a1 0 c1) (F.comb a2 0 c2) = vsmul (a1 * c2 - c1 * a2) (cross3 F.v1 F.v3) := by
    simp only [comb, cross3, vadd, vsmul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  rw [hcr, Q3_vsmul]
  exact mul_ne_zero (mul_ne_zero hs1 hs1) (mul_ne_zero (mul_ne_zero hs2 hs2)
    (mul_ne_zero (mul_ne_zero hne hne) (Q3_ne_zero_of_int F.h13_int)))

/-- Membership of a frame point in `polarLine F.ptU4`. -/
lemma mem_polarLine_ptU4_of_comb {a b c : K} (h : Q3 (F.comb a b c) ≠ 0) (heq : a + b - c = 0) :
    mkNonIso (F.comb a b c) h ∈ polarLine F.ptU4 := by
  rw [mem_polarLine_iff, ptU4, dot3_mkNonIso_eq_zero_iff, dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]
  simp only [comb, dot3_vadd_right, dot3_vsmul_right, F.hu4_v1, F.hu4_v2, F.hu4_v3]
  linear_combination heq

lemma notMem_polarLine_ptU4_of_comb {a b c : K} (h : Q3 (F.comb a b c) ≠ 0) (hne : a + b - c ≠ 0) :
    mkNonIso (F.comb a b c) h ∉ polarLine F.ptU4 := by
  rw [mem_polarLine_iff, ptU4, dot3_mkNonIso_eq_zero_iff, dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]
  simp only [comb, dot3_vadd_right, dot3_vsmul_right, F.hu4_v1, F.hu4_v2, F.hu4_v3]
  intro h0; exact hne (by linear_combination h0)

/-- Line joining two distinct points, where the first is interior (so ALWAYS a polar line!). -/
def lineOfInt (P Q : NonIsoPt K) (hP : ¬ IsSquare (-Q3 P.1)) (hne : P ≠ Q) : NonIsoPt K :=
  mkNonIso (cross3 P.1 Q.1)
    (Q3_cross3_ne_zero_of_interior hP (fun h0 => hne (nonIso_eq_iff_cross3_zero.mpr h0)))

lemma mem_polarLine_lineOfInt_iff (P Q Z : NonIsoPt K) (hP : ¬ IsSquare (-Q3 P.1)) (hne : P ≠ Q) :
    Z ∈ polarLine (lineOfInt P Q hP hne) ↔ det3 P.1 Q.1 Z.1 = 0 := by
  rw [mem_polarLine_iff, lineOfInt, dot3_mkNonIso_eq_zero_iff, ← det3_eq_dot3_cross3]

lemma mem_polarLine_lineOfInt_comb {a1 b1 c1 a2 b2 c2 a3 b3 c3 : K}
    (h1 : Q3 (F.comb a1 b1 c1) ≠ 0) (h2 : Q3 (F.comb a2 b2 c2) ≠ 0) (h3 : Q3 (F.comb a3 b3 c3) ≠ 0)
    (hP : ¬ IsSquare (-Q3 (mkNonIso (F.comb a1 b1 c1) h1).1))
    (hne : mkNonIso (F.comb a1 b1 c1) h1 ≠ mkNonIso (F.comb a2 b2 c2) h2)
    (hdet0 : det3 (a1, b1, c1) (a2, b2, c2) (a3, b3, c3) = 0) :
    mkNonIso (F.comb a3 b3 c3) h3 ∈
      polarLine (lineOfInt (mkNonIso (F.comb a1 b1 c1) h1) (mkNonIso (F.comb a2 b2 c2) h2) hP hne) := by
  rw [mem_polarLine_lineOfInt_iff]
  obtain ⟨s1, _, hsm1⟩ := mkNonIso_spec (F.comb a1 b1 c1) h1
  obtain ⟨s2, _, hsm2⟩ := mkNonIso_spec (F.comb a2 b2 c2) h2
  obtain ⟨s3, _, hsm3⟩ := mkNonIso_spec (F.comb a3 b3 c3) h3
  rw [hsm1, hsm2, hsm3]
  have hfac : det3 (vsmul s1 (F.comb a1 b1 c1)) (vsmul s2 (F.comb a2 b2 c2))
      (vsmul s3 (F.comb a3 b3 c3)) =
      s1 * s2 * s3 * det3 (F.comb a1 b1 c1) (F.comb a2 b2 c2) (F.comb a3 b3 c3) := by
    simp only [det3, dot3_vsmul_right, cross3_vsmul_left, cross3_vsmul_right, dot3_vsmul_left]; ring
  rw [hfac, F.det3_comb, hdet0, zero_mul, mul_zero]

end SuperFrame

/-- **Existence of a Double-Interior Triangle** in `PG(2, K)` for EVERY odd-characteristic finite
field `K` with `5 ≤ Fintype.card K`, via exact pigeonhole `|A1| + |A2| = |U| + 1`. -/
lemma exists_double_interior_triangle
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (hK5 : 5 ≤ Fintype.card K) :
    ∃ P1 P2 P3 : NonIsoPt K,
      IsInterior P1 ∧ IsInterior P2 ∧ IsInterior P3 ∧
      det3 P1.1 P2.1 P3.1 ≠ 0 ∧
      ¬ IsSquare (-Q3 (cross3 P1.1 P2.1)) ∧
      ¬ IsSquare (-Q3 (cross3 P2.1 P3.1)) ∧
      ¬ IsSquare (-Q3 (cross3 P1.1 P3.1)) := by
  set q := Fintype.card K with hq_def
  have hodd : Odd q := card_odd_of_ringChar_ne_two (ringChar_ne_two_of_two_ne_zero h2)
  rcases hodd with ⟨m, hm⟩
  have hm2 : 2 ≤ m := by omega
  -- Total interior points = q * (q - 1) / 2 ≥ 10 > 0; pick interior `P1`!
  have hNint : 2 * (Finset.univ.filter (fun p : NonIsoPt K => IsInterior p)).card = q * (q - 1) := by
    simpa [hq_def] using card_interior_global h2
  have hq5 : 5 ≤ q := by omega
  have hexP1 : (Finset.univ.filter (fun p : NonIsoPt K => IsInterior p)).Nonempty := by
    apply Finset.card_pos.mp
    have hq1 : 4 ≤ q - 1 := by omega
    have hprod : 2 ≤ q * (q - 1) := by nlinarith
    omega
  rcases hexP1 with ⟨P1, hP1_mem⟩
  have hP1_int : IsInterior P1 := (Finset.mem_filter.mp hP1_mem).2
  -- Pick interior `u ∈ polarLine P1` (count = (q + 1)/2 ≥ 3 > 0)!
  have hPu1_cnt := ((polarLine_counts h2 P1).1 hP1_int).2.2
  have hexU : ((polarLine P1).filter (fun v => IsInterior v)).Nonempty := by
    apply Finset.card_pos.mp; omega
  rcases hexU with ⟨u, hu_mem⟩
  rcases Finset.mem_filter.mp hu_mem with ⟨huL, hu_int⟩
  have hP1u : P1 ∈ polarLine u := (mem_polarLine_iff u P1).mpr (by rw [dot3_comm]; exact (mem_polarLine_iff P1 u).mp huL)
  -- Pick interior `P2 ∈ polarLine u` with `P2 ≠ P1` (count - 1 = (q - 1)/2 ≥ 2 > 0)!
  have hLu_cnt := ((polarLine_counts h2 u).1 hu_int).2.2
  have hexP2 : (((polarLine u).filter (fun v => IsInterior v)).erase P1).Nonempty := by
    apply Finset.card_pos.mp
    have hmem : P1 ∈ (polarLine u).filter (fun v => IsInterior v) := Finset.mem_filter.mpr ⟨hP1u, hP1_int⟩
    rw [Finset.card_erase_of_mem hmem]
    rw [← hq_def] at hLu_cnt; omega
  rcases hexP2 with ⟨P2, hP2_mem⟩
  have hP2_ne : P2 ≠ P1 := (Finset.mem_erase.mp hP2_mem).1
  rcases Finset.mem_filter.mp (Finset.mem_erase.mp hP2_mem).2 with ⟨hP2u, hP2_int⟩
  have hcr12_ne : cross3 P1.1 P2.1 ≠ (0, 0, 0) := fun h0 => hP2_ne (nonIso_eq_iff_cross3_zero.mpr h0).symm
  have hcr12_sm : ∃ c : K, c ≠ 0 ∧ cross3 P1.1 P2.1 = vsmul c u.1 := by
    have hpar : cross3 u.1 (cross3 P1.1 P2.1) = (0, 0, 0) := by
      rw [cross3_cross3, (mem_polarLine_iff u P2).mp hP2u, (mem_polarLine_iff u P1).mp hP1u]
      simp [vsmul, vsub]
    rcases (cross3_eq_zero_iff_smul (isPG2Rep_ne_zero u.2.1)).mp hpar with ⟨c, hc⟩
    exact ⟨c, fun hc0 => hcr12_ne (by rw [hc, hc0]; simp [vsmul]), hc⟩
  have h12_int : ¬ IsSquare (-Q3 (cross3 P1.1 P2.1)) := by
    rcases hcr12_sm with ⟨c, hc, hsm⟩
    rw [hsm]; exact not_isSquare_neg_Q3_vsmul hc hu_int
  -- Define `U := {P3 interior | P3 ∉ polarLine u}`!
  let allInt := Finset.univ.filter (fun p : NonIsoPt K => IsInterior p)
  let lineInt := (polarLine u).filter (fun p : NonIsoPt K => IsInterior p)
  let U := allInt \ lineInt
  have hU_card : U.card = 2 * m ^ 2 - 1 := by
    have hsub : lineInt ⊆ allInt := fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    have hcard_all : allInt.card = m * (2 * m + 1) := by
      have h1 : 2 * allInt.card = (2 * m + 1) * (2 * m) := by
        dsimp only [allInt]; rw [hNint, hm, Nat.add_sub_cancel]
      nlinarith
    have hcard_line : lineInt.card = m + 1 := by
      have : 2 * lineInt.card = 2 * m + 2 := by rw [hLu_cnt, ← hq_def, hm]
      omega
    rw [Finset.card_sdiff_of_subset hsub, hcard_all, hcard_line]
    have hge : m + 1 ≤ m * (2 * m + 1) := by nlinarith
    have hsub_eq : m * (2 * m + 1) - (m + 1) = 2 * m ^ 2 - 1 := by
      zify [hge, show 1 ≤ 2 * m ^ 2 by nlinarith]; ring
    exact hsub_eq
  -- Helper: for any interior `P ∈ polarLine u`, the set `A(P) := {z ∈ U | ¬ IsSquare (-Q3 (P × z))}`
  -- has cardinality `≥ m ^ 2` (it contains the disjoint union over `m` passant lines through `P` other than `u`)!
  have hA_card : ∀ P : NonIsoPt K, P ∈ polarLine u → IsInterior P →
      m ^ 2 ≤ (U.filter (fun z => ¬ IsSquare (-Q3 (cross3 P.1 z.1)))).card := by
    intro P hPu hPint
    have huP : u ∈ (polarLine P).filter (fun w => IsInterior w) :=
      Finset.mem_filter.mpr ⟨(mem_polarLine_iff P u).mpr (by rw [dot3_comm]; exact (mem_polarLine_iff u P).mp hPu), hu_int⟩
    let linesP := ((polarLine P).filter (fun w => IsInterior w)).erase u
    have hlinesP_card : linesP.card = m := by
      have hcnt := ((polarLine_counts h2 P).1 hPint).2.2
      rw [Finset.card_erase_of_mem huP]; omega
    let fib : NonIsoPt K → Finset (NonIsoPt K) := fun w =>
      ((polarLine w).filter (fun z => IsInterior z)).erase P
    have hfib_card : ∀ w ∈ linesP, (fib w).card = m := by
      intro w hw
      have hw_mem := Finset.mem_erase.mp hw
      have hwL := (Finset.mem_filter.mp hw_mem.2).1
      have hw_int := (Finset.mem_filter.mp hw_mem.2).2
      have hPw : P ∈ (polarLine w).filter (fun z => IsInterior z) :=
        Finset.mem_filter.mpr ⟨(mem_polarLine_iff w P).mpr (by rw [dot3_comm]; exact (mem_polarLine_iff P w).mp hwL), hPint⟩
      have hcnt := ((polarLine_counts h2 w).1 hw_int).2.2
      dsimp only [fib]; rw [Finset.card_erase_of_mem hPw]; omega
    have hdisj : (linesP : Set (NonIsoPt K)).PairwiseDisjoint fib := by
      intro w1 hw1 w2 hw2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz1 hz2
      have hzP : z ≠ P := (Finset.mem_erase.mp hz1).1
      have hz1w : dot3 w1.1 z.1 = 0 := (mem_polarLine_iff w1 z).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hz1).2).1
      have hz2w : dot3 w2.1 z.1 = 0 := (mem_polarLine_iff w2 z).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hz2).2).1
      have hP1w : dot3 P.1 w1.1 = 0 := (mem_polarLine_iff P w1).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hw1).2).1
      have hP2w : dot3 P.1 w2.1 = 0 := (mem_polarLine_iff P w2).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hw2).2).1
      -- Both `w1, w2` are orthogonal to `P` and `z` (distinct!), so `w1 = w2`!
      have hcr : cross3 P.1 z.1 ≠ (0, 0, 0) := fun h0 => hzP (nonIso_eq_iff_cross3_zero.mpr h0).symm
      have hp1 : cross3 (cross3 P.1 z.1) w1.1 = (0, 0, 0) := by
        rw [cross3_anticomm, cross3_cross3, hz1w, dot3_comm w1.1 P.1, hP1w]; simp [vsmul, vsub]
      have hp2 : cross3 (cross3 P.1 z.1) w2.1 = (0, 0, 0) := by
        rw [cross3_anticomm, cross3_cross3, hz2w, dot3_comm w2.1 P.1, hP2w]; simp [vsmul, vsub]
      rcases (cross3_eq_zero_iff_smul hcr).mp hp1 with ⟨c1, hc1⟩
      rcases (cross3_eq_zero_iff_smul hcr).mp hp2 with ⟨c2, hc2⟩
      have hc1_ne : c1 ≠ 0 := fun h0 => isPG2Rep_ne_zero w1.2.1 (by rw [hc1, h0]; simp [vsmul])
      have hsm : w2.1 = vsmul (c2 * c1⁻¹) w1.1 := by
        rw [hc1, hc2]; rcases cross3 P.1 z.1 with ⟨a, b, c⟩
        simp only [vsmul, Prod.mk.injEq]
        exact ⟨by field_simp [hc1_ne], by field_simp [hc1_ne], by field_simp [hc1_ne]⟩
      exact hne (Subtype.ext (isPG2Rep_eq_of_smul w1.2.1 w2.2.1 hsm).1)
    have hsub_bi : linesP.biUnion fib ⊆ U.filter (fun z => ¬ IsSquare (-Q3 (cross3 P.1 z.1))) := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨w, hw, hzw⟩
      have hw_ne : w ≠ u := (Finset.mem_erase.mp hw).1
      have hwL := (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).1
      have hw_int := (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2
      have hzP : z ≠ P := (Finset.mem_erase.mp hzw).1
      have hzwL := (Finset.mem_filter.mp (Finset.mem_erase.mp hzw).2).1
      have hz_int := (Finset.mem_filter.mp (Finset.mem_erase.mp hzw).2).2
      have hcr_ne : cross3 P.1 z.1 ≠ (0, 0, 0) := fun h0 => hzP (nonIso_eq_iff_cross3_zero.mpr h0).symm
      have hcr_sm : ∃ c : K, c ≠ 0 ∧ cross3 P.1 z.1 = vsmul c w.1 := by
        have hpar : cross3 w.1 (cross3 P.1 z.1) = (0, 0, 0) := by
          rw [cross3_cross3, (mem_polarLine_iff w z).mp hzwL, dot3_comm w.1 P.1, (mem_polarLine_iff P w).mp hwL]
          simp [vsmul, vsub]
        rcases (cross3_eq_zero_iff_smul (isPG2Rep_ne_zero w.2.1)).mp hpar with ⟨c, hc⟩
        exact ⟨c, fun hc0 => hcr_ne (by rw [hc, hc0]; simp [vsmul]), hc⟩
      have hzu : z ∉ lineInt := by
        intro hzm
        have hzuL := (Finset.mem_filter.mp hzm).1
        -- Both `w` and `u` are orthogonal to `P` and `z` (`P ≠ z`), so `w = u`!
        have hp1 : cross3 (cross3 P.1 z.1) w.1 = (0, 0, 0) := by
          rw [cross3_anticomm, cross3_cross3, (mem_polarLine_iff w z).mp hzwL, dot3_comm w.1 P.1,
            (mem_polarLine_iff P w).mp hwL]; simp [vsmul, vsub]
        have hp2 : cross3 (cross3 P.1 z.1) u.1 = (0, 0, 0) := by
          rw [cross3_anticomm, cross3_cross3, (mem_polarLine_iff u z).mp hzuL, (mem_polarLine_iff u P).mp hPu]
          simp [vsmul, vsub]
        rcases (cross3_eq_zero_iff_smul hcr_ne).mp hp1 with ⟨c1, hc1⟩
        rcases (cross3_eq_zero_iff_smul hcr_ne).mp hp2 with ⟨c2, hc2⟩
        have hc1_ne : c1 ≠ 0 := fun h0 => isPG2Rep_ne_zero w.2.1 (by rw [hc1, h0]; simp [vsmul])
        have hsm : u.1 = vsmul (c2 * c1⁻¹) w.1 := by
          rw [hc1, hc2]; rcases cross3 P.1 z.1 with ⟨a, b, c⟩
          simp only [vsmul, Prod.mk.injEq]
          exact ⟨by field_simp [hc1_ne], by field_simp [hc1_ne], by field_simp [hc1_ne]⟩
        exact hw_ne (Subtype.ext (isPG2Rep_eq_of_smul w.2.1 u.2.1 hsm).1)
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_int⟩, hzu⟩, ?_⟩
      rcases hcr_sm with ⟨c, hc, hsm⟩
      rw [hsm]; exact not_isSquare_neg_Q3_vsmul hc hw_int
    calc m ^ 2 = ∑ _w ∈ linesP, m := by rw [Finset.sum_const, hlinesP_card, smul_eq_mul, sq]
      _ = ∑ w ∈ linesP, (fib w).card := Finset.sum_congr rfl (fun w hw => (hfib_card w hw).symm)
      _ = (linesP.biUnion fib).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (U.filter (fun z => ¬ IsSquare (-Q3 (cross3 P.1 z.1)))).card := Finset.card_le_card hsub_bi
  let A1 := U.filter (fun z => ¬ IsSquare (-Q3 (cross3 P1.1 z.1)))
  let A2 := U.filter (fun z => ¬ IsSquare (-Q3 (cross3 P2.1 z.1)))
  have hA1 : m ^ 2 ≤ A1.card := hA_card P1 hP1u hP1_int
  have hA2 : m ^ 2 ≤ A2.card := hA_card P2 hP2u hP2_int
  have hun : (A1 ∪ A2).card ≤ U.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hinter_pos : 0 < (A1 ∩ A2).card := by
    have hiu := Finset.card_inter_add_card_union A1 A2
    have hm_pos : 1 ≤ 2 * m ^ 2 := by nlinarith
    omega
  rcases Finset.card_pos.mp hinter_pos with ⟨P3, hP3_mem⟩
  rcases Finset.mem_inter.mp hP3_mem with ⟨hP3_1, hP3_2⟩
  have hP3_U : P3 ∈ U := (Finset.mem_filter.mp hP3_1).1
  have hP3_int : IsInterior P3 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hP3_U).1).2
  have hP3_notL : P3 ∉ lineInt := (Finset.mem_sdiff.mp hP3_U).2
  have hP3u_ne : dot3 u.1 P3.1 ≠ 0 := fun h0 =>
    hP3_notL (Finset.mem_filter.mpr ⟨(mem_polarLine_iff u P3).mpr h0, hP3_int⟩)
  have hdet_ne : det3 P1.1 P2.1 P3.1 ≠ 0 := by
    rcases hcr12_sm with ⟨c, hc, hsm⟩
    rw [det3_eq_dot3_cross3, hsm, dot3_vsmul_left]
    exact mul_ne_zero hc hP3u_ne
  exact ⟨P1, P2, P3, hP1_int, hP2_int, hP3_int, hdet_ne, h12_int,
    (Finset.mem_filter.mp hP3_2).2, (Finset.mem_filter.mp hP3_1).2⟩

/-- **Existence of a Passant Super-Frame with `L_5` Passant** for EVERY odd-characteristic finite
field `K` with `7 ≤ Fintype.card K` (in particular every `3^r ≥ 27`!). -/
lemma exists_superFrame_L5_passant
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (hK7 : 7 ≤ Fintype.card K) :
    ∃ F : SuperFrame K, ¬ IsSquare (-Q3 (cross3 F.v1 (vadd F.v2 F.v3))) := by
  obtain ⟨P1, P2, P3, hP1_int, hP2_int, hP3_int, hdet, h12_int, h23_int, h13_int⟩ :=
    exists_double_interior_triangle h2 (by omega)
  let u12 := mkNonIso (cross3 P1.1 P2.1) (Q3_ne_zero_of_int h12_int)
  let u23 := mkNonIso (cross3 P2.1 P3.1) (Q3_ne_zero_of_int h23_int)
  let u13 := mkNonIso (cross3 P1.1 P3.1) (Q3_ne_zero_of_int h13_int)
  have hu23_int : IsInterior u23 := by
    obtain ⟨c, hc, hsm⟩ := mkNonIso_spec (cross3 P2.1 P3.1) (Q3_ne_zero_of_int h23_int)
    change ¬ IsSquare (-Q3 u23.1); rw [hsm]; exact not_isSquare_neg_Q3_vsmul hc h23_int
  -- Step 1: Pick interior `u5 ∈ polarLine P1 \ {u12, u13}` (`(q+1)/2 ≥ 4 > 2`)!
  let intP1 := (polarLine P1).filter (fun w => IsInterior w)
  have hintP1_card : 4 ≤ intP1.card := by
    have hcnt := ((polarLine_counts h2 P1).1 hP1_int).2.2; dsimp only [intP1]; omega
  have hexU5 : (intP1 \ ({u12, u13} : Finset (NonIsoPt K))).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have h1 := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    have h2' : ({u12, u13} : Finset (NonIsoPt K)).card ≤ 2 := Finset.card_le_two
    omega
  rcases hexU5 with ⟨u5, hu5_mem⟩
  rcases Finset.mem_sdiff.mp hu5_mem with ⟨hu5_in, hu5_not⟩
  rcases Finset.mem_filter.mp hu5_in with ⟨hu5_P1, hu5_int⟩
  have hu5_ne12 : u5 ≠ u12 := fun h => hu5_not (by simp [h])
  have hu5_ne13 : u5 ≠ u13 := fun h => hu5_not (by simp [h])
  have hP1_u5 : dot3 P1.1 u5.1 = 0 := (mem_polarLine_iff P1 u5).mp hu5_P1
  -- `u5 ≠ u23` because `P1 ⊥ u5` while `P1 ∦ u23` (`det3 P1 P2 P3 ≠ 0`)!
  have hu5_ne23 : u5 ≠ u23 := by
    intro hEq
    have h0 : dot3 P1.1 u23.1 = 0 := by rw [← hEq]; exact hP1_u5
    rw [dot3_comm, dot3_mkNonIso_eq_zero_iff] at h0
    have hdet0 : det3 P1.1 P2.1 P3.1 = 0 := by
      have : det3 P1.1 P2.1 P3.1 = dot3 (cross3 P2.1 P3.1) P1.1 := by
        rcases P1.1 with ⟨a1, b1, c1⟩; rcases P2.1 with ⟨a2, b2, c2⟩; rcases P3.1 with ⟨a3, b3, c3⟩
        simp only [det3, dot3, cross3]; ring
      rw [this]; exact h0
    exact hdet hdet0
  -- Step 2: `Q1 := u5 × u23` (non-isotropic because `u5` is interior and `u5 ≠ u23`!)
  have hqQ1 : Q3 (cross3 u5.1 u23.1) ≠ 0 :=
    Q3_cross3_ne_zero_of_interior hu5_int (fun h0 => hu5_ne23 (nonIso_eq_iff_cross3_zero.mpr h0))
  let Q1 := mkNonIso (cross3 u5.1 u23.1) hqQ1
  have hQ1_u5 : dot3 Q1.1 u5.1 = 0 := by
    rw [dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_left _ _
  have hQ1_u23 : dot3 Q1.1 u23.1 = 0 := by
    rw [dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_right _ _
  -- Check `Q1 ≠ P1, Q1 ≠ P2, Q1 ≠ P3`!
  have hQ1_neP1 : Q1 ≠ P1 := by
    intro hEq
    have h0 : dot3 P1.1 u23.1 = 0 := by rw [← hEq]; exact hQ1_u23
    rw [dot3_comm, dot3_mkNonIso_eq_zero_iff] at h0
    have hdet0 : det3 P1.1 P2.1 P3.1 = 0 := by
      have : det3 P1.1 P2.1 P3.1 = dot3 (cross3 P2.1 P3.1) P1.1 := by
        rcases P1.1 with ⟨a1, b1, c1⟩; rcases P2.1 with ⟨a2, b2, c2⟩; rcases P3.1 with ⟨a3, b3, c3⟩
        simp only [det3, dot3, cross3]; ring
      rw [this]; exact h0
    exact hdet hdet0
  have hQ1_neP2 : Q1 ≠ P2 := by
    intro hEq
    have hP2u5 : dot3 P2.1 u5.1 = 0 := by rw [← hEq]; exact hQ1_u5
    have hcr : cross3 P1.1 P2.1 ≠ (0, 0, 0) := fun h0 => hdet (by rw [det3_eq_dot3_cross3, h0]; simp [dot3])
    have hpar : cross3 (cross3 P1.1 P2.1) u5.1 = (0, 0, 0) := by
      rw [cross3_anticomm, cross3_cross3, dot3_comm u5.1 P2.1, hP2u5, dot3_comm u5.1 P1.1, hP1_u5]
      simp [vsmul, vsub]
    apply hu5_ne12
    obtain ⟨c, hc, hsm⟩ := mkNonIso_spec (cross3 P1.1 P2.1) (Q3_ne_zero_of_int h12_int)
    exact nonIso_eq_iff_cross3_zero.mpr (by rw [hsm, cross3_vsmul_right, cross3_anticomm, hpar]; simp [vsmul])
  have hQ1_neP3 : Q1 ≠ P3 := by
    intro hEq
    have hP3u5 : dot3 P3.1 u5.1 = 0 := by rw [← hEq]; exact hQ1_u5
    have hpar : cross3 (cross3 P1.1 P3.1) u5.1 = (0, 0, 0) := by
      rw [cross3_anticomm, cross3_cross3, dot3_comm u5.1 P3.1, hP3u5, dot3_comm u5.1 P1.1, hP1_u5]
      simp [vsmul, vsub]
    apply hu5_ne13
    obtain ⟨c, hc, hsm⟩ := mkNonIso_spec (cross3 P1.1 P3.1) (Q3_ne_zero_of_int h13_int)
    exact nonIso_eq_iff_cross3_zero.mpr (by rw [hsm, cross3_vsmul_right, cross3_anticomm, hpar]; simp [vsmul])
  -- Step 3: Pick interior `u4_pt ∈ polarLine Q1 \ {u23, u5}` (`≥ (q-1)/2 ≥ 3 > 2`)!
  let intQ1 := (polarLine Q1).filter (fun w => IsInterior w)
  have hintQ1_card : 3 ≤ intQ1.card := by
    dsimp only [intQ1]
    by_cases hE : IsExterior Q1
    · have hcnt := ((polarLine_counts h2 Q1).2 hE).2.2; omega
    · have hcnt := ((polarLine_counts h2 Q1).1 hE).2.2; omega
  have hexU4 : (intQ1 \ ({u23, u5} : Finset (NonIsoPt K))).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have h1 := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    have h2' : ({u23, u5} : Finset (NonIsoPt K)).card ≤ 2 := Finset.card_le_two
    omega
  rcases hexU4 with ⟨u4_pt, hu4_mem⟩
  rcases Finset.mem_sdiff.mp hu4_mem with ⟨hu4_in, hu4_not⟩
  rcases Finset.mem_filter.mp hu4_in with ⟨hu4_Q1, hu4_int⟩
  have hu4_ne23 : u4_pt ≠ u23 := fun h => hu4_not (by simp [h])
  have hu4_ne5 : u4_pt ≠ u5 := fun h => hu4_not (by simp [h])
  have hQ1_u4 : dot3 Q1.1 u4_pt.1 = 0 := (mem_polarLine_iff Q1 u4_pt).mp hu4_Q1
  -- Check `dot3 u4_pt.1 P_i.1 ≠ 0` for `i = 1, 2, 3`!
  have hu4_P1 : dot3 u4_pt.1 P1.1 ≠ 0 := by
    intro h0
    have hcr : cross3 P1.1 Q1.1 ≠ (0, 0, 0) := fun h => hQ1_neP1 (nonIso_eq_iff_cross3_zero.mpr h).symm
    have hp1 : cross3 (cross3 P1.1 Q1.1) u4_pt.1 = (0, 0, 0) := by
      rw [cross3_anticomm, cross3_cross3, dot3_comm u4_pt.1 Q1.1, hQ1_u4, h0]; simp [vsmul, vsub]
    have hp2 : cross3 (cross3 P1.1 Q1.1) u5.1 = (0, 0, 0) := by
      rw [cross3_anticomm, cross3_cross3, dot3_comm u5.1 Q1.1, hQ1_u5, dot3_comm u5.1 P1.1, hP1_u5]
      simp [vsmul, vsub]
    rcases (cross3_eq_zero_iff_smul hcr).mp hp1 with ⟨c1, hc1⟩
    rcases (cross3_eq_zero_iff_smul hcr).mp hp2 with ⟨c2, hc2⟩
    have hc1_ne : c1 ≠ 0 := fun hc => isPG2Rep_ne_zero u4_pt.2.1 (by rw [hc1, hc]; simp [vsmul])
    have hsm : u5.1 = vsmul (c2 * c1⁻¹) u4_pt.1 := by
      rw [hc1, hc2]; rcases cross3 P1.1 Q1.1 with ⟨a, b, c⟩
      simp only [vsmul, Prod.mk.injEq]
      exact ⟨by field_simp [hc1_ne], by field_simp [hc1_ne], by field_simp [hc1_ne]⟩
    exact hu4_ne5 (Subtype.ext (isPG2Rep_eq_of_smul u4_pt.2.1 u5.2.1 hsm).1)
  have hu4_P2 : dot3 u4_pt.1 P2.1 ≠ 0 := by
    intro h0
    have hcr : cross3 P2.1 Q1.1 ≠ (0, 0, 0) := fun h => hQ1_neP2 (nonIso_eq_iff_cross3_zero.mpr h).symm
    have hP2_u23 : dot3 P2.1 u23.1 = 0 := by
      rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_left _ _
    have hp1 : cross3 (cross3 P2.1 Q1.1) u4_pt.1 = (0, 0, 0) := by
      rw [cross3_anticomm, cross3_cross3, dot3_comm u4_pt.1 Q1.1, hQ1_u4, h0]; simp [vsmul, vsub]
    have hp2 : cross3 (cross3 P2.1 Q1.1) u23.1 = (0, 0, 0) := by
      rw [cross3_anticomm, cross3_cross3, dot3_comm u23.1 Q1.1, hQ1_u23, dot3_comm u23.1 P2.1, hP2_u23]
      simp [vsmul, vsub]
    rcases (cross3_eq_zero_iff_smul hcr).mp hp1 with ⟨c1, hc1⟩
    rcases (cross3_eq_zero_iff_smul hcr).mp hp2 with ⟨c2, hc2⟩
    have hc1_ne : c1 ≠ 0 := fun hc => isPG2Rep_ne_zero u4_pt.2.1 (by rw [hc1, hc]; simp [vsmul])
    have hsm : u23.1 = vsmul (c2 * c1⁻¹) u4_pt.1 := by
      rw [hc1, hc2]; rcases cross3 P2.1 Q1.1 with ⟨a, b, c⟩
      simp only [vsmul, Prod.mk.injEq]
      exact ⟨by field_simp [hc1_ne], by field_simp [hc1_ne], by field_simp [hc1_ne]⟩
    exact hu4_ne23 (Subtype.ext (isPG2Rep_eq_of_smul u4_pt.2.1 u23.2.1 hsm).1)
  have hu4_P3 : dot3 u4_pt.1 P3.1 ≠ 0 := by
    intro h0
    have hcr : cross3 P3.1 Q1.1 ≠ (0, 0, 0) := fun h => hQ1_neP3 (nonIso_eq_iff_cross3_zero.mpr h).symm
    have hP3_u23 : dot3 P3.1 u23.1 = 0 := by
      rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_right _ _
    have hp1 : cross3 (cross3 P3.1 Q1.1) u4_pt.1 = (0, 0, 0) := by
      rw [cross3_anticomm, cross3_cross3, dot3_comm u4_pt.1 Q1.1, hQ1_u4, h0]; simp [vsmul, vsub]
    have hp2 : cross3 (cross3 P3.1 Q1.1) u23.1 = (0, 0, 0) := by
      rw [cross3_anticomm, cross3_cross3, dot3_comm u23.1 Q1.1, hQ1_u23, dot3_comm u23.1 P3.1, hP3_u23]
      simp [vsmul, vsub]
    rcases (cross3_eq_zero_iff_smul hcr).mp hp1 with ⟨c1, hc1⟩
    rcases (cross3_eq_zero_iff_smul hcr).mp hp2 with ⟨c2, hc2⟩
    have hc1_ne : c1 ≠ 0 := fun hc => isPG2Rep_ne_zero u4_pt.2.1 (by rw [hc1, hc]; simp [vsmul])
    have hsm : u23.1 = vsmul (c2 * c1⁻¹) u4_pt.1 := by
      rw [hc1, hc2]; rcases cross3 P3.1 Q1.1 with ⟨a, b, c⟩
      simp only [vsmul, Prod.mk.injEq]
      exact ⟨by field_simp [hc1_ne], by field_simp [hc1_ne], by field_simp [hc1_ne]⟩
    exact hu4_ne23 (Subtype.ext (isPG2Rep_eq_of_smul u4_pt.2.1 u23.2.1 hsm).1)
  -- Step 4: Rescale `v1, v2, v3` so `u4·v1 = 1, u4·v2 = 1, u4·v3 = -1`!
  set s1 := (dot3 u4_pt.1 P1.1)⁻¹
  set s2 := (dot3 u4_pt.1 P2.1)⁻¹
  set s3 := -(dot3 u4_pt.1 P3.1)⁻¹
  have hs1 : s1 ≠ 0 := inv_ne_zero hu4_P1
  have hs2 : s2 ≠ 0 := inv_ne_zero hu4_P2
  have hs3 : s3 ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hu4_P3)
  let v1 := vsmul s1 P1.1
  let v2 := vsmul s2 P2.1
  let v3 := vsmul s3 P3.1
  have hv1_u4 : dot3 u4_pt.1 v1 = 1 := by dsimp only [v1, s1]; rw [dot3_vsmul_right, inv_mul_cancel₀ hu4_P1]
  have hv2_u4 : dot3 u4_pt.1 v2 = 1 := by dsimp only [v2, s2]; rw [dot3_vsmul_right, inv_mul_cancel₀ hu4_P2]
  have hv3_u4 : dot3 u4_pt.1 v3 = -1 := by
    dsimp only [v3, s3]; rw [dot3_vsmul_right, neg_mul, inv_mul_cancel₀ hu4_P3]
  have hdet_v : det3 v1 v2 v3 ≠ 0 := by
    dsimp only [v1, v2, v3]
    have : det3 (vsmul s1 P1.1) (vsmul s2 P2.1) (vsmul s3 P3.1) = s1 * s2 * s3 * det3 P1.1 P2.1 P3.1 := by
      simp only [det3, cross3_vsmul_left, cross3_vsmul_right, dot3_vsmul_left, dot3_vsmul_right]; ring
    rw [this]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs1 hs2) hs3) hdet
  -- Step 5: Show `cross3 v1 (v2 + v3)` is proportional to `u5.1`, hence `L_5` is passant!
  have hL5_int : ¬ IsSquare (-Q3 (cross3 v1 (vadd v2 v3))) := by
    -- Express `v2 + v3` as a nonzero scalar multiple of `Q1.1` (both are orthogonal to `u4_pt` and `u23`)!
    have hv23_ne : vadd v2 v3 ≠ (0, 0, 0) := by
      have : vadd v2 v3 = vadd (vadd (vsmul 0 v1) (vsmul 1 v2)) (vsmul 1 v3) := by simp [vadd, vsmul]
      rw [this]; exact lincomb3_ne_zero_of_det3 hdet_v (Or.inr (Or.inl one_ne_zero))
    have hv23_u4 : dot3 u4_pt.1 (vadd v2 v3) = 0 := by rw [dot3_vadd_right, hv2_u4, hv3_u4]; ring
    have hv23_u23 : dot3 u23.1 (vadd v2 v3) = 0 := by
      rw [dot3_mkNonIso_eq_zero_iff, dot3_vadd_right]
      dsimp only [v2, v3]; rw [dot3_vsmul_right, dot3_vsmul_right, dot3_comm _ P2.1, dot3_cross3_left,
        dot3_comm _ P3.1, dot3_cross3_right]; ring
    have hcr423 : cross3 u4_pt.1 u23.1 ≠ (0, 0, 0) := fun h0 => hu4_ne23 (nonIso_eq_iff_cross3_zero.mpr h0)
    have hpar1 : cross3 (cross3 u4_pt.1 u23.1) (vadd v2 v3) = (0, 0, 0) := by
      rw [cross3_anticomm, cross3_cross3, dot3_comm _ u23.1, hv23_u23, dot3_comm _ u4_pt.1, hv23_u4]
      simp [vsmul, vsub]
    have hpar2 : cross3 (cross3 u4_pt.1 u23.1) Q1.1 = (0, 0, 0) := by
      rw [cross3_anticomm, cross3_cross3, hQ1_u23, hQ1_u4]; simp [vsmul, vsub]
    rcases (cross3_eq_zero_iff_smul hcr423).mp hpar1 with ⟨c1, hc1⟩
    rcases (cross3_eq_zero_iff_smul hcr423).mp hpar2 with ⟨c2, hc2⟩
    have hc1_ne : c1 ≠ 0 := fun hc => hv23_ne (by rw [hc1, hc]; simp [vsmul])
    have hc2_ne : c2 ≠ 0 := fun hc => isPG2Rep_ne_zero Q1.2.1 (by rw [hc2, hc]; simp [vsmul])
    have hv23_sm : vadd v2 v3 = vsmul (c1 * c2⁻¹) Q1.1 := by
      rw [hc1, hc2]; rcases cross3 u4_pt.1 u23.1 with ⟨a, b, c⟩
      simp only [vsmul, Prod.mk.injEq]
      exact ⟨by field_simp [hc2_ne], by field_simp [hc2_ne], by field_simp [hc2_ne]⟩
    -- Now `cross3 v1 (v2 + v3) = (s1 * c1 * c2⁻¹) • (P1 × Q1)`, which is proportional to `u5.1`!
    have hcrPQ_ne : cross3 P1.1 Q1.1 ≠ (0, 0, 0) := fun h0 => hQ1_neP1 (nonIso_eq_iff_cross3_zero.mpr h0).symm
    have hparU5 : cross3 u5.1 (cross3 P1.1 Q1.1) = (0, 0, 0) := by
      rw [cross3_cross3, dot3_comm u5.1 Q1.1, hQ1_u5, dot3_comm u5.1 P1.1, hP1_u5]; simp [vsmul, vsub]
    rcases (cross3_eq_zero_iff_smul (isPG2Rep_ne_zero u5.2.1)).mp hparU5 with ⟨c3, hc3⟩
    have hc3_ne : c3 ≠ 0 := fun hc => hcrPQ_ne (by rw [hc3, hc]; simp [vsmul])
    have hfinal : cross3 v1 (vadd v2 v3) = vsmul (s1 * (c1 * c2⁻¹) * c3) u5.1 := by
      rw [hv23_sm]; dsimp only [v1]
      rw [cross3_vsmul_left, cross3_vsmul_right, hc3]
      rcases u5.1 with ⟨a, b, c⟩; simp only [vsmul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
    rw [hfinal]
    exact not_isSquare_neg_Q3_vsmul (mul_ne_zero (mul_ne_zero hs1 (mul_ne_zero hc1_ne (inv_ne_zero hc2_ne))) hc3_ne) hu5_int
  have hR_nz : Q3 (vadd (vadd v1 v2) v3) ≠ 0 := by
    have : vadd (vadd v1 v2) v3 = vadd (vsmul 1 v1) (vsmul 1 (vadd v2 v3)) := by
      rcases v1 with ⟨a1, b1, c1⟩; rcases v2 with ⟨a2, b2, c2⟩; rcases v3 with ⟨a3, b3, c3⟩
      simp only [vadd, vsmul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
    rw [this]; exact Q3_lincomb_ne_zero_of_passant hL5_int 1 1 (Or.inl one_ne_zero)
  refine ⟨⟨v1, v2, v3, u4_pt.1, hdet_v,
    not_isSquare_neg_Q3_vsmul hs1 hP1_int,
    not_isSquare_neg_Q3_vsmul hs2 hP2_int,
    not_isSquare_neg_Q3_vsmul hs3 hP3_int,
    hu4_int, ?_, ?_, ?_, hv1_u4, hv2_u4, hv3_u4, hR_nz⟩, hL5_int⟩
  · dsimp only [v1, v2]; rw [cross3_vsmul_left, cross3_vsmul_right]
    exact not_isSquare_neg_Q3_vsmul hs1 (not_isSquare_neg_Q3_vsmul hs2 h12_int)
  · dsimp only [v2, v3]; rw [cross3_vsmul_left, cross3_vsmul_right]
    exact not_isSquare_neg_Q3_vsmul hs2 (not_isSquare_neg_Q3_vsmul hs3 h23_int)
  · dsimp only [v1, v3]; rw [cross3_vsmul_left, cross3_vsmul_right]
    exact not_isSquare_neg_Q3_vsmul hs1 (not_isSquare_neg_Q3_vsmul hs3 h13_int)

/-- **Explicit Double-Passant (`L_5` AND `L_6` Passant) Super-Frame in `𝔽_9`** (`[CharP K 3]`,
`Fintype.card K = 9`), constructed purely algebraically from `i² = -1` (ZERO `native_decide`)! -/
lemma exists_superFrame_L5_L6_passant_card9
    {K : Type*} [Field K] [CharP K 3] [Fintype K] [DecidableEq K]
    (hK9 : Fintype.card K = 9) :
    ∃ F : SuperFrame K,
      ¬ IsSquare (-Q3 (cross3 F.v1 (vadd F.v2 F.v3))) ∧
      ¬ IsSquare (-Q3 (cross3 F.v2 (vadd F.v1 F.v3))) := by
  have h3 : (3 : K) = 0 := char3_three_eq_zero
  obtain ⟨i, hi2, _, _, hnsq_iff⟩ := char3_card9_structure hK9
  have hi_ne0 : i ≠ 0 := fun h0 => zero_ne_one (by linear_combination -hi2 + i * h0)
  have h1mi_nsq : ¬ IsSquare ((1 : K) - i) := (hnsq_iff (1 - i)).mpr (Or.inr (Or.inl rfl))
  have hm1pi_nsq : ¬ IsSquare ((-1 : K) + i) := (hnsq_iff (-1 + i)).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hm1mi_nsq : ¬ IsSquare ((-1 : K) - i) := (hnsq_iff (-1 - i)).mpr (Or.inr (Or.inr (Or.inr rfl)))
  let v1 : Vec3 K := (0, -1 + i, -i)
  let v2 : Vec3 K := (-1 + i, 0, -i)
  let v3 : Vec3 K := (1 + i, 1 + i, -1)
  let u4 : Vec3 K := (i, i, -1 - i)
  have hL5 : ¬ IsSquare (-Q3 (cross3 v1 (vadd v2 v3))) := by
    rw [show -Q3 (cross3 v1 (vadd v2 v3)) = -1 - i by simp only [v1, v2, v3, Q3, dot3, cross3, vadd]; grind]
    exact hm1mi_nsq
  have hL6 : ¬ IsSquare (-Q3 (cross3 v2 (vadd v1 v3))) := by
    rw [show -Q3 (cross3 v2 (vadd v1 v3)) = -1 - i by simp only [v1, v2, v3, Q3, dot3, cross3, vadd]; grind]
    exact hm1mi_nsq
  refine ⟨⟨v1, v2, v3, u4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hL5, hL6⟩
  · rw [show det3 v1 v2 v3 = -i by simp only [v1, v2, v3, det3, dot3, cross3]; grind]
    exact neg_ne_zero.mpr hi_ne0
  · rw [show -Q3 v1 = 1 - i by simp only [v1, Q3, dot3]; grind]; exact h1mi_nsq
  · rw [show -Q3 v2 = 1 - i by simp only [v2, Q3, dot3]; grind]; exact h1mi_nsq
  · rw [show -Q3 v3 = -1 - i by simp only [v3, Q3, dot3]; grind]; exact hm1mi_nsq
  · rw [show -Q3 u4 = -1 + i by simp only [u4, Q3, dot3]; grind]; exact hm1pi_nsq
  · rw [show -Q3 (cross3 v1 v2) = 1 - i by simp only [v1, v2, Q3, dot3, cross3]; grind]; exact h1mi_nsq
  · rw [show -Q3 (cross3 v2 v3) = -1 - i by simp only [v2, v3, Q3, dot3, cross3]; grind]; exact hm1mi_nsq
  · rw [show -Q3 (cross3 v1 v3) = -1 - i by simp only [v1, v3, Q3, dot3, cross3]; grind]; exact hm1mi_nsq
  · simp only [u4, v1, dot3]; grind
  · simp only [u4, v2, dot3]; grind
  · simp only [u4, v3, dot3]; grind
  · have hqR : ¬ IsSquare (-Q3 (vadd (vadd v1 v2) v3)) := by
      rw [show -Q3 (vadd (vadd v1 v2) v3) = -1 - i by simp only [v1, v2, v3, Q3, dot3, vadd]; grind]
      exact hm1mi_nsq
    exact Q3_ne_zero_of_int hqR

end SuperFrameSection

/-!
==============================================================================
SECTION 4: Nonlinear Non-Fano (`F₇⁻`) Abelian Group Extraction
==============================================================================
-/

section NonFanoAbelianGroup

/-- **Headline Theorem 6 (`f7minus_forces_addCommGroup`):**
Nonlinear Non-Fano (`F₇⁻`) abelian group extraction.
Given ANY set `S` with basepoint `(a0, b0, c0, d0)` and three ternary functions
`f1, f2, f3 : S → S → S → S` that are bijective in every argument and obey the three
projective line-recovery laws `(L5)`, `(L6)`, `(L4)` of the 7-point Non-Fano configuration `F₇⁻`,
there exists an `AddCommGroup S` (with `0 = f3 b0 c0 d0`) and six coordinate-gauge equivalences
`eA, eB, eC, eD, e1, e2 : S ≃ S` simultaneously linearizing all three ternary laws:
- `e1 (f1 a c d) = -eA a + eD d + eC c`
- `e2 (f2 a b d) = eB b + eD d + eA a`
- `f3 b c d = eB b + eD d + eC c`
with `eA a0 = 0`, `eB b0 = 0`, `eC c0 = 0`, `eD d0 = 0`. -/
theorem f7minus_forces_addCommGroup
    {S : Type*} (a0 b0 c0 d0 : S)
    (f1 f2 f3 : S → S → S → S)
    (hf1_c : ∀ a d, Function.Bijective (fun c => f1 a c d))
    (hf2_a : ∀ b d, Function.Bijective (fun a => f2 a b d))
    (hf2_b : ∀ a d, Function.Bijective (fun b => f2 a b d))
    (hf3_b : ∀ c d, Function.Bijective (fun b => f3 b c d))
    (hf3_c : ∀ b d, Function.Bijective (fun c => f3 b c d))
    (hf3_d : ∀ b c, Function.Bijective (fun d => f3 b c d))
    (hL5 : ∀ a b b' c d d', f2 a b d = f2 a b' d' ↔ f3 b c d = f3 b' c d')
    (hL6 : ∀ a b c c' d d', f1 a c d = f1 a c' d' ↔ f3 b c d = f3 b c' d')
    (hL4 : ∀ a a' b b' c c' d, f1 a c d = f1 a' c' d → f2 a b d = f2 a' b' d →
      f3 b c d = f3 b' c' d) :
    ∃ (inst : AddCommGroup S) (eA eB eC eD e1 e2 : S ≃ S),
      letI := inst
      (0 : S) = f3 b0 c0 d0 ∧
      eA a0 = 0 ∧ eB b0 = 0 ∧ eC c0 = 0 ∧ eD d0 = 0 ∧
      (∀ a c d, e1 (f1 a c d) = -eA a + eD d + eC c) ∧
      (∀ a b d, e2 (f2 a b d) = eB b + eD d + eA a) ∧
      (∀ b c d, f3 b c d = eB b + eD d + eC c) := by
  let eB : S ≃ S := Equiv.ofBijective (fun b => f3 b c0 d0) (hf3_b c0 d0)
  let eC : S ≃ S := Equiv.ofBijective (fun c => f3 b0 c d0) (hf3_c b0 d0)
  let eD : S ≃ S := Equiv.ofBijective (fun d => f3 b0 c0 d) (hf3_d b0 c0)
  let zeroS : S := f3 b0 c0 d0
  let addS : S → S → S := fun x y => f3 (eB.symm x) (eC.symm y) d0
  have heB0 : eB b0 = zeroS := rfl
  have heC0 : eC c0 = zeroS := rfl
  have heD0 : eD d0 = zeroS := rfl
  have heB_symm0 : eB.symm zeroS = b0 := eB.symm_apply_apply b0
  have heC_symm0 : eC.symm zeroS = c0 := eC.symm_apply_apply c0
  have heD_symm0 : eD.symm zeroS = d0 := eD.symm_apply_apply d0
  have hadd_zero : ∀ x : S, addS x zeroS = x := fun x => by
    dsimp only [addS]; rw [heC_symm0]; exact eB.apply_symm_apply x
  have hzero_add : ∀ y : S, addS zeroS y = y := fun y => by
    dsimp only [addS]; rw [heB_symm0]; exact eC.apply_symm_apply y
  -- Step 1: `(L5)` + `(L6)` give `f3 b c d = addS (f3 b c0 d) (eC c)` AND `addS (eB b) (f3 b0 c d)`!
  have hf3_L5 : ∀ b c d : S, f3 b c d = addS (f3 b c0 d) (eC c) := by
    intro b c d
    obtain ⟨b', hb'⟩ := (hf2_b a0 d0).2 (f2 a0 b d)
    have hEq : ∀ c', f3 b c' d = f3 b' c' d0 := fun c' => (hL5 a0 b b' c' d d0).mp hb'.symm
    have hb'_eq : b' = eB.symm (f3 b c0 d) := by
      apply eB.injective; rw [eB.apply_symm_apply]; exact (hEq c0).symm
    rw [hEq c, hb'_eq]; dsimp only [addS]; rw [eC.symm_apply_apply]
  have hf3_L6 : ∀ b c d : S, f3 b c d = addS (eB b) (f3 b0 c d) := by
    intro b c d
    obtain ⟨c', hc'⟩ := (hf1_c a0 d0).2 (f1 a0 c d)
    have hEq : ∀ b', f3 b' c d = f3 b' c' d0 := fun b' => (hL6 a0 b' c c' d d0).mp hc'.symm
    have hc'_eq : c' = eC.symm (f3 b0 c d) := by
      apply eC.injective; rw [eC.apply_symm_apply]; exact (hEq b0).symm
    rw [hEq b, hc'_eq]; dsimp only [addS]; rw [eB.symm_apply_apply]
  have hf3_b0 : ∀ b d : S, f3 b c0 d = addS (eB b) (eD d) := fun b d => hf3_L6 b c0 d
  have hf3_c0 : ∀ c d : S, f3 b0 c d = addS (eD d) (eC c) := fun c d => hf3_L5 b0 c d
  have hf3_left : ∀ b c d : S, f3 b c d = addS (addS (eB b) (eD d)) (eC c) := fun b c d => by
    rw [hf3_L5 b c d, hf3_b0]
  have hf3_right : ∀ b c d : S, f3 b c d = addS (eB b) (addS (eD d) (eC c)) := fun b c d => by
    rw [hf3_L6 b c d, hf3_c0]
  -- Step 2: Associativity of `addS`!
  have hadd_assoc : ∀ x w y : S, addS (addS x w) y = addS x (addS w y) := fun x w y => by
    have h1 := hf3_left (eB.symm x) (eC.symm y) (eD.symm w)
    have h2 := hf3_right (eB.symm x) (eC.symm y) (eD.symm w)
    rw [eB.apply_symm_apply, eC.apply_symm_apply, eD.apply_symm_apply] at h1 h2
    exact h1.symm.trans h2
  -- Step 3: Left and right inverses (every `addS x _` and `addS _ y` is bijective)!
  have hadd_right_bij : ∀ x : S, Function.Bijective (fun y => addS x y) := fun x =>
    (hf3_c (eB.symm x) d0).comp eC.symm.bijective
  have hadd_left_bij : ∀ y : S, Function.Bijective (fun x => addS x y) := fun y =>
    (hf3_b (eC.symm y) d0).comp eB.symm.bijective
  let negS : S → S := fun x => (Equiv.ofBijective _ (hadd_left_bij x)).symm zeroS
  have hneg_add : ∀ x : S, addS (negS x) x = zeroS := fun x =>
    (Equiv.ofBijective _ (hadd_left_bij x)).apply_symm_apply zeroS
  have hadd_neg : ∀ x : S, addS x (negS x) = zeroS := fun x => by
    -- In an associative loop, left inverse = right inverse!
    have h1 : addS (negS (negS x)) (addS (negS x) x) = addS (negS (negS x)) zeroS := by rw [hneg_add]
    rw [← hadd_assoc, hneg_add, hzero_add, hadd_zero] at h1
    conv_lhs => arg 1; rw [h1]
    exact hneg_add (negS x)
  -- Step 4: Normalize `e1, e2, eA` via `f1, f2` at `d = d0`!
  let e1 : S ≃ S := (Equiv.ofBijective (fun y => f1 a0 (eC.symm y) d0) ((hf1_c a0 d0).comp eC.symm.bijective)).symm
  let e2 : S ≃ S := (Equiv.ofBijective (fun x => f2 a0 (eB.symm x) d0) ((hf2_b a0 d0).comp eB.symm.bijective)).symm
  have he1_spec : ∀ y : S, f1 a0 (eC.symm y) d0 = e1.symm y := fun y => rfl
  have he2_spec : ∀ x : S, f2 a0 (eB.symm x) d0 = e2.symm x := fun x => rfl
  let eA : S ≃ S := (Equiv.ofBijective (fun a => f2 a b0 d0) (hf2_a b0 d0)).trans e2
  have heA0 : eA a0 = zeroS := by
    dsimp only [eA, Equiv.trans_apply, Equiv.ofBijective_apply]
    have : f2 a0 b0 d0 = e2.symm zeroS := by rw [← he2_spec, heB_symm0]
    rw [this, e2.apply_symm_apply]
  have hf2_a_b0 : ∀ a : S, f2 a b0 d0 = e2.symm (eA a) := fun a => by
    dsimp only [eA, Equiv.trans_apply, Equiv.ofBijective_apply]; exact (e2.symm_apply_apply _).symm
  -- Step 5: Compute `e1 (f1 a c0 d0) = negS (eA a)` via `(L4)`!
  have hf1_a_c0 : ∀ a : S, e1 (f1 a c0 d0) = negS (eA a) := by
    intro a
    set u := eA a
    set v := e1 (f1 a c0 d0)
    have h1 : f1 a c0 d0 = f1 a0 (eC.symm v) d0 := by rw [he1_spec]; exact (e1.symm_apply_apply _).symm
    have h2 : f2 a b0 d0 = f2 a0 (eB.symm u) d0 := by rw [he2_spec, hf2_a_b0]
    have h3 := hL4 a a0 b0 (eB.symm u) c0 (eC.symm v) d0 h1 h2
    have h3' : zeroS = addS u v := h3
    calc v = addS zeroS v := (hzero_add v).symm
      _ = addS (addS (negS u) u) v := by rw [hneg_add]
      _ = addS (negS u) (addS u v) := hadd_assoc _ _ _
      _ = addS (negS u) zeroS := by rw [← h3']
      _ = negS u := hadd_zero _
  -- Step 6: Compute `e2 (f2 a b d0) = addS (eB b) (eA a)` and `e1 (f1 a c d0) = addS (negS (eA a)) (eC c)`!
  have hf2_d0 : ∀ a b : S, e2 (f2 a b d0) = addS (eB b) (eA a) := by
    intro a b
    set u := eA a
    set x := eB b
    set x' := e2 (f2 a b d0)
    have h1 : f1 a c0 d0 = f1 a0 (eC.symm (negS u)) d0 := by
      rw [he1_spec, ← hf1_a_c0 a, e1.symm_apply_apply]
    have h2 : f2 a b d0 = f2 a0 (eB.symm x') d0 := by rw [he2_spec]; exact (e2.symm_apply_apply _).symm
    have h3 := hL4 a a0 b (eB.symm x') c0 (eC.symm (negS u)) d0 h1 h2
    have h3' : x = addS x' (negS u) := by
      have : f3 b c0 d0 = x := rfl
      rw [← this]; exact h3
    calc x' = addS x' zeroS := (hadd_zero x').symm
      _ = addS x' (addS (negS u) u) := by rw [hneg_add]
      _ = addS (addS x' (negS u)) u := (hadd_assoc _ _ _).symm
      _ = addS x u := by rw [← h3']
  have hf1_d0 : ∀ a c : S, e1 (f1 a c d0) = addS (negS (eA a)) (eC c) := by
    intro a c
    set u := eA a
    set y := eC c
    set y' := e1 (f1 a c d0)
    have h1 : f1 a c d0 = f1 a0 (eC.symm y') d0 := by rw [he1_spec]; exact (e1.symm_apply_apply _).symm
    have h2 : f2 a b0 d0 = f2 a0 (eB.symm u) d0 := by rw [he2_spec, hf2_a_b0]
    have h3 := hL4 a a0 b0 (eB.symm u) c (eC.symm y') d0 h1 h2
    have h3' : y = addS u y' := by
      have : f3 b0 c d0 = y := rfl
      rw [← this]; exact h3
    calc y' = addS zeroS y' := (hzero_add y').symm
      _ = addS (addS (negS u) u) y' := by rw [hneg_add]
      _ = addS (negS u) (addS u y') := hadd_assoc _ _ _
      _ = addS (negS u) y := by rw [← h3']
  -- Step 7: Lift `f2` and `f1` to ARBITRARY `d` via `(L5)` and `(L6)`!
  have hf2_gen : ∀ a b d : S, e2 (f2 a b d) = addS (addS (eB b) (eD d)) (eA a) := by
    intro a b d
    have hf3_eq : f3 b c0 d = f3 (eB.symm (addS (eB b) (eD d))) c0 d0 := by
      rw [hf3_b0 b d]; exact (eB.apply_symm_apply _).symm
    have hf2_eq : f2 a b d = f2 a (eB.symm (addS (eB b) (eD d))) d0 :=
      (hL5 a b (eB.symm (addS (eB b) (eD d))) c0 d d0).mpr hf3_eq
    rw [hf2_eq, hf2_d0, eB.apply_symm_apply]
  have hf1_gen : ∀ a c d : S, e1 (f1 a c d) = addS (negS (eA a)) (addS (eD d) (eC c)) := by
    intro a c d
    have hf3_eq : f3 b0 c d = f3 b0 (eC.symm (addS (eD d) (eC c))) d0 := by
      rw [hf3_c0 c d]; exact (eC.apply_symm_apply _).symm
    have hf1_eq : f1 a c d = f1 a (eC.symm (addS (eD d) (eC c))) d0 :=
      (hL6 a b0 c (eC.symm (addS (eD d) (eC c))) d d0).mpr hf3_eq
    rw [hf1_eq, hf1_d0, eC.apply_symm_apply]
  -- Step 8: COMMUTATIVITY from `(L4)` at arbitrary `d = eD.symm w`!
  have hadd_comm : ∀ u w : S, addS w u = addS u w := by
    intro u w
    set a := eA.symm u
    set d := eD.symm w
    set x' := addS (addS w u) (negS w)
    set y' := addS (addS (negS w) (negS u)) w
    have h1 : f1 a c0 d = f1 a0 (eC.symm y') d := by
      apply e1.injective
      rw [hf1_gen, hf1_gen, eA.apply_symm_apply, eD.apply_symm_apply, heC0, heA0, eC.apply_symm_apply]
      have hneg0 : negS zeroS = zeroS := by
        have := hneg_add zeroS; rw [hadd_zero] at this; exact this
      rw [hneg0, hzero_add, hadd_zero]
      dsimp only [y']
      calc addS (negS u) w = addS (addS zeroS (negS u)) w := by rw [hzero_add]
        _ = addS (addS (addS w (negS w)) (negS u)) w := by rw [hadd_neg]
        _ = addS (addS w (addS (negS w) (negS u))) w := by rw [hadd_assoc w (negS w) (negS u)]
        _ = addS w (addS (addS (negS w) (negS u)) w) := hadd_assoc w _ w
    have h2 : f2 a b0 d = f2 a0 (eB.symm x') d := by
      apply e2.injective
      rw [hf2_gen, hf2_gen, eA.apply_symm_apply, eD.apply_symm_apply, heB0, heA0, eB.apply_symm_apply]
      rw [hzero_add, hadd_zero]
      dsimp only [x']
      calc addS w u = addS (addS w u) zeroS := (hadd_zero _).symm
        _ = addS (addS w u) (addS (negS w) w) := by rw [hneg_add]
        _ = addS (addS (addS w u) (negS w)) w := (hadd_assoc _ _ _).symm
    have h3 := hL4 a a0 b0 (eB.symm x') c0 (eC.symm y') d h1 h2
    rw [hf3_left, hf3_left, heB0, heC0, eD.apply_symm_apply, eB.apply_symm_apply, eC.apply_symm_apply,
      hzero_add, hadd_zero] at h3
    -- `h3 : w = ((w + u + (-w)) + w) + ((-w) + (-u) + w) = w + u + (-w) + (-u) + w`!
    have h3_simp : addS (addS x' w) y' = addS w (addS (addS (addS u (negS w)) (negS u)) w) := by
      dsimp only [x', y']
      calc addS (addS (addS (addS w u) (negS w)) w) (addS (addS (negS w) (negS u)) w)
          = addS (addS (addS w u) (addS (negS w) w)) (addS (addS (negS w) (negS u)) w) := by
              rw [hadd_assoc (addS w u) (negS w) w]
        _ = addS (addS w u) (addS (addS (negS w) (negS u)) w) := by rw [hneg_add, hadd_zero]
        _ = addS w (addS u (addS (addS (negS w) (negS u)) w)) := hadd_assoc w u _
        _ = addS w (addS (addS u (addS (negS w) (negS u))) w) := by rw [← hadd_assoc u _ w]
        _ = addS w (addS (addS (addS u (negS w)) (negS u)) w) := by rw [← hadd_assoc u (negS w) (negS u)]
    rw [h3_simp] at h3
    -- Cancel `w` on the left (`zeroS = u + (-w) + (-u) + w`), then rearrange to `w + u = u + w`!
    have hcomm_neg : addS (addS (addS u (negS w)) (negS u)) w = zeroS := by
      have := congrArg (addS (negS w)) h3
      rw [hneg_add, ← hadd_assoc, hneg_add, hzero_add] at this
      exact this.symm
    have hstep1 : addS (addS u (negS w)) (negS u) = negS w := by
      have := congrArg (fun t => addS t (negS w)) hcomm_neg
      rw [hadd_assoc, hadd_neg, hadd_zero, hzero_add] at this; exact this
    have hstep2 : addS u (negS w) = addS (negS w) u := by
      have := congrArg (fun t => addS t u) hstep1
      rw [hadd_assoc, hneg_add, hadd_zero] at this; exact this
    -- Add `w` on the left and on the right of `u + (-w) = (-w) + u` to get `w + u = u + w`!
    have hstep3 := congrArg (fun t => addS w (addS t w)) hstep2
    have hlhs : addS w (addS (addS u (negS w)) w) = addS w u := by
      rw [hadd_assoc u (negS w) w, hneg_add, hadd_zero]
    have hrhs : addS w (addS (addS (negS w) u) w) = addS u w := by
      rw [← hadd_assoc w (addS (negS w) u) w, ← hadd_assoc w (negS w) u, hadd_neg, hzero_add]
    rw [hlhs, hrhs] at hstep3
    exact hstep3
  -- Assemble `AddCommGroup S`!
  let : Zero S := ⟨zeroS⟩
  let : Add S := ⟨addS⟩
  let : Neg S := ⟨negS⟩
  let inst : AddCommGroup S :=
    { add := addS
      add_assoc := hadd_assoc
      zero := zeroS
      zero_add := hzero_add
      add_zero := hadd_zero
      nsmul := nsmulRec
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      neg := negS
      zsmul := zsmulRec
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      neg_add_cancel := hneg_add
      add_comm := fun a b => hadd_comm b a }
  refine ⟨inst, eA, eB, eC, eD, e1, e2, rfl, heA0, heB0, heC0, heD0, ?_, ?_, ?_⟩
  · intro a c d
    change e1 (f1 a c d) = addS (addS (negS (eA a)) (eD d)) (eC c)
    rw [hf1_gen, hadd_assoc]
  · intro a b d
    exact hf2_gen a b d
  · intro b c d
    exact hf3_left b c d

end NonFanoAbelianGroup

/-!
==============================================================================
SECTION 5: Field-Action Extraction, Exact Characterization & Period-r Oscillation
==============================================================================
-/

section FieldActionExtraction

/-! ### Part 5A: Number-Theoretic & Group-Action Divisibility Helpers -/

/-- Any finite `AddCommGroup S` of prime exponent `p` (`∀ x : S, p • x = 0`) has cardinality `p ^ m`. -/
private lemma card_eq_prime_pow_of_nsmul_eq_zero
    {S : Type*} [Fintype S] [AddCommGroup S] {p : ℕ} (hp : Nat.Prime p)
    (hpx : ∀ x : S, p • x = 0) :
    ∃ m : ℕ, Fintype.card S = p ^ m := by
  have hprime_dvd : ∀ q : ℕ, Nat.Prime q → q ∣ Fintype.card S → q = p := by
    intro q hq hdvd
    have : Fact (Nat.Prime q) := ⟨hq⟩
    rcases exists_prime_addOrderOf_dvd_card q hdvd with ⟨x, hx⟩
    have hqdvd : q ∣ p := by rw [← hx]; exact addOrderOf_dvd_of_nsmul_eq_zero (hpx x)
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqdvd
  set m := (Fintype.card S).factorization p with hm_def
  have hpow_dvd : p ^ m ∣ Fintype.card S := Nat.ordProj_dvd (Fintype.card S) p
  rcases hpow_dvd with ⟨k, hk⟩
  have hpos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨0⟩
  have hk_eq : k = 1 := by
    by_contra hk1
    have hk0 : k ≠ 0 := fun h0 => hpos.ne' (by rw [hk, h0, mul_zero])
    have hq_prime : Nat.Prime k.minFac := Nat.minFac_prime hk1
    have hqk : k.minFac ∣ k := Nat.minFac_dvd k
    have hqS : k.minFac ∣ Fintype.card S := by rw [hk]; exact dvd_mul_of_dvd_right hqk _
    have hqp : k.minFac = p := hprime_dvd k.minFac hq_prime hqS
    rw [hqp] at hqk
    rcases hqk with ⟨t, ht⟩
    have hpm1 : p ^ (m + 1) ∣ Fintype.card S := ⟨t, by rw [hk, ht, pow_succ]; ring⟩
    have hle : m + 1 ≤ (Fintype.card S).factorization p :=
      (hp.pow_dvd_iff_le_factorization hpos.ne').mp hpm1
    omega
  exact ⟨m, by rw [hk, hk_eq, mul_one]⟩

/-- For any base `p ≥ 2` and `r ≥ 1`, `(p ^ r - 1) ∣ (p ^ m - 1)` implies `r ∣ m`. -/
private lemma dvd_of_pow_sub_one_dvd {p r m : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r)
    (hd : (p ^ r - 1) ∣ (p ^ m - 1)) : r ∣ m := by
  have hpr_gt1 : 1 < p ^ r := by
    calc 1 < p := by omega
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right (by omega) hr
  have hmul_dvd : ∀ q : ℕ, (p ^ r - 1) ∣ (p ^ (r * q) - 1) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have h1 : 1 ≤ p ^ (r * q) := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ p ^ r := by omega
      have hsplit : p ^ (r * (q + 1)) - 1 = (p ^ r - 1) * p ^ (r * q) + (p ^ (r * q) - 1) := by
        zify [show 1 ≤ p ^ (r * (q + 1)) from Nat.one_le_pow _ _ (by omega), h1, h2]
        rw [mul_add, mul_one, pow_add]; ring
      rw [hsplit]
      exact dvd_add (dvd_mul_right _ _) ih
  set q := m / r
  set s := m % r
  have hm_eq : m = r * q + s := (Nat.div_add_mod m r).symm
  have hs_lt : s < r := Nat.mod_lt m (by omega)
  have h1s : 1 ≤ p ^ s := Nat.one_le_pow _ _ (by omega)
  have h1rq : 1 ≤ p ^ (r * q) := Nat.one_le_pow _ _ (by omega)
  have hsplit : p ^ m - 1 = p ^ s * (p ^ (r * q) - 1) + (p ^ s - 1) := by
    zify [show 1 ≤ p ^ m from Nat.one_le_pow _ _ (by omega), h1s, h1rq]
    rw [hm_eq, pow_add]; ring
  have hd_s : (p ^ r - 1) ∣ (p ^ s - 1) := by
    rw [hsplit] at hd
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (hmul_dvd q) _)).mp hd
  have hps_lt : p ^ s < p ^ r := Nat.pow_lt_pow_right (by omega) hs_lt
  have hs_sub0 : p ^ s - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hd_s (by omega)
  have hs0 : s = 0 := by
    by_contra hs_ne
    have : p ^ 1 ≤ p ^ s := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one] at this; omega
  exact Nat.dvd_of_mod_eq_zero hs0

/-- If a finite group `G` acts freely on a finite type `T`, then `Fintype.card G ∣ Fintype.card T`. -/
private lemma card_group_dvd_of_free_action
    {G T : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype T] [DecidableEq T]
    (act : G →* Equiv.Perm T)
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : T, act g x ≠ x) :
    Fintype.card G ∣ Fintype.card T := by
  let orb : T → Finset T := fun x => Finset.univ.image (fun g : G => act g x)
  have hmem_self : ∀ x : T, x ∈ orb x := fun x =>
    Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩
  have hcard_orb : ∀ x : T, (orb x).card = Fintype.card G := fun x => by
    rw [Finset.card_image_of_injective _ (fun g1 g2 h => by
      by_contra hne
      have h1 : g2⁻¹ * g1 ≠ 1 := fun h0 => hne (by
        have := congrArg (g2 * ·) h0; simpa [mul_assoc] using this)
      apply hfree (g2⁻¹ * g1) h1 x
      rw [map_mul, Equiv.Perm.mul_apply, h, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        Equiv.Perm.one_apply])]
    exact Finset.card_univ
  have horb_eq : ∀ x y : T, y ∈ orb x → orb y = orb x := by
    intro x y hy
    rcases Finset.mem_image.mp hy with ⟨g0, _, rfl⟩
    ext z; simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g * g0, by rw [map_mul, Equiv.Perm.mul_apply]⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g * g0⁻¹, by rw [← Equiv.Perm.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
  let orbs : Finset (Finset T) := Finset.univ.image orb
  have hdisj : (orbs : Set (Finset T)).PairwiseDisjoint id := by
    intro O1 hO1 O2 hO2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hO1 with ⟨x1, _, rfl⟩
    rcases Finset.mem_image.mp hO2 with ⟨x2, _, rfl⟩
    exact hne ((horb_eq x1 z hz1).symm.trans (horb_eq x2 z hz2))
  have hunion : orbs.biUnion id = Finset.univ := by
    ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨orb x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, hmem_self x⟩
  have htot : Fintype.card T = orbs.card * Fintype.card G := by
    calc Fintype.card T = (Finset.univ : Finset T).card := rfl
      _ = (orbs.biUnion id).card := by rw [hunion]
      _ = ∑ O ∈ orbs, O.card := Finset.card_biUnion hdisj
      _ = ∑ _O ∈ orbs, Fintype.card G := Finset.sum_congr rfl (fun O hO => by
            rcases Finset.mem_image.mp hO with ⟨x, _, rfl⟩; exact hcard_orb x)
      _ = orbs.card * Fintype.card G := by rw [Finset.sum_const, smul_eq_mul]
  exact ⟨orbs.card, by rw [htot, mul_comm]⟩

/-! ### Part 5B: Uniform Super-Frame Code Extraction (`polarSpec_superFrame_extract`) -/

/-- Unique codeword in `C` matching `g` outside a non-collinear polar triple `(p1, p2, p3)`. -/
private noncomputable def SymPG2PolarSpec.uniqueCW
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {S : Type*} [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C)
    (p1 p2 p3 : NonIsoPt K) (hdet : det3 p1.1 p2.1 p3.1 ≠ 0) (hq12 : Q3 (cross3 p1.1 p2.1) ≠ 0)
    (g : NonIsoPt K → S) : {c // c ∈ C} :=
  (Equiv.ofBijective _ (hspec.noncollinear_polar_bijective p1 p2 p3 hdet hq12)).symm (fun q => g q.1)

private lemma SymPG2PolarSpec.uniqueCW_eq_of_notMem
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {S : Type*} [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C)
    (p1 p2 p3 : NonIsoPt K) (hdet : det3 p1.1 p2.1 p3.1 ≠ 0) (hq12 : Q3 (cross3 p1.1 p2.1) ≠ 0)
    (g : NonIsoPt K → S) {q : NonIsoPt K} (hq : q ∉ ({p1, p2, p3} : Finset (NonIsoPt K))) :
    (hspec.uniqueCW p1 p2 p3 hdet hq12 g).1 q = g q := by
  have h := (Equiv.ofBijective _ (hspec.noncollinear_polar_bijective p1 p2 p3 hdet hq12)).apply_symm_apply
    (fun r : {r : NonIsoPt K // r ∉ ({p1, p2, p3} : Finset (NonIsoPt K))} => g r.1)
  exact congrFun h ⟨q, hq⟩

private lemma SymPG2PolarSpec.uniqueCW_unique
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {S : Type*} [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C)
    (p1 p2 p3 : NonIsoPt K) (hdet : det3 p1.1 p2.1 p3.1 ≠ 0) (hq12 : Q3 (cross3 p1.1 p2.1) ≠ 0)
    (g : NonIsoPt K → S) {c : NonIsoPt K → S} (hc : c ∈ C)
    (hag : ∀ q ∉ ({p1, p2, p3} : Finset (NonIsoPt K)), c q = g q) :
    c = (hspec.uniqueCW p1 p2 p3 hdet hq12 g).1 := by
  have hbij := hspec.noncollinear_polar_bijective p1 p2 p3 hdet hq12
  have hinj := hbij.1
  have hEq : (⟨c, hc⟩ : {y // y ∈ C}) = hspec.uniqueCW p1 p2 p3 hdet hq12 g := by
    apply hinj; funext ⟨q, hq⟩; dsimp only
    rw [hspec.uniqueCW_eq_of_notMem p1 p2 p3 hdet hq12 g hq]; exact hag q hq
  exact congrArg Subtype.val hEq

/-- Part 1 of `polarSpec_superFrame_extract`: extracts the `F₇⁻` abelian group `AddCommGroup S`,
coordinate gauges `eA, eB, eC, eD, e1, e2 : S ≃ S`, and the linearized 4-parameter codeword
family `cw4 : S → S → S → S → {x // x ∈ C}` around a base codeword `c0 ∈ C`. -/
private lemma polarSpec_superFrame_f7_setup
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {S : Type*} [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C)
    (F : SuperFrame K) (c0 : NonIsoPt K → S) (hc0 : c0 ∈ C) :
    ∃ (inst : AddCommGroup S) (eA eB eC eD e1 e2 : S ≃ S) (cw4 : S → S → S → S → {x // x ∈ C}),
      letI := inst
      eA (c0 F.ptQ3m) = 0 ∧ eB (c0 F.ptQ1) = 0 ∧ eC (c0 F.ptQ2) = 0 ∧ eD (c0 F.ptR) = 0 ∧
      e1 (c0 F.ptP1) = 0 ∧ e2 (c0 F.ptP2) = 0 ∧ c0 F.ptP3 = 0 ∧
      (∀ a b c d, (cw4 a b c d).1 F.ptQ3m = a) ∧
      (∀ a b c d, (cw4 a b c d).1 F.ptQ1 = b) ∧
      (∀ a b c d, (cw4 a b c d).1 F.ptQ2 = c) ∧
      (∀ a b c d, (cw4 a b c d).1 F.ptR = d) ∧
      (∀ a b c d (p : NonIsoPt K),
        p ∉ ({F.ptP1, F.ptP2, F.ptP3, F.ptQ3m, F.ptQ1, F.ptQ2, F.ptR} : Finset (NonIsoPt K)) →
        (cw4 a b c d).1 p = c0 p) ∧
      (∀ a b c d, e1 ((cw4 a b c d).1 F.ptP1) = -eA a + eD d + eC c) ∧
      (∀ a b c d, e2 ((cw4 a b c d).1 F.ptP2) = eB b + eD d + eA a) ∧
      (∀ a b c d, (cw4 a b c d).1 F.ptP3 = eB b + eD d + eC c) := by
  let P1 := F.ptP1; let P2 := F.ptP2; let P3 := F.ptP3
  let Q1 := F.ptQ1; let Q2 := F.ptQ2; let Q3m := F.ptQ3m; let R := F.ptR
  have hdet123 : det3 P1.1 P2.1 P3.1 ≠ 0 :=
    F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])
  have hq12 : Q3 (cross3 P1.1 P2.1) ≠ 0 := F.Q3_cross3_of_comb_on_L12 _ _ (by ring_nf; exact one_ne_zero)
  have hne_comb : ∀ {a1 b1 c1 a2 b2 c2 : K} {h1 : Q3 (F.comb a1 b1 c1) ≠ 0} {h2' : Q3 (F.comb a2 b2 c2) ≠ 0},
      cross3 (a1, b1, c1) (a2, b2, c2) ≠ (0, 0, 0) →
      mkNonIso (F.comb a1 b1 c1) h1 ≠ mkNonIso (F.comb a2 b2 c2) h2' := fun {a1 b1 c1 a2 b2 c2 h1 h2'} hcr hEq =>
    hcr ((F.mkNonIso_comb_eq_iff h1 h2').mp hEq)
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  have hm10 : (-1 : K) ≠ 0 := neg_ne_zero.mpr h10
  have hP1P2 : P1 ≠ P2 := hne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.2) h))
  have hP1P3 : P1 ≠ P3 := hne_comb (fun h => hm10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h))
  have hP2P3 : P2 ≠ P3 := hne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.1) h))
  have hQ3m_ne : Q3m ≠ P1 ∧ Q3m ≠ P2 ∧ Q3m ≠ P3 :=
    ⟨hne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.2) h)),
     hne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.2) h)),
     hne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.1) h))⟩
  have hQ1_ne : Q1 ≠ P1 ∧ Q1 ≠ P2 ∧ Q1 ≠ P3 ∧ Q1 ≠ Q3m :=
    ⟨hne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h)),
     hne_comb (fun h => hm10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.1) h)),
     hne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.1) h)),
     hne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.1) h))⟩
  have hQ2_ne : Q2 ≠ P1 ∧ Q2 ≠ P2 ∧ Q2 ≠ P3 ∧ Q2 ≠ Q3m ∧ Q2 ≠ Q1 :=
    ⟨hne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h)),
     hne_comb (fun h => hm10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.1) h)),
     hne_comb (fun h => hm10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h)),
     hne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.1) h)),
     hne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.1) h))⟩
  have hR_ne : R ≠ P1 ∧ R ≠ P2 ∧ R ≠ P3 ∧ R ≠ Q3m ∧ R ≠ Q1 ∧ R ≠ Q2 :=
    ⟨hne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h)),
     hne_comb (fun h => hm10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.1) h)),
     hne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.1) h)),
     hne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.1) h)),
     hne_comb (fun h => hm10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h)),
     hne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.1) h))⟩
  -- Define the 4-parameter codeword family `cw4 a b c d`!
  let cw4 (a b c d : S) : {x // x ∈ C} :=
    hspec.uniqueCW P1 P2 P3 hdet123 hq12 (fun p =>
      if p = Q3m then a else if p = Q1 then b else if p = Q2 then c else if p = R then d else c0 p)
  have hcw4_Q3m : ∀ a b c d, (cw4 a b c d).1 Q3m = a := fun a b c d => by
    rw [hspec.uniqueCW_eq_of_notMem _ _ _ _ _ _ (by simp [hQ3m_ne])]; simp
  have hcw4_Q1 : ∀ a b c d, (cw4 a b c d).1 Q1 = b := fun a b c d => by
    rw [hspec.uniqueCW_eq_of_notMem _ _ _ _ _ _ (by simp [hQ1_ne])]; simp [hQ1_ne.2.2.2]
  have hcw4_Q2 : ∀ a b c d, (cw4 a b c d).1 Q2 = c := fun a b c d => by
    rw [hspec.uniqueCW_eq_of_notMem _ _ _ _ _ _ (by simp [hQ2_ne])]; simp [hQ2_ne.2.2.2.1, hQ2_ne.2.2.2.2]
  have hcw4_R : ∀ a b c d, (cw4 a b c d).1 R = d := fun a b c d => by
    rw [hspec.uniqueCW_eq_of_notMem _ _ _ _ _ _ (by simp [hR_ne])]
    simp [hR_ne.2.2.2.1, hR_ne.2.2.2.2.1, hR_ne.2.2.2.2.2]
  have hcw4_out : ∀ a b c d (p : NonIsoPt K),
      p ∉ ({P1, P2, P3, Q3m, Q1, Q2, R} : Finset (NonIsoPt K)) → (cw4 a b c d).1 p = c0 p := by
    intro a b c d p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    rw [hspec.uniqueCW_eq_of_notMem _ _ _ _ _ _ (by simp [hp.1, hp.2.1, hp.2.2.1])]
    simp [hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2]
  have hcw4_c0 : (cw4 (c0 Q3m) (c0 Q1) (c0 Q2) (c0 R)).1 = c0 := by
    symm; apply hspec.uniqueCW_unique P1 P2 P3 hdet123 hq12 _ hc0
    intro q _; split_ifs with h1 h2' h3' h4' <;> simp_all
  -- Define `f1, f2, f3` (and prove independence of the unused variable via the 3 triangle sides)!
  let u12 := SuperFrame.lineOfInt P1 P2 F.ptP1_int hP1P2
  let u23 := SuperFrame.lineOfInt P2 P3 F.ptP2_int hP2P3
  let u13 := SuperFrame.lineOfInt P1 P3 F.ptP1_int hP1P3
  let u5 := SuperFrame.lineOfInt P1 R F.ptP1_int hR_ne.1.symm
  let u6 := SuperFrame.lineOfInt P2 R F.ptP2_int hR_ne.2.1.symm
  -- Side polar-line independence: `P1` indep of `b`, `P2` indep of `c`, `P3` indep of `a`!
  have hP1_indep_b : ∀ a b b' c d, (cw4 a b c d).1 P1 = (cw4 a b' c d).1 P1 := by
    intro a b b' c d
    apply hspec.polar_line_recovery u23 P1 (by
      rw [SuperFrame.mem_polarLine_lineOfInt_iff]
      exact F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])) _ (cw4 a b c d).2 _ (cw4 a b' c d).2
    intro p hp
    by_cases hmem : p ∈ ({P1, P2, P3, Q3m, Q1, Q2, R} : Finset (NonIsoPt K))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (Finset.mem_insert_self _ _) hp
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP2_int hP2P3 (by simp [det3, dot3, cross3]))) hp
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP2_int hP2P3 (by simp [det3, dot3, cross3]))) hp
      · rw [hcw4_Q3m, hcw4_Q3m]
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP2_int hP2P3 (by simp [det3, dot3, cross3]))) hp
      · rw [hcw4_Q2, hcw4_Q2]
      · rw [hcw4_R, hcw4_R]
    · rw [hcw4_out _ _ _ _ p hmem, hcw4_out _ _ _ _ p hmem]
  have hP2_indep_c : ∀ a b c c' d, (cw4 a b c d).1 P2 = (cw4 a b c' d).1 P2 := by
    intro a b c c' d
    apply hspec.polar_line_recovery u13 P2 (by
      rw [SuperFrame.mem_polarLine_lineOfInt_iff]
      exact F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])) _ (cw4 a b c d).2 _ (cw4 a b c' d).2
    intro p hp
    by_cases hmem : p ∈ ({P1, P2, P3, Q3m, Q1, Q2, R} : Finset (NonIsoPt K))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP1_int hP1P3 (by simp [det3, dot3, cross3]))) hp
      · exact absurd (Finset.mem_insert_self _ _) hp
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP1_int hP1P3 (by simp [det3, dot3, cross3]))) hp
      · rw [hcw4_Q3m, hcw4_Q3m]
      · rw [hcw4_Q1, hcw4_Q1]
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP1_int hP1P3 (by simp [det3, dot3, cross3]))) hp
      · rw [hcw4_R, hcw4_R]
    · rw [hcw4_out _ _ _ _ p hmem, hcw4_out _ _ _ _ p hmem]
  have hP3_indep_a : ∀ a a' b c d, (cw4 a b c d).1 P3 = (cw4 a' b c d).1 P3 := by
    intro a a' b c d
    apply hspec.polar_line_recovery u12 P3 (by
      rw [SuperFrame.mem_polarLine_lineOfInt_iff]
      exact F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])) _ (cw4 a b c d).2 _ (cw4 a' b c d).2
    intro p hp
    by_cases hmem : p ∈ ({P1, P2, P3, Q3m, Q1, Q2, R} : Finset (NonIsoPt K))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP1_int hP1P2 (by simp [det3, dot3, cross3]))) hp
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP1_int hP1P2 (by simp [det3, dot3, cross3]))) hp
      · exact absurd (Finset.mem_insert_self _ _) hp
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP1_int hP1P2 (by simp [det3, dot3, cross3]))) hp
      · rw [hcw4_Q1, hcw4_Q1]
      · rw [hcw4_Q2, hcw4_Q2]
      · rw [hcw4_R, hcw4_R]
    · rw [hcw4_out _ _ _ _ p hmem, hcw4_out _ _ _ _ p hmem]
  let a0 := c0 Q3m; let b0 := c0 Q1; let c0v := c0 Q2; let d0 := c0 R
  let f1 : S → S → S → S := fun a c d => (cw4 a b0 c d).1 P1
  let f2 : S → S → S → S := fun a b d => (cw4 a b c0v d).1 P2
  let f3 : S → S → S → S := fun b c d => (cw4 a0 b c d).1 P3
  have hf1_eq : ∀ a b c d, (cw4 a b c d).1 P1 = f1 a c d := fun a b c d => hP1_indep_b a b b0 c d
  have hf2_eq : ∀ a b c d, (cw4 a b c d).1 P2 = f2 a b d := fun a b c d => hP2_indep_c a b c c0v d
  have hf3_eq : ∀ a b c d, (cw4 a b c d).1 P3 = f3 b c d := fun a b c d => hP3_indep_a a a0 b c d
  -- Verify the 6 slot bijections (injectivity on finite `S` suffices!)!
  have hfin_bij : ∀ g : S → S, Function.Injective g → Function.Bijective g := fun g hg =>
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, rfl⟩
  have hf1_c : ∀ a d, Function.Bijective (fun c => f1 a c d) := fun a d => hfin_bij _ (fun c1 c2 hEq => by
    have hdet' : det3 Q2.1 P3.1 P2.1 ≠ 0 := F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])
    have hq' : Q3 (cross3 Q2.1 P3.1) ≠ 0 := F.Q3_cross3_of_comb_on_L13 _ _ (by ring_nf; exact one_ne_zero)
    have hcw_eq : (cw4 a b0 c1 d).1 = (cw4 a b0 c2 d).1 := by
      have h1 := hspec.uniqueCW_unique Q2 P3 P2 hdet' hq' (cw4 a b0 c2 d).1 (cw4 a b0 c1 d).2 (fun q hq => by
        by_cases hmem : q ∈ ({P1, P2, P3, Q3m, Q1, Q2, R} : Finset (NonIsoPt K))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hEq
          · exact absurd (by simp) hq
          · exact absurd (by simp) hq
          · rw [hcw4_Q3m, hcw4_Q3m]
          · rw [hcw4_Q1, hcw4_Q1]
          · exact absurd (by simp) hq
          · rw [hcw4_R, hcw4_R]
        · rw [hcw4_out _ _ _ _ q hmem, hcw4_out _ _ _ _ q hmem])
      have h2' := hspec.uniqueCW_unique Q2 P3 P2 hdet' hq' (cw4 a b0 c2 d).1 (cw4 a b0 c2 d).2 (fun _ _ => rfl)
      exact h1.trans h2'.symm
    have := congrFun hcw_eq Q2; rwa [hcw4_Q2, hcw4_Q2] at this)
  have hf2_a : ∀ b d, Function.Bijective (fun a => f2 a b d) := fun b d => hfin_bij _ (fun a1 a2 hEq => by
    have hdet' : det3 Q3m.1 P1.1 P3.1 ≠ 0 := F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])
    have hq' : Q3 (cross3 Q3m.1 P1.1) ≠ 0 := F.Q3_cross3_of_comb_on_L12 _ _ (by ring_nf; exact one_ne_zero)
    have hcw_eq : (cw4 a1 b c0v d).1 = (cw4 a2 b c0v d).1 := by
      have h1 := hspec.uniqueCW_unique Q3m P1 P3 hdet' hq' (cw4 a2 b c0v d).1 (cw4 a1 b c0v d).2 (fun q hq => by
        by_cases hmem : q ∈ ({P1, P2, P3, Q3m, Q1, Q2, R} : Finset (NonIsoPt K))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd (by simp) hq
          · exact hEq
          · exact absurd (by simp) hq
          · exact absurd (by simp) hq
          · rw [hcw4_Q1, hcw4_Q1]
          · rw [hcw4_Q2, hcw4_Q2]
          · rw [hcw4_R, hcw4_R]
        · rw [hcw4_out _ _ _ _ q hmem, hcw4_out _ _ _ _ q hmem])
      have h2' := hspec.uniqueCW_unique Q3m P1 P3 hdet' hq' (cw4 a2 b c0v d).1 (cw4 a2 b c0v d).2 (fun _ _ => rfl)
      exact h1.trans h2'.symm
    have := congrFun hcw_eq Q3m; rwa [hcw4_Q3m, hcw4_Q3m] at this)
  have hf2_b : ∀ a d, Function.Bijective (fun b => f2 a b d) := fun a d => hfin_bij _ (fun b1 b2 hEq => by
    have hdet' : det3 Q1.1 P3.1 P1.1 ≠ 0 := F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])
    have hq' : Q3 (cross3 Q1.1 P3.1) ≠ 0 := F.Q3_cross3_of_comb_on_L23 _ _ (by ring_nf; exact one_ne_zero)
    have hcw_eq : (cw4 a b1 c0v d).1 = (cw4 a b2 c0v d).1 := by
      have h1 := hspec.uniqueCW_unique Q1 P3 P1 hdet' hq' (cw4 a b2 c0v d).1 (cw4 a b1 c0v d).2 (fun q hq => by
        by_cases hmem : q ∈ ({P1, P2, P3, Q3m, Q1, Q2, R} : Finset (NonIsoPt K))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd (by simp) hq
          · exact hEq
          · exact absurd (by simp) hq
          · rw [hcw4_Q3m, hcw4_Q3m]
          · exact absurd (by simp) hq
          · rw [hcw4_Q2, hcw4_Q2]
          · rw [hcw4_R, hcw4_R]
        · rw [hcw4_out _ _ _ _ q hmem, hcw4_out _ _ _ _ q hmem])
      have h2' := hspec.uniqueCW_unique Q1 P3 P1 hdet' hq' (cw4 a b2 c0v d).1 (cw4 a b2 c0v d).2 (fun _ _ => rfl)
      exact h1.trans h2'.symm
    have := congrFun hcw_eq Q1; rwa [hcw4_Q1, hcw4_Q1] at this)
  have hf3_b : ∀ c d, Function.Bijective (fun b => f3 b c d) := fun c d => hfin_bij _ (fun b1 b2 hEq => by
    have hdet' : det3 Q1.1 P2.1 P1.1 ≠ 0 := F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])
    have hq' : Q3 (cross3 Q1.1 P2.1) ≠ 0 := F.Q3_cross3_of_comb_on_L23 _ _ (by ring_nf; exact neg_ne_zero.mpr one_ne_zero)
    have hcw_eq : (cw4 a0 b1 c d).1 = (cw4 a0 b2 c d).1 := by
      have h1 := hspec.uniqueCW_unique Q1 P2 P1 hdet' hq' (cw4 a0 b2 c d).1 (cw4 a0 b1 c d).2 (fun q hq => by
        by_cases hmem : q ∈ ({P1, P2, P3, Q3m, Q1, Q2, R} : Finset (NonIsoPt K))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd (by simp) hq
          · exact absurd (by simp) hq
          · exact hEq
          · rw [hcw4_Q3m, hcw4_Q3m]
          · exact absurd (by simp) hq
          · rw [hcw4_Q2, hcw4_Q2]
          · rw [hcw4_R, hcw4_R]
        · rw [hcw4_out _ _ _ _ q hmem, hcw4_out _ _ _ _ q hmem])
      have h2' := hspec.uniqueCW_unique Q1 P2 P1 hdet' hq' (cw4 a0 b2 c d).1 (cw4 a0 b2 c d).2 (fun _ _ => rfl)
      exact h1.trans h2'.symm
    have := congrFun hcw_eq Q1; rwa [hcw4_Q1, hcw4_Q1] at this)
  have hf3_c : ∀ b d, Function.Bijective (fun c => f3 b c d) := fun b d => hfin_bij _ (fun c1 c2 hEq => by
    have hdet' : det3 Q2.1 P1.1 P2.1 ≠ 0 := F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])
    have hq' : Q3 (cross3 Q2.1 P1.1) ≠ 0 := F.Q3_cross3_of_comb_on_L13 _ _ (by ring_nf; exact neg_ne_zero.mpr one_ne_zero)
    have hcw_eq : (cw4 a0 b c1 d).1 = (cw4 a0 b c2 d).1 := by
      have h1 := hspec.uniqueCW_unique Q2 P1 P2 hdet' hq' (cw4 a0 b c2 d).1 (cw4 a0 b c1 d).2 (fun q hq => by
        by_cases hmem : q ∈ ({P1, P2, P3, Q3m, Q1, Q2, R} : Finset (NonIsoPt K))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd (by simp) hq
          · exact absurd (by simp) hq
          · exact hEq
          · rw [hcw4_Q3m, hcw4_Q3m]
          · rw [hcw4_Q1, hcw4_Q1]
          · exact absurd (by simp) hq
          · rw [hcw4_R, hcw4_R]
        · rw [hcw4_out _ _ _ _ q hmem, hcw4_out _ _ _ _ q hmem])
      have h2' := hspec.uniqueCW_unique Q2 P1 P2 hdet' hq' (cw4 a0 b c2 d).1 (cw4 a0 b c2 d).2 (fun _ _ => rfl)
      exact h1.trans h2'.symm
    have := congrFun hcw_eq Q2; rwa [hcw4_Q2, hcw4_Q2] at this)
  have hf3_d : ∀ b c, Function.Bijective (fun d => f3 b c d) := fun b c => hfin_bij _ (fun d1 d2 hEq => by
    have hdet' : det3 P1.1 P2.1 R.1 ≠ 0 := F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])
    have hcw_eq : (cw4 a0 b c d1).1 = (cw4 a0 b c d2).1 := by
      have h1 := hspec.uniqueCW_unique P1 P2 R hdet' hq12 (cw4 a0 b c d2).1 (cw4 a0 b c d1).2 (fun q hq => by
        by_cases hmem : q ∈ ({P1, P2, P3, Q3m, Q1, Q2, R} : Finset (NonIsoPt K))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd (by simp) hq
          · exact absurd (by simp) hq
          · exact hEq
          · rw [hcw4_Q3m, hcw4_Q3m]
          · rw [hcw4_Q1, hcw4_Q1]
          · rw [hcw4_Q2, hcw4_Q2]
          · exact absurd (by simp) hq
        · rw [hcw4_out _ _ _ _ q hmem, hcw4_out _ _ _ _ q hmem])
      have h2' := hspec.uniqueCW_unique P1 P2 R hdet' hq12 (cw4 a0 b c d2).1 (cw4 a0 b c d2).2 (fun _ _ => rfl)
      exact h1.trans h2'.symm
    have := congrFun hcw_eq R; rwa [hcw4_R, hcw4_R] at this)
  -- Verify the 3 `F_7^-` line-recovery laws `(L5)`, `(L6)`, `(L4)`!
  have hL5 : ∀ a b b' c d d', f2 a b d = f2 a b' d' ↔ f3 b c d = f3 b' c d' := by
    intro a b b' c d d'
    constructor
    · intro hEq
      rw [← hf3_eq a b c d, ← hf3_eq a b' c d']
      apply hspec.polar_line_recovery u5 P3 (by
        rw [SuperFrame.mem_polarLine_lineOfInt_iff]
        exact F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])) _ (cw4 a b c d).2 _ (cw4 a b' c d').2
      intro p hp
      by_cases hmem : p ∈ ({P1, P2, P3, Q3m, Q1, Q2, R} : Finset (NonIsoPt K))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP1_int hR_ne.1.symm (by simp [det3, dot3, cross3]))) hp
        · rw [hf2_eq, hf2_eq]; exact hEq
        · exact absurd (Finset.mem_insert_self _ _) hp
        · rw [hcw4_Q3m, hcw4_Q3m]
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP1_int hR_ne.1.symm (by simp [det3, dot3, cross3]))) hp
        · rw [hcw4_Q2, hcw4_Q2]
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP1_int hR_ne.1.symm (by simp [det3, dot3, cross3]))) hp
      · rw [hcw4_out _ _ _ _ p hmem, hcw4_out _ _ _ _ p hmem]
    · intro hEq
      rw [← hf2_eq a b c d, ← hf2_eq a b' c d']
      apply hspec.polar_line_recovery u5 P2 (by
        rw [SuperFrame.mem_polarLine_lineOfInt_iff]
        exact F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])) _ (cw4 a b c d).2 _ (cw4 a b' c d').2
      intro p hp
      by_cases hmem : p ∈ ({P1, P2, P3, Q3m, Q1, Q2, R} : Finset (NonIsoPt K))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP1_int hR_ne.1.symm (by simp [det3, dot3, cross3]))) hp
        · exact absurd (Finset.mem_insert_self _ _) hp
        · rw [hf3_eq, hf3_eq]; exact hEq
        · rw [hcw4_Q3m, hcw4_Q3m]
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP1_int hR_ne.1.symm (by simp [det3, dot3, cross3]))) hp
        · rw [hcw4_Q2, hcw4_Q2]
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP1_int hR_ne.1.symm (by simp [det3, dot3, cross3]))) hp
      · rw [hcw4_out _ _ _ _ p hmem, hcw4_out _ _ _ _ p hmem]
  have hL6 : ∀ a b c c' d d', f1 a c d = f1 a c' d' ↔ f3 b c d = f3 b c' d' := by
    intro a b c c' d d'
    constructor
    · intro hEq
      rw [← hf3_eq a b c d, ← hf3_eq a b c' d']
      apply hspec.polar_line_recovery u6 P3 (by
        rw [SuperFrame.mem_polarLine_lineOfInt_iff]
        exact F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])) _ (cw4 a b c d).2 _ (cw4 a b c' d').2
      intro p hp
      by_cases hmem : p ∈ ({P1, P2, P3, Q3m, Q1, Q2, R} : Finset (NonIsoPt K))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hf1_eq, hf1_eq]; exact hEq
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP2_int hR_ne.2.1.symm (by simp [det3, dot3, cross3]))) hp
        · exact absurd (Finset.mem_insert_self _ _) hp
        · rw [hcw4_Q3m, hcw4_Q3m]
        · rw [hcw4_Q1, hcw4_Q1]
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP2_int hR_ne.2.1.symm (by simp [det3, dot3, cross3]))) hp
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP2_int hR_ne.2.1.symm (by simp [det3, dot3, cross3]))) hp
      · rw [hcw4_out _ _ _ _ p hmem, hcw4_out _ _ _ _ p hmem]
    · intro hEq
      rw [← hf1_eq a b c d, ← hf1_eq a b c' d']
      apply hspec.polar_line_recovery u6 P1 (by
        rw [SuperFrame.mem_polarLine_lineOfInt_iff]
        exact F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])) _ (cw4 a b c d).2 _ (cw4 a b c' d').2
      intro p hp
      by_cases hmem : p ∈ ({P1, P2, P3, Q3m, Q1, Q2, R} : Finset (NonIsoPt K))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (Finset.mem_insert_self _ _) hp
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP2_int hR_ne.2.1.symm (by simp [det3, dot3, cross3]))) hp
        · rw [hf3_eq, hf3_eq]; exact hEq
        · rw [hcw4_Q3m, hcw4_Q3m]
        · rw [hcw4_Q1, hcw4_Q1]
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP2_int hR_ne.2.1.symm (by simp [det3, dot3, cross3]))) hp
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP2_int hR_ne.2.1.symm (by simp [det3, dot3, cross3]))) hp
      · rw [hcw4_out _ _ _ _ p hmem, hcw4_out _ _ _ _ p hmem]
  have hL4 : ∀ a a' b b' c c' d, f1 a c d = f1 a' c' d → f2 a b d = f2 a' b' d →
      f3 b c d = f3 b' c' d := by
    intro a a' b b' c c' d h1 h2'
    rw [← hf3_eq a b c d, ← hf3_eq a' b' c' d]
    apply hspec.polar_line_recovery F.ptU4 P3
      (F.notMem_polarLine_ptU4_of_comb _ (by ring_nf; exact neg_ne_zero.mpr one_ne_zero))
      _ (cw4 a b c d).2 _ (cw4 a' b' c' d).2
    intro p hp
    by_cases hmem : p ∈ ({P1, P2, P3, Q3m, Q1, Q2, R} : Finset (NonIsoPt K))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hf1_eq, hf1_eq]; exact h1
      · rw [hf2_eq, hf2_eq]; exact h2'
      · exact absurd (Finset.mem_insert_self _ _) hp
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_ptU4_of_comb _ (by ring))) hp
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_ptU4_of_comb _ (by ring))) hp
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_ptU4_of_comb _ (by ring))) hp
      · rw [hcw4_R, hcw4_R]
    · rw [hcw4_out _ _ _ _ p hmem, hcw4_out _ _ _ _ p hmem]
  -- Extract `AddCommGroup S` and coordinate gauges from Headline Theorem 6 (`f7minus_forces_addCommGroup`)!
  obtain ⟨inst, eA, eB, eC, eD, e1, e2, h0_eq, heA0, heB0, heC0, heD0, hf1_lin, hf2_lin, hf3_lin⟩ :=
    f7minus_forces_addCommGroup a0 b0 c0v d0 f1 f2 f3 hf1_c hf2_a hf2_b hf3_b hf3_c hf3_d hL5 hL6 hL4
  let := inst
  have hc0_P1 : e1 (c0 P1) = 0 := by
    have h1 := hf1_lin a0 c0v d0
    have h2' : f1 a0 c0v d0 = c0 P1 := by dsimp only [f1]; rw [hcw4_c0]
    rw [h2', heA0, heD0, heC0, neg_zero, add_zero, add_zero] at h1; exact h1
  have hc0_P2 : e2 (c0 P2) = 0 := by
    have h1 := hf2_lin a0 b0 d0
    have h2' : f2 a0 b0 d0 = c0 P2 := by dsimp only [f2]; rw [hcw4_c0]
    rw [h2', heB0, heD0, heA0, add_zero, add_zero] at h1; exact h1
  have hc0_P3 : c0 P3 = 0 := by
    have h1 : f3 b0 c0v d0 = c0 P3 := by dsimp only [f3]; rw [hcw4_c0]
    rw [← h1, h0_eq]
  exact ⟨inst, eA, eB, eC, eD, e1, e2, cw4, heA0, heB0, heC0, heD0, hc0_P1, hc0_P2, hc0_P3,
    hcw4_Q3m, hcw4_Q1, hcw4_Q2, hcw4_R, hcw4_out,
    fun a b c d => by rw [hf1_eq, hf1_lin],
    fun a b c d => by rw [hf2_eq, hf2_lin],
    fun a b c d => by rw [hf3_eq, hf3_lin]⟩

private lemma sf_ne_comb {K : Type*} [Field K] [Fintype K] [DecidableEq K] {F : SuperFrame K}
    {a1 b1 c1 a2 b2 c2 : K} {h1 : Q3 (F.comb a1 b1 c1) ≠ 0} {h2' : Q3 (F.comb a2 b2 c2) ≠ 0}
    (hcr : cross3 (a1, b1, c1) (a2, b2, c2) ≠ (0, 0, 0)) :
    mkNonIso (F.comb a1 b1 c1) h1 ≠ mkNonIso (F.comb a2 b2 c2) h2' :=
  fun hEq => hcr ((F.mkNonIso_comb_eq_iff h1 h2').mp hEq)

private lemma sf_P1_ne_P2 {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : SuperFrame K) : F.ptP1 ≠ F.ptP2 :=
  sf_ne_comb (fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.2) h))

private lemma sf_P1_ne_P3 {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : SuperFrame K) : F.ptP1 ≠ F.ptP3 :=
  sf_ne_comb (fun h => (neg_ne_zero.mpr one_ne_zero : (-1 : K) ≠ 0) (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h))

private lemma sf_P2_ne_P3 {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : SuperFrame K) : F.ptP2 ≠ F.ptP3 :=
  sf_ne_comb (fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa [cross3] using congrArg (fun p : Vec3 K => p.1) h))

private lemma sf_A_ne_P1 {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : SuperFrame K) (a : Kˣ) : F.ptA a.1 ≠ F.ptP1 :=
  sf_ne_comb (fun h => a.ne_zero (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.2) h))

private lemma sf_C_ne_P1 {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : SuperFrame K) (b : Kˣ) : F.ptC b.1 ≠ F.ptP1 :=
  sf_ne_comb (fun h => b.ne_zero (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h))

private lemma sf_B_ne_P3 {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : SuperFrame K) (c : Kˣ) : F.ptB c.1 ≠ F.ptP3 :=
  sf_ne_comb (fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa [cross3] using congrArg (fun p : Vec3 K => p.1) h))

private lemma sf_q23 {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : SuperFrame K) :
    Q3 (cross3 F.ptP2.1 F.ptP3.1) ≠ 0 :=
  F.Q3_cross3_of_comb_on_L23 _ _ (by ring_nf; exact one_ne_zero)

private lemma sf_q12 {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : SuperFrame K) :
    Q3 (cross3 F.ptP1.1 F.ptP2.1) ≠ 0 :=
  F.Q3_cross3_of_comb_on_L12 _ _ (by ring_nf; exact one_ne_zero)

private lemma sf_detA {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : SuperFrame K) (a : Kˣ) :
    det3 F.ptP2.1 F.ptP3.1 (F.ptA a.1).1 ≠ 0 :=
  F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])

private lemma sf_detC {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : SuperFrame K) (b : Kˣ) :
    det3 F.ptP2.1 F.ptP3.1 (F.ptC b.1).1 ≠ 0 :=
  F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])

private lemma sf_detB {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : SuperFrame K) (c : Kˣ) :
    det3 F.ptP1.1 F.ptP2.1 (F.ptB c.1).1 ≠ 0 :=
  F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3, c.ne_zero])

private noncomputable def sfSinglePt
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (Z : NonIsoPt K) (hdetZ : det3 F.ptP2.1 F.ptP3.1 Z.1 ≠ 0) (s : S) :
    {x // x ∈ C} :=
  hspec.uniqueCW F.ptP2 F.ptP3 Z hdetZ (sf_q23 F)
    (fun p => if p = F.ptP1 then s else c0 p)

private lemma sfSinglePt_P1
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (Z : NonIsoPt K) (hdetZ : det3 F.ptP2.1 F.ptP3.1 Z.1 ≠ 0)
    (hZP1 : Z ≠ F.ptP1) (s : S) :
    (sfSinglePt hspec F c0 Z hdetZ s).1 F.ptP1 = s := by
  dsimp only [sfSinglePt]
  rw [hspec.uniqueCW_eq_of_notMem _ _ _ _ _ _ (by simp [sf_P1_ne_P2 F, sf_P1_ne_P3 F, hZP1.symm])]; simp

private lemma sfSinglePt_out
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (Z : NonIsoPt K) (hdetZ : det3 F.ptP2.1 F.ptP3.1 Z.1 ≠ 0)
    (s : S) (p : NonIsoPt K) (hp : p ∉ ({F.ptP1, F.ptP2, F.ptP3, Z} : Finset (NonIsoPt K))) :
    (sfSinglePt hspec F c0 Z hdetZ s).1 p = c0 p := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  dsimp only [sfSinglePt]
  rw [hspec.uniqueCW_eq_of_notMem _ _ _ _ _ _ (by simp [hp.2.1, hp.2.2.1, hp.2.2.2])]; simp [hp.1]

private lemma sfSinglePt_c0
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (hc0 : c0 ∈ C) (Z : NonIsoPt K) (hdetZ : det3 F.ptP2.1 F.ptP3.1 Z.1 ≠ 0) :
    (sfSinglePt hspec F c0 Z hdetZ (c0 F.ptP1)).1 = c0 := by
  symm; dsimp only [sfSinglePt]
  apply hspec.uniqueCW_unique F.ptP2 F.ptP3 Z hdetZ (sf_q23 F) _ hc0
  intro q _; split_ifs with h <;> simp_all

private noncomputable abbrev sfSingleA
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (a : Kˣ) (s : S) : {x // x ∈ C} :=
  sfSinglePt hspec F c0 (F.ptA a.1) (sf_detA F a) s

private noncomputable abbrev sfSingleC
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (b : Kˣ) (s : S) : {x // x ∈ C} :=
  sfSinglePt hspec F c0 (F.ptC b.1) (sf_detC F b) s

private noncomputable def sfSingleB
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (c : Kˣ) (s : S) : {x // x ∈ C} :=
  hspec.uniqueCW F.ptP1 F.ptP2 (F.ptB c.1) (sf_detB F c) (sf_q12 F)
    (fun p => if p = F.ptP3 then s else c0 p)

private lemma sfSingleB_P3
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (c : Kˣ) (s : S) :
    (sfSingleB hspec F c0 c s).1 F.ptP3 = s := by
  dsimp only [sfSingleB]
  rw [hspec.uniqueCW_eq_of_notMem _ _ _ _ _ _ (by simp [(sf_P1_ne_P3 F).symm, (sf_P2_ne_P3 F).symm, (sf_B_ne_P3 F c).symm])]; simp

private lemma sfSingleB_out
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (c : Kˣ) (s : S) (p : NonIsoPt K)
    (hp : p ∉ ({F.ptP1, F.ptP2, F.ptP3, F.ptB c.1} : Finset (NonIsoPt K))) :
    (sfSingleB hspec F c0 c s).1 p = c0 p := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  dsimp only [sfSingleB]
  rw [hspec.uniqueCW_eq_of_notMem _ _ _ _ _ _ (by simp [hp.1, hp.2.1, hp.2.2.2])]; simp [hp.2.2.1]

private lemma sfSingleB_c0
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (hc0 : c0 ∈ C) (c : Kˣ) :
    (sfSingleB hspec F c0 c (c0 F.ptP3)).1 = c0 := by
  symm; dsimp only [sfSingleB]
  apply hspec.uniqueCW_unique F.ptP1 F.ptP2 (F.ptB c.1) _ _ _ hc0
  intro q _; split_ifs with h <;> simp_all

private lemma sfAlpha_bij
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (e1 e2 : S ≃ S) (a : Kˣ) :
    Function.Bijective (fun x : S => e2 ((sfSingleA hspec F c0 a (e1.symm x)).1 F.ptP2)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr; refine ⟨?_, rfl⟩
  intro x1 x2 hEq
  have hP2_eq : (sfSingleA hspec F c0 a (e1.symm x1)).1 F.ptP2 =
      (sfSingleA hspec F c0 a (e1.symm x2)).1 F.ptP2 := e2.injective hEq
  have hdet' : det3 F.ptP1.1 F.ptP3.1 (F.ptA a.1).1 ≠ 0 :=
    F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3, a.ne_zero])
  have hq13 : Q3 (cross3 F.ptP1.1 F.ptP3.1) ≠ 0 :=
    F.Q3_cross3_of_comb_on_L13 _ _ (by ring_nf; exact one_ne_zero)
  have hcw_eq : (sfSingleA hspec F c0 a (e1.symm x1)).1 = (sfSingleA hspec F c0 a (e1.symm x2)).1 := by
    have h1 := hspec.uniqueCW_unique F.ptP1 F.ptP3 (F.ptA a.1) hdet' hq13
      (sfSingleA hspec F c0 a (e1.symm x2)).1 (sfSingleA hspec F c0 a (e1.symm x1)).2 (fun q hq => by
        by_cases hmem : q ∈ ({F.ptP1, F.ptP2, F.ptP3, F.ptA a.1} : Finset (NonIsoPt K))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl
          · exact absurd (by simp) hq
          · exact hP2_eq
          · exact absurd (by simp) hq
          · exact absurd (by simp) hq
        · rw [sfSinglePt_out hspec F c0 _ _ _ q hmem, sfSinglePt_out hspec F c0 _ _ _ q hmem])
    have h2' := hspec.uniqueCW_unique F.ptP1 F.ptP3 (F.ptA a.1) hdet' hq13
      (sfSingleA hspec F c0 a (e1.symm x2)).1 (sfSingleA hspec F c0 a (e1.symm x2)).2 (fun _ _ => rfl)
    exact h1.trans h2'.symm
  have hP1 := congrFun hcw_eq F.ptP1
  rw [sfSinglePt_P1 hspec F c0 _ _ (sf_A_ne_P1 F a), sfSinglePt_P1 hspec F c0 _ _ (sf_A_ne_P1 F a)] at hP1
  exact e1.symm.injective hP1

private lemma sfGamma_bij
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (e1 : S ≃ S) (b : Kˣ) :
    Function.Bijective (fun x : S => (sfSingleC hspec F c0 b (e1.symm x)).1 F.ptP3) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr; refine ⟨?_, rfl⟩
  intro x1 x2 hEq
  have hdet' : det3 F.ptP1.1 F.ptP2.1 (F.ptC b.1).1 ≠ 0 :=
    F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3, b.ne_zero])
  have hq12 : Q3 (cross3 F.ptP1.1 F.ptP2.1) ≠ 0 :=
    F.Q3_cross3_of_comb_on_L12 _ _ (by ring_nf; exact one_ne_zero)
  have hcw_eq : (sfSingleC hspec F c0 b (e1.symm x1)).1 = (sfSingleC hspec F c0 b (e1.symm x2)).1 := by
    have h1 := hspec.uniqueCW_unique F.ptP1 F.ptP2 (F.ptC b.1) hdet' hq12
      (sfSingleC hspec F c0 b (e1.symm x2)).1 (sfSingleC hspec F c0 b (e1.symm x1)).2 (fun q hq => by
        by_cases hmem : q ∈ ({F.ptP1, F.ptP2, F.ptP3, F.ptC b.1} : Finset (NonIsoPt K))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl
          · exact absurd (by simp) hq
          · exact absurd (by simp) hq
          · exact hEq
          · exact absurd (by simp) hq
        · rw [sfSinglePt_out hspec F c0 _ _ _ q hmem, sfSinglePt_out hspec F c0 _ _ _ q hmem])
    have h2' := hspec.uniqueCW_unique F.ptP1 F.ptP2 (F.ptC b.1) hdet' hq12
      (sfSingleC hspec F c0 b (e1.symm x2)).1 (sfSingleC hspec F c0 b (e1.symm x2)).2 (fun _ _ => rfl)
    exact h1.trans h2'.symm
  have hP1 := congrFun hcw_eq F.ptP1
  rw [sfSinglePt_P1 hspec F c0 _ _ (sf_C_ne_P1 F b), sfSinglePt_P1 hspec F c0 _ _ (sf_C_ne_P1 F b)] at hP1
  exact e1.symm.injective hP1

private lemma sfBeta_bij
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (e2 : S ≃ S) (c : Kˣ) :
    Function.Bijective (fun x : S => e2 ((sfSingleB hspec F c0 c x).1 F.ptP2)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr; refine ⟨?_, rfl⟩
  intro x1 x2 hEq
  have hP2_eq : (sfSingleB hspec F c0 c x1).1 F.ptP2 = (sfSingleB hspec F c0 c x2).1 F.ptP2 :=
    e2.injective hEq
  have hdet' : det3 F.ptP1.1 F.ptP3.1 (F.ptB c.1).1 ≠ 0 :=
    F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])
  have hq13 : Q3 (cross3 F.ptP1.1 F.ptP3.1) ≠ 0 :=
    F.Q3_cross3_of_comb_on_L13 _ _ (by ring_nf; exact one_ne_zero)
  have hcw_eq : (sfSingleB hspec F c0 c x1).1 = (sfSingleB hspec F c0 c x2).1 := by
    have h1 := hspec.uniqueCW_unique F.ptP1 F.ptP3 (F.ptB c.1) hdet' hq13
      (sfSingleB hspec F c0 c x2).1 (sfSingleB hspec F c0 c x1).2 (fun q hq => by
        by_cases hmem : q ∈ ({F.ptP1, F.ptP2, F.ptP3, F.ptB c.1} : Finset (NonIsoPt K))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl
          · exact absurd (by simp) hq
          · exact hP2_eq
          · exact absurd (by simp) hq
          · exact absurd (by simp) hq
        · rw [sfSingleB_out hspec F c0 _ _ q hmem, sfSingleB_out hspec F c0 _ _ q hmem])
    have h2' := hspec.uniqueCW_unique F.ptP1 F.ptP3 (F.ptB c.1) hdet' hq13
      (sfSingleB hspec F c0 c x2).1 (sfSingleB hspec F c0 c x2).2 (fun _ _ => rfl)
    exact h1.trans h2'.symm
  have hP3 := congrFun hcw_eq F.ptP3
  rw [sfSingleB_P3, sfSingleB_P3] at hP3; exact hP3

private lemma polarSpec_superFrame_Wq
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (e1 e2 : S ≃ S)
    (a b : Kˣ) (hqR2 : Q3 (F.comb 1 a.1 b.1) ≠ 0) (x : S) :
    e2 ((sfSingleA hspec F c0 a (e1.symm x)).1 F.ptP2) =
      e2 ((sfSingleB hspec F c0 (a⁻¹ * b) ((sfSingleC hspec F c0 b (e1.symm x)).1 F.ptP3)).1 F.ptP2) := by
  let R2 := F.ptR2 a.1 b.1 hqR2
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  have hm10 : (-1 : K) ≠ 0 := neg_ne_zero.mpr h10
  have hdetR2 : det3 F.ptP2.1 F.ptP3.1 R2.1 ≠ 0 :=
    F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])
  have hR2_neP1 : R2 ≠ F.ptP1 := sf_ne_comb (fun h => b.ne_zero (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h))
  have hR2_neP2 : R2 ≠ F.ptP2 := sf_ne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.2) h))
  have hR2_neP3 : R2 ≠ F.ptP3 := sf_ne_comb (fun h => hm10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h))
  let cR := sfSinglePt hspec F c0 R2 hdetR2 (e1.symm x)
  let l3 := SuperFrame.lineOfInt F.ptP3 R2 F.ptP3_int hR2_neP3.symm
  have hP2_eq : cR.1 F.ptP2 = (sfSingleA hspec F c0 a (e1.symm x)).1 F.ptP2 := by
    apply hspec.polar_line_recovery l3 F.ptP2 (by
      rw [SuperFrame.mem_polarLine_lineOfInt_iff]
      exact F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])) _ cR.2 _ (sfSingleA hspec F c0 a (e1.symm x)).2
    intro p hp
    by_cases hmem : p ∈ ({F.ptP1, F.ptP2, F.ptP3, R2, F.ptA a.1} : Finset (NonIsoPt K))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · rw [sfSinglePt_P1 hspec F c0 _ _ hR2_neP1, sfSinglePt_P1 hspec F c0 _ _ (sf_A_ne_P1 F a)]
      · exact absurd (Finset.mem_insert_self _ _) hp
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP3_int hR2_neP3.symm (by simp [det3, dot3, cross3]))) hp
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP3_int hR2_neP3.symm (by simp [det3, dot3, cross3]))) hp
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP3_int hR2_neP3.symm (by simp [det3, dot3, cross3]))) hp
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
      rw [sfSinglePt_out hspec F c0 _ _ _ p (by simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1]),
          sfSinglePt_out hspec F c0 _ _ _ p (by simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.2])]
  let l2 := SuperFrame.lineOfInt F.ptP2 R2 F.ptP2_int hR2_neP2.symm
  have hP3_eq : cR.1 F.ptP3 = (sfSingleC hspec F c0 b (e1.symm x)).1 F.ptP3 := by
    apply hspec.polar_line_recovery l2 F.ptP3 (by
      rw [SuperFrame.mem_polarLine_lineOfInt_iff]
      exact F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])) _ cR.2 _ (sfSingleC hspec F c0 b (e1.symm x)).2
    intro p hp
    by_cases hmem : p ∈ ({F.ptP1, F.ptP2, F.ptP3, R2, F.ptC b.1} : Finset (NonIsoPt K))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · rw [sfSinglePt_P1 hspec F c0 _ _ hR2_neP1, sfSinglePt_P1 hspec F c0 _ _ (sf_C_ne_P1 F b)]
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP2_int hR2_neP2.symm (by simp [det3, dot3, cross3]))) hp
      · exact absurd (Finset.mem_insert_self _ _) hp
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP2_int hR2_neP2.symm (by simp [det3, dot3, cross3]))) hp
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP2_int hR2_neP2.symm (by simp [det3, dot3, cross3]))) hp
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
      rw [sfSinglePt_out hspec F c0 _ _ _ p (by simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1]),
          sfSinglePt_out hspec F c0 _ _ _ p (by simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.2])]
  let l1 := SuperFrame.lineOfInt F.ptP1 R2 F.ptP1_int hR2_neP1.symm
  have hP2_B : cR.1 F.ptP2 = (sfSingleB hspec F c0 (a⁻¹ * b) (cR.1 F.ptP3)).1 F.ptP2 := by
    apply hspec.polar_line_recovery l1 F.ptP2 (by
      rw [SuperFrame.mem_polarLine_lineOfInt_iff]
      exact F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3, b.ne_zero]))
      _ cR.2 _ (sfSingleB hspec F c0 (a⁻¹ * b) (cR.1 F.ptP3)).2
    intro p hp
    by_cases hmem : p ∈ ({F.ptP1, F.ptP2, F.ptP3, R2, F.ptB (a⁻¹ * b).1} : Finset (NonIsoPt K))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP1_int hR2_neP1.symm (by simp [det3, dot3, cross3]))) hp
      · exact absurd (Finset.mem_insert_self _ _) hp
      · rw [sfSingleB_P3]
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP1_int hR2_neP1.symm (by simp [det3, dot3, cross3]; ring))) hp
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP1_int hR2_neP1.symm (by
          simp only [det3, dot3, cross3, Units.val_mul, Units.val_inv_eq_inv_val]
          have ha0 : a.1 ≠ 0 := a.ne_zero
          field_simp [ha0]; ring))) hp
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
      rw [sfSinglePt_out hspec F c0 _ _ _ p (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1⟩),
          sfSingleB_out hspec F c0 _ _ p (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.2⟩)]
  rw [← hP2_eq, ← hP3_eq, hP2_B]

private lemma polarSpec_superFrame_L4
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    [AddCommGroup S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S)
    (eA eB eC eD e1 e2 : S ≃ S)
    (cw4 : S → S → S → S → {x // x ∈ C})
    (heA0 : eA (c0 F.ptQ3m) = 0) (heD0 : eD (c0 F.ptR) = 0)
    (hcw4_R : ∀ a b c d, (cw4 a b c d).1 F.ptR = d)
    (hcw4_out : ∀ a b c d (p : NonIsoPt K),
      p ∉ ({F.ptP1, F.ptP2, F.ptP3, F.ptQ3m, F.ptQ1, F.ptQ2, F.ptR} : Finset (NonIsoPt K)) →
      (cw4 a b c d).1 p = c0 p)
    (hf1_eq : ∀ a b c d, e1 ((cw4 a b c d).1 F.ptP1) = -eA a + eD d + eC c)
    (hf2_eq : ∀ a b c d, e2 ((cw4 a b c d).1 F.ptP2) = eB b + eD d + eA a)
    (hf3_eq : ∀ a b c d, (cw4 a b c d).1 F.ptP3 = eB b + eD d + eC c)
    (t : Kˣ) (ht1 : (1 : K) + t.1 ≠ 0) (x : S) :
    (sfSingleC hspec F c0 (Units.mk0 (1 + t.1) ht1) (e1.symm x)).1 F.ptP3 =
      x + e2 ((sfSingleA hspec F c0 t (e1.symm x)).1 F.ptP2) := by
  let Pt := F.ptL4 t.1
  let u1t := Units.mk0 (1 + t.1) ht1
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  have hm10 : (-1 : K) ≠ 0 := neg_ne_zero.mpr h10
  have hdetPt : det3 F.ptP2.1 F.ptP3.1 Pt.1 ≠ 0 :=
    F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])
  have hPt_neP1 : Pt ≠ F.ptP1 := sf_ne_comb (fun h => ht1 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h))
  have hPt_neP2 : Pt ≠ F.ptP2 := sf_ne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.2) h))
  have hPt_neP3 : Pt ≠ F.ptP3 := sf_ne_comb (fun h => hm10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h))
  have hR_neP1 : F.ptR ≠ F.ptP1 := sf_ne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h))
  have hR_neP2 : F.ptR ≠ F.ptP2 := sf_ne_comb (fun h => hm10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.1) h))
  have hR_neP3 : F.ptR ≠ F.ptP3 := sf_ne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.1) h))
  let cM := sfSinglePt hspec F c0 Pt hdetPt (e1.symm x)
  let cAdd := cw4 (c0 F.ptQ3m) (eB.symm (e2 ((sfSingleA hspec F c0 t (e1.symm x)).1 F.ptP2))) (eC.symm x) (c0 F.ptR)
  let l3 := SuperFrame.lineOfInt F.ptP3 Pt F.ptP3_int hPt_neP3.symm
  have hM_P2 : cM.1 F.ptP2 = (sfSingleA hspec F c0 t (e1.symm x)).1 F.ptP2 := by
    apply hspec.polar_line_recovery l3 F.ptP2 (by
      rw [SuperFrame.mem_polarLine_lineOfInt_iff]
      exact F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])) _ cM.2 _ (sfSingleA hspec F c0 t (e1.symm x)).2
    intro p hp
    by_cases hmem : p ∈ ({F.ptP1, F.ptP2, F.ptP3, Pt, F.ptA t.1} : Finset (NonIsoPt K))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · rw [sfSinglePt_P1 hspec F c0 _ _ hPt_neP1, sfSinglePt_P1 hspec F c0 _ _ (sf_A_ne_P1 F t)]
      · exact absurd (Finset.mem_insert_self _ _) hp
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP3_int hPt_neP3.symm (by simp [det3, dot3, cross3]))) hp
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP3_int hPt_neP3.symm (by simp [det3, dot3, cross3]))) hp
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP3_int hPt_neP3.symm (by simp [det3, dot3, cross3]))) hp
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
      rw [sfSinglePt_out hspec F c0 _ _ _ p (by simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1]),
          sfSinglePt_out hspec F c0 _ _ _ p (by simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.2])]
  let l2 := SuperFrame.lineOfInt F.ptP2 Pt F.ptP2_int hPt_neP2.symm
  have hM_P3 : cM.1 F.ptP3 = (sfSingleC hspec F c0 u1t (e1.symm x)).1 F.ptP3 := by
    apply hspec.polar_line_recovery l2 F.ptP3 (by
      rw [SuperFrame.mem_polarLine_lineOfInt_iff]
      exact F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])) _ cM.2 _ (sfSingleC hspec F c0 u1t (e1.symm x)).2
    intro p hp
    by_cases hmem : p ∈ ({F.ptP1, F.ptP2, F.ptP3, Pt, F.ptC u1t.1} : Finset (NonIsoPt K))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · rw [sfSinglePt_P1 hspec F c0 _ _ hPt_neP1, sfSinglePt_P1 hspec F c0 _ _ (sf_C_ne_P1 F u1t)]
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP2_int hPt_neP2.symm (by simp [det3, dot3, cross3]))) hp
      · exact absurd (Finset.mem_insert_self _ _) hp
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP2_int hPt_neP2.symm (by simp [det3, dot3, cross3]))) hp
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP2_int hPt_neP2.symm (by simp [det3, dot3, cross3, u1t]))) hp
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
      rw [sfSinglePt_out hspec F c0 _ _ _ p (by simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1]),
          sfSinglePt_out hspec F c0 _ _ _ p (by simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.2])]
  have hM_Add : cM.1 F.ptP3 = cAdd.1 F.ptP3 := by
    apply hspec.polar_line_recovery F.ptU4 F.ptP3
      (F.notMem_polarLine_ptU4_of_comb _ (by ring_nf; exact neg_ne_zero.mpr one_ne_zero))
      _ cM.2 _ cAdd.2
    intro p hp
    by_cases hmem : p ∈ ({F.ptP1, F.ptP2, F.ptP3, F.ptQ3m, F.ptQ1, F.ptQ2, F.ptR, Pt} : Finset (NonIsoPt K))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [sfSinglePt_P1 hspec F c0 _ _ hPt_neP1]
        apply e1.injective; rw [e1.apply_symm_apply]
        dsimp only [cAdd]; rw [hf1_eq, heA0, heD0, eC.apply_symm_apply]; simp
      · rw [hM_P2]
        apply e2.injective
        dsimp only [cAdd]; rw [hf2_eq, eB.apply_symm_apply, heD0, heA0]; simp
      · exact absurd (Finset.mem_insert_self _ _) hp
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_ptU4_of_comb _ (by ring))) hp
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_ptU4_of_comb _ (by ring))) hp
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_ptU4_of_comb _ (by ring))) hp
      · have hRnePt : F.ptR ≠ Pt := sf_ne_comb (fun h => by
          have h1 := congrArg Prod.fst h
          simp only [cross3] at h1; exact one_ne_zero (by linear_combination h1))
        rw [sfSinglePt_out hspec F c0 _ _ _ F.ptR (by simp [hR_neP1, hR_neP2, hR_neP3, hRnePt]), hcw4_R]
      · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_ptU4_of_comb _ (by ring))) hp
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
      rw [sfSinglePt_out hspec F c0 _ _ _ p (by simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.2.2.2.2]),
          hcw4_out _ _ _ _ p (by simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1, hmem.2.2.2.2.1,
            hmem.2.2.2.2.2.1, hmem.2.2.2.2.2.2.1])]
  rw [← hM_P3, hM_Add]
  dsimp only [cAdd]; rw [hf3_eq, eB.apply_symm_apply, heD0, eC.apply_symm_apply]
  simp [add_comm]

/-- **Unified Odd-Characteristic Super-Frame Extraction:**
For ANY odd-characteristic finite field `K`, ANY `SymPG2PolarSpec K C` (`2 ≤ |S|`), and ANY
`F : SuperFrame K`, there exist an `AddCommGroup S` and three `Kˣ`-indexed families of
permutations `α, β, γ : Kˣ → (S ≃ S)` satisfying:
1. `α 1 = 1`, `β 1 = 1`, `γ 1 = 1`
2. `∀ x, α (-1) x = -x`
3. `∀ u, α u 0 = 0 ∧ β u 0 = 0 ∧ γ u 0 = 0`
4. **Unsigned `W_q` 3-line law:** whenever `Q3 (F.comb 1 a b) ≠ 0`, `α a x = β (a⁻¹ * b) (γ b x)`!
5. **Affine `L_4` law:** whenever `1 + t ≠ 0`, `γ (1 + t) x = x + α t x`! -/
private lemma polarSpec_superFrame_extract
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (_h2 : (2 : K) ≠ 0)
    {S : Type*} [Fintype S] [DecidableEq S]
    (hS : 2 ≤ Fintype.card S)
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C)
    (F : SuperFrame K) :
    ∃ (inst : AddCommGroup S) (α β γ : Kˣ → (S ≃ S)),
      letI := inst
      (α 1 = Equiv.refl S ∧ β 1 = Equiv.refl S ∧ γ 1 = Equiv.refl S) ∧
      (∀ x : S, α (-1) x = -x) ∧
      (∀ u : Kˣ, α u 0 = 0 ∧ β u 0 = 0 ∧ γ u 0 = 0) ∧
      (∀ (a b : Kˣ), Q3 (F.comb 1 a.1 b.1) ≠ 0 → ∀ x : S, α a x = β (a⁻¹ * b) (γ b x)) ∧
      (∀ (t : Kˣ) (ht1 : (1 : K) + t.1 ≠ 0) (x : S),
        γ (Units.mk0 (1 + t.1) ht1) x = x + α t x) := by
  have hS_pos : 0 < Fintype.card S := by omega
  have hC_ne : C.Nonempty := Finset.card_pos.mp (by rw [hspec.card_eq]; exact pow_pos hS_pos _)
  rcases hC_ne with ⟨c0, hc0⟩
  obtain ⟨inst, eA, eB, eC, eD, e1, e2, cw4, heA0, heB0, heC0, heD0, hc0_P1, hc0_P2, hc0_P3,
    hcw4_Q3m, hcw4_Q1, hcw4_Q2, hcw4_R, hcw4_out, hf1_eq, hf2_eq, hf3_eq⟩ :=
    polarSpec_superFrame_f7_setup hspec F c0 hc0
  let := inst
  let α : Kˣ → (S ≃ S) := fun a => Equiv.ofBijective _ (sfAlpha_bij hspec F c0 e1 e2 a)
  let γ : Kˣ → (S ≃ S) := fun b => Equiv.ofBijective _ (sfGamma_bij hspec F c0 e1 b)
  let β : Kˣ → (S ≃ S) := fun c => Equiv.ofBijective _ (sfBeta_bij hspec F c0 e2 c)
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  have hm10 : (-1 : K) ≠ 0 := neg_ne_zero.mpr h10
  have hQ3m_ne1 : F.ptQ3m ≠ F.ptP1 := sf_ne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.2) h))
  have hQ3m_ne3 : F.ptQ3m ≠ F.ptP3 := sf_ne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.1) h))
  have hQ1_ne1 : F.ptQ1 ≠ F.ptP1 := sf_ne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h))
  have hQ2_ne1 : F.ptQ2 ≠ F.ptP1 := sf_ne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h))
  have hQ2_ne3 : F.ptQ2 ≠ F.ptP3 := sf_ne_comb (fun h => hm10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h))
  have hR_ne1 : F.ptR ≠ F.ptP1 := sf_ne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h))
  have hR_ne3 : F.ptR ≠ F.ptP3 := sf_ne_comb (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.1) h))
  have hzero_all : ∀ u : Kˣ, α u 0 = 0 ∧ β u 0 = 0 ∧ γ u 0 = 0 := fun u => by
    have he10 : e1.symm 0 = c0 F.ptP1 := by apply e1.injective; rw [e1.apply_symm_apply, hc0_P1]
    refine ⟨?_, ?_, ?_⟩
    · change e2 ((sfSingleA hspec F c0 u (e1.symm 0)).1 F.ptP2) = 0
      rw [he10, sfSinglePt_c0 hspec F c0 hc0]; exact hc0_P2
    · change e2 ((sfSingleB hspec F c0 u 0).1 F.ptP2) = 0
      have h0 := sfSingleB_c0 hspec F c0 hc0 u; rw [hc0_P3] at h0; rw [h0]; exact hc0_P2
    · change (sfSingleC hspec F c0 u (e1.symm 0)).1 F.ptP3 = 0
      rw [he10, sfSinglePt_c0 hspec F c0 hc0]; exact hc0_P3
  have hWq : ∀ (a b : Kˣ), Q3 (F.comb 1 a.1 b.1) ≠ 0 → ∀ x : S, α a x = β (a⁻¹ * b) (γ b x) :=
    fun a b hqR2 x => polarSpec_superFrame_Wq hspec F c0 e1 e2 a b hqR2 x
  have hβ1 : β 1 = Equiv.refl S := by
    ext x
    change e2 ((sfSingleB hspec F c0 1 x).1 F.ptP2) = x
    have hcw_eq : (sfSingleB hspec F c0 1 x).1 = (cw4 (c0 F.ptQ3m) (eB.symm x) (c0 F.ptQ2) (c0 F.ptR)).1 := by
      symm; dsimp only [sfSingleB]
      apply hspec.uniqueCW_unique F.ptP1 F.ptP2 (F.ptB (1 : Kˣ).1) _ _ _ (cw4 _ _ _ _).2
      intro q hq
      have hqB : q ≠ F.ptQ1 := by simpa [SuperFrame.ptQ1] using (by intro h; apply hq; simp [h] : q ≠ F.ptB (1 : Kˣ).1)
      by_cases hmem : q ∈ ({F.ptP1, F.ptP2, F.ptP3, F.ptQ3m, F.ptQ1, F.ptQ2, F.ptR} : Finset (NonIsoPt K))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (by simp) hq
        · exact absurd (by simp) hq
        · simp only [↓reduceIte]; rw [hf3_eq, eB.apply_symm_apply, heD0, heC0, add_zero, add_zero]
        · simp only [hQ3m_ne3, ↓reduceIte]; exact hcw4_Q3m _ _ _ _
        · exact absurd rfl hqB
        · simp only [hQ2_ne3, ↓reduceIte]; exact hcw4_Q2 _ _ _ _
        · simp only [hR_ne3, ↓reduceIte]; exact hcw4_R _ _ _ _
      · have hqP3 : q ≠ F.ptP3 := fun h => hmem (by simp [h])
        simp only [hqP3, ↓reduceIte]; exact hcw4_out _ _ _ _ q hmem
    rw [hcw_eq, hf2_eq, eB.apply_symm_apply, heD0, heA0, add_zero, add_zero]
  have hγ1 : γ 1 = Equiv.refl S := by
    ext x
    change (sfSingleC hspec F c0 1 (e1.symm x)).1 F.ptP3 = x
    have hcw_eq : (sfSingleC hspec F c0 1 (e1.symm x)).1 = (cw4 (c0 F.ptQ3m) (c0 F.ptQ1) (eC.symm x) (c0 F.ptR)).1 := by
      symm; dsimp only [sfSingleC, sfSinglePt]
      apply hspec.uniqueCW_unique F.ptP2 F.ptP3 (F.ptC (1 : Kˣ).1) _ _ _ (cw4 _ _ _ _).2
      intro q hq
      have hqC : q ≠ F.ptQ2 := by simpa [SuperFrame.ptQ2] using (by intro h; apply hq; simp [h] : q ≠ F.ptC (1 : Kˣ).1)
      by_cases hmem : q ∈ ({F.ptP1, F.ptP2, F.ptP3, F.ptQ3m, F.ptQ1, F.ptQ2, F.ptR} : Finset (NonIsoPt K))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [↓reduceIte]
          apply e1.injective; rw [e1.apply_symm_apply, hf1_eq, heA0, heD0, eC.apply_symm_apply]; simp
        · exact absurd (by simp) hq
        · exact absurd (by simp) hq
        · simp only [hQ3m_ne1, ↓reduceIte]; exact hcw4_Q3m _ _ _ _
        · simp only [hQ1_ne1, ↓reduceIte]; exact hcw4_Q1 _ _ _ _
        · exact absurd rfl hqC
        · simp only [hR_ne1, ↓reduceIte]; exact hcw4_R _ _ _ _
      · have hqP1 : q ≠ F.ptP1 := fun h => hmem (by simp [h])
        simp only [hqP1, ↓reduceIte]; exact hcw4_out _ _ _ _ q hmem
    rw [hcw_eq, hf3_eq, heB0, heD0, eC.apply_symm_apply]; simp
  have hα1 : α 1 = Equiv.refl S := by
    ext x
    have hq11 : Q3 (F.comb 1 (1 : Kˣ).1 (1 : Kˣ).1) ≠ 0 := by
      have : F.comb 1 (1 : Kˣ).1 (1 : Kˣ).1 = vadd (vadd F.v1 F.v2) F.v3 := by simp [SuperFrame.comb, vsmul]
      rw [this]; exact F.hR_nz
    have h1 := hWq 1 1 hq11 x
    rw [inv_one, one_mul, hβ1, hγ1] at h1
    exact h1
  have hα_neg1 : ∀ x : S, α (-1) x = -x := fun x => by
    change e2 ((sfSingleA hspec F c0 (-1) (e1.symm x)).1 F.ptP2) = -x
    have hcw_eq : (sfSingleA hspec F c0 (-1) (e1.symm x)).1 = (cw4 (eA.symm (-x)) (c0 F.ptQ1) (c0 F.ptQ2) (c0 F.ptR)).1 := by
      symm; dsimp only [sfSingleA, sfSinglePt]
      apply hspec.uniqueCW_unique F.ptP2 F.ptP3 (F.ptA (-1 : Kˣ).1) _ _ _ (cw4 _ _ _ _).2
      intro q hq
      have hqA : q ≠ F.ptQ3m := by simpa [SuperFrame.ptQ3m] using (by intro h; apply hq; simp [h] : q ≠ F.ptA (-1 : Kˣ).1)
      by_cases hmem : q ∈ ({F.ptP1, F.ptP2, F.ptP3, F.ptQ3m, F.ptQ1, F.ptQ2, F.ptR} : Finset (NonIsoPt K))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [↓reduceIte]
          apply e1.injective; rw [e1.apply_symm_apply, hf1_eq, eA.apply_symm_apply, heD0, heC0]; simp
        · exact absurd (by simp) hq
        · exact absurd (by simp) hq
        · exact absurd rfl hqA
        · simp only [hQ1_ne1, ↓reduceIte]; exact hcw4_Q1 _ _ _ _
        · simp only [hQ2_ne1, ↓reduceIte]; exact hcw4_Q2 _ _ _ _
        · simp only [hR_ne1, ↓reduceIte]; exact hcw4_R _ _ _ _
      · have hqP1 : q ≠ F.ptP1 := fun h => hmem (by simp [h])
        simp only [hqP1, ↓reduceIte]; exact hcw4_out _ _ _ _ q hmem
    rw [hcw_eq, hf2_eq, heB0, heD0, eA.apply_symm_apply]; simp
  have hL4_aff : ∀ (t : Kˣ) (ht1 : (1 : K) + t.1 ≠ 0) (x : S),
      γ (Units.mk0 (1 + t.1) ht1) x = x + α t x :=
    fun t ht1 x => polarSpec_superFrame_L4 hspec F c0 eA eB eC eD e1 e2 cw4 heA0 heD0
      hcw4_R hcw4_out hf1_eq hf2_eq hf3_eq t ht1 x
  exact ⟨inst, α, β, γ, ⟨hα1, hβ1, hγ1⟩, hα_neg1, hzero_all, hWq, hL4_aff⟩

/-! ### Part 5C: Characteristic-3 Universal Field-Action Extraction & Headlines #7, #8, #9 -/

/-- Helper: in any field `K`, for `v1, v2, v3 : Vec3 K` and fixed scalars, the set of `s : Kˣ`
where a linear-in-`s` combination `u + s • w` with `Q3 w ≠ 0` becomes isotropic has card ≤ 2. -/
private lemma card_units_iso_linear_le_two
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (u w : Vec3 K) (hqw : Q3 w ≠ 0) :
    (Finset.univ.filter (fun s : Kˣ => Q3 (vadd u (vsmul s.1 w)) = 0)).card ≤ 2 := by
  let B := Finset.univ.filter (fun s : Kˣ => Q3 (vadd u (vsmul s.1 w)) = 0)
  let R := Finset.univ.filter (fun x : K => Q3 w * x ^ 2 + (2 * dot3 u w) * x + Q3 u = 0)
  have hR : R.card ≤ 2 := card_quad_roots_le_two Finset.univ hqw
  refine le_trans ?_ hR
  refine Finset.card_le_card_of_injOn (fun s : Kˣ => s.1) ?_ (fun _ _ _ _ h => Units.ext h)
  intro s hs
  have h0 : Q3 (vadd u (vsmul s.1 w)) = 0 := (Finset.mem_filter.mp hs).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [Q3_vadd, dot3_vsmul_right, Q3_vsmul] at h0
  linear_combination h0

/-- **Headline Theorem 7 (`symPG2_char3_optimal_code_forces_field_action`):**
For EVERY finite field `K` of characteristic `3` with `9 ≤ Fintype.card K`, EVERY finite nonempty
alphabet `S`, and EVERY locally recoverable code `C` on `symPG2Graph K` attaining the universal
nonlinear ceiling `C.card = (Fintype.card S) ^ ((Fintype.card K)^2 - 3)`, there exist:
- an `AddCommGroup S` of exponent `3` (`∀ x : S, x + x + x = 0`),
- a multiplicative group action `α : Kˣ →* Equiv.Perm S` fixing `0` (`∀ u, α u 0 = 0`),
  acting fixed-point-freely on `S \ {0}` (`∀ u ≠ 1, ∀ x ≠ 0, α u x ≠ x`), and satisfying the
  exact affine field-addition law `α (1 + t) x = x + α t x` for all `t ∈ Kˣ \ {-1}`, and
- an integer `d : ℕ` such that `Fintype.card S = (Fintype.card K) ^ d`! -/
theorem symPG2_char3_optimal_code_forces_field_action
    {K : Type*} [Field K] [CharP K 3] [Fintype K] [DecidableEq K]
    (hK9 : 9 ≤ Fintype.card K)
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (C : Finset (NonIsoPt K → S))
    (hrec : IsRecoverableCode (symPG2Graph K) C)
    (hcard : C.card = (Fintype.card S) ^ ((Fintype.card K) ^ 2 - 3)) :
    ∃ (inst : AddCommGroup S) (α : Kˣ →* Equiv.Perm S) (d : ℕ),
      letI := inst
      (∀ x : S, x + x + x = 0) ∧
      (∀ u : Kˣ, α u 0 = 0) ∧
      (∀ u : Kˣ, u ≠ 1 → ∀ x : S, x ≠ 0 → α u x ≠ x) ∧
      (∀ (t : Kˣ) (ht1 : (1 : K) + t.1 ≠ 0) (x : S),
        α (Units.mk0 (1 + t.1) ht1) x = x + α t x) ∧
      Fintype.card S = (Fintype.card K) ^ d := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_char3
  have h3 : (3 : K) = 0 := char3_three_eq_zero
  have hchar : ringChar K ≠ 2 := ringChar_ne_two_of_two_ne_zero h2
  by_cases hS1 : Fintype.card S = 1
  · -- Degenerate alphabet `|S| = 1`: `d = 0`, trivial group and trivial action!
    have hsub : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rcases ‹Nonempty S› with ⟨s0⟩
    let inst : AddCommGroup S :=
      { add := fun _ _ => s0
        add_assoc := fun _ _ _ => rfl
        zero := s0
        zero_add := fun a => hsub.elim s0 a
        add_zero := fun a => hsub.elim s0 a
        nsmul := fun _ _ => s0
        nsmul_zero := fun _ => rfl
        nsmul_succ := fun _ _ => rfl
        neg := fun _ => s0
        zsmul := fun _ _ => s0
        zsmul_zero' := fun _ => rfl
        zsmul_succ' := fun _ _ => rfl
        zsmul_neg' := fun _ _ => rfl
        neg_add_cancel := fun _ => rfl
        add_comm := fun _ _ => rfl }
    refine ⟨inst, 1, 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro _; rfl
    · intro _; rfl
    · intro _ _ x hx; exact absurd (hsub.elim x s0) hx
    · intro _ _ _; exact hsub.elim _ _
    · rw [hS1, pow_zero]
  · -- Nontrivial alphabet `2 ≤ |S|`: full nonlinear extraction!
    have hS2 : 2 ≤ Fintype.card S := by
      have : 0 < Fintype.card S := Fintype.card_pos; omega
    have hspec : SymPG2PolarSpec K C :=
      symPG2_optimal_code_to_polarSpec hchar (by omega) hS2 C hrec hcard
        (fun h hh _ _ hne => symPG2_pair_eq_two_char3 hK9 hh hne)
    -- Split `|K| = 9` vs `13 ≤ |K|` (`3^r ≥ 27`)!
    have h9_or_13 : Fintype.card K = 9 ∨ 13 ≤ Fintype.card K := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      rcases FiniteField.card K 3 with ⟨r, _, hcardK⟩
      rw [hcardK] at hK9 ⊢
      have hr : 2 ≤ (r : ℕ) := by
        by_contra hlt; push Not at hlt
        have : 3 ^ (r : ℕ) ≤ 3 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      by_cases hr2 : (r : ℕ) = 2
      · left; rw [hr2]; norm_num
      · right; exact le_trans (by norm_num : 13 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
    -- Unified helper: given `(inst, α_eq, β_eq, γ_eq)` from a SuperFrame with `L_5` passant + multiplicativity!
    have hfinish : ∀ (inst : AddCommGroup S) (α_eq : Kˣ → (S ≃ S)),
        letI := inst
        (∀ x : S, α_eq (-1) x = -x) →
        (∀ u : Kˣ, α_eq u 0 = 0) →
        (∀ (t : Kˣ) (ht1 : (1 : K) + t.1 ≠ 0) (x : S),
          α_eq (Units.mk0 (1 + t.1) ht1) x = x + α_eq t x) →
        (∀ a t : Kˣ, ∀ x : S, α_eq (a * t) x = α_eq a (α_eq t x)) →
        (α_eq 1 = Equiv.refl S) →
        ∃ (inst' : AddCommGroup S) (α : Kˣ →* Equiv.Perm S) (d : ℕ),
          letI := inst'
          (∀ x : S, x + x + x = 0) ∧
          (∀ u : Kˣ, α u 0 = 0) ∧
          (∀ u : Kˣ, u ≠ 1 → ∀ x : S, x ≠ 0 → α u x ≠ x) ∧
          (∀ (t : Kˣ) (ht1 : (1 : K) + t.1 ≠ 0) (x : S),
            α (Units.mk0 (1 + t.1) ht1) x = x + α t x) ∧
          Fintype.card S = (Fintype.card K) ^ d := by
      intro inst α_eq hneg1 h0 haff hmul h1
      let := inst
      let α : Kˣ →* Equiv.Perm S :=
        { toFun := α_eq
          map_one' := h1
          map_mul' := fun a t => by ext x; exact hmul a t x }
      -- Exponent 3: `t = 1` in `haff` gives `-x = α (-1) x = x + α 1 x = x + x`, so `x + x + x = 0`!
      have hexp3 : ∀ x : S, x + x + x = 0 := fun x => by
        have h11 : (1 : K) + (1 : Kˣ).1 = (-1 : Kˣ).1 := by
          change (1 : K) + 1 = -1; linear_combination h3
        have h11_ne : (1 : K) + (1 : Kˣ).1 ≠ 0 := by rw [h11]; exact (-1 : Kˣ).ne_zero
        have hstep := haff 1 h11_ne x
        have hu_eq : Units.mk0 ((1 : K) + (1 : Kˣ).1) h11_ne = -1 := Units.ext h11
        rw [hu_eq, hneg1, h1, Equiv.refl_apply] at hstep
        -- `hstep : -x = x + x`!
        calc x + x + x = -x + x := by rw [← hstep]
          _ = 0 := neg_add_cancel x
      -- Fixed-point-free on `S \ {0}`!
      have hfpf : ∀ u : Kˣ, u ≠ 1 → ∀ x : S, x ≠ 0 → α u x ≠ x := by
        intro u hu1 x hx hfix
        have hneg_u : α (-u) x = -x := by
          have : -u = (-1 : Kˣ) * u := by ext; simp
          rw [this, map_mul, Equiv.Perm.mul_apply, hfix]; exact hneg1 x
        have h1nu : (1 : K) + (-u).1 ≠ 0 := by
          intro h0'; apply hu1; apply Units.ext
          change u.1 = 1; have : (1 : K) + (-u.1) = 0 := h0'; linear_combination -this
        have hstep := haff (-u) h1nu x
        rw [show α_eq (-u) x = α (-u) x from rfl, hneg_u, add_neg_cancel] at hstep
        have h0_eq : α_eq (Units.mk0 (1 + (-u).1) h1nu) x = α_eq (Units.mk0 (1 + (-u).1) h1nu) 0 := by
          rw [hstep, h0]
        exact hx ((α_eq (Units.mk0 (1 + (-u).1) h1nu)).injective h0_eq)
      -- Cardinality forcing: `|S| = 3^m` and `(3^r - 1) ∣ (3^m - 1)` ⟹ `r ∣ m` ⟹ `|S| = |K|^d`!
      have h3x : ∀ x : S, 3 • x = 0 := fun x => by
        rw [show 3 • x = x + x + x by simp [succ_nsmul]]; exact hexp3 x
      obtain ⟨m, hm⟩ := card_eq_prime_pow_of_nsmul_eq_zero Nat.prime_three h3x
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      obtain ⟨r, _, hK_eq⟩ := FiniteField.card K 3
      let S0 := {x : S // x ≠ 0}
      have hα0 : ∀ u : Kˣ, α u 0 = 0 := h0
      let act0 : Kˣ →* Equiv.Perm S0 :=
        { toFun := fun u =>
            { toFun := fun ⟨x, hx⟩ => ⟨α u x, fun h0' => hx ((α u).injective (by rw [h0', hα0]))⟩
              invFun := fun ⟨x, hx⟩ => ⟨(α u).symm x, fun h0' => hx (by
                have := congrArg (α u) h0'; rw [Equiv.apply_symm_apply, hα0] at this; exact this)⟩
              left_inv := fun ⟨x, _⟩ => Subtype.ext ((α u).symm_apply_apply x)
              right_inv := fun ⟨x, _⟩ => Subtype.ext ((α u).apply_symm_apply x) }
          map_one' := by ext ⟨x, _⟩; simp
          map_mul' := fun u v => by ext ⟨x, _⟩; simp }
      have hfree0 : ∀ u : Kˣ, u ≠ 1 → ∀ x : S0, act0 u x ≠ x := fun u hu ⟨x, hx⟩ hEq =>
        hfpf u hu x hx (congrArg Subtype.val hEq)
      have hdvd_raw : Fintype.card Kˣ ∣ Fintype.card S0 := card_group_dvd_of_free_action act0 hfree0
      have hcard_S0 : Fintype.card S0 = Fintype.card S - 1 := by
        have : Fintype.card S0 = (Finset.univ.erase (0 : S)).card := by
          rw [Fintype.card_subtype]
          congr 1; ext x; simp
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      rw [Fintype.card_units, hK_eq, hcard_S0, hm] at hdvd_raw
      obtain ⟨d, hd⟩ := dvd_of_pow_sub_one_dvd (by omega : 2 ≤ 3) r.pos hdvd_raw
      refine ⟨inst, α, d, hexp3, h0, hfpf, haff, ?_⟩
      rw [hm, hd, pow_mul, ← hK_eq]
    -- Now dispatch `|K| = 9` (L5 & L6 passant, 3-cond pigeonhole) vs `13 ≤ |K|` (L5 passant, 4-cond pigeonhole)!
    rcases h9_or_13 with hK_eq9 | hK13
    · obtain ⟨F, hL5, hL6⟩ := exists_superFrame_L5_L6_passant_card9 hK_eq9
      obtain ⟨inst, α, β, γ, ⟨hα1, hβ1, hγ1⟩, hneg1, h0_all, hWq, hL4_aff⟩ :=
        polarSpec_superFrame_extract h2 hS2 hspec F
      have hαγ : ∀ a : Kˣ, ∀ x : S, α a x = γ a x := fun a x => by
        have hqaa : Q3 (F.comb 1 a.1 a.1) ≠ 0 := by
          have : F.comb 1 a.1 a.1 = vadd (vsmul 1 F.v1) (vsmul a.1 (vadd F.v2 F.v3)) := by
            simp only [SuperFrame.comb, vadd, vsmul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
          rw [this]; exact Q3_lincomb_ne_zero_of_passant hL5 1 a.1 (Or.inl one_ne_zero)
        have h := hWq a a hqaa x
        rw [inv_mul_cancel, hβ1, Equiv.refl_apply] at h; exact h
      have hβα : ∀ a : Kˣ, ∀ x : S, β a⁻¹ x = α a x := fun a x => by
        have hqa1 : Q3 (F.comb 1 a.1 (1 : Kˣ).1) ≠ 0 := by
          have : F.comb 1 a.1 (1 : Kˣ).1 = vadd (vsmul a.1 F.v2) (vsmul 1 (vadd F.v1 F.v3)) := by
            simp only [SuperFrame.comb, vadd, vsmul, Units.val_one, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
          rw [this]; exact Q3_lincomb_ne_zero_of_passant hL6 a.1 1 (Or.inr one_ne_zero)
        have h := hWq a 1 hqa1 x
        rw [mul_one, hγ1, Equiv.refl_apply] at h; exact h.symm
      have hWq_α : ∀ (u v : Kˣ), Q3 (F.comb 1 u.1 v.1) ≠ 0 → ∀ x : S, α u x = α (u * v⁻¹) (α v x) := by
        intro u v hq x
        have h := hWq u v hq x
        have hinv : (u * v⁻¹)⁻¹ = u⁻¹ * v := by rw [mul_inv, inv_inv]
        rw [← hαγ v x, ← hinv, hβα (u * v⁻¹)] at h; exact h
      have hmul : ∀ a t : Kˣ, ∀ x : S, α (a * t) x = α a (α t x) := by
        intro a t x
        -- 3-condition pigeonhole on `Kˣ` (`6 < 8 = |Kˣ|`!):
        let B1 := Finset.univ.filter (fun s : Kˣ => Q3 (vadd (F.comb 1 (a * t).1 0) (vsmul s.1 F.v3)) = 0)
        let B2 := Finset.univ.filter (fun s : Kˣ => Q3 (vadd (F.comb 1 t.1 0) (vsmul s.1 F.v3)) = 0)
        let B3 := Finset.univ.filter (fun s : Kˣ => Q3 (vadd (F.comb 0 (a * t).1 t.1) (vsmul s.1 F.v1)) = 0)
        have hB1 : B1.card ≤ 2 := card_units_iso_linear_le_two _ F.v3 (Q3_ne_zero_of_int F.hv3_int)
        have hB2 : B2.card ≤ 2 := card_units_iso_linear_le_two _ F.v3 (Q3_ne_zero_of_int F.hv3_int)
        have hB3 : B3.card ≤ 2 := card_units_iso_linear_le_two _ F.v1 (Q3_ne_zero_of_int F.hv1_int)
        have hex : (Finset.univ \ (B1 ∪ B2 ∪ B3)).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hemp
          have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          have hu1 := Finset.card_union_le (B1 ∪ B2) B3
          have hu2 := Finset.card_union_le B1 B2
          have hc : (Finset.univ : Finset Kˣ).card = 8 := by rw [Finset.card_univ, Fintype.card_units, hK_eq9]
          omega
        rcases hex with ⟨s, hs⟩
        have hs_not := (Finset.mem_sdiff.mp hs).2
        have hq1 : Q3 (F.comb 1 (a * t).1 s.1) ≠ 0 := by
          have heq : F.comb 1 (a * t).1 s.1 = vadd (F.comb 1 (a * t).1 0) (vsmul s.1 F.v3) := by
            simp [SuperFrame.comb, vadd, vsmul]
          rw [heq]; intro h0; exact hs_not (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)))
        have hq2 : Q3 (F.comb 1 t.1 s.1) ≠ 0 := by
          have heq : F.comb 1 t.1 s.1 = vadd (F.comb 1 t.1 0) (vsmul s.1 F.v3) := by
            simp [SuperFrame.comb, vadd, vsmul]
          rw [heq]; intro h0; exact hs_not (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)))
        have hq3 : Q3 (F.comb 1 (a * t * s⁻¹).1 (t * s⁻¹).1) ≠ 0 := by
          have hsm : vadd (F.comb 0 (a * t).1 t.1) (vsmul s.1 F.v1) =
              vsmul s.1 (F.comb 1 (a * t * s⁻¹).1 (t * s⁻¹).1) := by
            simp only [SuperFrame.comb, vadd, vsmul, Units.val_mul, Units.val_inv_eq_inv_val, Prod.mk.injEq]
            have hs0 : s.1 ≠ 0 := s.ne_zero
            exact ⟨by field_simp [hs0]; ring, by field_simp [hs0]; ring, by field_simp [hs0]; ring⟩
          intro h0; apply hs_not; refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          rw [hsm, Q3_vsmul, h0, mul_zero]
        have h1 := hWq_α (a * t) s hq1 x
        have h2' := hWq_α (a * t * s⁻¹) (t * s⁻¹) hq3 (α s x)
        have h3' := hWq_α t s hq2 x
        have hsimp : (a * t * s⁻¹) * (t * s⁻¹)⁻¹ = a := by group
        rw [hsimp] at h2'
        rw [h1, h2', ← h3']
      exact hfinish inst α hneg1 (fun u => (h0_all u).1)
        (fun t ht1 x => by rw [hαγ _ x]; exact hL4_aff t ht1 x) hmul hα1
    · obtain ⟨F, hL5⟩ := exists_superFrame_L5_passant h2 (by omega)
      obtain ⟨inst, α, β, γ, ⟨hα1, hβ1, hγ1⟩, hneg1, h0_all, hWq, hL4_aff⟩ :=
        polarSpec_superFrame_extract h2 hS2 hspec F
      have hαγ : ∀ a : Kˣ, ∀ x : S, α a x = γ a x := fun a x => by
        have hqaa : Q3 (F.comb 1 a.1 a.1) ≠ 0 := by
          have : F.comb 1 a.1 a.1 = vadd (vsmul 1 F.v1) (vsmul a.1 (vadd F.v2 F.v3)) := by
            simp only [SuperFrame.comb, vadd, vsmul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
          rw [this]; exact Q3_lincomb_ne_zero_of_passant hL5 1 a.1 (Or.inl one_ne_zero)
        have h := hWq a a hqaa x
        rw [inv_mul_cancel, hβ1, Equiv.refl_apply] at h; exact h
      have hmul : ∀ a t : Kˣ, ∀ x : S, α (a * t) x = α a (α t x) := by
        intro a t x
        -- 4-condition pigeonhole on `Kˣ` (`8 < 12 ≤ |Kˣ|`!):
        let B1 := Finset.univ.filter (fun s : Kˣ => Q3 (vadd (F.comb 1 0 1) (vsmul s.1 F.v2)) = 0)
        let B2 := Finset.univ.filter (fun s : Kˣ => Q3 (vadd (F.comb 1 (a * t).1 0) (vsmul s.1 (vsmul t.1 F.v3))) = 0)
        let B3 := Finset.univ.filter (fun s : Kˣ => Q3 (vadd (F.comb 1 a.1 0) (vsmul s.1 F.v3)) = 0)
        let B4 := Finset.univ.filter (fun s : Kˣ => Q3 (vadd (F.comb 1 0 t.1) (vsmul s.1 (vsmul t.1 F.v2))) = 0)
        have hB1 : B1.card ≤ 2 := card_units_iso_linear_le_two _ F.v2 (Q3_ne_zero_of_int F.hv2_int)
        have hB2 : B2.card ≤ 2 := card_units_iso_linear_le_two _ (vsmul t.1 F.v3)
          (by rw [Q3_vsmul]; exact mul_ne_zero (mul_ne_zero t.ne_zero t.ne_zero) (Q3_ne_zero_of_int F.hv3_int))
        have hB3 : B3.card ≤ 2 := card_units_iso_linear_le_two _ F.v3 (Q3_ne_zero_of_int F.hv3_int)
        have hB4 : B4.card ≤ 2 := card_units_iso_linear_le_two _ (vsmul t.1 F.v2)
          (by rw [Q3_vsmul]; exact mul_ne_zero (mul_ne_zero t.ne_zero t.ne_zero) (Q3_ne_zero_of_int F.hv2_int))
        have hex : (Finset.univ \ ((B1 ∪ B2) ∪ (B3 ∪ B4))).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hemp
          have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          have hu0 := Finset.card_union_le (B1 ∪ B2) (B3 ∪ B4)
          have hu1 := Finset.card_union_le B1 B2
          have hu2 := Finset.card_union_le B3 B4
          have hc : 12 ≤ (Finset.univ : Finset Kˣ).card := by rw [Finset.card_univ, Fintype.card_units]; omega
          omega
        rcases hex with ⟨s, hs⟩
        have hs_not := (Finset.mem_sdiff.mp hs).2
        have hq1 : Q3 (F.comb 1 s.1 (1 : Kˣ).1) ≠ 0 := by
          have heq : F.comb 1 s.1 (1 : Kˣ).1 = vadd (F.comb 1 0 1) (vsmul s.1 F.v2) := by
            simp only [SuperFrame.comb, vadd, vsmul, Units.val_one, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
          rw [heq]; intro h0; exact hs_not (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)))
        have hq2 : Q3 (F.comb 1 (a * t).1 (s * t).1) ≠ 0 := by
          have heq : F.comb 1 (a * t).1 (s * t).1 = vadd (F.comb 1 (a * t).1 0) (vsmul s.1 (vsmul t.1 F.v3)) := by
            simp only [SuperFrame.comb, vadd, vsmul, Units.val_mul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
          rw [heq]; intro h0; exact hs_not (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)))
        have hq3 : Q3 (F.comb 1 a.1 s.1) ≠ 0 := by
          have heq : F.comb 1 a.1 s.1 = vadd (F.comb 1 a.1 0) (vsmul s.1 F.v3) := by
            simp only [SuperFrame.comb, vadd, vsmul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
          rw [heq]; intro h0; exact hs_not (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)))
        have hq4 : Q3 (F.comb 1 (s * t).1 t.1) ≠ 0 := by
          have heq : F.comb 1 (s * t).1 t.1 = vadd (F.comb 1 0 t.1) (vsmul s.1 (vsmul t.1 F.v2)) := by
            simp only [SuperFrame.comb, vadd, vsmul, Units.val_mul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
          rw [heq]; intro h0; exact hs_not (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)))
        -- 4-line chain:
        -- 1. `β s⁻¹ = α s` (from `hq1`)
        -- 2. `α (s * t) y = α s (α t y)` (from `hq4` + 1)
        -- 3. `α a y = β (a⁻¹ * s) (α s y)` (from `hq3`)
        -- 4. `α (a * t) x = β (a⁻¹ * s) (α (s * t) x) = β (a⁻¹ * s) (α s (α t x)) = α a (α t x)` (from `hq2` + 2 + 3)!
        have hstep1 : ∀ y : S, β s⁻¹ y = α s y := fun y => by
          have h := hWq s 1 hq1 y; rw [mul_one, hγ1, Equiv.refl_apply] at h; exact h.symm
        have hstep2 : ∀ y : S, α (s * t) y = α s (α t y) := fun y => by
          have h := hWq (s * t) t hq4 y
          have hsimp : (s * t)⁻¹ * t = s⁻¹ := by rw [mul_inv, mul_assoc, inv_mul_cancel, mul_one]
          rw [hsimp, hstep1, ← hαγ t y] at h; exact h
        have hstep3 : ∀ y : S, α a y = β (a⁻¹ * s) (α s y) := fun y => by
          have h := hWq a s hq3 y; rw [← hαγ s y] at h; exact h
        have hstep4 := hWq (a * t) (s * t) hq2 x
        have hsimp2 : (a * t)⁻¹ * (s * t) = a⁻¹ * s := by
          apply Units.ext; simp only [Units.val_mul, Units.val_inv_eq_inv_val]
          have ha0 : a.1 ≠ 0 := a.ne_zero
          have ht0 : t.1 ≠ 0 := t.ne_zero
          field_simp [ha0, ht0]
        rw [hsimp2, ← hαγ (s * t) x, hstep2 x, ← hstep3 (α t x)] at hstep4
        exact hstep4
      exact hfinish inst α hneg1 (fun u => (h0_all u).1)
        (fun t ht1 x => by rw [hαγ _ x]; exact hL4_aff t ht1 x) hmul hα1

/-- Transport an `IsRecoverableCode` along an alphabet equivalence `S₁ ≃ S₂`. -/
private lemma isRecoverableCode_transport_alphabet
    {V S₁ S₂ : Type*} [Fintype V] [DecidableEq V] [DecidableEq S₁] [DecidableEq S₂]
    {G : SimpleGraph V} {C₁ : Finset (V → S₁)}
    (hrec : IsRecoverableCode G C₁) (e : S₁ ≃ S₂) :
    ∃ C₂ : Finset (V → S₂), IsRecoverableCode G C₂ ∧ C₂.card = C₁.card := by
  let mapF : (V → S₁) → (V → S₂) := fun c v => e (c v)
  have hinj : Function.Injective mapF := fun c₁ c₂ h => by
    funext v; exact e.injective (congrFun h v)
  refine ⟨C₁.image mapF, ?_, Finset.card_image_of_injective C₁ hinj⟩
  intro v c₁ hc₁ c₂ hc₂ hag
  rcases Finset.mem_image.mp hc₁ with ⟨x₁, hx₁, rfl⟩
  rcases Finset.mem_image.mp hc₂ with ⟨x₂, hx₂, rfl⟩
  exact congrArg e (hrec v x₁ hx₁ x₂ hx₂ (fun u hu => e.injective (hag u hu)))

/-- **Headline Theorem 8 (`symPG2_char3_optimal_code_exists_iff_pow`):**
Exact if-and-only-if alphabet characterization for EVERY finite field `K` of characteristic `3`
with `9 ≤ Fintype.card K` and EVERY finite nonempty alphabet `S`:
an optimal nonlinear recoverable code on `symPG2Graph K` of size `|S| ^ (|K|^2 - 3)` exists
**if and only if** `∃ d : ℕ, Fintype.card S = (Fintype.card K) ^ d`! -/
theorem symPG2_char3_optimal_code_exists_iff_pow
    {K : Type*} [Field K] [CharP K 3] [Fintype K] [DecidableEq K]
    (hK9 : 9 ≤ Fintype.card K)
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] :
    (∃ C : Finset (NonIsoPt K → S),
      IsRecoverableCode (symPG2Graph K) C ∧
      C.card = (Fintype.card S) ^ ((Fintype.card K) ^ 2 - 3)) ↔
    (∃ d : ℕ, Fintype.card S = (Fintype.card K) ^ d) := by
  have hchar : ringChar K ≠ 2 := ringChar_ne_two_of_two_ne_zero two_ne_zero_of_char3
  constructor
  · rintro ⟨C, hrec, hcard⟩
    obtain ⟨_, _, d, _, _, _, _, hd⟩ := symPG2_char3_optimal_code_forces_field_action hK9 C hrec hcard
    exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩
    obtain ⟨C₁, hrec₁, hcard₁⟩ := symPG2Graph_linear_attainment K hchar d
    have hcard_eq : Fintype.card (Fin d → K) = Fintype.card S := by
      rw [Fintype.card_fun, Fintype.card_fin, hd]
    obtain ⟨C₂, hrec₂, hcard₂⟩ :=
      isRecoverableCode_transport_alphabet hrec₁ (Fintype.equivOfCardEq hcard_eq)
    refine ⟨C₂, hrec₂, ?_⟩
    rw [hcard₂, hcard₁, hcard_eq]

/-- **Headline Theorem 9a (`universal_char3_graph_arbitrary_period_oscillation`):**
For EVERY integer `r ≥ 2`, there exists an explicit `9 ^ r`-vertex simple undirected graph `G`
(`symPG2Graph (GaloisField 3 r)`) such that for EVERY `k : ℕ`, an optimal nonlinear locally
recoverable code over `Fin (3 ^ k)` attaining the universal ceiling `(3 ^ k) ^ (9 ^ r - 3)`
exists **if and only if `r ∣ k`**! -/
theorem universal_char3_graph_arbitrary_period_oscillation (r : ℕ) (hr : 2 ≤ r) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      Fintype.card V = 9 ^ r ∧
      ∀ k : ℕ,
        (∃ C : Finset (V → Fin (3 ^ k)),
          IsRecoverableCode G C ∧ C.card = (3 ^ k) ^ (9 ^ r - 3)) ↔ r ∣ k := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let K := GaloisField 3 r
  have hnc : Nat.card K = 3 ^ r := GaloisField.card 3 r (by omega)
  have hfin : Finite K := Nat.finite_of_card_ne_zero (by rw [hnc]; positivity)
  let : Fintype K := Fintype.ofFinite K
  have hK_card : Fintype.card K = 3 ^ r := by rw [Fintype.card_eq_nat_card, hnc]
  have hchar : ringChar K ≠ 2 := ringChar_ne_two_of_two_ne_zero two_ne_zero_of_char3
  have hK9 : 9 ≤ Fintype.card K := by
    rw [hK_card]; exact le_trans (by norm_num : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by omega) hr)
  have hV_card : Fintype.card (NonIsoPt K) = 9 ^ r := by
    rw [card_nonIsoPt K hchar, hK_card, ← pow_mul, mul_comm, pow_mul]; norm_num
  refine ⟨NonIsoPt K, inferInstance, inferInstance, symPG2Graph K, hV_card, fun k => ?_⟩
  have hpos : 0 < 3 ^ k := pow_pos (by omega) k
  have : Nonempty (Fin (3 ^ k)) := ⟨⟨0, hpos⟩⟩
  have hiff := symPG2_char3_optimal_code_exists_iff_pow (K := K) hK9 (S := Fin (3 ^ k))
  have hK2 : (Fintype.card K) ^ 2 = 9 ^ r := by
    rw [hK_card, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [Fintype.card_fin, hK2] at hiff
  rw [hiff]
  constructor
  · rintro ⟨d, hd⟩
    rw [hK_card, ← pow_mul] at hd
    exact ⟨d, Nat.pow_right_injective (by omega : 2 ≤ 3) hd⟩
  · rintro ⟨d, rfl⟩
    exact ⟨d, by rw [hK_card, ← pow_mul]⟩

/-- **Headline Theorem 9b (`symPG2_81v_separates_9_from_3`):**
Concrete 81-vertex separation (`symPG2Graph (GaloisField 3 2)`):
the universal ceiling is attained over `Fin 9` (`9^78`) and IMPOSSIBLE over `Fin 3` (`3^78`)! -/
theorem symPG2_81v_separates_9_from_3 :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      Fintype.card V = 81 ∧
      (∃ C : Finset (V → Fin 9), IsRecoverableCode G C ∧ C.card = 9 ^ 78) ∧
      ¬ (∃ C : Finset (V → Fin 3), IsRecoverableCode G C ∧ C.card = 3 ^ 78) := by
  obtain ⟨V, hF, hD, G, hV, hosc⟩ := universal_char3_graph_arbitrary_period_oscillation 2 (le_refl 2)
  refine ⟨V, hF, hD, G, by norm_num at hV; exact hV, ?_, ?_⟩
  · have h2 := (hosc 2).mpr (dvd_refl 2)
    norm_num at h2; exact h2
  · intro h1
    have hdvd : 2 ∣ 1 := (hosc 1).mp (by norm_num; exact h1)
    omega

end FieldActionExtraction

/-!
==============================================================================
SECTION 6 (Bonus): Exact 25-Vertex `𝔽₅` Rigidity (`symPG2_f5_25v_exists_iff_pow_five`)
==============================================================================
-/

section BonusZMod5

instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Uniform 2-step orthogonal-chain absorption helper in an orthogonal basis `(e0, e1, e2)` over
any odd-characteristic field `K`: absorbs `P_v`, `P_{c1}`, `P_{c2}` and extracts orthogonal
triangle `{t1, t2, t3}` to conclude `h {x, y} = 2`! -/
private lemma pair_eq_two_of_orth_chain
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0)
    {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    {x y : NonIsoPt K}
    {e0 e1 e2 : Vec3 K} {d0 d1 d2 : K}
    (h01 : dot3 e0 e1 = 0) (h02 : dot3 e0 e2 = 0) (h12 : dot3 e1 e2 = 0)
    (hq0 : Q3 e0 = d0) (hq1 : Q3 e1 = d1) (hq2 : Q3 e2 = d2)
    (xv yv uv vv wv a1v b1v c1v a2v b2v c2v t1v t2v t3v : Vec3 K)
    (hx_eq : ∃ s : K, s ≠ 0 ∧ x.1 = vsmul s (vadd (vadd (vsmul xv.1 e0) (vsmul xv.2.1 e1)) (vsmul xv.2.2 e2)))
    (hy_eq : ∃ s : K, s ≠ 0 ∧ y.1 = vsmul s (vadd (vadd (vsmul yv.1 e0) (vsmul yv.2.1 e1)) (vsmul yv.2.2 e2)))
    (hqu : diagDot d0 d1 d2 uv uv ≠ 0) (hqv : diagDot d0 d1 d2 vv vv ≠ 0)
    (hqw : diagDot d0 d1 d2 wv wv ≠ 0) (hqa1 : diagDot d0 d1 d2 a1v a1v ≠ 0)
    (hqb1 : diagDot d0 d1 d2 b1v b1v ≠ 0) (hqc1 : diagDot d0 d1 d2 c1v c1v ≠ 0)
    (hqa2 : diagDot d0 d1 d2 a2v a2v ≠ 0) (hqb2 : diagDot d0 d1 d2 b2v b2v ≠ 0)
    (hqc2 : diagDot d0 d1 d2 c2v c2v ≠ 0) (hqt1 : diagDot d0 d1 d2 t1v t1v ≠ 0)
    (hqt2 : diagDot d0 d1 d2 t2v t2v ≠ 0) (hqt3 : diagDot d0 d1 d2 t3v t3v ≠ 0)
    (hxu : diagDot d0 d1 d2 uv xv = 0) (hyv : diagDot d0 d1 d2 vv yv = 0)
    (huw : diagDot d0 d1 d2 uv wv = 0) (hvw : diagDot d0 d1 d2 vv wv = 0)
    (hyw : diagDot d0 d1 d2 yv wv = 0)
    (ha1b1 : diagDot d0 d1 d2 a1v b1v = 0) (hc1a1 : diagDot d0 d1 d2 c1v a1v = 0)
    (hc1b1 : diagDot d0 d1 d2 c1v b1v = 0)
    (ha1_in : diagDot d0 d1 d2 uv a1v = 0 ∨ diagDot d0 d1 d2 vv a1v = 0)
    (hb1_in : diagDot d0 d1 d2 uv b1v = 0 ∨ diagDot d0 d1 d2 vv b1v = 0)
    (ha2b2 : diagDot d0 d1 d2 a2v b2v = 0) (hc2a2 : diagDot d0 d1 d2 c2v a2v = 0)
    (hc2b2 : diagDot d0 d1 d2 c2v b2v = 0)
    (ha2_in : diagDot d0 d1 d2 uv a2v = 0 ∨ diagDot d0 d1 d2 vv a2v = 0 ∨ diagDot d0 d1 d2 c1v a2v = 0)
    (hb2_in : diagDot d0 d1 d2 uv b2v = 0 ∨ diagDot d0 d1 d2 vv b2v = 0 ∨ diagDot d0 d1 d2 c1v b2v = 0)
    (ht12 : diagDot d0 d1 d2 t1v t2v = 0) (ht13 : diagDot d0 d1 d2 t1v t3v = 0)
    (ht23 : diagDot d0 d1 d2 t2v t3v = 0)
    (ht1_in : diagDot d0 d1 d2 uv t1v = 0 ∨ diagDot d0 d1 d2 vv t1v = 0 ∨
      diagDot d0 d1 d2 c1v t1v = 0 ∨ diagDot d0 d1 d2 c2v t1v = 0)
    (ht2_in : diagDot d0 d1 d2 uv t2v = 0 ∨ diagDot d0 d1 d2 vv t2v = 0 ∨
      diagDot d0 d1 d2 c1v t2v = 0 ∨ diagDot d0 d1 d2 c2v t2v = 0)
    (ht3_in : diagDot d0 d1 d2 uv t3v = 0 ∨ diagDot d0 d1 d2 vv t3v = 0 ∨
      diagDot d0 d1 d2 c1v t3v = 0 ∨ diagDot d0 d1 d2 c2v t3v = 0) :
    h {x, y} = 2 := by
  let emb : Vec3 K → Vec3 K := fun p => vadd (vadd (vsmul p.1 e0) (vsmul p.2.1 e1)) (vsmul p.2.2 e2)
  have hemb_dot : ∀ p q : Vec3 K, dot3 (emb p) (emb q) = diagDot d0 d1 d2 p q := fun p q => by
    simp only [emb, diagDot, dot3_vadd_left, dot3_vadd_right, dot3_vsmul_left, dot3_vsmul_right,
      h01, h02, h12, dot3_comm e1 e0, dot3_comm e2 e0, dot3_comm e2 e1]
    have h0' : dot3 e0 e0 = d0 := hq0
    have h1' : dot3 e1 e1 = d1 := hq1
    have h2' : dot3 e2 e2 = d2 := hq2
    rw [h0', h1', h2']; ring
  have hemb_Q : ∀ p : Vec3 K, Q3 (emb p) = diagDot d0 d1 d2 p p := fun p => hemb_dot p p
  let mk (p : Vec3 K) (hp : diagDot d0 d1 d2 p p ≠ 0) : NonIsoPt K :=
    mkNonIso (emb p) (by rwa [hemb_Q])
  have hdot_mk : ∀ {p q : Vec3 K} (hp : diagDot d0 d1 d2 p p ≠ 0) (hq : diagDot d0 d1 d2 q q ≠ 0),
      diagDot d0 d1 d2 p q = 0 → dot3 (mk p hp).1 (mk q hq).1 = 0 := fun {p q} hp hq h0 => by
    obtain ⟨s1, _, h1⟩ := mkNonIso_spec (emb p) (by rwa [hemb_Q])
    obtain ⟨s2, _, h2'⟩ := mkNonIso_spec (emb q) (by rwa [hemb_Q])
    rw [h1, h2', dot3_vsmul_left, dot3_vsmul_right, hemb_dot, h0, mul_zero, mul_zero]
  let u := mk uv hqu; let v := mk vv hqv; let w := mk wv hqw
  let a1 := mk a1v hqa1; let b1 := mk b1v hqb1; let c1 := mk c1v hqc1
  let a2 := mk a2v hqa2; let b2 := mk b2v hqb2; let c2 := mk c2v hqc2
  let t1 := mk t1v hqt1; let t2 := mk t2v hqt2; let t3 := mk t3v hqt3
  have hxu' : dot3 u.1 x.1 = 0 := by
    obtain ⟨su, _, hu_sm⟩ := mkNonIso_spec (emb uv) (by rwa [hemb_Q])
    rcases hx_eq with ⟨sx, _, hx_sm⟩
    rw [hu_sm, hx_sm, dot3_vsmul_left, dot3_vsmul_right, hemb_dot, hxu, mul_zero, mul_zero]
  have hyv' : dot3 v.1 y.1 = 0 := by
    obtain ⟨sv, _, hv_sm⟩ := mkNonIso_spec (emb vv) (by rwa [hemb_Q])
    rcases hy_eq with ⟨sy, _, hy_sm⟩
    rw [hv_sm, hy_sm, dot3_vsmul_left, dot3_vsmul_right, hemb_dot, hyv, mul_zero, mul_zero]
  have hyw' : dot3 y.1 w.1 = 0 := by
    obtain ⟨sw, _, hw_sm⟩ := mkNonIso_spec (emb wv) (by rwa [hemb_Q])
    rcases hy_eq with ⟨sy, _, hy_sm⟩
    rw [hy_sm, hw_sm, dot3_vsmul_left, dot3_vsmul_right, hemb_dot, hyw, mul_zero, mul_zero]
  let S0 := insert y (polarLine u)
  let S1 := S0 ∪ polarLine v
  let S2 := S1 ∪ polarLine c1
  let S3 := S2 ∪ polarLine c2
  have hS1 : h S1 ≤ h S0 := hh.zero_cost_absorb_orth h2 (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem ((mem_polarLine_iff u w).mpr (hdot_mk hqu hqw huw)))
    hyw' hyv' (hdot_mk hqv hqw hvw)
  have hmem1 : ∀ {pv : Vec3 K} (hp : diagDot d0 d1 d2 pv pv ≠ 0),
      (diagDot d0 d1 d2 uv pv = 0 ∨ diagDot d0 d1 d2 vv pv = 0) → mk pv hp ∈ S1 := by
    intro pv hp hdisj
    rcases hdisj with hu0 | hv0
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem ((mem_polarLine_iff u _).mpr (hdot_mk hqu hp hu0)))
    · exact Finset.mem_union_right _ ((mem_polarLine_iff v _).mpr (hdot_mk hqv hp hv0))
  have hS2 : h S2 ≤ h S1 := hh.zero_cost_absorb_orth h2
    (hmem1 hqa1 ha1_in) (hmem1 hqb1 hb1_in)
    (hdot_mk hqa1 hqb1 ha1b1) (hdot_mk hqc1 hqa1 hc1a1) (hdot_mk hqc1 hqb1 hc1b1)
  have hmem2 : ∀ {pv : Vec3 K} (hp : diagDot d0 d1 d2 pv pv ≠ 0),
      (diagDot d0 d1 d2 uv pv = 0 ∨ diagDot d0 d1 d2 vv pv = 0 ∨ diagDot d0 d1 d2 c1v pv = 0) → mk pv hp ∈ S2 := by
    intro pv hp hdisj
    rcases hdisj with hu0 | hv0 | hc0
    · exact Finset.mem_union_left _ (hmem1 hp (Or.inl hu0))
    · exact Finset.mem_union_left _ (hmem1 hp (Or.inr hv0))
    · exact Finset.mem_union_right _ ((mem_polarLine_iff c1 _).mpr (hdot_mk hqc1 hp hc0))
  have hS3 : h S3 ≤ h S2 := hh.zero_cost_absorb_orth h2
    (hmem2 hqa2 ha2_in) (hmem2 hqb2 hb2_in)
    (hdot_mk hqa2 hqb2 ha2b2) (hdot_mk hqc2 hqa2 hc2a2) (hdot_mk hqc2 hqb2 hc2b2)
  have hmem3 : ∀ {pv : Vec3 K} (hp : diagDot d0 d1 d2 pv pv ≠ 0),
      (diagDot d0 d1 d2 uv pv = 0 ∨ diagDot d0 d1 d2 vv pv = 0 ∨
        diagDot d0 d1 d2 c1v pv = 0 ∨ diagDot d0 d1 d2 c2v pv = 0) → mk pv hp ∈ S3 := by
    intro pv hp hdisj
    rcases hdisj with hu0 | hv0 | hc10 | hc20
    · exact Finset.mem_union_left _ (hmem2 hp (Or.inl hu0))
    · exact Finset.mem_union_left _ (hmem2 hp (Or.inr (Or.inl hv0)))
    · exact Finset.mem_union_left _ (hmem2 hp (Or.inr (Or.inr hc10)))
    · exact Finset.mem_union_right _ ((mem_polarLine_iff c2 _).mpr (hdot_mk hqc2 hp hc20))
  exact hh.pair_eq_two_of_tri_bound h2 hxu' (by linarith)
    (hmem3 hqt1 ht1_in) (hmem3 hqt2 ht2_in) (hmem3 hqt3 ht3_in)
    (hdot_mk hqt1 hqt2 ht12) (hdot_mk hqt1 hqt3 ht13) (hdot_mk hqt2 hqt3 ht23)

/-- Helper: every nonzero element of `ZMod 5` is either `r^2` (square) or `2 * r^2` (non-square). -/
private lemma zmod5_nz_decomp (z : ZMod 5) (hz : z ≠ 0) :
    (∃ r : ZMod 5, r ≠ 0 ∧ z = r * r) ∨ (∃ r : ZMod 5, r ≠ 0 ∧ z = 2 * (r * r)) := by
  fin_cases z
  · exact absurd rfl hz
  · left; exact ⟨1, by decide, by rfl⟩
  · right; exact ⟨1, by decide, by rfl⟩
  · right; exact ⟨2, by decide, by rfl⟩
  · left; exact ⟨2, by decide, by rfl⟩

/-- Closed-form orbit-reduced proof of `h {x, y} = 2` for ALL distinct `x ≠ y : NonIsoPt (ZMod 5)`
(uses ONLY the 8 verified orthogonal-basis witnesses + pure kernel `decide` on `(ZMod 5)^3` constants;
ZERO `native_decide`!). -/
private lemma symPG2_pair_eq_two_zmod5
    {h : Finset (NonIsoPt (ZMod 5)) → ℝ} (hh : IsSymPG2DualPoly (ZMod 5) h)
    {x y : NonIsoPt (ZMod 5)} (hxy_ne : x ≠ y) :
    h {x, y} = 2 := by
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  by_cases hxy : dot3 x.1 y.1 = 0
  · exact hh.orth_pair_eq_two hxy
  · -- Non-orthogonal pair `x ∦ y`: split on `Q3 (x × y) ≠ 0` vs `= 0`!
    by_cases hqw0 : Q3 (cross3 x.1 y.1) ≠ 0
    · -- Case 1: `w0 = x × y` non-isotropic! Normalize orthogonal basis `(f0, f1, f2)` to `d ∈ {(1,1,1),(2,2,1),(2,1,2),(1,2,2)}`!
      let w0 := cross3 x.1 y.1
      have hxw0 : dot3 x.1 w0 = 0 := dot3_cross3_left _ _
      have hyw0 : dot3 y.1 w0 = 0 := dot3_cross3_right _ _
      -- Normalize `f0 ∝ x.1` (`Q3 f0 = d0 ∈ {1, 2}`) and `f2 ∝ w0` (`Q3 f2 = d2 ∈ {1, 2}`)!
      have hnorm : ∀ v : Vec3 (ZMod 5), Q3 v ≠ 0 →
          ∃ (d r : ZMod 5), (d = 1 ∨ d = 2) ∧ r ≠ 0 ∧ Q3 (vsmul r v) = d := fun v hv => by
        rcases zmod5_nz_decomp (Q3 v) hv with ⟨s, hs, hq⟩ | ⟨s, hs, hq⟩
        · exact ⟨1, s⁻¹, Or.inl rfl, inv_ne_zero hs, by rw [Q3_vsmul, hq]; field_simp [hs]⟩
        · exact ⟨2, s⁻¹, Or.inr rfl, inv_ne_zero hs, by rw [Q3_vsmul, hq]; field_simp [hs]⟩
      obtain ⟨d0, r0, hd0_mem, hr0, hqf0⟩ := hnorm x.1 x.2.2
      obtain ⟨d2, r2, hd2_mem, hr2, hqf2⟩ := hnorm w0 hqw0
      let f0 := vsmul r0 x.1
      let f2 := vsmul r2 w0
      have hf02 : dot3 f0 f2 = 0 := by rw [dot3_vsmul_left, dot3_vsmul_right, hxw0, mul_zero, mul_zero]
      have hd0_ne : d0 ≠ 0 := by rcases hd0_mem with rfl | rfl <;> decide
      have hd2_ne : d2 ≠ 0 := by rcases hd2_mem with rfl | rfl <;> decide
      -- `f1_raw := cross3 f0 f2` has `Q3 f1_raw = d0 * d2`!
      let f1_raw := cross3 f0 f2
      have hqf1r : Q3 f1_raw = d0 * d2 := by rw [Q3_cross3_of_orth hf02, hqf0, hqf2]
      -- Scale `f1_raw` to `f1_0` with `Q3 f1_0 = d1 ∈ {1, 2}`:
      -- `d0 * d2 = 1 → d1 = 1` (`r1 = 1`); `d0 * d2 = 2 → d1 = 2` (`r1 = 1`); `d0 * d2 = 4 → d1 = 1` (`r1 = 2`)!
      obtain ⟨d1, r1, hd1_mem, hr1, hqf1_0⟩ := hnorm f1_raw (by rw [hqf1r]; exact mul_ne_zero hd0_ne hd2_ne)
      let f1_0 := vsmul r1 f1_raw
      have hd1_ne : d1 ≠ 0 := by rcases hd1_mem with rfl | rfl <;> decide
      have hf01_0 : dot3 f0 f1_0 = 0 := by rw [dot3_vsmul_right, dot3_cross3_left, mul_zero]
      have hf12_0 : dot3 f1_0 f2 = 0 := by rw [dot3_vsmul_left, dot3_comm, dot3_cross3_right, mul_zero]
      -- Expand `y.1 = p0 • f0 + p1 • f1_0` (`y · f2 = 0`)!
      have hyf2 : dot3 y.1 f2 = 0 := by rw [dot3_vsmul_right, hyw0, mul_zero]
      have hy_exp := orth_basis_expand hf01_0 hf02 hf12_0 (by rw [hqf0]; exact hd0_ne)
        (by rw [hqf1_0]; exact hd1_ne) (by rw [hqf2]; exact hd2_ne) y.1
      rw [hyf2, zero_div] at hy_exp
      set p0 := dot3 y.1 f0 / Q3 f0
      set p1 := dot3 y.1 f1_0 / Q3 f1_0
      have hp0 : p0 ≠ 0 := div_ne_zero (by dsimp only [f0]; rw [dot3_vsmul_right, dot3_comm]; exact mul_ne_zero hr0 hxy)
        (by rw [hqf0]; exact hd0_ne)
      have hp1 : p1 ≠ 0 := by
        intro hp10
        have hy_sm : y.1 = vsmul (p0 * r0) x.1 := by
          rw [hy_exp, hp10]; dsimp only [f0]
          rcases x.1 with ⟨a, b, c⟩; simp only [vadd, vsmul, zero_mul, add_zero, Prod.mk.injEq]
          exact ⟨by ring, by ring, by ring⟩
        exact hxy_ne (Subtype.ext (isPG2Rep_eq_of_smul x.2.1 y.2.1 hy_sm).1)
      set a0 := p1 / p0
      have ha0 : a0 ≠ 0 := div_ne_zero hp1 hp0
      -- Flip `f1 := ± f1_0` so `a ∈ {1, 2}`!
      let sgn : ZMod 5 := if (a0 = 1 ∨ a0 = 2) then 1 else -1
      let a : ZMod 5 := sgn * a0
      let f1 := vsmul sgn f1_0
      have hsgn2 : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> decide
      have ha_mem : a = 1 ∨ a = 2 := by
        have haux : ∀ z : ZMod 5, z ≠ 0 →
            (if z = 1 ∨ z = 2 then (1 : ZMod 5) else -1) * z = 1 ∨
            (if z = 1 ∨ z = 2 then (1 : ZMod 5) else -1) * z = 2 := by decide
        exact haux a0 ha0
      have hqf1 : Q3 f1 = d1 := by rw [Q3_vsmul, hsgn2, hqf1_0, one_mul]
      have hf01 : dot3 f0 f1 = 0 := by rw [dot3_vsmul_right, hf01_0, mul_zero]
      have hf12 : dot3 f1 f2 = 0 := by rw [dot3_vsmul_left, hf12_0, mul_zero]
      have hx_f : x.1 = vsmul r0⁻¹ (vadd (vadd (vsmul 1 f0) (vsmul 0 f1)) (vsmul 0 f2)) := by
        dsimp only [f0]; simp only [vadd, vsmul, zero_mul, add_zero, one_mul]
        exact Prod.ext (by field_simp [hr0]) (Prod.ext (by field_simp [hr0]) (by field_simp [hr0]))
      have hy_f : y.1 = vsmul p0 (vadd (vadd (vsmul 1 f0) (vsmul a f1)) (vsmul 0 f2)) := by
        rw [hy_exp]
        have hp1_eq : p1 = p0 * (a * sgn) := by
          dsimp only [a, a0]
          rw [show p0 * (sgn * (p1 / p0) * sgn) = (sgn * sgn) * (p0 * (p1 / p0)) by ring,
            hsgn2, one_mul, mul_div_cancel₀ _ hp0]
        rw [hp1_eq]; dsimp only [f1]
        simp only [vadd, vsmul, zero_mul, add_zero, one_mul, Prod.mk.injEq]
        exact ⟨by ring, by ring, by ring⟩
      -- Note `d1` is uniquely fixed by `(d0, d2)` (`r1^2 * (d0 * d2) = d1`) AND `d0 + a^2 * d1 ≠ 0` (since `Q3 y ≠ 0`)!
      have hd1_rel : r1 * r1 * (d0 * d2) = d1 := by rw [← hqf1r, ← Q3_vsmul]; exact hqf1_0
      have hqy_f : d0 + a * a * d1 ≠ 0 := by
        intro h0; apply y.2.2
        rw [hy_f, Q3_vsmul]
        have : Q3 (vadd (vadd (vsmul 1 f0) (vsmul a f1)) (vsmul 0 f2)) = d0 + a * a * d1 := by
          simp only [Q3, dot3_vadd_left, dot3_vadd_right, dot3_vsmul_left, dot3_vsmul_right,
            hf01, hf02, hf12, dot3_comm f1 f0, dot3_comm f2 f0, dot3_comm f2 f1]
          have h0' : dot3 f0 f0 = d0 := hqf0
          have h1' : dot3 f1 f1 = d1 := hqf1
          rw [h0', h1']; ring
        rw [this, h0, mul_zero]
      -- Dispatch the 6 valid `(d0, d1, d2, a)` orbits using our 6 verified witnesses!
      rcases hd0_mem with rfl | rfl <;> rcases hd1_mem with rfl | rfl <;>
        rcases hd2_mem with rfl | rfl <;> rcases ha_mem with ha_eq | ha_eq
      all_goals rw [ha_eq] at hy_f hqy_f
      · -- `(1, 1, 1), a = 1`
        exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 1, 0) (0, 1, 4) (1, 4, 2) (1, 4, 4)
          (1, 1, 1) (1, 3, 1) (1, 0, 4) (1, 2, 1) (1, 3, 3) (1, 1, 2) (1, 2, 3) (1, 1, 4) (0, 1, 1)
          ⟨r0⁻¹, inv_ne_zero hr0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd (by decide : (1 : ZMod 5) + 2 * 2 * 1 = 0) hqy_f
      · exfalso; fin_cases r1 <;> revert hd1_rel <;> decide
      · exfalso; fin_cases r1 <;> revert hd1_rel <;> decide
      · exfalso; fin_cases r1 <;> revert hd1_rel <;> decide
      · exfalso; fin_cases r1 <;> revert hd1_rel <;> decide
      · -- `(1, 2, 2), a = 1`
        exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 1, 0) (0, 1, 0) (1, 2, 0) (0, 0, 1)
          (1, 0, 1) (1, 1, 2) (1, 3, 2) (1, 0, 4) (1, 1, 3) (1, 3, 3) (1, 0, 0) (0, 1, 4) (0, 1, 1)
          ⟨r0⁻¹, inv_ne_zero hr0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- `(1, 2, 2), a = 2` (1-step: repeat `c2 = c1`)
        exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 2, 0) (0, 1, 0) (1, 1, 0) (0, 0, 1)
          (1, 0, 1) (1, 2, 2) (1, 4, 2) (1, 0, 1) (1, 2, 2) (1, 4, 2) (1, 0, 4) (1, 4, 3) (1, 2, 3)
          ⟨r0⁻¹, inv_ne_zero hr0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exfalso; fin_cases r1 <;> revert hd1_rel <;> decide
      · exfalso; fin_cases r1 <;> revert hd1_rel <;> decide
      · -- `(2, 1, 2), a = 1`
        exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 1, 0) (0, 1, 4) (1, 3, 3) (1, 3, 4)
          (1, 2, 1) (1, 2, 2) (1, 4, 0) (1, 2, 0) (1, 4, 2) (1, 4, 3) (1, 0, 0) (0, 1, 2) (0, 1, 1)
          ⟨r0⁻¹, inv_ne_zero hr0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- `(2, 1, 2), a = 2`
        exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 2, 0) (0, 1, 0) (1, 4, 0) (0, 0, 1)
          (1, 0, 1) (1, 2, 4) (1, 3, 4) (0, 1, 4) (1, 2, 1) (1, 1, 3) (1, 1, 0) (1, 3, 0) (0, 0, 1)
          ⟨r0⁻¹, inv_ne_zero hr0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- `(2, 2, 1), a = 1` (1-step: repeat `c2 = c1`)
        exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 1, 0) (0, 1, 4) (1, 4, 2) (1, 4, 3)
          (1, 0, 4) (1, 1, 2) (1, 2, 2) (1, 0, 4) (1, 1, 2) (1, 2, 2) (0, 1, 3) (1, 0, 0) (0, 1, 1)
          ⟨r0⁻¹, inv_ne_zero hr0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd (by decide : (2 : ZMod 5) + 2 * 2 * 2 = 0) hqy_f
      · exfalso; fin_cases r1 <;> revert hd1_rel <;> decide
      · exfalso; fin_cases r1 <;> revert hd1_rel <;> decide
    · -- Case 2: `Q3 (cross3 x.1 y.1) = 0` (`x × y` isotropic)!
      push Not at hqw0
      -- `x` MUST be exterior (since nonzero isotropic `x × y` is orthogonal to `x`)!
      have hx_ext : IsExterior x := by
        by_contra hx_int
        exact Q3_ne_zero_of_orth_interior hx_int (dot3_cross3_left x.1 y.1)
          (fun h0 => hxy_ne (nonIso_eq_iff_cross3_zero.mpr h0)) hqw0
      have hneg_sq : ∀ z : ZMod 5, IsSquare (-z) → IsSquare z := by
        rintro z ⟨r, hr⟩
        have h4 : (4 : ZMod 5) = -1 := by decide
        exact ⟨2 * r, by linear_combination -hr - r ^ 2 * h4⟩
      have hqx_sq : IsSquare (Q3 x.1) := hneg_sq _ hx_ext
      rcases hqx_sq with ⟨rx, hrx⟩
      have hrx0 : rx ≠ 0 := fun h => x.2.2 (by rw [hrx, h, mul_zero])
      -- Pick exterior `w1 ∈ polarLine x` (`N_ext(x) = (5 - 1)/2 = 2 > 0`)!
      have hex_w1 : ((polarLine x).filter (fun w => IsExterior w)).Nonempty := by
        apply Finset.card_pos.mp
        have hcnt := ((polarLine_counts h2 x).2 hx_ext).2.1
        have hc5 : Fintype.card (ZMod 5) = 5 := ZMod.card 5
        omega
      rcases hex_w1 with ⟨w1, hw1⟩
      rcases Finset.mem_filter.mp hw1 with ⟨hw1L, hw1E⟩
      have hxw1 : dot3 x.1 w1.1 = 0 := (mem_polarLine_iff x w1).mp hw1L
      rcases hneg_sq _ hw1E with ⟨r1, hr1⟩
      have hr10 : r1 ≠ 0 := fun h => w1.2.2 (by rw [hr1, h, mul_zero])
      let f0 := vsmul rx⁻¹ x.1
      let f1_0 := vsmul r1⁻¹ w1.1
      let f2_0 := cross3 f0 f1_0
      have hqf0 : Q3 f0 = 1 := by rw [Q3_vsmul, hrx]; field_simp [hrx0]
      have hqf1_0 : Q3 f1_0 = 1 := by rw [Q3_vsmul, hr1]; field_simp [hr10]
      have hf01_0 : dot3 f0 f1_0 = 0 := by rw [dot3_vsmul_left, dot3_vsmul_right, hxw1, mul_zero, mul_zero]
      have hqf2_0 : Q3 f2_0 = 1 := by rw [Q3_cross3_of_orth hf01_0, hqf0, hqf1_0, mul_one]
      have hf02_0 : dot3 f0 f2_0 = 0 := dot3_cross3_left _ _
      have hf12_0 : dot3 f1_0 f2_0 = 0 := dot3_cross3_right _ _
      -- Expand `y.1 = p0 • f0 + p1 • f1_0 + p2 • f2_0`!
      have hy_exp := orth_basis_expand hf01_0 hf02_0 hf12_0 (by rw [hqf0]; decide)
        (by rw [hqf1_0]; decide) (by rw [hqf2_0]; decide) y.1
      rw [hqf0, hqf1_0, hqf2_0, div_one, div_one, div_one] at hy_exp
      set p0 := dot3 y.1 f0; set p1 := dot3 y.1 f1_0; set p2 := dot3 y.1 f2_0
      have hp0 : p0 ≠ 0 := by dsimp only [p0, f0]; rw [dot3_vsmul_right, dot3_comm]; exact mul_ne_zero (inv_ne_zero hrx0) hxy
      set c1 := p1 / p0; set c2 := p2 / p0
      have hc_sq : c1 * c1 + c2 * c2 = 0 := by
        have hqy_e : Q3 y.1 = p0 * p0 + p1 * p1 + p2 * p2 := by
          conv_lhs => rw [hy_exp]
          simp only [Q3, dot3_vadd_left, dot3_vadd_right, dot3_vsmul_left, dot3_vsmul_right,
            hf01_0, hf02_0, hf12_0, dot3_comm f1_0 f0, dot3_comm f2_0 f0, dot3_comm f2_0 f1_0]
          have h0' : dot3 f0 f0 = 1 := hqf0
          have h1' : dot3 f1_0 f1_0 = 1 := hqf1_0
          have h2' : dot3 f2_0 f2_0 = 1 := hqf2_0
          rw [h0', h1', h2']; ring
        have hxy_p : dot3 x.1 y.1 = rx * p0 := by
          dsimp only [p0, f0]; rw [dot3_vsmul_right, dot3_comm]; field_simp [hrx0]
        have hcross_eq : Q3 x.1 * Q3 y.1 - dot3 x.1 y.1 ^ 2 = 0 := by rw [← Q3_cross3]; exact hqw0
        rw [hrx, hqy_e, hxy_p] at hcross_eq
        have hp12 : p1 * p1 + p2 * p2 = 0 := by
          have : rx * rx * (p1 * p1 + p2 * p2) = 0 := by linear_combination hcross_eq
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hrx0 hrx0)
        dsimp only [c1, c2]; field_simp [hp0]; linear_combination hp12
      have hc1_ne : c1 ≠ 0 := by
        intro hc10
        have hc20 : c2 = 0 := by rw [hc10] at hc_sq; exact (mul_eq_zero.mp (by linear_combination hc_sq)).elim id id
        have hp10 : p1 = 0 := (div_eq_zero_iff.mp hc10).resolve_right hp0
        have hp20 : p2 = 0 := (div_eq_zero_iff.mp hc20).resolve_right hp0
        have hy_sm : y.1 = vsmul (p0 * rx⁻¹) x.1 := by
          rw [hy_exp, hp10, hp20]; dsimp only [f0]
          rcases x.1 with ⟨a, b, c⟩; simp only [vadd, vsmul, zero_mul, add_zero, Prod.mk.injEq]
          exact ⟨by ring, by ring, by ring⟩
        exact hxy_ne (Subtype.ext (isPG2Rep_eq_of_smul x.2.1 y.2.1 hy_sm).1)
      -- Flip signs `(s1, s2) ∈ {1, -1}²` so `c1' = s1 * c1 ∈ {1, 2}` and `c2' = s2 * c2 = 2 * c1'`!
      let s1 : ZMod 5 := if (c1 = 1 ∨ c1 = 2) then 1 else -1
      let c : ZMod 5 := s1 * c1
      have hs1_sq : s1 * s1 = 1 := by dsimp only [s1]; split_ifs <;> decide
      have hc_mem : c = 1 ∨ c = 2 := by
        have haux : ∀ z : ZMod 5, z ≠ 0 →
            (if z = 1 ∨ z = 2 then (1 : ZMod 5) else -1) * z = 1 ∨
            (if z = 1 ∨ z = 2 then (1 : ZMod 5) else -1) * z = 2 := by decide
        exact haux c1 hc1_ne
      have hc2_cases : c2 = 2 * c ∨ c2 = -(2 * c) := by
        have hsq' : c2 * c2 = (2 * c) * (2 * c) := by
          dsimp only [c]
          have h4 : (4 : ZMod 5) = -1 := by decide
          calc c2 * c2 = -(c1 * c1) := by linear_combination hc_sq
            _ = (-1) * (c1 * c1) := by ring
            _ = 4 * ((s1 * s1) * (c1 * c1)) := by rw [← h4, hs1_sq, one_mul]
            _ = (2 * (s1 * c1)) * (2 * (s1 * c1)) := by ring
        have hfac : (c2 - 2 * c) * (c2 + 2 * c) = 0 := by linear_combination hsq'
        rcases mul_eq_zero.mp hfac with h | h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h)
      let s2 : ZMod 5 := if c2 = 2 * c then 1 else -1
      have hs2_sq : s2 * s2 = 1 := by dsimp only [s2]; split_ifs <;> decide
      have hs2_c2 : s2 * c2 = 2 * c := by
        dsimp only [s2]; split_ifs with h
        · rw [one_mul, h]
        · rw [hc2_cases.resolve_left h]; ring
      let f1 := vsmul s1 f1_0
      let f2 := vsmul s2 f2_0
      have hqf1 : Q3 f1 = 1 := by rw [Q3_vsmul, hs1_sq, hqf1_0, one_mul]
      have hqf2 : Q3 f2 = 1 := by rw [Q3_vsmul, hs2_sq, hqf2_0, one_mul]
      have hf01 : dot3 f0 f1 = 0 := by rw [dot3_vsmul_right, hf01_0, mul_zero]
      have hf02 : dot3 f0 f2 = 0 := by rw [dot3_vsmul_right, hf02_0, mul_zero]
      have hf12 : dot3 f1 f2 = 0 := by rw [dot3_vsmul_left, dot3_vsmul_right, hf12_0, mul_zero, mul_zero]
      have hx_f : x.1 = vsmul rx (vadd (vadd (vsmul 1 f0) (vsmul 0 f1)) (vsmul 0 f2)) := by
        dsimp only [f0]; simp only [vadd, vsmul, zero_mul, add_zero, one_mul]
        exact Prod.ext (by field_simp [hrx0]) (Prod.ext (by field_simp [hrx0]) (by field_simp [hrx0]))
      have hy_f : y.1 = vsmul p0 (vadd (vadd (vsmul 1 f0) (vsmul c f1)) (vsmul (2 * c) f2)) := by
        rw [hy_exp]
        have hp1_eq : p1 = p0 * (c * s1) := by
          dsimp only [c, c1]
          rw [show p0 * (s1 * (p1 / p0) * s1) = (s1 * s1) * (p0 * (p1 / p0)) by ring,
            hs1_sq, one_mul, mul_div_cancel₀ _ hp0]
        have hp2_eq : p2 = p0 * ((2 * c) * s2) := by
          rw [← hs2_c2]; dsimp only [c2]
          rw [show p0 * (s2 * (p2 / p0) * s2) = (s2 * s2) * (p0 * (p2 / p0)) by ring,
            hs2_sq, one_mul, mul_div_cancel₀ _ hp0]
        rw [hp1_eq, hp2_eq]; dsimp only [f1, f2]
        simp only [vadd, vsmul, one_mul, Prod.mk.injEq]
        exact ⟨by ring, by ring, by ring⟩
      rcases hc_mem with hc_eq | hc_eq
      · -- `iso c = 1`: `y = (1, 1, 2)`
        rw [hc_eq, show (2 : ZMod 5) * 1 = 2 by decide] at hy_f
        exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 1, 2) (0, 0, 1) (1, 1, 4) (1, 4, 0)
          (0, 1, 0) (1, 0, 1) (1, 0, 4) (1, 1, 2) (1, 2, 1) (1, 3, 3) (0, 1, 4) (1, 0, 0) (0, 1, 1)
          ⟨rx, hrx0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- `iso c = 2`: `y = (1, 2, 4)` (1-step: repeat `c2 = c1`)
        rw [hc_eq, show (2 : ZMod 5) * 2 = 4 by decide] at hy_f
        exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 2, 4) (0, 1, 4) (1, 0, 1) (1, 4, 4)
          (1, 0, 4) (1, 1, 1) (1, 3, 1) (1, 0, 4) (1, 1, 1) (1, 3, 1) (1, 2, 3) (1, 1, 4) (0, 1, 1)
          ⟨rx, hrx0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Explicit Double-Interior Passant `SuperFrame` in `PG(2, ZMod 5)`. -/
private def superFrameZMod5 : SuperFrame (ZMod 5) where
  v1 := (0, 1, 1)
  v2 := (1, 0, 1)
  v3 := (2, 2, 0)
  u4 := (1, 1, 0)
  hdet := by decide
  hv1_int := by rintro ⟨r, hr⟩; fin_cases r <;> revert hr <;> decide
  hv2_int := by rintro ⟨r, hr⟩; fin_cases r <;> revert hr <;> decide
  hv3_int := by rintro ⟨r, hr⟩; fin_cases r <;> revert hr <;> decide
  hu4_int := by rintro ⟨r, hr⟩; fin_cases r <;> revert hr <;> decide
  h12_int := by rintro ⟨r, hr⟩; fin_cases r <;> revert hr <;> decide
  h23_int := by rintro ⟨r, hr⟩; fin_cases r <;> revert hr <;> decide
  h13_int := by rintro ⟨r, hr⟩; fin_cases r <;> revert hr <;> decide
  hu4_v1 := by decide
  hu4_v2 := by decide
  hu4_v3 := by decide
  hR_nz := by decide

/-- **Bonus Headline Theorem 10 (`symPG2_f5_25v_exists_iff_pow_five`):**
On the explicit **25-vertex** simple undirected graph `symPG2Graph (ZMod 5)`, for EVERY finite
nonempty alphabet `S`, an optimal nonlinear locally recoverable code of size `(Fintype.card S) ^ 22`
exists **if and only if** `∃ d : ℕ, Fintype.card S = 5 ^ d`! -/
theorem symPG2_f5_25v_exists_iff_pow_five
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] :
    (∃ C : Finset (NonIsoPt (ZMod 5) → S),
      IsRecoverableCode (symPG2Graph (ZMod 5)) C ∧
      C.card = (Fintype.card S) ^ 22) ↔
    (∃ d : ℕ, Fintype.card S = 5 ^ d) := by
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have hchar : ringChar (ZMod 5) ≠ 2 := ringChar_ne_two_of_two_ne_zero h2
  have hcard5 : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  constructor
  · rintro ⟨C, hrec, hcard⟩
    by_cases hS1 : Fintype.card S = 1
    · exact ⟨0, by rw [hS1, pow_zero]⟩
    · have hS2 : 2 ≤ Fintype.card S := by
        have : 0 < Fintype.card S := Fintype.card_pos; omega
      have hcard' : C.card = (Fintype.card S) ^ ((Fintype.card (ZMod 5)) ^ 2 - 3) := by
        rw [hcard5]; exact hcard
      have hspec : SymPG2PolarSpec (ZMod 5) C :=
        symPG2_optimal_code_to_polarSpec hchar (by rw [hcard5]) hS2 C hrec hcard'
          (fun h hh _ _ hne => symPG2_pair_eq_two_zmod5 hh hne)
      obtain ⟨inst, α, β, γ, ⟨hα1, hβ1, _⟩, hneg1, _, hWq, hL4_aff⟩ :=
        polarSpec_superFrame_extract h2 hS2 hspec superFrameZMod5
      let := inst
      -- Units `u1=1, u2=2, u3=3, u4=4=-1` in `(ZMod 5)ˣ`!
      let u1 : (ZMod 5)ˣ := 1
      let u2 : (ZMod 5)ˣ := Units.mk0 2 (by decide)
      let u3 : (ZMod 5)ˣ := Units.mk0 3 (by decide)
      let u4 : (ZMod 5)ˣ := -1
      -- The 5 verified `W_5` pairs `(1,2), (1,3), (3,3), (3,4), (4,3)`!
      have hW12 : ∀ x : S, α u1 x = β (u1⁻¹ * u2) (γ u2 x) := hWq u1 u2 (by decide)
      have hW13 : ∀ x : S, α u1 x = β (u1⁻¹ * u3) (γ u3 x) := hWq u1 u3 (by decide)
      have hW33 : ∀ x : S, α u3 x = β (u3⁻¹ * u3) (γ u3 x) := hWq u3 u3 (by decide)
      have hW34 : ∀ x : S, α u3 x = β (u3⁻¹ * u4) (γ u4 x) := hWq u3 u4 (by decide)
      have hW43 : ∀ x : S, α u4 x = β (u4⁻¹ * u3) (γ u3 x) := hWq u4 u3 (by decide)
      -- 7-line proof of `5 • x = 0`!
      have hγ2 : ∀ x : S, γ u2 x = x + x := fun x => by
        have h11 : (1 : ZMod 5) + u1.1 ≠ 0 := by decide
        have hstep := hL4_aff u1 h11 x
        have heq : Units.mk0 ((1 : ZMod 5) + u1.1) h11 = u2 :=
          Units.ext (by simp only [Units.val_mk0, u1, u2, Units.val_one]; decide)
        rw [heq, hα1, Equiv.refl_apply] at hstep; exact hstep
      have hγ3 : ∀ x : S, γ u3 x = -x + -x := fun x => by
        have h1 : β u2 (γ u2 (-x)) = -x := by
          have h := hW12 (-x); rw [inv_one, one_mul, hα1, Equiv.refl_apply] at h; exact h.symm
        have h2' : β u2 (γ u3 x) = -x := by
          have hu : u4⁻¹ * u3 = u2 := by
            apply mul_left_cancel (a := u4)
            rw [← mul_assoc, mul_inv_cancel, one_mul]
            exact Units.ext (by simp only [u4, u3, u2, Units.val_mul, Units.val_mk0, Units.val_neg, Units.val_one]; decide)
          have h := hW43 x; rw [hu, hneg1] at h; exact h.symm
        have h3' : γ u3 x = γ u2 (-x) := (β u2).injective (h2'.trans h1.symm)
        rw [h3', hγ2]
      have hα3 : ∀ x : S, α u3 x = -x + -x := fun x => by
        have h := hW33 x; rw [inv_mul_cancel, hβ1, Equiv.refl_apply, hγ3] at h; exact h
      have hγ4 : ∀ x : S, γ u4 x = -x := fun x => by
        have h13 : (1 : ZMod 5) + u3.1 ≠ 0 := by decide
        have hstep := hL4_aff u3 h13 x
        have heq : Units.mk0 ((1 : ZMod 5) + u3.1) h13 = u4 :=
          Units.ext (by simp only [Units.val_mk0, u3, u4, Units.val_neg, Units.val_one]; decide)
        rw [heq, hα3] at hstep
        rw [hstep, ← add_assoc, add_neg_cancel, zero_add]
      have h5x : ∀ x : S, 5 • x = 0 := fun x => by
        have h1 : β u3 (γ u3 (α u3 x)) = α u3 x := by
          have h := hW13 (α u3 x); rw [inv_one, one_mul, hα1, Equiv.refl_apply] at h; exact h.symm
        have h2' : β u3 (-x) = α u3 x := by
          have hu : u3⁻¹ * u4 = u3 := by
            apply mul_left_cancel (a := u3)
            rw [← mul_assoc, mul_inv_cancel, one_mul]
            exact Units.ext (by simp only [u4, u3, Units.val_mul, Units.val_mk0, Units.val_neg, Units.val_one]; decide)
          have h := hW34 x; rw [hu, hγ4] at h; exact h.symm
        have h3' : γ u3 (α u3 x) = -x := (β u3).injective (h1.trans h2'.symm)
        rw [hγ3, hα3, neg_add, neg_neg] at h3'
        -- `h3' : (x + x) + (x + x) = -x`!
        have h5 : 5 • x = x + ((x + x) + (x + x)) := by
          simp only [succ_nsmul, zero_nsmul, zero_add]; abel
        rw [h5, h3', add_neg_cancel]
      exact card_eq_prime_pow_of_nsmul_eq_zero Nat.prime_five h5x
  · rintro ⟨d, hd⟩
    obtain ⟨C₁, hrec₁, hcard₁⟩ := symPG2Graph_linear_attainment (ZMod 5) hchar d
    have hcard_eq : Fintype.card (Fin d → ZMod 5) = Fintype.card S := by
      rw [Fintype.card_fun, Fintype.card_fin, hcard5, hd]
    obtain ⟨C₂, hrec₂, hcard₂⟩ :=
      isRecoverableCode_transport_alphabet hrec₁ (Fintype.equivOfCardEq hcard_eq)
    refine ⟨C₂, hrec₂, ?_⟩
    rw [hcard₂, hcard₁, hcard_eq, hcard5]; norm_num

end BonusZMod5

end UniversalOddGraphFields
end AgreementCalculus

