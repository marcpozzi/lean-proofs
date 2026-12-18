import Mathlib
import MathDiscovery.AgreementCalculus.UniversalOddGraphFields
import MathDiscovery.InformationForcedAlgebra.UniversalBinaryGraphFields

/-!
# Complete All-Characteristic Pure-Graph Finite-Field Forcing (`UniversalAllOddGraphFields`)

This module closes the remaining characteristic gap in `UniversalOddGraphFields.lean`
(which handled characteristic `3` for all `3^r ≥ 9` plus the bonus `q = 5` case), establishing
**complete, characteristic-free pure-graph finite-field forcing** for:

- **EVERY odd finite field** `K` with `5 ≤ Fintype.card K` (on `symPG2Graph K`, `q²` vertices,
  universal ceiling `|S|^(q² - 3)`), and
- **EVERY prime power** `q = p^r ≥ 4` (both `p = 2` via `UniversalBinaryGraphFields.ag3Graph`
  and odd `p ≥ 3` via `UniversalOddGraphFields.symPG2Graph`).
-/

namespace AgreementCalculus
namespace UniversalAllOddGraphFields

open Finset BigOperators Polynomial
open AgreementCalculus.UniversalOddGraphFields
open InformationForcedAlgebra.PureGraphF4Rigidity (IsRecoverableCode)
open InformationForcedAlgebra.UniversalBinaryGraphFields
  (AG3Pt ag3Graph ag3Graph_card_le_and_attainment ag3Graph_optimal_code_exists_iff_pow)

/-!
==============================================================================
SECTION 1: Odd-Field Euler Criterion, Conic Count & 14×15 Stepanov Theorem
==============================================================================
-/

section Stepanov14x15

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- In any odd-characteristic finite field `K`, `2 * ((|K| - 1) / 2) = |K| - 1`. -/
lemma two_mul_half_card_sub_one (h2 : (2 : K) ≠ 0) :
    2 * ((Fintype.card K - 1) / 2) = Fintype.card K - 1 := by
  have hodd : Odd (Fintype.card K) := card_odd_of_ringChar_ne_two (ringChar_ne_two_of_two_ne_zero h2)
  rcases hodd with ⟨k, hk⟩
  omega

omit [DecidableEq K] in
/-- In any finite field `K`, the cardinality `Fintype.card K` casts to `0 : K`. -/
lemma card_cast_eq_zero : ((Fintype.card K : ℕ) : K) = 0 := by
  have hp_pos : ringChar K ≠ 0 := by
    intro h0
    have hch0 : CharP K 0 := h0 ▸ ringChar.charP K
    have : CharZero K := CharP.charP_to_charZero K
    exact not_finite K
  have hprime : Nat.Prime (ringChar K) :=
    (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right hp_pos
  have : Fact (Nat.Prime (ringChar K)) := ⟨hprime⟩
  obtain ⟨r, _, hcard⟩ := FiniteField.card K (ringChar K)
  rw [hcard]
  have hdvd : ringChar K ∣ (ringChar K) ^ (r : ℕ) := dvd_pow_self _ r.pos.ne'
  exact (CharP.cast_eq_zero_iff K (ringChar K) _).mpr hdvd

/-- For any odd finite field `K`, `((Fintype.card K - 1) / 2 : K) = -(2⁻¹ : K)`. -/
lemma half_card_sub_one_cast (h2 : (2 : K) ≠ 0) :
    ((((Fintype.card K - 1) / 2 : ℕ) : K)) = -(2⁻¹ : K) := by
  have hq_pos : 1 ≤ Fintype.card K := Fintype.card_pos_iff.mpr ⟨0⟩
  have h2m : 2 * ((Fintype.card K - 1) / 2) + 1 = Fintype.card K := by
    have := two_mul_half_card_sub_one h2; omega
  have hcast : (2 : K) * (((Fintype.card K - 1) / 2 : ℕ) : K) + 1 = 0 := by
    have := congrArg (fun n : ℕ => (n : K)) h2m
    push_cast at this
    rw [this, card_cast_eq_zero]
  apply mul_left_cancel₀ h2
  rw [mul_neg, mul_inv_cancel₀ h2]
  linear_combination hcast

/-- **Euler's Criterion (Square Case):** For `u ≠ 0` in an odd finite field `K`,
`IsSquare u ↔ u ^ ((|K| - 1) / 2) = 1`. -/
lemma euler_criterion_isSquare (h2 : (2 : K) ≠ 0) {u : K} (hu : u ≠ 0) :
    IsSquare u ↔ u ^ ((Fintype.card K - 1) / 2) = 1 := by
  set m := (Fintype.card K - 1) / 2
  have h2m : 2 * m = Fintype.card K - 1 := two_mul_half_card_sub_one h2
  have hq_pos : 1 ≤ Fintype.card K := Fintype.card_pos_iff.mpr ⟨0⟩
  have hfermat : ∀ x : K, x ≠ 0 → x ^ (Fintype.card K - 1) = 1 := fun x hx => by
    have h1 : x ^ Fintype.card K = x := FiniteField.pow_card x
    have h2' : x * x ^ (Fintype.card K - 1) = x * 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hq_pos, h1, mul_one]
    exact mul_left_cancel₀ hx h2'
  constructor
  · rintro ⟨r, rfl⟩
    have hr : r ≠ 0 := fun h => hu (by rw [h, mul_zero])
    rw [← sq, ← pow_mul, h2m]
    exact hfermat r hr
  · intro hpow
    let sqs := Finset.univ.filter (fun x : K => x ≠ 0 ∧ IsSquare x)
    let roots := Finset.univ.filter (fun x : K => x ^ m = 1)
    have hsub : sqs ⊆ roots := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨_, hx0, ⟨r, rfl⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hr : r ≠ 0 := fun h => hx0 (by rw [h, mul_zero])
      rw [← sq, ← pow_mul, h2m]
      exact hfermat r hr
    have hsqs_card : sqs.card = m := by
      have h2s := card_nonzero_squares h2
      change 2 * sqs.card = Fintype.card K - 1 at h2s
      omega
    have hm_pos : 0 < m := by
      have hodd := card_odd_of_ringChar_ne_two (ringChar_ne_two_of_two_ne_zero h2)
      have h2c : 2 ≤ Fintype.card K := Fintype.one_lt_card
      rcases hodd with ⟨k, hk⟩
      omega
    have hroots_le : roots.card ≤ m := by
      let f : K[X] := X ^ m - 1
      have hf_ne : f ≠ 0 := by
        intro h0
        have h1 : f.coeff m = 0 := by rw [h0]; simp
        have h2' : f.coeff m = 1 := by
          simp [f, Polynomial.coeff_X_pow, Polynomial.coeff_one, hm_pos.ne']
        exact one_ne_zero (h2'.symm.trans h1)
      have hdeg : f.natDegree ≤ m := by
        calc f.natDegree ≤ max (X ^ m : K[X]).natDegree (1 : K[X]).natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ ≤ m := by simp
      have hsub_r : roots.val ⊆ f.roots := by
        intro x hx
        have hx' : x ^ m = 1 := (Finset.mem_filter.mp (Finset.mem_def.mpr hx)).2
        rw [Polynomial.mem_roots hf_ne, Polynomial.IsRoot, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, hx', sub_self]
      have hcard_r : roots.card ≤ f.roots.card :=
        Multiset.card_le_card ((Multiset.le_iff_subset roots.nodup).mpr hsub_r)
      exact le_trans hcard_r (le_trans (Polynomial.card_roots' f) hdeg)
    have heq_set : sqs = roots := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hu_mem : u ∈ sqs := by
      rw [heq_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpow⟩
    exact (Finset.mem_filter.mp hu_mem).2.2

/-- **Euler's Criterion (Non-Square Case):** For `u ≠ 0` in an odd finite field `K`,
`¬ IsSquare u ↔ u ^ ((|K| - 1) / 2) = -1`. -/
lemma euler_criterion_not_isSquare (h2 : (2 : K) ≠ 0) {u : K} (hu : u ≠ 0) :
    ¬ IsSquare u ↔ u ^ ((Fintype.card K - 1) / 2) = -1 := by
  set m := (Fintype.card K - 1) / 2
  have h2m : 2 * m = Fintype.card K - 1 := two_mul_half_card_sub_one h2
  have hq_pos : 1 ≤ Fintype.card K := Fintype.card_pos_iff.mpr ⟨0⟩
  have hsq1 : (u ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, h2m]
    have h1 : u ^ Fintype.card K = u := FiniteField.pow_card u
    have h2' : u * u ^ (Fintype.card K - 1) = u * 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hq_pos, h1, mul_one]
    exact mul_left_cancel₀ hu h2'
  have hfac : (u ^ m - 1) * (u ^ m + 1) = 0 := by linear_combination hsq1
  rw [euler_criterion_isSquare h2 hu]
  constructor
  · intro hne
    rcases mul_eq_zero.mp hfac with h1 | h2'
    · exact absurd (sub_eq_zero.mp h1) hne
    · exact eq_neg_of_add_eq_zero_left h2'
  · intro hm1 h1
    rw [h1] at hm1
    exact h2 (by linear_combination hm1)

/-- Elementary affine conic lower bound via `card_diagConic`:
for any quadratic `g(T) = cA * T^2 + cB * T + cC` over an odd finite field `K` with
`cA ≠ 0` and discriminant `Δ = cB^2 - 4 * cA * cC ≠ 0`, there are at least `|K| - 1`
affine solutions `(T, Y) ∈ K × K` to `Y^2 = cA * T^2 + cB * T + cC`. -/
lemma card_affine_quad_conic_ge (h2 : (2 : K) ≠ 0) {cA cB cC : K}
    (hA : cA ≠ 0) (hΔ : cB ^ 2 - 4 * cA * cC ≠ 0) :
    Fintype.card K - 1 ≤
      (Finset.univ.filter (fun p : K × K => p.2 ^ 2 = cA * p.1 ^ 2 + cB * p.1 + cC)).card := by
  set Δ := cB ^ 2 - 4 * cA * cC
  have h4A : -4 * cA ≠ 0 := by
    intro h0; apply hA
    have h4 : (-4 : K) ≠ 0 := fun h => h2 ((mul_eq_zero.mp (by linear_combination -h : (2 : K) * 2 = 0)).elim id id)
    exact (mul_eq_zero.mp h0).resolve_left h4
  have hnegΔ : -Δ ≠ 0 := neg_ne_zero.mpr hΔ
  let conic : Finset (PG2Pt K) :=
    Finset.univ.filter (fun p : PG2Pt K => 1 * p.1.1 ^ 2 + (-4 * cA) * p.1.2.1 ^ 2 + (-Δ) * p.1.2.2 ^ 2 = 0)
  have hconic_card : conic.card = Fintype.card K + 1 :=
    card_diagConic h2 one_ne_zero h4A hnegΔ
  let infPts := conic.filter (fun p : PG2Pt K => p.1.2.2 = 0)
  let affPts := conic.filter (fun p : PG2Pt K => p.1.2.2 ≠ 0)
  have hsplit : infPts.card + affPts.card = conic.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [infPts, affPts, Finset.mem_union, Finset.mem_filter]
      by_cases h : p.1.2.2 = 0 <;> simp [h]
    · rw [Finset.disjoint_left]; intro p h1 h2'
      exact (Finset.mem_filter.mp h2').2 (Finset.mem_filter.mp h1).2
  have hinf_le : infPts.card ≤ 2 := by
    let ySet := Finset.univ.filter (fun y : K => (-4 * cA) * y ^ 2 + 1 = 0)
    have hySet_le : ySet.card ≤ 2 := by
      let f : K[X] := Polynomial.C (-4 * cA) * X ^ 2 + 1
      have hf_ne : f ≠ 0 := by
        intro h0
        have h1 : f.coeff 2 = 0 := by rw [h0]; simp
        have h2' : f.coeff 2 = -4 * cA := by
          simp only [f, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_one]
          norm_num
        exact h4A (h2'.symm.trans h1)
      have hdeg : f.natDegree ≤ 2 := by
        calc f.natDegree ≤ max (Polynomial.C (-4 * cA) * X ^ 2 : K[X]).natDegree (1 : K[X]).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ 2 := by
              simp only [Polynomial.natDegree_one, max_le_iff, Nat.zero_le, and_true]
              exact le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add])
      have hsub : ySet.val ⊆ f.roots := by
        intro y hy
        have hy' : (-4 * cA) * y ^ 2 + 1 = 0 := (Finset.mem_filter.mp (Finset.mem_def.mpr hy)).2
        rw [Polynomial.mem_roots hf_ne, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        exact hy'
      exact le_trans (Multiset.card_le_card ((Multiset.le_iff_subset ySet.nodup).mpr hsub))
        (le_trans (Polynomial.card_roots' f) hdeg)
    refine le_trans ?_ hySet_le
    refine Finset.card_le_card_of_injOn (fun p : PG2Pt K => p.1.2.1) ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpC, hpz⟩
      have heq := (Finset.mem_filter.mp hpC).2
      rw [hpz] at heq
      have hx1 : p.1.1 = 1 := by
        rcases p.2 with h1 | ⟨h1, h2'⟩ | ⟨_, _, h3⟩
        · exact h1
        · exfalso; rw [h1, h2'] at heq; exact h4A (by linear_combination heq)
        · exfalso; exact one_ne_zero (h3.symm.trans hpz)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hx1] at heq; linear_combination heq
    · intro p1 hp1 p2 hp2 hyeq
      rcases Finset.mem_filter.mp hp1 with ⟨hp1C, hp1z⟩
      rcases Finset.mem_filter.mp hp2 with ⟨hp2C, hp2z⟩
      have hx1 : p1.1.1 = 1 := by
        have heq := (Finset.mem_filter.mp hp1C).2; rw [hp1z] at heq
        rcases p1.2 with h1 | ⟨h1, h2'⟩ | ⟨_, _, h3⟩
        · exact h1
        · exfalso; rw [h1, h2'] at heq; exact h4A (by linear_combination heq)
        · exfalso; exact one_ne_zero (h3.symm.trans hp1z)
      have hx2 : p2.1.1 = 1 := by
        have heq := (Finset.mem_filter.mp hp2C).2; rw [hp2z] at heq
        rcases p2.2 with h1 | ⟨h1, h2'⟩ | ⟨_, _, h3⟩
        · exact h1
        · exfalso; rw [h1, h2'] at heq; exact h4A (by linear_combination heq)
        · exfalso; exact one_ne_zero (h3.symm.trans hp2z)
      exact Subtype.ext (Prod.ext (hx1.trans hx2.symm) (Prod.ext hyeq (hp1z.trans hp2z.symm)))
  have h2A : 2 * cA ≠ 0 := mul_ne_zero h2 hA
  have haff_le : affPts.card ≤
      (Finset.univ.filter (fun p : K × K => p.2 ^ 2 = cA * p.1 ^ 2 + cB * p.1 + cC)).card := by
    refine Finset.card_le_card_of_injOn
      (fun p : PG2Pt K => ((p.1.1 / p.1.2.2 - cB) / (2 * cA), p.1.2.1 / p.1.2.2)) ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpC, hpz⟩
      have heq := (Finset.mem_filter.mp hpC).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      have hU : (p.1.1 / p.1.2.2) ^ 2 - 4 * cA * (p.1.2.1 / p.1.2.2) ^ 2 = Δ := by
        field_simp [hpz]
        linear_combination heq
      have h4id : 4 * cA * (cA * ((p.1.1 / p.1.2.2 - cB) / (2 * cA)) ^ 2 +
          cB * ((p.1.1 / p.1.2.2 - cB) / (2 * cA)) + cC) = (p.1.1 / p.1.2.2) ^ 2 - Δ := by
        change 4 * cA * (cA * ((p.1.1 / p.1.2.2 - cB) / (2 * cA)) ^ 2 +
          cB * ((p.1.1 / p.1.2.2 - cB) / (2 * cA)) + cC) = (p.1.1 / p.1.2.2) ^ 2 - (cB ^ 2 - 4 * cA * cC)
        field_simp [h2, hA]; ring
      have h4y : 4 * cA * (p.1.2.1 / p.1.2.2) ^ 2 = (p.1.1 / p.1.2.2) ^ 2 - Δ := by
        linear_combination -hU
      have h4A_pos : 4 * cA ≠ 0 := fun h0 => h4A (by linear_combination -h0)
      exact mul_left_cancel₀ h4A_pos (h4y.trans h4id.symm)
    · intro p1 hp1 p2 hp2 hEq
      have hp1z : p1.1.2.2 ≠ 0 := (Finset.mem_filter.mp hp1).2
      have hp2z : p2.1.2.2 ≠ 0 := (Finset.mem_filter.mp hp2).2
      have h1 : (p1.1.1 / p1.1.2.2 - cB) / (2 * cA) = (p2.1.1 / p2.1.2.2 - cB) / (2 * cA) :=
        congrArg Prod.fst hEq
      have h2' : p1.1.2.1 / p1.1.2.2 = p2.1.2.1 / p2.1.2.2 := congrArg Prod.snd hEq
      have hu : p1.1.1 / p1.1.2.2 = p2.1.1 / p2.1.2.2 := by
        have := congrArg (fun x => x * (2 * cA) + cB) h1
        rw [div_mul_cancel₀ _ h2A, div_mul_cancel₀ _ h2A] at this
        linear_combination this
      have hsm : p2.1 = vsmul (p2.1.2.2 / p1.1.2.2) p1.1 := by
        rcases p1 with ⟨⟨x1, y1, z1⟩, _⟩; rcases p2 with ⟨⟨x2, y2, z2⟩, _⟩
        dsimp only at hp1z hp2z hu h2' ⊢
        simp only [vsmul, Prod.mk.injEq]
        refine ⟨?_, ?_, ?_⟩
        · field_simp [hp1z, hp2z] at hu ⊢; linear_combination -hu
        · field_simp [hp1z, hp2z] at h2' ⊢; linear_combination -h2'
        · field_simp [hp1z]
      exact Subtype.ext (isPG2Rep_eq_of_smul p1.2 p2.2 hsm).1
  omega

/-- The 3-polar-line discriminant polynomial `g_z(T)` of degree `2` over `K`:
`g_z(T) = -4*ε * ((1 + z)*ε^2 * T^2 + (2 + z - z^2/4)*ε * T + 1)`. -/
noncomputable def stepanovGz (ε z : K) : K[X] :=
  Polynomial.C (-4 * ε ^ 3 * (1 + z)) * X ^ 2 +
    Polynomial.C (ε ^ 2 * (z ^ 2 - 4 * z - 8)) * X +
    Polynomial.C (-4 * ε)

omit [Fintype K] [DecidableEq K] in
/-- Evaluation formula for `stepanovGz ε z`. -/
lemma stepanovGz_eval (ε z T : K) :
    (stepanovGz ε z).eval T =
      (-4 * ε ^ 3 * (1 + z)) * T ^ 2 + (ε ^ 2 * (z ^ 2 - 4 * z - 8)) * T + (-4 * ε) := by
  simp [stepanovGz]

/-- Part 1 of the 14×15 first-derivative Stepanov bound:
for any odd finite field `K` (`13 ≤ |K|`) and any `ε ≠ 0`, `z ∉ {0, -1, 8}`,
the non-square set `S_-` of `h(T) = T * stepanovGz ε z T` plus the roots `Z` of `stepanovGz ε z`
satisfy `(1 + |Z|) + 2 * |S_-| ≤ 3 * ((|K| - 1) / 2) + 4`. -/
private lemma stepanov_14x15_root_bound
    (h2 : (2 : K) ≠ 0) (hK13 : 13 ≤ Fintype.card K)
    {ε z : K} (hε : ε ≠ 0) (hz0 : z ≠ 0) (hz1 : 1 + z ≠ 0) (hz8 : z ≠ 8) :
    (1 + (Finset.univ.filter (fun T : K => (stepanovGz ε z).eval T = 0)).card) +
      2 * (Finset.univ.filter (fun T : K =>
        (X * stepanovGz ε z).eval T ≠ 0 ∧
        ((X * stepanovGz ε z).eval T) ^ ((Fintype.card K - 1) / 2) = -1)).card ≤
      3 * ((Fintype.card K - 1) / 2) + 4 := by
  set q := Fintype.card K
  set m := (q - 1) / 2
  have h2m : 2 * m = q - 1 := two_mul_half_card_sub_one h2
  have hm6 : 6 ≤ m := by omega
  have h4ne : (-4 : K) ≠ 0 := fun h =>
    h2 ((mul_eq_zero.mp (by linear_combination -h : (2 : K) * 2 = 0)).elim id id)
  let g : K[X] := stepanovGz ε z
  let h : K[X] := X * g
  set cA : K := -4 * ε ^ 3 * (1 + z)
  set cB : K := ε ^ 2 * (z ^ 2 - 4 * z - 8)
  set cC : K := -4 * ε
  have hcA : cA ≠ 0 := mul_ne_zero (mul_ne_zero h4ne (pow_ne_zero 3 hε)) hz1
  have hcC : cC ≠ 0 := mul_ne_zero h4ne hε
  have hΔ : cB ^ 2 - 4 * cA * cC ≠ 0 := by
    have hid : cB ^ 2 - 4 * cA * cC = ε ^ 4 * z ^ 3 * (z - 8) := by
      dsimp only [cA, cB, cC]; ring
    rw [hid]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hε) (pow_ne_zero 3 hz0)) (sub_ne_zero.mpr hz8)
  have hg_eq : g = Polynomial.C cA * X ^ 2 + Polynomial.C cB * X + Polynomial.C cC := rfl
  have hg_deg : g.natDegree = 2 := by
    have hcoeff2 : g.coeff 2 = cA := by
      rw [hg_eq]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have hle : g.natDegree ≤ 2 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hg_eq]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      have hN0 : N ≠ 0 := by omega
      have h1N : (1 : ℕ) ≠ N := by omega
      have hN2 : N ≠ 2 := by omega
      simp [hN0, h1N, hN2]
    have hge : 2 ≤ g.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff2]; exact hcA)
    omega
  have hg_ne : g ≠ 0 := fun h0 => by rw [h0] at hg_deg; simp at hg_deg
  have hh_ne : h ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hg_ne
  have hh_deg : h.natDegree = 3 := by
    dsimp only [h]
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hg_ne, Polynomial.natDegree_X, hg_deg]
  -- 14×15 linear algebra: `V = (Fin 5 → K)^3` (dim 15) → `W = (Fin 6 → K) × (Fin 8 → K)` (dim 14)
  let toPoly : (Fin 5 → K) →ₗ[K] K[X] :=
    { toFun := fun v => ∑ i : Fin 5, Polynomial.C (v i) * X ^ (i : ℕ)
      map_add' := fun u v => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, mul_assoc,
          ← Finset.mul_sum, Polynomial.smul_eq_C_mul] }
  have htoPoly_coeff : ∀ (v : Fin 5 → K) (n : ℕ),
      (toPoly v).coeff n = if hn : n < 5 then v ⟨n, hn⟩ else 0 := by
    intro v n
    change Polynomial.lcoeff K n (∑ i : Fin 5, Polynomial.C (v i) * X ^ (i : ℕ)) = _
    rw [map_sum]
    split_ifs with hn
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro i _ hine
        have hval : (i : ℕ) ≠ n := fun h0 => hine (Fin.ext h0)
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hval.symm]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · refine Finset.sum_eq_zero fun i _ => ?_
      have hne : (i : ℕ) ≠ n := fun h0 => hn (h0 ▸ i.isLt)
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
  have htoPoly_deg : ∀ v : Fin 5 → K, (toPoly v).natDegree ≤ 4 := by
    intro v
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [htoPoly_coeff]
    have : ¬ N < 5 := by omega
    simp [this]
  have htoPoly_inj : Function.Injective toPoly := by
    intro u v hEq
    funext i
    have h0 := congrArg (fun p : K[X] => p.coeff (i : ℕ)) hEq
    rw [htoPoly_coeff, htoPoly_coeff] at h0
    simpa [i.isLt] using h0
  let Q0map : ((Fin 5 → K) × (Fin 5 → K) × (Fin 5 → K)) →ₗ[K] K[X] :=
    { toFun := fun v => toPoly v.1 + toPoly v.2.1 * X - toPoly v.2.2
      map_add' := fun u v => by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      map_smul' := fun c v => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply,
          Polynomial.smul_eq_C_mul]; ring }
  let Q1map : ((Fin 5 → K) × (Fin 5 → K) × (Fin 5 → K)) →ₗ[K] K[X] :=
    { toFun := fun v =>
        h * ((toPoly v.1).derivative + (toPoly v.2.1).derivative * X) -
          h * (toPoly v.2.2).derivative + Polynomial.C (2⁻¹ : K) * h.derivative * toPoly v.2.2
      map_add' := fun u v => by
        simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      map_smul' := fun c v => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply,
          Polynomial.smul_eq_C_mul, Polynomial.derivative_mul, Polynomial.derivative_C,
          zero_mul, zero_add]; ring }
  let L : ((Fin 5 → K) × (Fin 5 → K) × (Fin 5 → K)) →ₗ[K] ((Fin 6 → K) × (Fin 8 → K)) :=
    { toFun := fun v => (fun j : Fin 6 => (Q0map v).coeff j.1, fun j : Fin 8 => (Q1map v).coeff j.1)
      map_add' := fun u v => by ext j <;> simp [map_add]
      map_smul' := fun c v => by ext j <;> simp [map_smul] }
  have hfin_dom : Module.finrank K ((Fin 5 → K) × (Fin 5 → K) × (Fin 5 → K)) = 15 := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
  have hfin_cod : Module.finrank K ((Fin 6 → K) × (Fin 8 → K)) = 14 := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin]
  have hker_pos : 0 < Module.finrank K (LinearMap.ker L) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hrle : Module.finrank K (LinearMap.range L) ≤ 14 := by
      rw [← hfin_cod]; exact Submodule.finrank_le _
    rw [hfin_dom] at hrk
    omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := fun hbot => by
    rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  set A0 : K[X] := toPoly v.1
  set A1 : K[X] := toPoly v.2.1
  set B0 : K[X] := toPoly v.2.2
  have hA0_deg : A0.natDegree ≤ 4 := htoPoly_deg v.1
  have hA1_deg : A1.natDegree ≤ 4 := htoPoly_deg v.2.1
  have hB0_deg : B0.natDegree ≤ 4 := htoPoly_deg v.2.2
  have hAB_ne : A0 ≠ 0 ∨ A1 ≠ 0 ∨ B0 ≠ 0 := by
    by_contra hall; push Not at hall
    rcases hall with ⟨h0, h1, h2'⟩
    apply hv_ne
    exact Prod.ext (htoPoly_inj (h0.trans (map_zero toPoly).symm))
      (Prod.ext (htoPoly_inj (h1.trans (map_zero toPoly).symm))
                (htoPoly_inj (h2'.trans (map_zero toPoly).symm)))
  have hQ0_zero : A0 + A1 * X - B0 = 0 := by
    have hdegQ0 : (A0 + A1 * X - B0).natDegree ≤ 5 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by omega))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) ?_)
      exact le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_X]; omega)
    ext n
    rw [Polynomial.coeff_zero]
    by_cases hn : n < 6
    · exact congrFun (congrArg Prod.fst (LinearMap.mem_ker.mp hv_ker)) ⟨n, hn⟩
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegQ0 (by omega))
  have hQ1_zero : h * (A0.derivative + A1.derivative * X) - h * B0.derivative +
      Polynomial.C (2⁻¹ : K) * h.derivative * B0 = 0 := by
    have hA0'_deg : A0.derivative.natDegree ≤ 3 := le_trans (Polynomial.natDegree_derivative_le A0) (by omega)
    have hA1'_deg : A1.derivative.natDegree ≤ 3 := le_trans (Polynomial.natDegree_derivative_le A1) (by omega)
    have hB0'_deg : B0.derivative.natDegree ≤ 3 := le_trans (Polynomial.natDegree_derivative_le B0) (by omega)
    have hh'_deg : h.derivative.natDegree ≤ 2 := le_trans (Polynomial.natDegree_derivative_le h) (by omega)
    have hdegQ1 : (h * (A0.derivative + A1.derivative * X) - h * B0.derivative +
        Polynomial.C (2⁻¹ : K) * h.derivative * B0).natDegree ≤ 7 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · refine le_trans Polynomial.natDegree_mul_le ?_
          rw [hh_deg]
          have hsum_deg : (A0.derivative + A1.derivative * X).natDegree ≤ 4 := by
            refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) ?_)
            exact le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_X]; omega)
          omega
        · exact le_trans Polynomial.natDegree_mul_le (by rw [hh_deg]; omega)
      · refine le_trans Polynomial.natDegree_mul_le ?_
        have hch'_deg : (Polynomial.C (2⁻¹ : K) * h.derivative).natDegree ≤ 2 :=
          le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C]; omega)
        omega
    ext n
    rw [Polynomial.coeff_zero]
    by_cases hn : n < 8
    · exact congrFun (congrArg Prod.snd (LinearMap.mem_ker.mp hv_ker)) ⟨n, hn⟩
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegQ1 (by omega))
  -- Construct `P := A0 + A1 * X^q + B0 * h^m` and prove `P ≠ 0` and `P.natDegree ≤ 3*m + 4`
  let P : K[X] := A0 + A1 * X ^ q + B0 * h ^ m
  have hP_ne : P ≠ 0 := by
    intro hP0
    dsimp only [P] at hP0
    by_cases hB0 : B0 = 0
    · rw [hB0, zero_mul, add_zero] at hP0
      by_cases hA1 : A1 = 0
      · rw [hA1, zero_mul, add_zero] at hP0
        rcases hAB_ne with h0 | h1 | h2'
        · exact h0 hP0
        · exact h1 hA1
        · exact h2' hB0
      · have hEq : A1 * X ^ q = -A0 := eq_neg_of_add_eq_zero_right hP0
        have hdeg_lhs : q ≤ (A1 * X ^ q).natDegree := by
          rw [Polynomial.natDegree_mul hA1 (pow_ne_zero q Polynomial.X_ne_zero),
            Polynomial.natDegree_X_pow]
          omega
        have hdeg_rhs : (-A0).natDegree ≤ 4 := by rw [Polynomial.natDegree_neg]; exact hA0_deg
        rw [hEq] at hdeg_lhs
        omega
    · have hEq1 : A0 + A1 * X ^ q = -(B0 * h ^ m) := eq_neg_of_add_eq_zero_left hP0
      have hEq2 : h * (A0 + A1 * X ^ q) ^ 2 = B0 ^ 2 * h ^ q := by
        rw [hEq1, neg_sq, mul_pow, ← pow_mul, mul_comm m 2, h2m]
        have hq1 : q = (q - 1) + 1 := by omega
        calc h * (B0 ^ 2 * h ^ (q - 1)) = B0 ^ 2 * (h ^ (q - 1) * h) := by ring
          _ = B0 ^ 2 * h ^ ((q - 1) + 1) := by rw [pow_succ h (q - 1)]
          _ = B0 ^ 2 * h ^ q := by rw [← hq1]
      have hRHS_ne : B0 ^ 2 * h ^ q ≠ 0 := mul_ne_zero (pow_ne_zero 2 hB0) (pow_ne_zero q hh_ne)
      have hdeg_rhs : 3 * q ≤ (B0 ^ 2 * h ^ q).natDegree := by
        rw [Polynomial.natDegree_mul (pow_ne_zero 2 hB0) (pow_ne_zero q hh_ne),
          Polynomial.natDegree_pow, Polynomial.natDegree_pow, hh_deg]
        omega
      have hdeg_lhs : (h * (A0 + A1 * X ^ q) ^ 2).natDegree ≤ 2 * q + 11 := by
        have hinner : (A0 + A1 * X ^ q).natDegree ≤ q + 4 := by
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) ?_)
          exact le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_X_pow]; omega)
        calc (h * (A0 + A1 * X ^ q) ^ 2).natDegree
            ≤ h.natDegree + ((A0 + A1 * X ^ q) ^ 2).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 3 + 2 * (A0 + A1 * X ^ q).natDegree := by
              rw [hh_deg]; exact Nat.add_le_add_left Polynomial.natDegree_pow_le 3
          _ ≤ 2 * q + 11 := by omega
      rw [hEq2] at hdeg_lhs
      omega
  have hP_deg : P.natDegree ≤ 3 * m + 4 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) ?_)
      have : (A1 * X ^ q).natDegree ≤ q + 4 :=
        le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_X_pow]; omega)
      omega
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have : (h ^ m).natDegree ≤ 3 * m := le_trans Polynomial.natDegree_pow_le (by rw [hh_deg]; omega)
      omega
  -- Double roots of `P` on `Sminus` and simple roots on `Z0 = insert 0 Z`
  let Z : Finset K := Finset.univ.filter (fun T : K => g.eval T = 0)
  let Z0 : Finset K := insert 0 Z
  let Sminus : Finset K := Finset.univ.filter (fun T : K => h.eval T ≠ 0 ∧ (h.eval T) ^ m = -1)
  have h0_notMem_Z : (0 : K) ∉ Z := by
    intro h0
    have hev := (Finset.mem_filter.mp h0).2
    rw [stepanovGz_eval] at hev
    exact hcC (by linear_combination hev)
  have hP_deriv :
      h * P.derivative =
        h * (A0.derivative + A1.derivative * X ^ q) +
        h * B0.derivative * h ^ m -
        Polynomial.C (2⁻¹ : K) * h.derivative * B0 * h ^ m := by
    have hXq' : (X ^ q : K[X]).derivative = 0 := by
      rw [Polynomial.derivative_X_pow, show (q : K) = 0 from card_cast_eq_zero, map_zero, zero_mul]
    have hhm' : h * (h ^ m).derivative = -(Polynomial.C (2⁻¹ : K) * h.derivative * h ^ m) := by
      rw [Polynomial.derivative_pow, half_card_sub_one_cast h2]
      have hm1 : h * h ^ (m - 1) = h ^ m := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
      calc h * (Polynomial.C (-(2⁻¹ : K)) * h ^ (m - 1) * h.derivative)
          = Polynomial.C (-(2⁻¹ : K)) * (h * h ^ (m - 1)) * h.derivative := by ring
        _ = Polynomial.C (-(2⁻¹ : K)) * h ^ m * h.derivative := by rw [hm1]
        _ = -(Polynomial.C (2⁻¹ : K) * h.derivative * h ^ m) := by rw [map_neg]; ring
    dsimp only [P]
    rw [Polynomial.derivative_add, Polynomial.derivative_add,
      Polynomial.derivative_mul, Polynomial.derivative_mul, hXq', mul_zero, add_zero]
    calc h * (A0.derivative + A1.derivative * X ^ q + (B0.derivative * h ^ m + B0 * (h ^ m).derivative))
        = h * (A0.derivative + A1.derivative * X ^ q) + h * B0.derivative * h ^ m +
            B0 * (h * (h ^ m).derivative) := by ring
      _ = h * (A0.derivative + A1.derivative * X ^ q) + h * B0.derivative * h ^ m +
            B0 * (-(Polynomial.C (2⁻¹ : K) * h.derivative * h ^ m)) := by rw [hhm']
      _ = h * (A0.derivative + A1.derivative * X ^ q) + h * B0.derivative * h ^ m -
            Polynomial.C (2⁻¹ : K) * h.derivative * B0 * h ^ m := by ring
  have hSminus_dvd : ∀ x ∈ Sminus, (X - Polynomial.C x) ^ 2 ∣ P := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨_, hhx_ne, hhm_eq⟩
    have hxq : x ^ q = x := FiniteField.pow_card x
    have hPx : P.eval x = 0 := by
      have hQ0x := congrArg (Polynomial.eval x) hQ0_zero
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_zero] at hQ0x
      dsimp only [P]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      rw [hxq, hhm_eq]
      linear_combination hQ0x
    have hP'x : P.derivative.eval x = 0 := by
      have h1 := congrArg (Polynomial.eval x) hP_deriv
      have hQ1x := congrArg (Polynomial.eval x) hQ1_zero
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero] at h1 hQ1x
      rw [hxq, hhm_eq] at h1
      have hprod0 : h.eval x * P.derivative.eval x = 0 := by linear_combination h1 + hQ1x
      exact (mul_eq_zero.mp hprod0).resolve_left hhx_ne
    obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hPx
    have hRx : R.eval x = 0 := by
      have hd := congrArg (Polynomial.eval x ∘ Polynomial.derivative) hR
      simp only [Function.comp_apply, Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hd
      rw [hP'x] at hd
      exact hd.symm
    obtain ⟨S', hS'⟩ := Polynomial.dvd_iff_isRoot.mpr hRx
    exact ⟨S', by rw [hR, hS']; ring⟩
  have hZ0_h0 : ∀ r ∈ Z0, h.eval r = 0 := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrZ
    · simp [h]
    · simp [h, (Finset.mem_filter.mp hrZ).2]
  have hg_deriv : g.derivative = Polynomial.C (2 * cA) * X + Polynomial.C cB := by
    rw [hg_eq]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_X_pow, Polynomial.derivative_X, mul_one,
      add_zero, Nat.cast_ofNat, map_mul, map_ofNat]
    ring
  have hZ0_dvd : ∀ r ∈ Z0, (X - Polynomial.C r) ∣ P := by
    intro r hr
    have hhr : h.eval r = 0 := hZ0_h0 r hr
    have hh'r : h.derivative.eval r ≠ 0 := by
      have hhd : h.derivative = g + X * g.derivative := by
        dsimp only [h]; rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
      rw [hhd, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      rcases Finset.mem_insert.mp hr with rfl | hrZ
      · rw [zero_mul, add_zero, stepanovGz_eval]
        simpa [cC] using hcC
      · have hgr : g.eval r = 0 := (Finset.mem_filter.mp hrZ).2
        have hr_ne : r ≠ 0 := fun h0 => h0_notMem_Z (h0 ▸ hrZ)
        rw [hgr, zero_add, hg_deriv]
        refine mul_ne_zero hr_ne ?_
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        intro h0
        have hgr' : cA * r ^ 2 + cB * r + cC = 0 := by rw [← stepanovGz_eval]; exact hgr
        exact hΔ (by linear_combination (2 * cA * r + cB) * h0 - 4 * cA * hgr')
    have hB0r : B0.eval r = 0 := by
      have hQ1r := congrArg (Polynomial.eval r) hQ1_zero
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_zero] at hQ1r
      rw [hhr, zero_mul, zero_mul, sub_zero, zero_add] at hQ1r
      exact (mul_eq_zero.mp hQ1r).resolve_left (mul_ne_zero (inv_ne_zero h2) hh'r)
    have hPr : P.eval r = 0 := by
      have hQ0r := congrArg (Polynomial.eval r) hQ0_zero
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_zero] at hQ0r
      dsimp only [P]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      rw [FiniteField.pow_card r, hhr, zero_pow (by omega : m ≠ 0), mul_zero, add_zero]
      linear_combination hQ0r + hB0r
    exact Polynomial.dvd_iff_isRoot.mpr hPr
  have hdisj_ZS : Disjoint Z0 Sminus := by
    rw [Finset.disjoint_left]
    intro r hrZ hrS
    exact (Finset.mem_filter.mp hrS).2.1 (hZ0_h0 r hrZ)
  let mult : K → ℕ := fun x => if x ∈ Sminus then 2 else 1
  let prodP : K[X] := ∏ x ∈ Z0 ∪ Sminus, (X - Polynomial.C x) ^ mult x
  have hprod_dvd : prodP ∣ P := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a _ b _ hab
      have hcop1 : IsCoprime (X - Polynomial.C a) (X - Polynomial.C b) := by
        refine ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, ?_⟩
        have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
        have : Polynomial.C (b - a)⁻¹ * (X - Polynomial.C a) +
            -Polynomial.C (b - a)⁻¹ * (X - Polynomial.C b) =
            Polynomial.C ((b - a)⁻¹ * (b - a)) := by
          rw [map_mul, map_sub]; ring
        rw [this, inv_mul_cancel₀ hba, map_one]
      exact (hcop1.pow_left).pow_right
    · intro x hx
      rcases Finset.mem_union.mp hx with hxZ | hxS
      · have hxnotS : x ∉ Sminus := Finset.disjoint_left.mp hdisj_ZS hxZ
        simp only [mult, hxnotS, ↓reduceIte, pow_one]
        exact hZ0_dvd x hxZ
      · simp only [mult, hxS, ↓reduceIte]
        exact hSminus_dvd x hxS
  have hprod_monic : ∀ x ∈ Z0 ∪ Sminus, ((X - Polynomial.C x) ^ mult x).Monic := fun x _ =>
    (Polynomial.monic_X_sub_C x).pow _
  have hprod_deg : prodP.natDegree = (1 + Z.card) + 2 * Sminus.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ hprod_monic, Finset.sum_union hdisj_ZS]
    have hsumZ : ∑ x ∈ Z0, ((X - Polynomial.C x) ^ mult x).natDegree = 1 + Z.card := by
      have : ∀ x ∈ Z0, ((X - Polynomial.C x) ^ mult x).natDegree = 1 := fun x hx => by
        have hxnotS : x ∉ Sminus := Finset.disjoint_left.mp hdisj_ZS hx
        simp [mult, hxnotS]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_insert_of_notMem h0_notMem_Z]
      omega
    have hsumS : ∑ x ∈ Sminus, ((X - Polynomial.C x) ^ mult x).natDegree = 2 * Sminus.card := by
      have : ∀ x ∈ Sminus, ((X - Polynomial.C x) ^ mult x).natDegree = 2 := fun x hx => by
        simp [mult, hx, Polynomial.natDegree_pow]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsumZ, hsumS]
  rw [← hprod_deg]
  exact le_trans (Polynomial.natDegree_le_of_dvd hprod_dvd hP_ne) hP_deg

/-- **Headline Theorem 1 (`stepanov_14x15_cubic_lower_bound`):**
For **EVERY** odd-characteristic finite field `K` with `37 ≤ Fintype.card K`, and **EVERY**
`ε, z : K` with `ε ≠ 0`, `z ≠ 0`, `1 + z ≠ 0`, and `z ≠ 8`, there exist at least **3** nonzero
squares `T ∈ (Kˣ)²` such that `(stepanovGz ε z).eval T` is ALSO a nonzero square in `(Kˣ)²`!

Proved via our completely elementary **14×15 first-derivative Stepanov auxiliary polynomial**
`P(T) = A₀(T) + A₁(T) T^q + B₀(T) h(T)^((q-1)/2)` (requiring only ordinary `Polynomial.derivative`,
zero Hasse derivatives, and zero Weil/Hasse-Weil machinery, valid in every odd characteristic
and for every prime power `q = p^r ≥ 37`). -/
theorem stepanov_14x15_cubic_lower_bound
    (h2 : (2 : K) ≠ 0) (hK37 : 37 ≤ Fintype.card K)
    {ε z : K} (hε : ε ≠ 0) (hz0 : z ≠ 0) (hz1 : 1 + z ≠ 0) (hz8 : z ≠ 8) :
    3 ≤ (Finset.univ.filter (fun T : K =>
      T ≠ 0 ∧ IsSquare T ∧
      (stepanovGz ε z).eval T ≠ 0 ∧ IsSquare ((stepanovGz ε z).eval T))).card := by
  set q := Fintype.card K
  set m := (q - 1) / 2
  have h2m : 2 * m = q - 1 := two_mul_half_card_sub_one h2
  have hm18 : 18 ≤ m := by omega
  have h4ne : (-4 : K) ≠ 0 := fun h =>
    h2 ((mul_eq_zero.mp (by linear_combination -h : (2 : K) * 2 = 0)).elim id id)
  let g : K[X] := stepanovGz ε z
  let h : K[X] := X * g
  set cA : K := -4 * ε ^ 3 * (1 + z)
  set cB : K := ε ^ 2 * (z ^ 2 - 4 * z - 8)
  set cC : K := -4 * ε
  have hcA : cA ≠ 0 := mul_ne_zero (mul_ne_zero h4ne (pow_ne_zero 3 hε)) hz1
  have hΔ : cB ^ 2 - 4 * cA * cC ≠ 0 := by
    have hid : cB ^ 2 - 4 * cA * cC = ε ^ 4 * z ^ 3 * (z - 8) := by
      dsimp only [cA, cB, cC]; ring
    rw [hid]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hε) (pow_ne_zero 3 hz0)) (sub_ne_zero.mpr hz8)
  let Z : Finset K := Finset.univ.filter (fun T : K => g.eval T = 0)
  let Sminus : Finset K := Finset.univ.filter (fun T : K => h.eval T ≠ 0 ∧ (h.eval T) ^ m = -1)
  have hbound_roots : (1 + Z.card) + 2 * Sminus.card ≤ 3 * m + 4 :=
    stepanov_14x15_root_bound h2 (by omega) hε hz0 hz1 hz8
  have hZ_le : Z.card ≤ 2 := by
    have hg_eq : g = Polynomial.C cA * X ^ 2 + Polynomial.C cB * X + Polynomial.C cC := rfl
    have hg_ne : g ≠ 0 := by
      intro h0
      have h1 : g.coeff 2 = 0 := by rw [h0]; simp
      have h2' : g.coeff 2 = cA := by
        rw [hg_eq]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]
        norm_num
      exact hcA (h2'.symm.trans h1)
    have hdeg : g.natDegree ≤ 2 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hg_eq]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      have hN0 : N ≠ 0 := by omega
      have h1N : (1 : ℕ) ≠ N := by omega
      have hN2 : N ≠ 2 := by omega
      simp [hN0, h1N, hN2]
    have hsub : Z.val ⊆ g.roots := by
      intro x hx
      rw [Polynomial.mem_roots hg_ne, Polynomial.IsRoot]
      exact (Finset.mem_filter.mp (Finset.mem_def.mpr hx)).2
    exact le_trans (Multiset.card_le_card ((Multiset.le_iff_subset Z.nodup).mpr hsub))
      (le_trans (Polynomial.card_roots' g) hdeg)
  -- Conic count for `Bset = {T ≠ 0 | g(T) ≠ 0 ∧ IsSquare (g(T))}`
  let Aset : Finset K := Finset.univ.filter (fun T : K => T ≠ 0 ∧ IsSquare T)
  let Bset : Finset K := Finset.univ.filter (fun T : K => T ≠ 0 ∧ g.eval T ≠ 0 ∧ IsSquare (g.eval T))
  let Eall : Finset (K × K) :=
    Finset.univ.filter (fun p : K × K => p.2 ^ 2 = cA * p.1 ^ 2 + cB * p.1 + cC)
  have hEall_ge : 2 * m ≤ Eall.card := by
    have h1 := card_affine_quad_conic_ge h2 hcA hΔ
    change q - 1 ≤ Eall.card at h1
    omega
  let EY0 := Eall.filter (fun p : K × K => p.2 = 0)
  let ET0 := Eall.filter (fun p : K × K => p.1 = 0)
  let Egood := Eall.filter (fun p : K × K => p.1 ≠ 0 ∧ p.2 ≠ 0)
  have hEall_sub : Eall ⊆ EY0 ∪ ET0 ∪ Egood := by
    intro p hp
    simp only [EY0, ET0, Egood, Finset.mem_union, Finset.mem_filter]
    by_cases h2' : p.2 = 0
    · exact Or.inl (Or.inl ⟨hp, h2'⟩)
    · by_cases h1' : p.1 = 0
      · exact Or.inl (Or.inr ⟨hp, h1'⟩)
      · exact Or.inr ⟨hp, h1', h2'⟩
  have hEY0_le : EY0.card ≤ Z.card := by
    refine Finset.card_le_card_of_injOn (fun p : K × K => p.1) ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpE, hp2⟩
      have heq := (Finset.mem_filter.mp hpE).2
      rw [hp2, zero_pow (by omega : 2 ≠ 0)] at heq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [stepanovGz_eval]; exact heq.symm
    · intro p1 hp1 p2 hp2 h1
      exact Prod.ext h1 ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm)
  have hET0_le : ET0.card ≤ 2 := by
    let Y0set := Finset.univ.filter (fun y : K => y ^ 2 = cC)
    have hY0_le : Y0set.card ≤ 2 := by
      let f : K[X] := X ^ 2 - Polynomial.C cC
      have hf_ne : f ≠ 0 := by
        intro h0
        have h1 : f.coeff 2 = 0 := by rw [h0]; simp
        have h2' : f.coeff 2 = 1 := by
          simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
          norm_num
        exact one_ne_zero (h2'.symm.trans h1)
      have hdeg : f.natDegree ≤ 2 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))
      have hsub : Y0set.val ⊆ f.roots := by
        intro y hy
        rw [Polynomial.mem_roots hf_ne, Polynomial.IsRoot, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
          (Finset.mem_filter.mp (Finset.mem_def.mpr hy)).2, sub_self]
      exact le_trans (Multiset.card_le_card ((Multiset.le_iff_subset Y0set.nodup).mpr hsub))
        (le_trans (Polynomial.card_roots' f) hdeg)
    refine le_trans ?_ hY0_le
    refine Finset.card_le_card_of_injOn (fun p : K × K => p.2) ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpE, hp1⟩
      have heq := (Finset.mem_filter.mp hpE).2
      rw [hp1] at heq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linear_combination heq⟩
    · intro p1 hp1 p2 hp2 h2'
      exact Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) h2'
  have hEgood_le : Egood.card ≤ 2 * Bset.card := by
    have hfib : ∀ T ∈ Bset, (Egood.filter (fun p : K × K => p.1 = T)).card ≤ 2 := by
      intro T hT
      rcases (Finset.mem_filter.mp hT).2.2.2 with ⟨r, hr⟩
      have hsub : Egood.filter (fun p : K × K => p.1 = T) ⊆ ({(T, r), (T, -r)} : Finset (K × K)) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpG, hp1⟩
        have heq := (Finset.mem_filter.mp (Finset.mem_filter.mp hpG).1).2
        rw [hp1] at heq
        have hsq : p.2 ^ 2 = r ^ 2 := by rw [heq, ← stepanovGz_eval, hr, sq]
        have hfac : (p.2 - r) * (p.2 + r) = 0 := by linear_combination hsq
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases mul_eq_zero.mp hfac with h1 | h2'
        · left; exact Prod.ext hp1 (sub_eq_zero.mp h1)
        · right; exact Prod.ext hp1 (eq_neg_of_add_eq_zero_left h2')
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    have hmaps : ∀ p ∈ Egood, p.1 ∈ Bset := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpE, hp1, hp2⟩
      have heq := (Finset.mem_filter.mp hpE).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1, ?_, ?_⟩
      · rw [stepanovGz_eval, ← heq]; exact pow_ne_zero 2 hp2
      · rw [stepanovGz_eval, ← heq]; exact ⟨p.2, sq p.2⟩
    have hpart : Egood.card = ∑ T ∈ Bset, (Egood.filter (fun p : K × K => p.1 = T)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hp => ⟨p.1, hmaps p hp, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
      · intro T1 _ T2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro p h1 h2'
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2').2)
    rw [hpart]
    calc ∑ T ∈ Bset, (Egood.filter (fun p : K × K => p.1 = T)).card
        ≤ ∑ _T ∈ Bset, 2 := Finset.sum_le_sum hfib
      _ = 2 * Bset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h2B_ge : 2 * m ≤ Z.card + 2 + 2 * Bset.card := by
    have h1 := Finset.card_le_card hEall_sub
    have h2' := Finset.card_union_le (EY0 ∪ ET0) Egood
    have h3 := Finset.card_union_le EY0 ET0
    omega
  have hA_card : Aset.card = m := by
    have h2s := card_nonzero_squares h2
    change 2 * Aset.card = Fintype.card K - 1 at h2s
    omega
  have hsub1 : (Aset \ (Bset ∪ Z)) ⊆ Sminus := by
    intro T hT
    rcases Finset.mem_sdiff.mp hT with ⟨hTA, hTnot⟩
    rcases Finset.mem_filter.mp hTA with ⟨_, hT0, hTsq⟩
    have hg0 : g.eval T ≠ 0 := fun h0 =>
      hTnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))
    have hgnsq : ¬ IsSquare (g.eval T) := fun hsq =>
      hTnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT0, hg0, hsq⟩))
    have hhT0 : h.eval T ≠ 0 := by simp [h, hT0, hg0]
    have hhnsq : ¬ IsSquare (h.eval T) := by
      simp only [h, Polynomial.eval_mul, Polynomial.eval_X]
      rw [isSquare_mul_iff h2 hT0 hg0]
      exact fun hiff => hgnsq (hiff.mp hTsq)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhT0, (euler_criterion_not_isSquare h2 hhT0).mp hhnsq⟩
  have hsub2 : (Bset \ Aset) ⊆ Sminus := by
    intro T hT
    rcases Finset.mem_sdiff.mp hT with ⟨hTB, hTnotA⟩
    rcases Finset.mem_filter.mp hTB with ⟨_, hT0, hg0, hgsq⟩
    have hTnsq : ¬ IsSquare T := fun hsq =>
      hTnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT0, hsq⟩)
    have hhT0 : h.eval T ≠ 0 := by simp [h, hT0, hg0]
    have hhnsq : ¬ IsSquare (h.eval T) := by
      simp only [h, Polynomial.eval_mul, Polynomial.eval_X]
      rw [isSquare_mul_iff h2 hT0 hg0]
      exact fun hiff => hTnsq (hiff.mpr hgsq)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhT0, (euler_criterion_not_isSquare h2 hhT0).mp hhnsq⟩
  have hdisj_12 : Disjoint (Aset \ (Bset ∪ Z)) (Bset \ Aset) := by
    rw [Finset.disjoint_left]; intro T h1 h2'
    exact (Finset.mem_sdiff.mp h2').2 (Finset.mem_sdiff.mp h1).1
  have hS_ge : (Aset \ (Bset ∪ Z)).card + (Bset \ Aset).card ≤ Sminus.card := by
    rw [← Finset.card_union_of_disjoint hdisj_12]
    exact Finset.card_le_card (Finset.union_subset hsub1 hsub2)
  have hAB_eq : Aset ∩ Bset = Finset.univ.filter (fun T : K =>
      T ≠ 0 ∧ IsSquare T ∧ (stepanovGz ε z).eval T ≠ 0 ∧ IsSquare ((stepanovGz ε z).eval T)) := by
    ext T; simp only [Aset, Bset, g, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hcard1 : Aset.card ≤ (Aset \ (Bset ∪ Z)).card + (Aset ∩ Bset).card + Z.card := by
    have hcov : Aset ⊆ (Aset \ (Bset ∪ Z)) ∪ (Aset ∩ Bset) ∪ Z := by
      intro T hT
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      by_cases hZ : T ∈ Z
      · exact Or.inr hZ
      · by_cases hB : T ∈ Bset
        · exact Or.inl (Or.inr ⟨hT, hB⟩)
        · exact Or.inl (Or.inl ⟨hT, fun h0 => h0.elim hB hZ⟩)
    have := Finset.card_le_card hcov
    have hu1 := Finset.card_union_le ((Aset \ (Bset ∪ Z)) ∪ (Aset ∩ Bset)) Z
    have hu2 := Finset.card_union_le (Aset \ (Bset ∪ Z)) (Aset ∩ Bset)
    omega
  have hcard2 : Bset.card = (Bset \ Aset).card + (Aset ∩ Bset).card := by
    have h0 := Finset.card_sdiff_add_card_inter Bset Aset
    rw [Finset.inter_comm] at h0; omega
  rw [← hAB_eq]
  omega

end Stepanov14x15

/-!
==============================================================================
SECTION 2: Exact 3-Polar-Line Pair-Separation Framework (All Odd `q ≥ 37` +
Master Interior-`u` Lemma for All Odd `q ≥ 11`)
==============================================================================
-/

section ThreePolarSeparation

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Exact 5-condition algebraic witness for 3-polar-line orthogonal-triangle closure
with normalized invariants `(ε, z)`. -/
def Valid3Polar (ε z s t : K) : Prop :=
  1 + ε * s ^ 2 ≠ 0 ∧
  1 + (1 + z) * ε * s ^ 2 ≠ 0 ∧
  1 + ε * t ^ 2 ≠ 0 ∧
  1 + (1 + z) * ε * t ^ 2 ≠ 0 ∧
  (1 + ε * s ^ 2) * (1 + ε * t ^ 2) + z * ε * s * t * (1 + ε * s * t) = 0

omit [Fintype K] [DecidableEq K] in
/-- Scaling invariance of `Valid3Polar`: replacing `ε` by `ε / r²` (`r ≠ 0`) rescales `(s, t)` to `(r*s, r*t)`. -/
lemma valid3Polar_scale {ε z s t r : K} (hr : r ≠ 0) (h : Valid3Polar ε z s t) :
    Valid3Polar (ε * (r * r)⁻¹) z (r * s) (r * t) := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  have hsq : ε * (r * r)⁻¹ * (r * s) ^ 2 = ε * s ^ 2 := by field_simp [hr]
  have hsq2 : ε * (r * r)⁻¹ * (r * t) ^ 2 = ε * t ^ 2 := by field_simp [hr]
  have hsqz1 : (1 + z) * (ε * (r * r)⁻¹) * (r * s) ^ 2 = (1 + z) * ε * s ^ 2 := by field_simp [hr]
  have hsqz2 : (1 + z) * (ε * (r * r)⁻¹) * (r * t) ^ 2 = (1 + z) * ε * t ^ 2 := by field_simp [hr]
  have hst : ε * (r * r)⁻¹ * (r * s) * (r * t) = ε * s * t := by field_simp [hr]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rwa [hsq]
  · rwa [hsqz1]
  · rwa [hsq2]
  · rwa [hsqz2]
  · rw [hsq, hsq2, show z * (ε * (r * r)⁻¹) * (r * s) * (r * t) = z * (ε * (r * r)⁻¹ * (r * s) * (r * t)) by ring,
      hst]
    linear_combination h5

omit [Fintype K] [DecidableEq K] in
/-- **Resultant Collapse Lemma:** Given ANY `T = s² ∈ (Kˣ)²` with `g_z(T) ∈ (Kˣ)²` avoiding ONLY
the **2** bad values `1 + ε * T = 0` and `1 + (1 + z) * ε * T = 0`, there exists `t : K`
such that `Valid3Polar ε z s t` holds! -/
lemma exists_valid3Polar_of_good_T (h2 : (2 : K) ≠ 0)
    {ε z T : K} (hε : ε ≠ 0) (hz0 : z ≠ 0)
    (hT0 : T ≠ 0) (hTsq : IsSquare T) (hg_sq : IsSquare ((stepanovGz ε z).eval T))
    (hbad1 : 1 + ε * T ≠ 0) (hbad2 : 1 + (1 + z) * ε * T ≠ 0) :
    ∃ s t : K, Valid3Polar ε z s t := by
  rcases hTsq with ⟨s, hs⟩
  have hs0 : s ≠ 0 := fun h => hT0 (by rw [hs, h, mul_zero])
  have hs2 : s ^ 2 = T := by rw [sq, hs]
  rcases hg_sq with ⟨δ, hδ⟩
  set At : K := ε * (1 + (1 + z) * ε * s ^ 2)
  set Bt : K := z * ε * s
  set Ct : K := 1 + ε * s ^ 2
  have hAt : At ≠ 0 := mul_ne_zero hε (by rwa [hs2])
  have hdisc : Bt ^ 2 - 4 * At * Ct = δ ^ 2 := by
    have hev : (stepanovGz ε z).eval T = Bt ^ 2 - 4 * At * Ct := by
      rw [stepanovGz_eval, ← hs2]; dsimp only [At, Bt, Ct]; ring
    rw [← hev, hδ, sq]
  let t : K := (-Bt + δ) / (2 * At)
  have hquad : At * t ^ 2 + Bt * t + Ct = 0 := by
    dsimp only [t]; field_simp [h2, hAt]
    linear_combination -hdisc
  have hF : (1 + ε * s ^ 2) * (1 + ε * t ^ 2) + z * ε * s * t * (1 + ε * s * t) = 0 := by
    dsimp only [At, Bt, Ct] at hquad
    linear_combination hquad
  have hbad1' : 1 + ε * s ^ 2 ≠ 0 := by rwa [hs2]
  have hbad2' : 1 + (1 + z) * ε * s ^ 2 ≠ 0 := by rwa [hs2]
  have ht1 : 1 + ε * t ^ 2 ≠ 0 := by
    intro h0
    have ht0 : t ≠ 0 := fun ht => one_ne_zero (by rw [ht] at h0; linear_combination h0)
    have hmul0 : z * ε * s * t * (1 + ε * s * t) = 0 := by
      linear_combination hF - (1 + ε * s ^ 2) * h0
    have h1est : 1 + ε * s * t = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hε) hs0) ht0)
    exact hbad1' (by linear_combination (1 - ε * s * t) * h1est + ε * s ^ 2 * h0)
  have ht2 : 1 + (1 + z) * ε * t ^ 2 ≠ 0 := by
    intro h0
    have hid2 : (1 + z) * ((1 + ε * s ^ 2) * (1 + ε * t ^ 2) + z * ε * s * t * (1 + ε * s * t)) -
        z * (1 + (1 + z) * ε * s * t) =
        (1 + (1 + z) * ε * s ^ 2) * (1 + (1 + z) * ε * t ^ 2) := by ring
    have hzprod : z * (1 + (1 + z) * ε * s * t) = 0 := by
      linear_combination (1 + z) * hF - hid2 - (1 + (1 + z) * ε * s ^ 2) * h0
    have h1zest : 1 + (1 + z) * ε * s * t = 0 := (mul_eq_zero.mp hzprod).resolve_left hz0
    exact hbad2' (by linear_combination (1 - (1 + z) * ε * s * t) * h1zest + (1 + z) * ε * s ^ 2 * h0)
  exact ⟨s, t, hbad1', hbad2', ht1, ht2, hF⟩

/-- **Core 3-Polar-Line Absorption Lemma:**
In an orthogonal basis `(e0, e1, e2)` with `e0 = u ∈ P_x`, `e2 = w ∈ P_u ∩ P_y`, `v = e0 + lam • e1 ∈ P_y`,
any `(s, t)` satisfying `Valid3Polar (Q3 u.1)⁻¹ (Q3 u.1 * Q3 v.1 / dot3 u.1 v.1 ^ 2 - 1) s t`
absorbs ONE single polar line `P_c` and exhibits an orthogonal triangle `{t₁ ∈ P_u, t₂ ∈ P_v, t₃ ∈ P_c}`
⇒ `h {x, y} = 2`! -/
lemma pair_eq_two_of_valid3Polar (h2 : (2 : K) ≠ 0)
    {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    {x y u v w : NonIsoPt K}
    (hxu : dot3 u.1 x.1 = 0) (hyv : dot3 v.1 y.1 = 0) (hyw : dot3 y.1 w.1 = 0)
    (huw : dot3 u.1 w.1 = 0) (hvw : dot3 v.1 w.1 = 0)
    (huv_ne : dot3 u.1 v.1 ≠ 0)
    {s t : K}
    (hval : Valid3Polar (Q3 u.1)⁻¹ (Q3 u.1 * Q3 v.1 / dot3 u.1 v.1 ^ 2 - 1) s t) :
    h {x, y} = 2 := by
  let e0 : Vec3 K := u.1
  let e2 : Vec3 K := w.1
  let e1 : Vec3 K := cross3 u.1 w.1
  set d0 : K := Q3 e0
  set d2 : K := Q3 e2
  set d1 : K := Q3 e1
  have hd0 : d0 ≠ 0 := u.2.2
  have hd2 : d2 ≠ 0 := w.2.2
  have h02 : dot3 e0 e2 = 0 := huw
  have h01 : dot3 e0 e1 = 0 := dot3_cross3_left _ _
  have h12 : dot3 e1 e2 = 0 := by rw [dot3_comm]; exact dot3_cross3_right _ _
  have hd1_eq : d1 = d0 * d2 := Q3_cross3_of_orth huw
  have hd1 : d1 ≠ 0 := by rw [hd1_eq]; exact mul_ne_zero hd0 hd2
  have hv_exp := orth_basis_expand h01 h02 h12 hd0 hd1 hd2 v.1
  rw [show dot3 v.1 e2 = 0 from hvw, zero_div] at hv_exp
  set c0 : K := dot3 v.1 e0 / d0
  set c1 : K := dot3 v.1 e1 / d1
  have hc0 : c0 ≠ 0 := div_ne_zero (by rw [dot3_comm]; exact huv_ne) hd0
  set lam : K := c1 / c0
  have hv_eq : v.1 = vsmul c0 (vadd (vadd (vsmul 1 e0) (vsmul lam e1)) (vsmul 0 e2)) := by
    rw [hv_exp]
    have hc1_eq : c1 = c0 * lam := by dsimp only [lam]; field_simp [hc0]
    rw [hc1_eq]
    rcases e0 with ⟨a0, b0, g0⟩; rcases e1 with ⟨a1, b1, g1⟩; rcases e2 with ⟨a2, b2, g2⟩
    simp only [vadd, vsmul, zero_mul, add_zero, one_mul, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  have hQv_eq : Q3 v.1 = c0 ^ 2 * (d0 + d1 * lam ^ 2) := by
    conv_lhs => rw [hv_eq]
    simp only [Q3, dot3_vsmul_left, dot3_vsmul_right, dot3_vadd_left, dot3_vadd_right,
      h01, h02, h12, dot3_comm e1 e0, dot3_comm e2 e0, dot3_comm e2 e1]
    have h0' : dot3 e0 e0 = d0 := rfl
    have h1' : dot3 e1 e1 = d1 := rfl
    have h2' : dot3 e2 e2 = d2 := rfl
    rw [h0', h1', h2']; ring
  have huv_eq : dot3 u.1 v.1 = c0 * d0 := by
    dsimp only [c0, e0]; rw [dot3_comm]; field_simp [hd0]
  have hε_eq : d0⁻¹ = d2 / d1 := by rw [hd1_eq]; field_simp [hd0, hd2]
  have hz_eq : d0 * Q3 v.1 / dot3 u.1 v.1 ^ 2 - 1 = d1 * lam ^ 2 / d0 := by
    rw [hQv_eq, huv_eq]
    field_simp [hc0, hd0]; ring
  rcases hval with ⟨hQa_f, hQb_f, hQt1_f, hQt2_f, hF⟩
  change 1 + d0⁻¹ * s ^ 2 ≠ 0 at hQa_f
  change 1 + (1 + (d0 * Q3 v.1 / dot3 u.1 v.1 ^ 2 - 1)) * d0⁻¹ * s ^ 2 ≠ 0 at hQb_f
  change 1 + d0⁻¹ * t ^ 2 ≠ 0 at hQt1_f
  change 1 + (1 + (d0 * Q3 v.1 / dot3 u.1 v.1 ^ 2 - 1)) * d0⁻¹ * t ^ 2 ≠ 0 at hQt2_f
  change (1 + d0⁻¹ * s ^ 2) * (1 + d0⁻¹ * t ^ 2) +
    (d0 * Q3 v.1 / dot3 u.1 v.1 ^ 2 - 1) * d0⁻¹ * s * t * (1 + d0⁻¹ * s * t) = 0 at hF
  rw [hε_eq] at hQa_f hQb_f hQt1_f hQt2_f hF
  rw [hz_eq] at hQb_f hQt2_f hF
  let emb : Vec3 K → Vec3 K := fun p => vadd (vadd (vsmul p.1 e0) (vsmul p.2.1 e1)) (vsmul p.2.2 e2)
  have hemb_dot : ∀ p q : Vec3 K, dot3 (emb p) (emb q) = diagDot d0 d1 d2 p q := fun p q => by
    simp only [emb, diagDot, dot3_vadd_left, dot3_vadd_right, dot3_vsmul_left, dot3_vsmul_right,
      h01, h02, h12, dot3_comm e1 e0, dot3_comm e2 e0, dot3_comm e2 e1]
    have h0' : dot3 e0 e0 = d0 := rfl
    have h1' : dot3 e1 e1 = d1 := rfl
    have h2' : dot3 e2 e2 = d2 := rfl
    rw [h0', h1', h2']; ring
  let aVec (r : K) : Vec3 K := (0, 1, r)
  let bVec (r : K) : Vec3 K := (d1 * d2 * lam * r, -d0 * d2 * r, d0 * d1)
  let cVec (r : K) : Vec3 K := (d1 + d2 * r ^ 2, d2 * lam * r ^ 2, -d1 * lam * r)
  have hQ_a : ∀ r : K, 1 + d2 / d1 * r ^ 2 ≠ 0 → diagDot d0 d1 d2 (aVec r) (aVec r) ≠ 0 := by
    intro r hr
    have : diagDot d0 d1 d2 (aVec r) (aVec r) = d1 * (1 + d2 / d1 * r ^ 2) := by
      simp only [diagDot, aVec]; field_simp [hd1]; ring
    rw [this]; exact mul_ne_zero hd1 hr
  have hQ_b : ∀ r : K, 1 + (1 + d1 * lam ^ 2 / d0) * (d2 / d1) * r ^ 2 ≠ 0 →
      diagDot d0 d1 d2 (bVec r) (bVec r) ≠ 0 := by
    intro r hr
    have : diagDot d0 d1 d2 (bVec r) (bVec r) =
        d0 ^ 2 * d1 ^ 2 * d2 * (1 + (1 + d1 * lam ^ 2 / d0) * (d2 / d1) * r ^ 2) := by
      simp only [diagDot, bVec]; field_simp [hd0, hd1]; ring
    rw [this]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd0) (pow_ne_zero 2 hd1)) hd2) hr
  have hQ_c : ∀ r : K, 1 + d2 / d1 * r ^ 2 ≠ 0 →
      1 + (1 + d1 * lam ^ 2 / d0) * (d2 / d1) * r ^ 2 ≠ 0 →
      diagDot d0 d1 d2 (cVec r) (cVec r) ≠ 0 := by
    intro r hr1 hr2
    have : diagDot d0 d1 d2 (cVec r) (cVec r) =
        d0 * d1 ^ 2 * (1 + d2 / d1 * r ^ 2) * (1 + (1 + d1 * lam ^ 2 / d0) * (d2 / d1) * r ^ 2) := by
      simp only [diagDot, cVec]; field_simp [hd0, hd1]; ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd0 (pow_ne_zero 2 hd1)) hr1) hr2
  let mk (p : Vec3 K) (hp : diagDot d0 d1 d2 p p ≠ 0) : NonIsoPt K :=
    mkNonIso (emb p) (by rw [Q3, hemb_dot]; exact hp)
  have hdot_mk : ∀ {p q : Vec3 K} (hp : diagDot d0 d1 d2 p p ≠ 0) (hq : diagDot d0 d1 d2 q q ≠ 0),
      diagDot d0 d1 d2 p q = 0 → dot3 (mk p hp).1 (mk q hq).1 = 0 := fun {p q} hp hq h0 => by
    obtain ⟨s1, _, h1⟩ := mkNonIso_spec (emb p) (by rw [Q3, hemb_dot]; exact hp)
    obtain ⟨s2, _, h2'⟩ := mkNonIso_spec (emb q) (by rw [Q3, hemb_dot]; exact hq)
    rw [h1, h2', dot3_vsmul_left, dot3_vsmul_right, hemb_dot, h0, mul_zero, mul_zero]
  have hmem_u : ∀ {p : Vec3 K} (hp : diagDot d0 d1 d2 p p ≠ 0), p.1 = 0 →
      dot3 u.1 (mk p hp).1 = 0 := fun {p} hp hp1 => by
    obtain ⟨sp, _, hsp⟩ := mkNonIso_spec (emb p) (by rw [Q3, hemb_dot]; exact hp)
    rw [hsp, dot3_vsmul_right]
    have hu_emb : u.1 = emb (1, 0, 0) := by
      dsimp only [emb, e0]; rcases u.1 with ⟨a, b, c⟩; simp [vadd, vsmul]
    rw [hu_emb, hemb_dot]; simp [diagDot, hp1]
  have hmem_v : ∀ {p : Vec3 K} (hp : diagDot d0 d1 d2 p p ≠ 0),
      diagDot d0 d1 d2 (1, lam, 0) p = 0 → dot3 v.1 (mk p hp).1 = 0 := fun {p} hp hpv => by
    obtain ⟨sp, _, hsp⟩ := mkNonIso_spec (emb p) (by rw [Q3, hemb_dot]; exact hp)
    rw [hv_eq, hsp, dot3_vsmul_left, dot3_vsmul_right]
    change c0 * (sp * dot3 (emb (1, lam, 0)) (emb p)) = 0
    rw [hemb_dot, hpv, mul_zero, mul_zero]
  let a := mk (aVec s) (hQ_a s hQa_f)
  let b := mk (bVec s) (hQ_b s hQb_f)
  let c := mk (cVec s) (hQ_c s hQa_f hQb_f)
  let t1 := mk (aVec t) (hQ_a t hQt1_f)
  let t2 := mk (bVec t) (hQ_b t hQt2_f)
  let t3 := mk (cVec t) (hQ_c t hQt1_f hQt2_f)
  let S0 := insert y (polarLine u)
  let S1 := S0 ∪ polarLine v
  let S2 := S1 ∪ polarLine c
  have hS1 : h S1 ≤ h S0 :=
    hh.zero_cost_absorb_orth h2 (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem ((mem_polarLine_iff u w).mpr huw)) hyw hyv hvw
  have ha_S1 : a ∈ S1 := Finset.mem_union_left _ (Finset.mem_insert_of_mem
    ((mem_polarLine_iff u a).mpr (hmem_u (hQ_a s hQa_f) rfl)))
  have hb_S1 : b ∈ S1 := Finset.mem_union_right _ ((mem_polarLine_iff v b).mpr
    (hmem_v (hQ_b s hQb_f) (by simp only [diagDot, bVec]; ring)))
  have hS2 : h S2 ≤ h S1 := hh.zero_cost_absorb_orth h2 ha_S1 hb_S1
    (hdot_mk (hQ_a s hQa_f) (hQ_b s hQb_f) (by simp only [diagDot, aVec, bVec]; ring))
    (hdot_mk (hQ_c s hQa_f hQb_f) (hQ_a s hQa_f) (by simp only [diagDot, cVec, aVec]; ring))
    (hdot_mk (hQ_c s hQa_f hQb_f) (hQ_b s hQb_f) (by simp only [diagDot, cVec, bVec]; ring))
  have ht1_S2 : t1 ∈ S2 := Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_insert_of_mem ((mem_polarLine_iff u t1).mpr (hmem_u (hQ_a t hQt1_f) rfl))))
  have ht2_S2 : t2 ∈ S2 := Finset.mem_union_left _ (Finset.mem_union_right _
    ((mem_polarLine_iff v t2).mpr (hmem_v (hQ_b t hQt2_f) (by simp only [diagDot, bVec]; ring))))
  have hct3 : diagDot d0 d1 d2 (cVec s) (cVec t) = 0 := by
    have hid : diagDot d0 d1 d2 (cVec s) (cVec t) =
        d0 * d1 ^ 2 * ((1 + d2 / d1 * s ^ 2) * (1 + d2 / d1 * t ^ 2) +
          (d1 * lam ^ 2 / d0) * (d2 / d1) * s * t * (1 + d2 / d1 * s * t)) := by
      simp only [diagDot, cVec]; field_simp [hd0, hd1]; ring
    rw [hid, hF, mul_zero]
  have ht3_S2 : t3 ∈ S2 := Finset.mem_union_right _
    ((mem_polarLine_iff c t3).mpr (hdot_mk (hQ_c s hQa_f hQb_f) (hQ_c t hQt1_f hQt2_f) hct3))
  exact hh.pair_eq_two_of_tri_bound h2 hxu (by linarith) ht1_S2 ht2_S2 ht3_S2
    (hdot_mk (hQ_a t hQt1_f) (hQ_b t hQt2_f) (by simp only [diagDot, aVec, bVec]; ring))
    (hdot_mk (hQ_a t hQt1_f) (hQ_c t hQt1_f hQt2_f) (by simp only [diagDot, aVec, cVec]; ring))
    (hdot_mk (hQ_b t hQt2_f) (hQ_c t hQt1_f hQt2_f) (by simp only [diagDot, bVec, cVec]; ring))

/-- **Master Interior-`u` 3-Polar-Line Theorem:**
For **EVERY** odd finite field `K` with `11 ≤ Fintype.card K`, fix ANY single `ε₀ : K` with
`¬ IsSquare (-ε₀)` and ANY single forbidden value `z_bad : K`.
If for every `z : K` with `z ≠ 0`, `1 + z ≠ 0`, `z ≠ z_bad` there exist `s, t : K` satisfying
`Valid3Polar ε₀ z s t`, then for EVERY normalized dual polymatroid `h` on `symPG2Graph K`
and EVERY distinct pair `x ≠ y : NonIsoPt K`, **`h {x, y} = 2`**! -/
theorem symPG2_pair_eq_two_of_interior_eps_avoiding_one
    (h2 : (2 : K) ≠ 0) (hK11 : 11 ≤ Fintype.card K)
    {ε₀ z_bad : K} (hε₀_nsq : ¬ IsSquare (-ε₀))
    (hcover : ∀ z : K, z ≠ 0 → 1 + z ≠ 0 → z ≠ z_bad → ∃ s t : K, Valid3Polar ε₀ z s t)
    {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    {x y : NonIsoPt K} (hxy_ne : x ≠ y) :
    h {x, y} = 2 := by
  by_cases horth : dot3 x.1 y.1 = 0
  · exact hh.orth_pair_eq_two horth
  · have hε₀ : ε₀ ≠ 0 := fun h0 => hε₀_nsq ⟨0, by rw [h0, neg_zero, mul_zero]⟩
    let intX : Finset (NonIsoPt K) := (polarLine x).filter (fun u => IsInterior u)
    have hintX_card : 5 ≤ intX.card := by
      dsimp only [intX]
      by_cases hxE : IsExterior x
      · have := ((polarLine_counts h2 x).2 hxE).2.2; omega
      · have := ((polarLine_counts h2 x).1 hxE).2.2; omega
    have hqw_ne : ∀ u ∈ intX, Q3 (cross3 y.1 u.1) ≠ 0 := by
      intro u hu
      have huL : u ∈ polarLine x := (Finset.mem_filter.mp hu).1
      have huInt : IsInterior u := (Finset.mem_filter.mp hu).2
      have huy_ne : u ≠ y := fun h0 => horth (by rw [← h0]; exact (mem_polarLine_iff x u).mp huL)
      have hcr_ne : cross3 y.1 u.1 ≠ (0, 0, 0) :=
        fun h0 => huy_ne (nonIso_eq_iff_cross3_zero.mpr h0).symm
      intro hq0
      obtain ⟨e1, e2, hu1, hu2, h12⟩ := exists_orth_basis_of_nonIso h2 u
      have hw_exp := orth_basis_expand hu1 hu2 h12 u.2.2 e1.2.2 e2.2.2 (cross3 y.1 u.1)
      have hwu : dot3 (cross3 y.1 u.1) u.1 = 0 := by rw [dot3_comm]; exact dot3_cross3_right _ _
      rw [hwu, zero_div] at hw_exp
      set a1 := dot3 (cross3 y.1 u.1) e1.1 / Q3 e1.1
      set a2 := dot3 (cross3 y.1 u.1) e2.1 / Q3 e2.1
      have hq_exp : a1 ^ 2 * Q3 e1.1 + a2 ^ 2 * Q3 e2.1 = 0 := by
        have : Q3 (cross3 y.1 u.1) = a1 ^ 2 * Q3 e1.1 + a2 ^ 2 * Q3 e2.1 := by
          conv_lhs => rw [hw_exp]
          simp only [Q3, dot3_vadd_left, dot3_vadd_right, dot3_vsmul_left, dot3_vsmul_right,
            hu1, hu2, h12, dot3_comm e1.1 u.1, dot3_comm e2.1 u.1, dot3_comm e2.1 e1.1]
          ring
        rw [← this, hq0]
      have ha2_ne : a2 ≠ 0 := by
        intro ha20
        rw [ha20] at hq_exp hw_exp
        have ha10 : a1 = 0 := by
          have : a1 * a1 * Q3 e1.1 = 0 := by linear_combination hq_exp
          exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right e1.2.2)).elim id id
        rw [ha10] at hw_exp
        exact hcr_ne (by rw [hw_exp]; simp [vadd, vsmul])
      have hdet_sq := det3_sq_of_orth hu1 hu2 h12
      apply huInt
      refine ⟨det3 u.1 e1.1 e2.1 * a1 / (a2 * Q3 e2.1), ?_⟩
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 (mul_ne_zero ha2_ne e2.2.2))]
      linear_combination -a1 ^ 2 * hdet_sq - Q3 u.1 * Q3 e2.1 * hq_exp
    by_cases hex_orth : ∃ u ∈ intX, dot3 y.1 u.1 ^ 2 - Q3 y.1 * Q3 u.1 = 0
    · rcases hex_orth with ⟨u, hu, huv0⟩
      have huL : u ∈ polarLine x := (Finset.mem_filter.mp hu).1
      have hxu : dot3 u.1 x.1 = 0 := by rw [dot3_comm]; exact (mem_polarLine_iff x u).mp huL
      let w := mkNonIso (cross3 y.1 u.1) (hqw_ne u hu)
      have hyw : dot3 y.1 w.1 = 0 := by
        rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_left _ _
      have huw : dot3 u.1 w.1 = 0 := by
        rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_right _ _
      have hqv : Q3 (cross3 y.1 w.1) ≠ 0 := by
        rw [Q3_cross3_of_orth hyw]; exact mul_ne_zero y.2.2 w.2.2
      let v := mkNonIso (cross3 y.1 w.1) hqv
      have hyv : dot3 v.1 y.1 = 0 := by
        rw [dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_left _ _
      have hvw : dot3 v.1 w.1 = 0 := by
        rw [dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_right _ _
      have huv : dot3 u.1 v.1 = 0 := by
        rw [dot3_comm, dot3_mkNonIso_eq_zero_iff]
        obtain ⟨cw, _, hcw⟩ := mkNonIso_spec (cross3 y.1 u.1) (hqw_ne u hu)
        rw [hcw, cross3_vsmul_right, cross3_cross3, dot3_comm, dot3_vsmul_right,
          dot3_vsub_right, dot3_vsmul_right, dot3_vsmul_right, dot3_comm u.1 y.1]
        have : dot3 y.1 u.1 * dot3 y.1 u.1 - dot3 y.1 y.1 * dot3 u.1 u.1 = 0 := by
          change dot3 y.1 u.1 * dot3 y.1 u.1 - Q3 y.1 * Q3 u.1 = 0
          linear_combination huv0
        rw [this, mul_zero]
      let S0 := insert y (polarLine u)
      let S1 := S0 ∪ polarLine v
      have hS1 : h S1 ≤ h S0 := hh.zero_cost_absorb_orth h2 (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem ((mem_polarLine_iff u w).mpr huw)) hyw hyv hvw
      exact hh.pair_eq_two_of_tri_bound h2 hxu hS1
        (Finset.mem_union_right _ ((mem_polarLine_iff v u).mpr (by rw [dot3_comm]; exact huv)))
        (Finset.mem_union_left _ (Finset.mem_insert_of_mem ((mem_polarLine_iff u v).mpr huv)))
        (Finset.mem_union_left _ (Finset.mem_insert_of_mem ((mem_polarLine_iff u w).mpr huw)))
        huv huw hvw
    · push Not at hex_orth
      let bad0 := intX.filter (fun u : NonIsoPt K => dot3 y.1 u.1 = 0)
      let badZ := intX.filter (fun u : NonIsoPt K =>
        (1 + z_bad) * dot3 y.1 u.1 ^ 2 = z_bad * Q3 y.1 * Q3 u.1)
      have hbad0_le : bad0.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun u1 hu1 u2 hu2 => ?_
        have h1x : dot3 x.1 u1.1 = 0 := (mem_polarLine_iff x u1).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu1).1).1
        have h2x : dot3 x.1 u2.1 = 0 := (mem_polarLine_iff x u2).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu2).1).1
        have h1y : dot3 y.1 u1.1 = 0 := (Finset.mem_filter.mp hu1).2
        have h2y : dot3 y.1 u2.1 = 0 := (Finset.mem_filter.mp hu2).2
        have hcr_ne : cross3 x.1 y.1 ≠ (0, 0, 0) := fun h0 => hxy_ne (nonIso_eq_iff_cross3_zero.mpr h0)
        have hp1 : cross3 (cross3 x.1 y.1) u1.1 = (0, 0, 0) := by
          rw [cross3_anticomm, cross3_cross3, dot3_comm u1.1 y.1, h1y, dot3_comm u1.1 x.1, h1x]
          simp [vsmul, vsub]
        have hp2 : cross3 (cross3 x.1 y.1) u2.1 = (0, 0, 0) := by
          rw [cross3_anticomm, cross3_cross3, dot3_comm u2.1 y.1, h2y, dot3_comm u2.1 x.1, h2x]
          simp [vsmul, vsub]
        rcases (cross3_eq_zero_iff_smul hcr_ne).mp hp1 with ⟨c1, hc1⟩
        rcases (cross3_eq_zero_iff_smul hcr_ne).mp hp2 with ⟨c2, hc2⟩
        have hc1_ne : c1 ≠ 0 := fun h0 => isPG2Rep_ne_zero u1.2.1 (by rw [hc1, h0]; simp [vsmul])
        have hsm : u2.1 = vsmul (c2 * c1⁻¹) u1.1 := by
          rw [hc1, hc2]; rcases cross3 x.1 y.1 with ⟨a, b, c⟩
          simp only [vsmul, Prod.mk.injEq]
          exact ⟨by field_simp [hc1_ne], by field_simp [hc1_ne], by field_simp [hc1_ne]⟩
        exact Subtype.ext (isPG2Rep_eq_of_smul u1.2.1 u2.2.1 hsm).1
      have hbadZ_le : badZ.card ≤ 2 := by
        by_cases hzb0 : z_bad = 0
        · have hsub : badZ ⊆ bad0 := by
            intro u hu
            rcases Finset.mem_filter.mp hu with ⟨huI, heq⟩
            rw [hzb0] at heq
            refine Finset.mem_filter.mpr ⟨huI, ?_⟩
            exact (mul_eq_zero.mp (by linear_combination heq : dot3 y.1 u.1 * dot3 y.1 u.1 = 0)).elim id id
          exact le_trans (Finset.card_le_card hsub) (by omega)
        · obtain ⟨f1, f2, hxf1, hxf2, hf12⟩ := exists_orth_basis_of_nonIso h2 x
          set q1 := Q3 f1.1; set q2 := Q3 f2.1
          set y1 := dot3 y.1 f1.1; set y2 := dot3 y.1 f2.1
          have hq1 : q1 ≠ 0 := f1.2.2
          have hq2 : q2 ≠ 0 := f2.2.2
          have hy12 : y1 ≠ 0 ∨ y2 ≠ 0 := by
            by_contra hall; push Not at hall
            have hy_exp := orth_basis_expand hxf1 hxf2 hf12 x.2.2 hq1 hq2 y.1
            rw [show dot3 y.1 f1.1 = 0 from hall.1, show dot3 y.1 f2.1 = 0 from hall.2,
              zero_div, zero_div] at hy_exp
            have hsm : y.1 = vsmul (dot3 y.1 x.1 / Q3 x.1) x.1 := by
              conv_lhs => rw [hy_exp]
              rcases x.1 with ⟨a, b, c⟩
              simp [vadd, vsmul]
            exact hxy_ne (Subtype.ext (isPG2Rep_eq_of_smul x.2.1 y.2.1 hsm).1)
          set c2 := (1 + z_bad) * y2 ^ 2 - z_bad * Q3 y.1 * q2
          set c1 := 2 * (1 + z_bad) * y1 * y2
          set c0 := (1 + z_bad) * y1 ^ 2 - z_bad * Q3 y.1 * q1
          have hpoly_ne : c2 ≠ 0 ∨ c1 ≠ 0 ∨ c0 ≠ 0 := by
            by_contra hall; push Not at hall
            rcases hall with ⟨hc2, hc1, hc0⟩
            by_cases h1pz : 1 + z_bad = 0
            · dsimp only [c0] at hc0; rw [h1pz] at hc0
              exact mul_ne_zero (mul_ne_zero hzb0 y.2.2) hq1 (by linear_combination -hc0)
            · have hy1y2 : y1 * y2 = 0 := by
                have : 2 * (1 + z_bad) * (y1 * y2) = 0 := by dsimp only [c1] at hc1; linear_combination hc1
                exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 h1pz)
              rcases mul_eq_zero.mp hy1y2 with hy10 | hy20
              · dsimp only [c0] at hc0; rw [hy10] at hc0
                exact mul_ne_zero (mul_ne_zero hzb0 y.2.2) hq1 (by linear_combination -hc0)
              · dsimp only [c2] at hc2; rw [hy20] at hc2
                exact mul_ne_zero (mul_ne_zero hzb0 y.2.2) hq2 (by linear_combination -hc2)
          let badZ_rest := badZ.erase f2
          let rootSet := Finset.univ.filter (fun τ : K => c2 * τ ^ 2 + c1 * τ + c0 = 0)
          have hrest_le : badZ_rest.card ≤ rootSet.card := by
            refine Finset.card_le_card_of_injOn
              (fun u : NonIsoPt K => (dot3 u.1 f2.1 / q2) / (dot3 u.1 f1.1 / q1)) ?_ ?_
            · intro u hu
              have huB : u ∈ badZ := Finset.mem_of_mem_erase hu
              have huf2 : u ≠ f2 := Finset.ne_of_mem_erase hu
              have huL : u ∈ polarLine x := (Finset.mem_filter.mp (Finset.mem_filter.mp huB).1).1
              have huEq : (1 + z_bad) * dot3 y.1 u.1 ^ 2 = z_bad * Q3 y.1 * Q3 u.1 :=
                (Finset.mem_filter.mp huB).2
              have hu_exp := orth_basis_expand hxf1 hxf2 hf12 x.2.2 hq1 hq2 u.1
              rw [dot3_comm u.1 x.1, (mem_polarLine_iff x u).mp huL, zero_div] at hu_exp
              set a1 := dot3 u.1 f1.1 / q1
              set a2 := dot3 u.1 f2.1 / q2
              have ha1_ne : a1 ≠ 0 := by
                intro ha10; apply huf2
                have hsm : u.1 = vsmul a2 f2.1 := by
                  rw [hu_exp, ha10]; rcases f2.1 with ⟨r1, r2, r3⟩; simp [vadd, vsmul]
                exact Subtype.ext (isPG2Rep_eq_of_smul f2.2.1 u.2.1 hsm).1.symm
              set τ := a2 / a1
              have hu_sm : u.1 = vsmul a1 (vadd f1.1 (vsmul τ f2.1)) := by
                rw [hu_exp]
                have ha2_eq : a2 = a1 * τ := by dsimp only [τ]; field_simp [ha1_ne]
                rw [ha2_eq]; rcases f1.1 with ⟨r1, r2, r3⟩; rcases f2.1 with ⟨s1, s2, s3⟩
                simp only [vadd, vsmul, zero_mul, zero_add, Prod.mk.injEq]
                exact ⟨by ring, by ring, by ring⟩
              have hyu_eq : dot3 y.1 u.1 = a1 * (y1 + τ * y2) := by
                rw [hu_sm, dot3_vsmul_right, dot3_vadd_right, dot3_vsmul_right]
              have hqu_eq : Q3 u.1 = a1 ^ 2 * (q1 + τ ^ 2 * q2) := by
                rw [hu_sm, Q3_vsmul, Q3_vadd, dot3_vsmul_right, hf12, Q3_vsmul]
                change a1 * a1 * (q1 + 2 * (τ * 0) + τ * τ * q2) = a1 ^ 2 * (q1 + τ ^ 2 * q2)
                ring
              rw [hyu_eq, hqu_eq] at huEq
              have hmul0 : a1 ^ 2 * (c2 * τ ^ 2 + c1 * τ + c0) = 0 := by
                dsimp only [c2, c1, c0]; linear_combination huEq
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero 2 ha1_ne)⟩
            · intro u1 hu1 u2 hu2 hτ
              have h1B := Finset.mem_of_mem_erase hu1
              have h2B := Finset.mem_of_mem_erase hu2
              have h1f2 := Finset.ne_of_mem_erase hu1
              have h2f2 := Finset.ne_of_mem_erase hu2
              have h1L := (Finset.mem_filter.mp (Finset.mem_filter.mp h1B).1).1
              have h2L := (Finset.mem_filter.mp (Finset.mem_filter.mp h2B).1).1
              have h1_exp := orth_basis_expand hxf1 hxf2 hf12 x.2.2 hq1 hq2 u1.1
              have h2_exp := orth_basis_expand hxf1 hxf2 hf12 x.2.2 hq1 hq2 u2.1
              rw [dot3_comm u1.1 x.1, (mem_polarLine_iff x u1).mp h1L, zero_div] at h1_exp
              rw [dot3_comm u2.1 x.1, (mem_polarLine_iff x u2).mp h2L, zero_div] at h2_exp
              set a1 := dot3 u1.1 f1.1 / q1; set b1 := dot3 u1.1 f2.1 / q2
              set a2 := dot3 u2.1 f1.1 / q1; set b2 := dot3 u2.1 f2.1 / q2
              have ha1_ne : a1 ≠ 0 := by
                intro ha; apply h1f2
                have hsm : u1.1 = vsmul b1 f2.1 := by
                  rw [h1_exp, ha]; rcases f2.1 with ⟨r1, r2, r3⟩; simp [vadd, vsmul]
                exact Subtype.ext (isPG2Rep_eq_of_smul f2.2.1 u1.2.1 hsm).1.symm
              have ha2_ne : a2 ≠ 0 := by
                intro ha; apply h2f2
                have hsm : u2.1 = vsmul b2 f2.1 := by
                  rw [h2_exp, ha]; rcases f2.1 with ⟨r1, r2, r3⟩; simp [vadd, vsmul]
                exact Subtype.ext (isPG2Rep_eq_of_smul f2.2.1 u2.2.1 hsm).1.symm
              have hsm : u2.1 = vsmul (a2 / a1) u1.1 := by
                rw [h1_exp, h2_exp]
                have hb2 : b2 = (a2 / a1) * b1 := by
                  have : b1 / a1 = b2 / a2 := hτ
                  field_simp [ha1_ne, ha2_ne] at this ⊢; linear_combination -this
                rw [hb2]; rcases f1.1 with ⟨r1, r2, r3⟩; rcases f2.1 with ⟨s1, s2, s3⟩
                simp only [vadd, vsmul, zero_mul, zero_add, Prod.mk.injEq]
                exact ⟨by field_simp [ha1_ne], by field_simp [ha1_ne], by field_simp [ha1_ne]⟩
              exact Subtype.ext (isPG2Rep_eq_of_smul u1.2.1 u2.2.1 hsm).1
          by_cases hf2_mem : f2 ∈ badZ
          · have hc2_zero : c2 = 0 := by
              have hEq := (Finset.mem_filter.mp hf2_mem).2
              dsimp only [c2, y2, q2]; linear_combination hEq
            have hlin_ne : c1 ≠ 0 ∨ c0 ≠ 0 := by
              rcases hpoly_ne with h0 | h1 | h2'
              · exact absurd hc2_zero h0
              · exact Or.inl h1
              · exact Or.inr h2'
            have hroot_le1 : rootSet.card ≤ 1 := by
              refine Finset.card_le_one.mpr fun t1 ht1 t2 ht2 => ?_
              have e1 := (Finset.mem_filter.mp ht1).2
              have e2 := (Finset.mem_filter.mp ht2).2
              rw [hc2_zero, zero_mul, zero_add] at e1 e2
              by_cases hc1_ne : c1 = 0
              · exfalso
                rw [hc1_ne, zero_mul, zero_add] at e1
                exact (hlin_ne.resolve_left (not_not.mpr hc1_ne)) e1
              · exact mul_left_cancel₀ hc1_ne (by linear_combination e1 - e2)
            have hcard_er : badZ.card = badZ_rest.card + 1 := by
              dsimp only [badZ_rest]
              rw [Finset.card_erase_of_mem hf2_mem]; have := Finset.card_pos.mpr ⟨f2, hf2_mem⟩; omega
            omega
          · have hcard_er : badZ.card = badZ_rest.card := by
              dsimp only [badZ_rest]; rw [Finset.erase_eq_of_notMem hf2_mem]
            let f : K[X] := Polynomial.C c2 * X ^ 2 + Polynomial.C c1 * X + Polynomial.C c0
            have hf_ne : f ≠ 0 := by
              intro h0
              rcases hpoly_ne with hc2 | hc1 | hc0
              · apply hc2; have := congrArg (fun p : K[X] => p.coeff 2) h0
                simp only [f, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                  Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
                norm_num at this; exact this
              · apply hc1; have := congrArg (fun p : K[X] => p.coeff 1) h0
                simp only [f, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                  Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
                norm_num at this; exact this
              · apply hc0; have := congrArg (fun p : K[X] => p.coeff 0) h0
                simp only [f, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                  Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
                norm_num at this; exact this
            have hdeg : f.natDegree ≤ 2 := by
              rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
              intro N hN
              simp only [f, Polynomial.coeff_add, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
              have hN0 : N ≠ 0 := by omega
              have h1N : (1 : ℕ) ≠ N := by omega
              have hN2 : N ≠ 2 := by omega
              simp [hN0, h1N, hN2]
            have hsub : rootSet.val ⊆ f.roots := by
              intro τ hτ
              rw [Polynomial.mem_roots hf_ne, Polynomial.IsRoot]
              simpa [f] using (Finset.mem_filter.mp (Finset.mem_def.mpr hτ)).2
            have hroot_le2 : rootSet.card ≤ 2 :=
              le_trans (Multiset.card_le_card ((Multiset.le_iff_subset rootSet.nodup).mpr hsub))
                (le_trans (Polynomial.card_roots' f) hdeg)
            omega
      have hex : (intX \ (bad0 ∪ badZ)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have h1 := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        have h2' := Finset.card_union_le bad0 badZ
        omega
      rcases hex with ⟨u, hu_mem⟩
      rcases Finset.mem_sdiff.mp hu_mem with ⟨huI, huGood⟩
      have huL : u ∈ polarLine x := (Finset.mem_filter.mp huI).1
      have huInt : IsInterior u := (Finset.mem_filter.mp huI).2
      have hxu : dot3 u.1 x.1 = 0 := by rw [dot3_comm]; exact (mem_polarLine_iff x u).mp huL
      have hyu_ne : dot3 y.1 u.1 ≠ 0 := fun h0 =>
        huGood (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huI, h0⟩))
      have hzb_ne : (1 + z_bad) * dot3 y.1 u.1 ^ 2 ≠ z_bad * Q3 y.1 * Q3 u.1 := fun h0 =>
        huGood (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huI, h0⟩))
      have huv_raw_ne : dot3 y.1 u.1 ^ 2 - Q3 y.1 * Q3 u.1 ≠ 0 := hex_orth u huI
      let w := mkNonIso (cross3 y.1 u.1) (hqw_ne u huI)
      have hyw : dot3 y.1 w.1 = 0 := by
        rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_left _ _
      have huw : dot3 u.1 w.1 = 0 := by
        rw [dot3_comm, dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_right _ _
      have hqv : Q3 (cross3 y.1 w.1) ≠ 0 := by
        rw [Q3_cross3_of_orth hyw]; exact mul_ne_zero y.2.2 w.2.2
      let v := mkNonIso (cross3 y.1 w.1) hqv
      have hyv : dot3 v.1 y.1 = 0 := by
        rw [dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_left _ _
      have hvw : dot3 v.1 w.1 = 0 := by
        rw [dot3_mkNonIso_eq_zero_iff, dot3_comm]; exact dot3_cross3_right _ _
      obtain ⟨cw, hcw_ne, hcw⟩ := mkNonIso_spec (cross3 y.1 u.1) (hqw_ne u huI)
      obtain ⟨cv, hcv_ne, hcv⟩ := mkNonIso_spec (cross3 y.1 w.1) hqv
      have hv_explicit : v.1 = vsmul (cv * cw) (vsub (vsmul (dot3 y.1 u.1) y.1) (vsmul (Q3 y.1) u.1)) := by
        rw [hcv, hcw, cross3_vsmul_right, cross3_cross3]
        rcases y.1 with ⟨y1, y2, y3⟩; rcases u.1 with ⟨u1, u2, u3⟩
        simp only [vsmul, vsub, Q3, dot3, Prod.mk.injEq]
        exact ⟨by ring, by ring, by ring⟩
      have huv_val : dot3 u.1 v.1 = (cv * cw) * (dot3 y.1 u.1 ^ 2 - Q3 y.1 * Q3 u.1) := by
        rw [hv_explicit, dot3_vsmul_right, dot3_vsub_right, dot3_vsmul_right, dot3_vsmul_right,
          dot3_comm u.1 y.1]
        change cv * cw * (dot3 y.1 u.1 * dot3 y.1 u.1 - Q3 y.1 * Q3 u.1) = _
        ring
      have huv_ne : dot3 u.1 v.1 ≠ 0 := by
        rw [huv_val]; exact mul_ne_zero (mul_ne_zero hcv_ne hcw_ne) huv_raw_ne
      have hQv_val : Q3 v.1 = (cv * cw) ^ 2 * Q3 y.1 * (Q3 y.1 * Q3 u.1 - dot3 y.1 u.1 ^ 2) := by
        rw [hcv, Q3_vsmul, Q3_cross3_of_orth hyw, hcw, Q3_vsmul, Q3_cross3]
        ring
      set z : K := Q3 u.1 * Q3 v.1 / dot3 u.1 v.1 ^ 2 - 1
      have hz_formula : z = dot3 y.1 u.1 ^ 2 / (Q3 y.1 * Q3 u.1 - dot3 y.1 u.1 ^ 2) := by
        dsimp only [z]
        rw [hQv_val, huv_val]
        have hden1 : cv * cw ≠ 0 := mul_ne_zero hcv_ne hcw_ne
        have hden2 : Q3 y.1 * Q3 u.1 - dot3 y.1 u.1 ^ 2 ≠ 0 := fun h0 =>
          huv_raw_ne (by linear_combination -h0)
        have hden2' : Q3 u.1 * Q3 y.1 - dot3 y.1 u.1 ^ 2 ≠ 0 := by rwa [mul_comm]
        have hsq : (cv * cw * (dot3 y.1 u.1 ^ 2 - Q3 y.1 * Q3 u.1)) ^ 2 =
            (cv * cw) ^ 2 * (Q3 y.1 * Q3 u.1 - dot3 y.1 u.1 ^ 2) ^ 2 := by ring
        rw [hsq]
        field_simp [hden1, hden2, hden2']; ring
      have hz0 : z ≠ 0 := by
        rw [hz_formula]
        exact div_ne_zero (pow_ne_zero 2 hyu_ne) (fun h0 => huv_raw_ne (by linear_combination -h0))
      have hz1 : 1 + z ≠ 0 := by
        dsimp only [z]
        rw [add_sub_cancel]
        exact div_ne_zero (mul_ne_zero u.2.2 v.2.2) (pow_ne_zero 2 huv_ne)
      have hz_ne_bad : z ≠ z_bad := by
        rw [hz_formula]; intro hEq
        have hden : Q3 y.1 * Q3 u.1 - dot3 y.1 u.1 ^ 2 ≠ 0 := fun h0 =>
          huv_raw_ne (by linear_combination -h0)
        apply hzb_ne
        have h1 := (div_eq_iff hden).mp hEq
        linear_combination h1
      have hratio_sq : IsSquare (ε₀ * Q3 u.1) := by
        have : ε₀ * Q3 u.1 = (-ε₀) * (-Q3 u.1) := by ring
        rw [this]
        exact isSquare_mul_of_not_isSquare h2 (neg_ne_zero.mpr hε₀) (neg_ne_zero.mpr u.2.2) hε₀_nsq huInt
      rcases hratio_sq with ⟨r, hr⟩
      have hr0 : r ≠ 0 := fun h0 => mul_ne_zero hε₀ u.2.2 (by rw [hr, h0, mul_zero])
      have hε_rel : (Q3 u.1)⁻¹ = ε₀ * (r * r)⁻¹ := by
        rw [← hr]; field_simp [hε₀, u.2.2]
      obtain ⟨s0, t0, hval0⟩ := hcover z hz0 hz1 hz_ne_bad
      have hval := valid3Polar_scale hr0 hval0
      rw [← hε_rel] at hval
      exact pair_eq_two_of_valid3Polar h2 hh hxu hyv hyw huw hvw huv_ne hval

/-- **Headline Theorem 2 (`symPG2_pair_eq_two_of_card_ge_37`):**
For **EVERY** odd-characteristic finite field `K` with `37 ≤ Fintype.card K`, EVERY normalized
dual polymatroid `h` on `symPG2Graph K`, and EVERY distinct pair `x ≠ y : NonIsoPt K`,
**`h {x, y} = 2`**! -/
theorem symPG2_pair_eq_two_of_card_ge_37
    (hchar : ringChar K ≠ 2) (hK37 : 37 ≤ Fintype.card K)
    {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    {x y : NonIsoPt K} (hxy_ne : x ≠ y) :
    h {x, y} = 2 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  have hex_nsq : ∃ η : K, ¬ IsSquare η := by
    by_contra hall; push Not at hall
    have hall_eq : Finset.univ.filter (fun x : K => IsSquare x) = Finset.univ := by
      ext a; simp [hall a]
    have h1 := card_all_squares h2
    rw [hall_eq, Finset.card_univ] at h1
    omega
  rcases hex_nsq with ⟨η, hη⟩
  let ε₀ : K := -η
  have hε₀_nsq : ¬ IsSquare (-ε₀) := by simpa [ε₀] using hη
  have hε₀ : ε₀ ≠ 0 := fun h0 => hε₀_nsq ⟨0, by rw [h0, neg_zero, mul_zero]⟩
  refine symPG2_pair_eq_two_of_interior_eps_avoiding_one h2 (by omega) (z_bad := 8) hε₀_nsq ?_ hh hxy_ne
  intro z hz0 hz1 hz8
  have h3 := stepanov_14x15_cubic_lower_bound h2 hK37 hε₀ hz0 hz1 hz8
  let goodT := Finset.univ.filter (fun T : K =>
    T ≠ 0 ∧ IsSquare T ∧ (stepanovGz ε₀ z).eval T ≠ 0 ∧ IsSquare ((stepanovGz ε₀ z).eval T))
  let badT : Finset K := {-ε₀⁻¹, -((1 + z) * ε₀)⁻¹}
  have hexT : (goodT \ badT).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    have hbad_le : badT.card ≤ 2 := Finset.card_le_two
    have h3' : 3 ≤ goodT.card := h3
    omega
  rcases hexT with ⟨T, hT⟩
  rcases Finset.mem_sdiff.mp hT with ⟨hTgood, hTnotBad⟩
  rcases Finset.mem_filter.mp hTgood with ⟨_, hT0, hTsq, _, hg_sq⟩
  have hbad1 : 1 + ε₀ * T ≠ 0 := by
    intro h0; apply hTnotBad
    refine Finset.mem_insert.mpr (Or.inl ?_)
    field_simp [hε₀]; linear_combination h0
  have hbad2 : 1 + (1 + z) * ε₀ * T ≠ 0 := by
    intro h0; apply hTnotBad
    refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
    field_simp [hz1, hε₀]; linear_combination h0
  exact exists_valid3Polar_of_good_T h2 hε₀ hz0 hT0 hTsq hg_sq hbad1 hbad2

end ThreePolarSeparation

/-!
==============================================================================
SECTION 3: All 9 Small Odd Fields (`q ∈ {7, 11, 13, 17, 19, 23, 25, 29, 31}`)
+ `q = 5` & Complete All-Odd Pair Separation (`symPG2_pair_eq_two_all_odd`)
==============================================================================
-/

section SmallOddFields

/-- Transport `IsSymPG2DualPoly` pair-separation across any ring isomorphism `e : K ≃+* L`. -/
lemma symPG2_pair_eq_two_of_ringEquiv
    {K L : Type*} [Field K] [Fintype K] [DecidableEq K] [Field L] [Fintype L] [DecidableEq L]
    (e : K ≃+* L)
    (hL : ∀ {h : Finset (NonIsoPt L) → ℝ}, IsSymPG2DualPoly L h →
      ∀ x y : NonIsoPt L, x ≠ y → h {x, y} = 2)
    {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    {x y : NonIsoPt K} (hxy : x ≠ y) :
    h {x, y} = 2 := by
  let mapV : Vec3 K → Vec3 L := fun v => (e v.1, e v.2.1, e v.2.2)
  let invV : Vec3 L → Vec3 K := fun v => (e.symm v.1, e.symm v.2.1, e.symm v.2.2)
  have hdot : ∀ u v : Vec3 K, dot3 (mapV u) (mapV v) = e (dot3 u v) := fun u v => by
    simp [mapV, dot3]
  have hQ : ∀ u : Vec3 K, Q3 (mapV u) = e (Q3 u) := fun u => hdot u u
  have hrep : ∀ u : Vec3 K, IsPG2Rep (mapV u) ↔ IsPG2Rep u := fun u => by
    simp only [IsPG2Rep, mapV]
    constructor
    · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inl (e.injective (by simpa using h1))
      · exact Or.inr (Or.inl ⟨e.injective (by simpa using h1), e.injective (by simpa using h2)⟩)
      · exact Or.inr (Or.inr ⟨e.injective (by simpa using h1), e.injective (by simpa using h2),
          e.injective (by simpa using h3)⟩)
    · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inl (by simp [h1])
      · exact Or.inr (Or.inl ⟨by simp [h1], by simp [h2]⟩)
      · exact Or.inr (Or.inr ⟨by simp [h1], by simp [h2], by simp [h3]⟩)
  have hrep_inv : ∀ u : Vec3 L, IsPG2Rep (invV u) ↔ IsPG2Rep u := fun u => by
    have h1 : mapV (invV u) = u := by
      rcases u with ⟨a, b, c⟩; simp [mapV, invV]
    rw [← hrep (invV u), h1]
  have hQ_inv : ∀ u : Vec3 L, Q3 (invV u) = e.symm (Q3 u) := fun u => by
    simp [invV, Q3, dot3]
  let eqPt : NonIsoPt K ≃ NonIsoPt L :=
    { toFun := fun p => ⟨mapV p.1, (hrep p.1).mpr p.2.1, fun h0 => p.2.2 (e.injective (by rw [← hQ, h0, map_zero]))⟩
      invFun := fun p => ⟨invV p.1, (hrep_inv p.1).mpr p.2.1, fun h0 => p.2.2 (e.symm.injective (by rw [← hQ_inv, h0, map_zero]))⟩
      left_inv := fun ⟨⟨a, b, c⟩, _, _⟩ => Subtype.ext (by simp [mapV, invV])
      right_inv := fun ⟨⟨a, b, c⟩, _, _⟩ => Subtype.ext (by simp [mapV, invV]) }
  have hadj : ∀ u v : NonIsoPt L, (symPG2Graph L).Adj u v ↔ (symPG2Graph K).Adj (eqPt.symm u) (eqPt.symm v) := by
    intro u v
    change (u ≠ v ∧ dot3 u.1 v.1 ≠ 0) ↔ (eqPt.symm u ≠ eqPt.symm v ∧ dot3 (eqPt.symm u).1 (eqPt.symm v).1 ≠ 0)
    have hne_iff : u ≠ v ↔ eqPt.symm u ≠ eqPt.symm v := eqPt.symm.injective.ne_iff.symm
    have hd_eq : dot3 (eqPt.symm u).1 (eqPt.symm v).1 = e.symm (dot3 u.1 v.1) := by
      change dot3 (invV u.1) (invV v.1) = e.symm (dot3 u.1 v.1)
      simp [invV, dot3]
    rw [hne_iff, hd_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h0 => h2 (e.symm.injective (by rw [h0, map_zero]))⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h0 => h2 (by rw [h0, map_zero])⟩
  let h' : Finset (NonIsoPt L) → ℝ := fun A => h (A.image eqPt.symm)
  have hh' : IsSymPG2DualPoly L h' :=
    { poly :=
        { empty_eq := by simp [h', hh.poly.empty_eq]
          mono := fun hAB => hh.poly.mono (Finset.image_subset_image hAB)
          submod := fun A B => by
            dsimp only [h']
            rw [Finset.image_union, Finset.image_inter _ _ eqPt.symm.injective]
            exact hh.poly.submod _ _ }
      univ_eq := by
        dsimp only [h']
        have huniv : Finset.univ.image eqPt.symm = Finset.univ := by
          ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          exact ⟨eqPt p, eqPt.symm_apply_apply p⟩
        rw [huniv, hh.univ_eq]
      marg := fun v A hv hno => by
        dsimp only [h']
        rw [Finset.image_insert]
        refine hh.marg (eqPt.symm v) (A.image eqPt.symm) ?_ ?_
        · intro hm
          rcases Finset.mem_image.mp hm with ⟨a, ha, heq⟩
          exact hv (eqPt.symm.injective heq ▸ ha)
        · intro u hu
          rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
          exact fun h1 => hno a ha ((hadj v a).mpr h1) }
  have h2 := hL hh' (eqPt x) (eqPt y) (eqPt.injective.ne hxy)
  dsimp only [h'] at h2
  have him : ({eqPt x, eqPt y} : Finset (NonIsoPt L)).image eqPt.symm = {x, y} := by
    ext p; simp [eqPt.symm_apply_apply]
  rwa [him] at h2

/-- Any finite field `K` of prime cardinality `p` is ring-isomorphic to `ZMod p`. -/
noncomputable def ringEquivZModOfCardPrime
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime]
    (hcard : Fintype.card K = p) : ZMod p ≃+* K := by
  have hchar_eq : ringChar K = p := by
    have hp_pos : ringChar K ≠ 0 := by
      intro h0
      have hch0 : CharP K 0 := h0 ▸ ringChar.charP K
      have : CharZero K := CharP.charP_to_charZero K
      exact not_finite K
    have hprime : Nat.Prime (ringChar K) :=
      (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right hp_pos
    have : Fact (Nat.Prime (ringChar K)) := ⟨hprime⟩
    obtain ⟨r, _, hK⟩ := FiniteField.card K (ringChar K)
    rw [hcard] at hK
    have hdvd : ringChar K ∣ p := by
      rw [hK]; exact dvd_pow_self _ r.pos.ne'
    exact (Nat.prime_dvd_prime_iff_eq hprime Fact.out).mp hdvd
  have hchP : CharP K p := hchar_eq ▸ ringChar.charP K
  let f : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨f.injective, by rw [ZMod.card p, hcard]⟩
  exact RingEquiv.ofBijective f hbij

/-- Transport `Valid3Polar` along any ring isomorphism `e : R ≃+* K`. -/
lemma valid3Polar_map {R K : Type*} [Field R] [Field K] (e : R ≃+* K)
    {ε z s t : R} (h : Valid3Polar ε z s t) :
    Valid3Polar (e ε) (e z) (e s) (e t) := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  have hne : ∀ x : R, x ≠ 0 → e x ≠ 0 := fun x hx h0 => hx (e.injective (by rw [h0, map_zero]))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [map_add, map_mul, map_one, map_pow] using hne _ h1
  · simpa [map_add, map_mul, map_one, map_pow] using hne _ h2
  · simpa [map_add, map_mul, map_one, map_pow] using hne _ h3
  · simpa [map_add, map_mul, map_one, map_pow] using hne _ h4
  · have := congrArg e h5
    simpa [map_add, map_mul, map_one, map_pow, map_zero] using this

/-- Decidable boolean checker for `Valid3Polar` over any finite commutative ring. -/
private def valid3PolarCheck {R : Type*} [CommRing R] [DecidableEq R] (ε z s t : R) : Bool :=
  decide (1 + ε * (s * s) ≠ 0) &&
  decide (1 + (1 + z) * ε * (s * s) ≠ 0) &&
  decide (1 + ε * (t * t) ≠ 0) &&
  decide (1 + (1 + z) * ε * (t * t) ≠ 0) &&
  decide ((1 + ε * (s * s)) * (1 + ε * (t * t)) + z * ε * s * t * (1 + ε * s * t) = 0)

private lemma valid3Polar_of_check {K : Type*} [Field K] [DecidableEq K] {ε z s t : K}
    (h : valid3PolarCheck ε z s t = true) : Valid3Polar ε z s t := by
  simp only [valid3PolarCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  exact ⟨by rwa [sq], by rwa [sq], by rwa [sq], by rwa [sq], by simpa [sq] using h5⟩

/-- Universal prime-field wrapper: given a `decide`-verified witness table `w : ZMod p → ZMod p × ZMod p`
at a single interior `ε₀` (`¬ IsSquare (-ε₀)`) missing at most `z_bad`, prove `h {x, y} = 2` for EVERY
field `K` of cardinality `p ≥ 11`! -/
private lemma symPG2_pair_eq_two_of_prime_table
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p) (hcard : Fintype.card K = p)
    (ε₀ z_bad : ZMod p) (w : ZMod p → ZMod p × ZMod p)
    (hnsq : ∀ r : ZMod p, r * r ≠ -ε₀)
    (hcheck : ∀ z : ZMod p, z ≠ 0 → 1 + z ≠ 0 → z ≠ z_bad →
      valid3PolarCheck ε₀ z (w z).1 (w z).2 = true)
    {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    {x y : NonIsoPt K} (hxy_ne : x ≠ y) :
    h {x, y} = 2 := by
  let e : ZMod p ≃+* K := ringEquivZModOfCardPrime hcard
  have h2 : (2 : K) ≠ 0 := by
    have hp2 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    intro h0; exact hp2 (e.injective (by rw [map_ofNat, map_zero]; exact h0))
  have hε₀_nsq : ¬ IsSquare (-e ε₀) := by
    rintro ⟨r, hr⟩
    have hr' : e.symm r * e.symm r = -ε₀ := by
      apply e.injective
      simp only [map_mul, map_neg, RingEquiv.apply_symm_apply]
      exact hr.symm
    exact hnsq (e.symm r) hr'
  refine symPG2_pair_eq_two_of_interior_eps_avoiding_one h2 (by omega) (ε₀ := e ε₀) (z_bad := e z_bad)
    hε₀_nsq ?_ hh hxy_ne
  intro z hz0 hz1 hzb
  set z0 : ZMod p := e.symm z
  have hz_eq : e z0 = z := e.apply_symm_apply z
  have hz0' : z0 ≠ 0 := fun h0 => hz0 (by rw [← hz_eq, h0, map_zero])
  have hz1' : 1 + z0 ≠ 0 := fun h0 => hz1 (by
    have := congrArg e h0; simp only [map_add, map_one, map_zero, hz_eq] at this; exact this)
  have hzb' : z0 ≠ z_bad := fun h0 => hzb (by rw [← hz_eq, h0])
  have hv0 : Valid3Polar ε₀ z0 (w z0).1 (w z0).2 := valid3Polar_of_check (hcheck z0 hz0' hz1' hzb')
  have hv := valid3Polar_map e hv0
  rw [hz_eq] at hv
  exact ⟨e (w z0).1, e (w z0).2, hv⟩

/-! ### Explicit Pure-Kernel Witness Tables for `p ∈ {11, 13, 17, 19, 23, 29, 31}` -/

private def w3p_11 (z : ZMod 11) : ZMod 11 × ZMod 11 :=
  match z.val with
  | 1 => (2, 6)   | 2 => (1, 2)   | 3 => (2, 3)   | 4 => (1, 6)
  | 6 => (1, 4)   | 7 => (4, 6)   | 8 => (2, 9)   | 9 => (3, 5)
  | _ => (0, 0)

private def w3p_13 (z : ZMod 13) : ZMod 13 × ZMod 13 :=
  match z.val with
  | 1 => (1, 7)   | 2 => (1, 10)  | 3 => (2, 6)   | 4 => (4, 6)
  | 5 => (3, 4)   | 6 => (3, 9)   | 7 => (1, 3)   | 9 => (2, 9)
  | 10 => (1, 4)  | 11 => (1, 2)
  | _ => (0, 0)

private def w3p_17 (z : ZMod 17) : ZMod 17 × ZMod 17 :=
  match z.val with
  | 1 => (1, 5)   | 2 => (1, 2)   | 3 => (1, 6)   | 4 => (2, 8)
  | 5 => (2, 3)   | 6 => (1, 12)  | 7 => (3, 7)   | 8 => (6, 11)
  | 9 => (5, 7)   | 10 => (4, 5)  | 11 => (3, 13) | 12 => (2, 4)
  | 13 => (1, 10) | 14 => (1, 4)  | 15 => (1, 3)
  | _ => (0, 0)

private def w3p_19 (z : ZMod 19) : ZMod 19 × ZMod 19 :=
  match z.val with
  | 1 => (6, 9)   | 2 => (4, 10)  | 3 => (1, 10)  | 4 => (1, 4)
  | 5 => (1, 7)   | 6 => (2, 6)   | 7 => (2, 4)   | 9 => (2, 15)
  | 10 => (1, 6)  | 11 => (1, 2)  | 12 => (5, 6)  | 13 => (1, 12)
  | 14 => (1, 13) | 15 => (3, 9)  | 16 => (1, 5)  | 17 => (2, 12)
  | _ => (0, 0)

private def w3p_23 (z : ZMod 23) : ZMod 23 × ZMod 23 :=
  match z.val with
  | 1 => (1, 19)  | 2 => (1, 16)  | 3 => (2, 5)   | 4 => (2, 10)
  | 5 => (3, 9)   | 6 => (1, 2)   | 7 => (1, 6)   | 8 => (10, 13)
  | 9 => (1, 5)   | 10 => (1, 11) | 11 => (3, 4)  | 12 => (1, 12)
  | 13 => (1, 7)  | 14 => (2, 6)  | 15 => (4, 15) | 16 => (3, 6)
  | 17 => (2, 12) | 18 => (1, 8)  | 19 => (1, 4)  | 20 => (3, 5)
  | 21 => (4, 11)
  | _ => (0, 0)

private def w3p_29 (z : ZMod 29) : ZMod 29 × ZMod 29 :=
  match z.val with
  | 1 => (1, 26)  | 2 => (1, 18)  | 3 => (1, 2)   | 4 => (2, 16)
  | 5 => (1, 15)  | 6 => (1, 21)  | 7 => (1, 8)   | 8 => (11, 18)
  | 9 => (1, 3)   | 10 => (1, 22) | 11 => (1, 5)  | 12 => (2, 8)
  | 13 => (2, 11) | 14 => (4, 10) | 15 => (2, 6)  | 16 => (3, 10)
  | 17 => (1, 6)  | 18 => (6, 20) | 19 => (1, 12) | 20 => (4, 15)
  | 21 => (2, 20) | 22 => (1, 11) | 23 => (2, 9)  | 24 => (1, 4)
  | 25 => (4, 8)  | 26 => (2, 19) | 27 => (4, 9)
  | _ => (0, 0)

private def w3p_31 (z : ZMod 31) : ZMod 31 × ZMod 31 :=
  match z.val with
  | 1 => (1, 18)  | 2 => (2, 19)  | 3 => (1, 9)   | 4 => (2, 13)
  | 5 => (1, 24)  | 6 => (5, 12)  | 7 => (1, 16)  | 9 => (2, 27)
  | 10 => (1, 10) | 11 => (2, 8)  | 12 => (1, 14) | 13 => (1, 6)
  | 14 => (4, 17) | 15 => (3, 25) | 16 => (1, 11) | 17 => (3, 5)
  | 18 => (1, 8)  | 19 => (1, 2)  | 20 => (1, 4)  | 21 => (1, 5)
  | 22 => (3, 7)  | 23 => (1, 13) | 24 => (2, 9)  | 25 => (2, 10)
  | 26 => (1, 21) | 27 => (1, 7)  | 28 => (5, 7)  | 29 => (2, 17)
  | _ => (0, 0)

private lemma nsq_11 : ∀ r : ZMod 11, r * r ≠ -1 := by decide
private lemma w3p_11_ok : ∀ z : ZMod 11, z ≠ 0 → 1 + z ≠ 0 → z ≠ 5 →
    valid3PolarCheck 1 z (w3p_11 z).1 (w3p_11 z).2 = true := by decide

private lemma nsq_13 : ∀ r : ZMod 13, r * r ≠ -2 := by decide
private lemma w3p_13_ok : ∀ z : ZMod 13, z ≠ 0 → 1 + z ≠ 0 → z ≠ 8 →
    valid3PolarCheck 2 z (w3p_13 z).1 (w3p_13 z).2 = true := by decide

private lemma nsq_17 : ∀ r : ZMod 17, r * r ≠ -3 := by decide
private lemma w3p_17_ok : ∀ z : ZMod 17, z ≠ 0 → 1 + z ≠ 0 → z ≠ 0 →
    valid3PolarCheck 3 z (w3p_17 z).1 (w3p_17 z).2 = true := by decide

private lemma nsq_19 : ∀ r : ZMod 19, r * r ≠ -1 := by decide
private lemma w3p_19_ok : ∀ z : ZMod 19, z ≠ 0 → 1 + z ≠ 0 → z ≠ 8 →
    valid3PolarCheck 1 z (w3p_19 z).1 (w3p_19 z).2 = true := by decide

private lemma nsq_23 : ∀ r : ZMod 23, r * r ≠ -1 := by decide
private lemma w3p_23_ok : ∀ z : ZMod 23, z ≠ 0 → 1 + z ≠ 0 → z ≠ 0 →
    valid3PolarCheck 1 z (w3p_23 z).1 (w3p_23 z).2 = true := by decide

private lemma nsq_29 : ∀ r : ZMod 29, r * r ≠ -2 := by decide
private lemma w3p_29_ok : ∀ z : ZMod 29, z ≠ 0 → 1 + z ≠ 0 → z ≠ 0 →
    valid3PolarCheck 2 z (w3p_29 z).1 (w3p_29 z).2 = true := by decide

private lemma nsq_31 : ∀ r : ZMod 31, r * r ≠ -1 := by decide
private lemma w3p_31_ok : ∀ z : ZMod 31, z ≠ 0 → 1 + z ≠ 0 → z ≠ 8 →
    valid3PolarCheck 1 z (w3p_31 z).1 (w3p_31 z).2 = true := by decide

private lemma symPG2_pair_eq_two_card11 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 11) {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    {x y : NonIsoPt K} (hxy_ne : x ≠ y) : h {x, y} = 2 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact symPG2_pair_eq_two_of_prime_table (by omega) hcard 1 5 w3p_11 nsq_11 w3p_11_ok hh hxy_ne

private lemma symPG2_pair_eq_two_card13 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 13) {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    {x y : NonIsoPt K} (hxy_ne : x ≠ y) : h {x, y} = 2 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact symPG2_pair_eq_two_of_prime_table (by omega) hcard 2 8 w3p_13 nsq_13 w3p_13_ok hh hxy_ne

private lemma symPG2_pair_eq_two_card17 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 17) {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    {x y : NonIsoPt K} (hxy_ne : x ≠ y) : h {x, y} = 2 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact symPG2_pair_eq_two_of_prime_table (by omega) hcard 3 0 w3p_17 nsq_17 w3p_17_ok hh hxy_ne

private lemma symPG2_pair_eq_two_card19 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 19) {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    {x y : NonIsoPt K} (hxy_ne : x ≠ y) : h {x, y} = 2 := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact symPG2_pair_eq_two_of_prime_table (by omega) hcard 1 8 w3p_19 nsq_19 w3p_19_ok hh hxy_ne

private lemma symPG2_pair_eq_two_card23 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 23) {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    {x y : NonIsoPt K} (hxy_ne : x ≠ y) : h {x, y} = 2 := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact symPG2_pair_eq_two_of_prime_table (by omega) hcard 1 0 w3p_23 nsq_23 w3p_23_ok hh hxy_ne

private lemma symPG2_pair_eq_two_card29 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 29) {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    {x y : NonIsoPt K} (hxy_ne : x ≠ y) : h {x, y} = 2 := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  exact symPG2_pair_eq_two_of_prime_table (by omega) hcard 2 0 w3p_29 nsq_29 w3p_29_ok hh hxy_ne

private lemma symPG2_pair_eq_two_card31 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 31) {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    {x y : NonIsoPt K} (hxy_ne : x ≠ y) : h {x, y} = 2 := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  exact symPG2_pair_eq_two_of_prime_table (by omega) hcard 1 8 w3p_31 nsq_31 w3p_31_ok hh hxy_ne

/-! ### Explicit Pure-Kernel `𝔽_25` Table (`K = 𝔽_5[i]`, `i² = 2`, ZERO `native_decide`) -/

private def add25 (x y : ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 := (x.1 + y.1, x.2 + y.2)
private def mul25 (x y : ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 := (x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

private def valid3PolarCheck25 (ε z s t : ZMod 5 × ZMod 5) : Bool :=
  let one : ZMod 5 × ZMod 5 := (1, 0)
  let zero : ZMod 5 × ZMod 5 := (0, 0)
  let es2 := mul25 ε (mul25 s s)
  let et2 := mul25 ε (mul25 t t)
  let est := mul25 ε (mul25 s t)
  let opz := add25 one z
  decide (add25 one es2 ≠ zero) &&
  decide (add25 one (mul25 opz es2) ≠ zero) &&
  decide (add25 one et2 ≠ zero) &&
  decide (add25 one (mul25 opz et2) ≠ zero) &&
  decide (add25 (mul25 (add25 one es2) (add25 one et2)) (mul25 z (mul25 est (add25 one est))) = zero)

private def w3p_25 (z : ZMod 5 × ZMod 5) : (ZMod 5 × ZMod 5) × (ZMod 5 × ZMod 5) :=
  match z.1.val, z.2.val with
  | 0, 1 => ((0, 1), (1, 2)) | 0, 2 => ((0, 1), (1, 0))
  | 0, 3 => ((0, 2), (1, 2)) | 0, 4 => ((0, 1), (2, 3))
  | 1, 0 => ((1, 0), (1, 3)) | 1, 1 => ((0, 2), (1, 4))
  | 1, 2 => ((1, 0), (1, 4)) | 1, 3 => ((1, 1), (2, 0))
  | 1, 4 => ((0, 1), (2, 2)) | 2, 0 => ((0, 1), (0, 4))
  | 2, 1 => ((0, 1), (0, 2)) | 2, 2 => ((0, 1), (3, 3))
  | 2, 3 => ((0, 1), (1, 1)) | 2, 4 => ((0, 1), (0, 3))
  | 3, 1 => ((0, 2), (2, 4)) | 3, 2 => ((1, 0), (3, 0))
  | 3, 3 => ((1, 0), (2, 0)) | 3, 4 => ((0, 1), (3, 1))
  | 4, 1 => ((0, 2), (4, 3)) | 4, 2 => ((0, 1), (1, 4))
  | 4, 3 => ((0, 2), (3, 3)) | 4, 4 => ((0, 1), (3, 4))
  | _, _ => ((0, 0), (0, 0))

private lemma add25_one_four : add25 (1, 0) (4, 0) = (0, 0) := by decide
private lemma nsq2_zmod5 : ∀ a : ZMod 5, a * a ≠ 2 := by decide

private lemma w3p_25_ok :
    ∀ z : ZMod 5 × ZMod 5, z ≠ (0, 0) → z ≠ (4, 0) → z ≠ (3, 0) →
      valid3PolarCheck25 (0, 1) z (w3p_25 z).1 (w3p_25 z).2 = true := by
  decide

private lemma symPG2_pair_eq_two_card25 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hcard : Fintype.card K = 25) {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    {x y : NonIsoPt K} (hxy_ne : x ≠ y) : h {x, y} = 2 := by
  have hchar5 : ringChar K = 5 := by
    have hp_pos : ringChar K ≠ 0 := by
      intro h0
      have hch0 : CharP K 0 := h0 ▸ ringChar.charP K
      have : CharZero K := CharP.charP_to_charZero K
      exact not_finite K
    have hprime : Nat.Prime (ringChar K) :=
      (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right hp_pos
    have : Fact (Nat.Prime (ringChar K)) := ⟨hprime⟩
    obtain ⟨r, _, hK⟩ := FiniteField.card K (ringChar K)
    rw [hcard] at hK
    have hdvd : ringChar K ∣ 5 ^ 2 := by rw [show (5 ^ 2 : ℕ) = 25 by norm_num, hK]; exact dvd_pow_self _ r.pos.ne'
    exact (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_five).mp (hprime.dvd_of_dvd_pow hdvd)
  have hch5 : CharP K 5 := hchar5 ▸ ringChar.charP K
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two (by omega)
  have h5zero : (5 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 5
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let ι : ZMod 5 →+* K := ZMod.castHom (dvd_refl 5) K
  -- In `K` (`|K| = 25`), `2^12 = (2^4)^3 = 1`, so `2` IS a square in `K` by Euler's criterion!
  have h2_sq : IsSquare (2 : K) := by
    rw [euler_criterion_isSquare h2 h2, hcard]
    norm_num
    linear_combination 819 * h5zero
  rcases h2_sq with ⟨i, hi⟩
  -- `i ∉ range ι` (since `2` is not a square in `ZMod 5`)!
  have hi_notMem : ∀ a : ZMod 5, ι a ≠ i := by
    intro a ha
    have hsq5 : a * a = 2 := by
      apply ι.injective
      rw [map_mul, ha, ← hi, map_ofNat]
    exact nsq2_zmod5 a hsq5
  -- Define explicit bijection `φ : ZMod 5 × ZMod 5 → K, (a, b) ↦ ι a + ι b * i`!
  let φ : ZMod 5 × ZMod 5 → K := fun p => ι p.1 + ι p.2 * i
  have hφ_add : ∀ u v, φ (add25 u v) = φ u + φ v := fun u v => by
    simp only [φ, add25, map_add]; ring
  have hφ_mul : ∀ u v, φ (mul25 u v) = φ u * φ v := fun u v => by
    simp only [φ, mul25, map_add, map_mul, map_ofNat]
    linear_combination (ι u.2 * ι v.2) * hi
  have hφ_zero : φ (0, 0) = 0 := by simp [φ]
  have hφ_one : φ (1, 0) = 1 := by simp [φ]
  have hφ_inj : Function.Injective φ := by
    intro u v hEq
    by_cases h2eq : u.2 = v.2
    · have h1eq : u.1 = v.1 := ι.injective (by
        have : ι u.1 + ι u.2 * i = ι v.1 + ι v.2 * i := hEq
        rw [h2eq] at this; linear_combination this)
      exact Prod.ext h1eq h2eq
    · exfalso
      have hne : ι (v.2 - u.2) ≠ 0 := fun h0 => h2eq (sub_eq_zero.mp (ι.injective (by simpa using h0))).symm
      apply hi_notMem ((u.1 - v.1) * (v.2 - u.2)⁻¹)
      have hsub : ι (u.1 - v.1) = ι (v.2 - u.2) * i := by
        simp only [map_sub]; linear_combination hEq
      rw [map_mul, map_inv₀, hsub]
      field_simp [hne]
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφ_inj, by rw [Fintype.card_prod, ZMod.card 5, hcard]⟩
  -- `(-i)^12 = (i^2)^6 = 2^6 = 64 = -1 ≠ 1` ⇒ `¬ IsSquare (-i)`!
  have hi_ne : i ≠ 0 := fun h0 => h2 (by rw [hi, h0, mul_zero])
  have hni_nsq : ¬ IsSquare (-i) := by
    rw [euler_criterion_isSquare h2 (neg_ne_zero.mpr hi_ne), hcard]
    norm_num
    have hpow : i ^ 12 = -1 := by
      have hi2 : i ^ 2 = 2 := by rw [sq, ← hi]
      have h64 : (2 : K) ^ 6 = -1 := by
        have : (2 : K) ^ 6 + 1 = 13 * 5 := by norm_num
        linear_combination this + 13 * h5zero
      calc i ^ 12 = (i ^ 2) ^ 6 := by ring
        _ = 2 ^ 6 := by rw [hi2]
        _ = -1 := h64
    rw [hpow]
    intro h0; exact h2 (by linear_combination -h0)
  have hφ_i : φ (0, 1) = i := by simp [φ]
  refine symPG2_pair_eq_two_of_interior_eps_avoiding_one h2 (by omega) (ε₀ := i) (z_bad := φ (3, 0))
    hni_nsq ?_ hh hxy_ne
  intro z hz0 hz1 hzb
  obtain ⟨z0, hz0_eq⟩ := hφ_bij.2 z
  have hz0_ne0 : z0 ≠ (0, 0) := fun h0 => hz0 (by rw [← hz0_eq, h0, hφ_zero])
  have hz0_ne4 : z0 ≠ (4, 0) := by
    intro h4; apply hz1
    rw [← hz0_eq, h4, ← hφ_one, ← hφ_add, add25_one_four, hφ_zero]
  have hz0_ne3 : z0 ≠ (3, 0) := fun h3 => hzb (by rw [← hz0_eq, h3])
  have hchk := w3p_25_ok z0 hz0_ne0 hz0_ne4 hz0_ne3
  simp only [valid3PolarCheck25, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩
  set s0 := (w3p_25 z0).1
  set t0 := (w3p_25 z0).2
  have hφ_ne : ∀ p, p ≠ (0, 0) → φ p ≠ 0 := fun p hp h0 => hp (hφ_inj (h0.trans hφ_zero.symm))
  refine ⟨φ s0, φ t0, ?_, ?_, ?_, ?_, ?_⟩
  · have := hφ_ne _ hc1; rw [hφ_add, hφ_one, hφ_mul, hφ_i, hφ_mul, ← sq] at this; exact this
  · have := hφ_ne _ hc2
    rw [hφ_add, hφ_one, hφ_mul, hφ_add, hφ_one, hz0_eq, hφ_mul, hφ_i, hφ_mul, ← sq] at this
    simpa [mul_assoc] using this
  · have := hφ_ne _ hc3; rw [hφ_add, hφ_one, hφ_mul, hφ_i, hφ_mul, ← sq] at this; exact this
  · have := hφ_ne _ hc4
    rw [hφ_add, hφ_one, hφ_mul, hφ_add, hφ_one, hz0_eq, hφ_mul, hφ_i, hφ_mul, ← sq] at this
    simpa [mul_assoc] using this
  · have := congrArg φ hc5
    rw [hφ_zero, hφ_add, hφ_mul, hφ_add, hφ_one, hφ_mul, hφ_i, hφ_mul, ← sq,
      hφ_add, hφ_one, hφ_mul, hφ_i, hφ_mul, ← sq,
      hφ_mul, hz0_eq, hφ_mul, hφ_mul, hφ_i, hφ_mul, hφ_add, hφ_one, hφ_mul, hφ_i, hφ_mul] at this
    linear_combination this

/-! ### Orbit-Reduced Pure-Kernel Orthogonal Chains for `ZMod 5` and `ZMod 7` -/

/-- Uniform 2-step orthogonal-chain absorption helper in an orthogonal basis `(e0, e1, e2)` over
any odd-characteristic field `K`. -/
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

/-- Helper: if `x` is interior and `w ≠ 0` is orthogonal to `x`, then `Q3 w ≠ 0`. -/
private lemma Q3_ne_zero_of_orth_interior_aux
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] (h2 : (2 : K) ≠ 0)
    {x : NonIsoPt K} (hx_int : IsInterior x) {w : Vec3 K} (hxw : dot3 x.1 w = 0)
    (hw_ne : w ≠ (0, 0, 0)) : Q3 w ≠ 0 := by
  intro hqw
  obtain ⟨e1, e2, hx1, hx2, h12⟩ := exists_orth_basis_of_nonIso h2 x
  have hexp := orth_basis_expand hx1 hx2 h12 x.2.2 e1.2.2 e2.2.2 w
  rw [dot3_comm w x.1, hxw, zero_div] at hexp
  set a1 := dot3 w e1.1 / Q3 e1.1
  set a2 := dot3 w e2.1 / Q3 e2.1
  have hq_exp : a1 ^ 2 * Q3 e1.1 + a2 ^ 2 * Q3 e2.1 = 0 := by
    have : Q3 w = a1 ^ 2 * Q3 e1.1 + a2 ^ 2 * Q3 e2.1 := by
      conv_lhs => rw [hexp]
      simp only [Q3, dot3_vadd_left, dot3_vadd_right, dot3_vsmul_left, dot3_vsmul_right,
        hx1, hx2, h12, dot3_comm e1.1 x.1, dot3_comm e2.1 x.1, dot3_comm e2.1 e1.1]
      ring
    rw [← this, hqw]
  have ha2_ne : a2 ≠ 0 := by
    intro ha20; rw [ha20] at hq_exp hexp
    have ha10 : a1 = 0 := by
      have : a1 * a1 * Q3 e1.1 = 0 := by linear_combination hq_exp
      exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right e1.2.2)).elim id id
    rw [ha10] at hexp
    exact hw_ne (by rw [hexp]; simp [vadd, vsmul])
  have hdet_sq := det3_sq_of_orth hx1 hx2 h12
  apply hx_int
  refine ⟨det3 x.1 e1.1 e2.1 * a1 / (a2 * Q3 e2.1), ?_⟩
  rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 (mul_ne_zero ha2_ne e2.2.2))]
  linear_combination -a1 ^ 2 * hdet_sq - Q3 x.1 * Q3 e2.1 * hq_exp

/-- Closed-form orbit-reduced pair separation on `ZMod 5` (8 verified orbits, ZERO `native_decide`). -/
private lemma symPG2_pair_eq_two_zmod5_local
    {h : Finset (NonIsoPt (ZMod 5)) → ℝ} (hh : IsSymPG2DualPoly (ZMod 5) h)
    {x y : NonIsoPt (ZMod 5)} (hxy_ne : x ≠ y) :
    h {x, y} = 2 := by
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have hnz5 : ∀ z : ZMod 5, z ≠ 0 →
      (∃ r : ZMod 5, r ≠ 0 ∧ z = r * r) ∨ (∃ r : ZMod 5, r ≠ 0 ∧ z = 2 * (r * r)) := by
    intro z hz; fin_cases z
    · exact absurd rfl hz
    · left; exact ⟨1, by decide, by rfl⟩
    · right; exact ⟨1, by decide, by rfl⟩
    · right; exact ⟨2, by decide, by rfl⟩
    · left; exact ⟨2, by decide, by rfl⟩
  by_cases hxy : dot3 x.1 y.1 = 0
  · exact hh.orth_pair_eq_two hxy
  · by_cases hqw0 : Q3 (cross3 x.1 y.1) ≠ 0
    · let w0 := cross3 x.1 y.1
      have hxw0 : dot3 x.1 w0 = 0 := dot3_cross3_left _ _
      have hyw0 : dot3 y.1 w0 = 0 := dot3_cross3_right _ _
      have hnorm : ∀ v : Vec3 (ZMod 5), Q3 v ≠ 0 →
          ∃ (d r : ZMod 5), (d = 1 ∨ d = 2) ∧ r ≠ 0 ∧ Q3 (vsmul r v) = d := fun v hv => by
        rcases hnz5 (Q3 v) hv with ⟨s, hs, hq⟩ | ⟨s, hs, hq⟩
        · exact ⟨1, s⁻¹, Or.inl rfl, inv_ne_zero hs, by rw [Q3_vsmul, hq]; field_simp [hs]⟩
        · exact ⟨2, s⁻¹, Or.inr rfl, inv_ne_zero hs, by rw [Q3_vsmul, hq]; field_simp [hs]⟩
      obtain ⟨d0, r0, hd0_mem, hr0, hqf0⟩ := hnorm x.1 x.2.2
      obtain ⟨d2, r2, hd2_mem, hr2, hqf2⟩ := hnorm w0 hqw0
      let f0 := vsmul r0 x.1; let f2 := vsmul r2 w0
      have hf02 : dot3 f0 f2 = 0 := by rw [dot3_vsmul_left, dot3_vsmul_right, hxw0, mul_zero, mul_zero]
      have hd0_ne : d0 ≠ 0 := by rcases hd0_mem with rfl | rfl <;> decide
      have hd2_ne : d2 ≠ 0 := by rcases hd2_mem with rfl | rfl <;> decide
      let f1_raw := cross3 f0 f2
      have hqf1r : Q3 f1_raw = d0 * d2 := by rw [Q3_cross3_of_orth hf02, hqf0, hqf2]
      obtain ⟨d1, r1, hd1_mem, hr1, hqf1_0⟩ := hnorm f1_raw (by rw [hqf1r]; exact mul_ne_zero hd0_ne hd2_ne)
      let f1_0 := vsmul r1 f1_raw
      have hd1_ne : d1 ≠ 0 := by rcases hd1_mem with rfl | rfl <;> decide
      have hf01_0 : dot3 f0 f1_0 = 0 := by rw [dot3_vsmul_right, dot3_cross3_left, mul_zero]
      have hf12_0 : dot3 f1_0 f2 = 0 := by rw [dot3_vsmul_left, dot3_comm, dot3_cross3_right, mul_zero]
      have hyf2 : dot3 y.1 f2 = 0 := by rw [dot3_vsmul_right, hyw0, mul_zero]
      have hy_exp := orth_basis_expand hf01_0 hf02 hf12_0 (by rw [hqf0]; exact hd0_ne)
        (by rw [hqf1_0]; exact hd1_ne) (by rw [hqf2]; exact hd2_ne) y.1
      rw [hyf2, zero_div] at hy_exp
      set p0 := dot3 y.1 f0 / Q3 f0; set p1 := dot3 y.1 f1_0 / Q3 f1_0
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
      have hd1_rel : r1 * r1 * (d0 * d2) = d1 := by rw [← hqf1r, ← Q3_vsmul]; exact hqf1_0
      have hqy_f : d0 + a * a * d1 ≠ 0 := by
        intro h0; apply y.2.2; rw [hy_f, Q3_vsmul]
        have : Q3 (vadd (vadd (vsmul 1 f0) (vsmul a f1)) (vsmul 0 f2)) = d0 + a * a * d1 := by
          simp only [Q3, dot3_vadd_left, dot3_vadd_right, dot3_vsmul_left, dot3_vsmul_right,
            hf01, hf02, hf12, dot3_comm f1 f0, dot3_comm f2 f0, dot3_comm f2 f1]
          have h0' : dot3 f0 f0 = d0 := hqf0
          have h1' : dot3 f1 f1 = d1 := hqf1
          rw [h0', h1']; ring
        rw [this, h0, mul_zero]
      rcases hd0_mem with rfl | rfl <;> rcases hd1_mem with rfl | rfl <;>
        rcases hd2_mem with rfl | rfl <;> rcases ha_mem with ha_eq | ha_eq
      all_goals rw [ha_eq] at hy_f hqy_f
      · exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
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
      · exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 1, 0) (0, 1, 0) (1, 2, 0) (0, 0, 1)
          (1, 0, 1) (1, 1, 2) (1, 3, 2) (1, 0, 4) (1, 1, 3) (1, 3, 3) (1, 0, 0) (0, 1, 4) (0, 1, 1)
          ⟨r0⁻¹, inv_ne_zero hr0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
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
      · exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 1, 0) (0, 1, 4) (1, 3, 3) (1, 3, 4)
          (1, 2, 1) (1, 2, 2) (1, 4, 0) (1, 2, 0) (1, 4, 2) (1, 4, 3) (1, 0, 0) (0, 1, 2) (0, 1, 1)
          ⟨r0⁻¹, inv_ne_zero hr0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 2, 0) (0, 1, 0) (1, 4, 0) (0, 0, 1)
          (1, 0, 1) (1, 2, 4) (1, 3, 4) (0, 1, 4) (1, 2, 1) (1, 1, 3) (1, 1, 0) (1, 3, 0) (0, 0, 1)
          ⟨r0⁻¹, inv_ne_zero hr0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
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
    · push Not at hqw0
      have hx_ext : IsExterior x := by
        by_contra hx_int
        exact Q3_ne_zero_of_orth_interior_aux h2 hx_int (dot3_cross3_left x.1 y.1)
          (fun h0 => hxy_ne (nonIso_eq_iff_cross3_zero.mpr h0)) hqw0
      have hneg_sq : ∀ z : ZMod 5, IsSquare (-z) → IsSquare z := by
        rintro z ⟨r, hr⟩
        have h4 : (4 : ZMod 5) = -1 := by decide
        exact ⟨2 * r, by linear_combination -hr - r ^ 2 * h4⟩
      rcases hneg_sq _ hx_ext with ⟨rx, hrx⟩
      have hrx0 : rx ≠ 0 := fun h0 => x.2.2 (by rw [hrx, h0, mul_zero])
      have hex_w1 : ((polarLine x).filter (fun w => IsExterior w)).Nonempty := by
        apply Finset.card_pos.mp
        have hcnt := ((polarLine_counts h2 x).2 hx_ext).2.1
        have hc5 : Fintype.card (ZMod 5) = 5 := ZMod.card 5
        omega
      rcases hex_w1 with ⟨w1, hw1⟩
      rcases Finset.mem_filter.mp hw1 with ⟨hw1L, hw1E⟩
      have hxw1 : dot3 x.1 w1.1 = 0 := (mem_polarLine_iff x w1).mp hw1L
      rcases hneg_sq _ hw1E with ⟨r1, hr1⟩
      have hr10 : r1 ≠ 0 := fun h0 => w1.2.2 (by rw [hr1, h0, mul_zero])
      let f0 := vsmul rx⁻¹ x.1; let f1_0 := vsmul r1⁻¹ w1.1; let f2_0 := cross3 f0 f1_0
      have hqf0 : Q3 f0 = 1 := by rw [Q3_vsmul, hrx]; field_simp [hrx0]
      have hqf1_0 : Q3 f1_0 = 1 := by rw [Q3_vsmul, hr1]; field_simp [hr10]
      have hf01_0 : dot3 f0 f1_0 = 0 := by rw [dot3_vsmul_left, dot3_vsmul_right, hxw1, mul_zero, mul_zero]
      have hqf2_0 : Q3 f2_0 = 1 := by rw [Q3_cross3_of_orth hf01_0, hqf0, hqf1_0, mul_one]
      have hf02_0 : dot3 f0 f2_0 = 0 := dot3_cross3_left _ _
      have hf12_0 : dot3 f1_0 f2_0 = 0 := dot3_cross3_right _ _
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
        rcases mul_eq_zero.mp hfac with h0 | h0
        · exact Or.inl (sub_eq_zero.mp h0)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h0)
      let s2 : ZMod 5 := if c2 = 2 * c then 1 else -1
      have hs2_sq : s2 * s2 = 1 := by dsimp only [s2]; split_ifs <;> decide
      have hs2_c2 : s2 * c2 = 2 * c := by
        dsimp only [s2]; split_ifs with h0
        · rw [one_mul, h0]
        · rw [hc2_cases.resolve_left h0]; ring
      let f1 := vsmul s1 f1_0; let f2 := vsmul s2 f2_0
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
      · rw [hc_eq, show (2 : ZMod 5) * 1 = 2 by decide] at hy_f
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
      · rw [hc_eq, show (2 : ZMod 5) * 2 = 4 by decide] at hy_f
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

instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Closed-form orbit-reduced pair separation on `ZMod 7` (13 verified `PGO(3, 7)` orbits,
pure kernel `decide`, ZERO `native_decide`). -/
lemma symPG2_pair_eq_two_zmod7
    {h : Finset (NonIsoPt (ZMod 7)) → ℝ} (hh : IsSymPG2DualPoly (ZMod 7) h)
    {x y : NonIsoPt (ZMod 7)} (hxy_ne : x ≠ y) :
    h {x, y} = 2 := by
  have h2 : (2 : ZMod 7) ≠ 0 := by decide
  have hnz7 : ∀ z : ZMod 7, z ≠ 0 →
      (∃ r : ZMod 7, r ≠ 0 ∧ z = r * r) ∨ (∃ r : ZMod 7, r ≠ 0 ∧ z = 3 * (r * r)) := by
    intro z hz; fin_cases z
    · exact absurd rfl hz
    · left; exact ⟨1, by decide, by rfl⟩
    · left; exact ⟨3, by decide, by rfl⟩
    · right; exact ⟨1, by decide, by rfl⟩
    · left; exact ⟨2, by decide, by rfl⟩
    · right; exact ⟨2, by decide, by rfl⟩
    · right; exact ⟨3, by decide, by rfl⟩
  by_cases hxy : dot3 x.1 y.1 = 0
  · exact hh.orth_pair_eq_two hxy
  · by_cases hqw0 : Q3 (cross3 x.1 y.1) ≠ 0
    · let w0 := cross3 x.1 y.1
      have hxw0 : dot3 x.1 w0 = 0 := dot3_cross3_left _ _
      have hyw0 : dot3 y.1 w0 = 0 := dot3_cross3_right _ _
      have hnorm : ∀ v : Vec3 (ZMod 7), Q3 v ≠ 0 →
          ∃ (d r : ZMod 7), (d = 1 ∨ d = 3) ∧ r ≠ 0 ∧ Q3 (vsmul r v) = d := fun v hv => by
        rcases hnz7 (Q3 v) hv with ⟨s, hs, hq⟩ | ⟨s, hs, hq⟩
        · exact ⟨1, s⁻¹, Or.inl rfl, inv_ne_zero hs, by rw [Q3_vsmul, hq]; field_simp [hs]⟩
        · exact ⟨3, s⁻¹, Or.inr rfl, inv_ne_zero hs, by rw [Q3_vsmul, hq]; field_simp [hs]⟩
      obtain ⟨d0, r0, hd0_mem, hr0, hqf0⟩ := hnorm x.1 x.2.2
      obtain ⟨d2, r2, hd2_mem, hr2, hqf2⟩ := hnorm w0 hqw0
      let f0 := vsmul r0 x.1; let f2 := vsmul r2 w0
      have hf02 : dot3 f0 f2 = 0 := by rw [dot3_vsmul_left, dot3_vsmul_right, hxw0, mul_zero, mul_zero]
      have hd0_ne : d0 ≠ 0 := by rcases hd0_mem with rfl | rfl <;> decide
      have hd2_ne : d2 ≠ 0 := by rcases hd2_mem with rfl | rfl <;> decide
      let f1_raw := cross3 f0 f2
      have hqf1r : Q3 f1_raw = d0 * d2 := by rw [Q3_cross3_of_orth hf02, hqf0, hqf2]
      obtain ⟨d1, r1, hd1_mem, hr1, hqf1_0⟩ := hnorm f1_raw (by rw [hqf1r]; exact mul_ne_zero hd0_ne hd2_ne)
      let f1_0 := vsmul r1 f1_raw
      have hd1_ne : d1 ≠ 0 := by rcases hd1_mem with rfl | rfl <;> decide
      have hf01_0 : dot3 f0 f1_0 = 0 := by rw [dot3_vsmul_right, dot3_cross3_left, mul_zero]
      have hf12_0 : dot3 f1_0 f2 = 0 := by rw [dot3_vsmul_left, dot3_comm, dot3_cross3_right, mul_zero]
      have hyf2 : dot3 y.1 f2 = 0 := by rw [dot3_vsmul_right, hyw0, mul_zero]
      have hy_exp := orth_basis_expand hf01_0 hf02 hf12_0 (by rw [hqf0]; exact hd0_ne)
        (by rw [hqf1_0]; exact hd1_ne) (by rw [hqf2]; exact hd2_ne) y.1
      rw [hyf2, zero_div] at hy_exp
      set p0 := dot3 y.1 f0 / Q3 f0; set p1 := dot3 y.1 f1_0 / Q3 f1_0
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
      let sgn : ZMod 7 := if (a0 = 1 ∨ a0 = 2 ∨ a0 = 3) then 1 else -1
      let a : ZMod 7 := sgn * a0
      let f1 := vsmul sgn f1_0
      have hsgn2 : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> decide
      have ha_mem : a = 1 ∨ a = 2 ∨ a = 3 := by
        have haux : ∀ z : ZMod 7, z ≠ 0 →
            (if z = 1 ∨ z = 2 ∨ z = 3 then (1 : ZMod 7) else -1) * z = 1 ∨
            (if z = 1 ∨ z = 2 ∨ z = 3 then (1 : ZMod 7) else -1) * z = 2 ∨
            (if z = 1 ∨ z = 2 ∨ z = 3 then (1 : ZMod 7) else -1) * z = 3 := by decide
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
      have hd1_rel : r1 * r1 * (d0 * d2) = d1 := by rw [← hqf1r, ← Q3_vsmul]; exact hqf1_0
      have hqy_f : d0 + a * a * d1 ≠ 0 := by
        intro h0; apply y.2.2; rw [hy_f, Q3_vsmul]
        have : Q3 (vadd (vadd (vsmul 1 f0) (vsmul a f1)) (vsmul 0 f2)) = d0 + a * a * d1 := by
          simp only [Q3, dot3_vadd_left, dot3_vadd_right, dot3_vsmul_left, dot3_vsmul_right,
            hf01, hf02, hf12, dot3_comm f1 f0, dot3_comm f2 f0, dot3_comm f2 f1]
          have h0' : dot3 f0 f0 = d0 := hqf0
          have h1' : dot3 f1 f1 = d1 := hqf1
          rw [h0', h1']; ring
        rw [this, h0, mul_zero]
      rcases hd0_mem with rfl | rfl <;> rcases hd1_mem with rfl | rfl <;>
        rcases hd2_mem with rfl | rfl <;> rcases ha_mem with ha_eq | ha_eq | ha_eq
      all_goals rw [ha_eq] at hy_f hqy_f
      -- (1, 1, 1), a ∈ {1, 2, 3}
      · exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 1, 0) (0, 1, 1) (1, 6, 5) (1, 6, 1)
          (1, 0, 0) (0, 1, 3) (0, 1, 2) (1, 1, 3) (1, 4, 3) (1, 0, 2) (1, 6, 4) (1, 1, 0) (1, 6, 3)
          ⟨r0⁻¹, inv_ne_zero hr0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 2, 0) (0, 1, 4) (1, 3, 4) (1, 3, 1)
          (1, 0, 0) (0, 1, 1) (0, 1, 6) (1, 0, 0) (0, 1, 1) (0, 1, 6) (1, 4, 6) (1, 6, 4) (1, 2, 2)
          ⟨r0⁻¹, inv_ne_zero hr0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 3, 0) (0, 1, 5) (1, 2, 2) (1, 2, 1)
          (1, 0, 0) (0, 1, 6) (0, 1, 1) (1, 1, 6) (1, 1, 2) (1, 6, 0) (1, 6, 3) (1, 6, 4) (1, 1, 0)
          ⟨r0⁻¹, inv_ne_zero hr0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      -- (1, 1, 3) impossible
      · exfalso; fin_cases r1 <;> revert hd1_rel <;> decide
      · exfalso; fin_cases r1 <;> revert hd1_rel <;> decide
      · exfalso; fin_cases r1 <;> revert hd1_rel <;> decide
      -- (1, 3, 1) impossible
      · exfalso; fin_cases r1 <;> revert hd1_rel <;> decide
      · exfalso; fin_cases r1 <;> revert hd1_rel <;> decide
      · exfalso; fin_cases r1 <;> revert hd1_rel <;> decide
      -- (1, 3, 3), a ∈ {1, 2, 3}
      · exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 1, 0) (0, 1, 5) (1, 2, 5) (1, 2, 1)
          (1, 0, 0) (0, 1, 1) (0, 1, 6) (1, 2, 2) (1, 1, 0) (1, 2, 6) (1, 5, 4) (0, 1, 4) (1, 4, 6)
          ⟨r0⁻¹, inv_ne_zero hr0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 2, 0) (0, 1, 3) (1, 1, 4) (1, 1, 2)
          (1, 0, 0) (0, 1, 5) (0, 1, 4) (1, 0, 0) (0, 1, 5) (0, 1, 4) (1, 3, 6) (1, 4, 3) (1, 6, 2)
          ⟨r0⁻¹, inv_ne_zero hr0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd (by decide : (1 : ZMod 7) + 3 * 3 * 3 = 0) hqy_f
      -- (3, 1, 1) impossible
      · exfalso; fin_cases r1 <;> revert hd1_rel <;> decide
      · exfalso; fin_cases r1 <;> revert hd1_rel <;> decide
      · exfalso; fin_cases r1 <;> revert hd1_rel <;> decide
      -- (3, 1, 3), a ∈ {1, 2, 3}
      · exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 1, 0) (0, 1, 1) (1, 4, 3) (1, 4, 1)
          (1, 0, 0) (0, 1, 5) (0, 1, 6) (1, 1, 5) (1, 5, 6) (1, 2, 2) (1, 1, 2) (1, 6, 2) (1, 0, 3)
          ⟨r0⁻¹, inv_ne_zero hr0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact absurd (by decide : (3 : ZMod 7) + 2 * 2 * 1 = 0) hqy_f
      · exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 3, 0) (0, 1, 6) (1, 6, 4) (1, 6, 2)
          (1, 1, 5) (1, 5, 6) (1, 2, 2) (1, 0, 3) (1, 6, 2) (1, 1, 2) (1, 5, 4) (1, 0, 5) (1, 1, 4)
          ⟨r0⁻¹, inv_ne_zero hr0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      -- (3, 3, 1), a ∈ {1, 2, 3}
      · exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 1, 0) (0, 1, 1) (1, 6, 5) (1, 6, 3)
          (1, 1, 4) (1, 3, 4) (1, 0, 1) (1, 1, 4) (1, 3, 4) (1, 0, 1) (0, 1, 4) (1, 2, 2) (1, 4, 4)
          ⟨r0⁻¹, inv_ne_zero hr0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 2, 0) (0, 1, 6) (1, 3, 6) (1, 3, 2)
          (1, 1, 3) (1, 1, 5) (1, 6, 0) (1, 1, 2) (1, 2, 6) (1, 5, 5) (1, 5, 1) (1, 5, 6) (1, 4, 0)
          ⟨r0⁻¹, inv_ne_zero hr0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 3, 0) (0, 1, 1) (1, 2, 6) (1, 2, 1)
          (1, 0, 0) (0, 1, 6) (0, 1, 3) (1, 2, 5) (1, 5, 6) (1, 6, 2) (1, 5, 5) (0, 1, 4) (1, 3, 3)
          ⟨r0⁻¹, inv_ne_zero hr0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      -- (3, 3, 3) impossible
      · exfalso; fin_cases r1 <;> revert hd1_rel <;> decide
      · exfalso; fin_cases r1 <;> revert hd1_rel <;> decide
      · exfalso; fin_cases r1 <;> revert hd1_rel <;> decide
    · -- Case 2: `Q3 (x × y) = 0` (`x` is exterior ⇒ `Q3 x = 3 * rx^2`; pick exterior `w1 ∈ P_x` ⇒ `d = (3, 3, 1)`!)
      push Not at hqw0
      have hx_ext : IsExterior x := by
        by_contra hx_int
        exact Q3_ne_zero_of_orth_interior_aux h2 hx_int (dot3_cross3_left x.1 y.1)
          (fun h0 => hxy_ne (nonIso_eq_iff_cross3_zero.mpr h0)) hqw0
      have hneg_nsq3 : ∀ z : ZMod 7, IsSquare (-z) → ∃ r : ZMod 7, z = 3 * (r * r) := by
        rintro z ⟨r, hr⟩
        have h6 : (3 : ZMod 7) * 3 * 3 = -1 := by decide
        exact ⟨3 * r, by linear_combination -hr - r ^ 2 * h6⟩
      rcases hneg_nsq3 _ hx_ext with ⟨rx, hrx⟩
      have hrx0 : rx ≠ 0 := fun h0 => x.2.2 (by rw [hrx, h0, mul_zero, mul_zero])
      have hex_w1 : ((polarLine x).filter (fun w => IsExterior w)).Nonempty := by
        apply Finset.card_pos.mp
        have hcnt := ((polarLine_counts h2 x).2 hx_ext).2.1
        have hc7 : Fintype.card (ZMod 7) = 7 := ZMod.card 7
        omega
      rcases hex_w1 with ⟨w1, hw1⟩
      rcases Finset.mem_filter.mp hw1 with ⟨hw1L, hw1E⟩
      have hxw1 : dot3 x.1 w1.1 = 0 := (mem_polarLine_iff x w1).mp hw1L
      rcases hneg_nsq3 _ hw1E with ⟨r1, hr1⟩
      have hr10 : r1 ≠ 0 := fun h0 => w1.2.2 (by rw [hr1, h0, mul_zero, mul_zero])
      let f0 := vsmul rx⁻¹ x.1; let f1_0 := vsmul r1⁻¹ w1.1
      -- `Q3 (f0 × f1_0) = 3 * 3 = 2`, and `5 * 5 * 2 = 50 = 1 (mod 7)`!
      let f2_0 := vsmul (5 : ZMod 7) (cross3 f0 f1_0)
      have hqf0 : Q3 f0 = 3 := by rw [Q3_vsmul, hrx]; field_simp [hrx0]
      have hqf1_0 : Q3 f1_0 = 3 := by rw [Q3_vsmul, hr1]; field_simp [hr10]
      have hf01_0 : dot3 f0 f1_0 = 0 := by rw [dot3_vsmul_left, dot3_vsmul_right, hxw1, mul_zero, mul_zero]
      have hqf2_0 : Q3 f2_0 = 1 := by
        rw [Q3_vsmul, Q3_cross3_of_orth hf01_0, hqf0, hqf1_0]; decide
      have hf02_0 : dot3 f0 f2_0 = 0 := by rw [dot3_vsmul_right, dot3_cross3_left, mul_zero]
      have hf12_0 : dot3 f1_0 f2_0 = 0 := by rw [dot3_vsmul_right, dot3_cross3_right, mul_zero]
      have hy_exp := orth_basis_expand hf01_0 hf02_0 hf12_0 (by rw [hqf0]; decide)
        (by rw [hqf1_0]; decide) (by rw [hqf2_0]; decide) y.1
      set p0 := dot3 y.1 f0 / Q3 f0; set p1 := dot3 y.1 f1_0 / Q3 f1_0; set p2 := dot3 y.1 f2_0 / Q3 f2_0
      have hp0 : p0 ≠ 0 := div_ne_zero
        (by dsimp only [f0]; rw [dot3_vsmul_right, dot3_comm]; exact mul_ne_zero (inv_ne_zero hrx0) hxy)
        (by rw [hqf0]; decide)
      set c1 := p1 / p0; set c2 := p2 / p0
      have hc_sq : 3 * (c1 * c1) + c2 * c2 = 0 := by
        have hqy_e : Q3 y.1 = 3 * (p0 * p0) + 3 * (p1 * p1) + p2 * p2 := by
          conv_lhs => rw [hy_exp]
          simp only [Q3, dot3_vadd_left, dot3_vadd_right, dot3_vsmul_left, dot3_vsmul_right,
            hf01_0, hf02_0, hf12_0, dot3_comm f1_0 f0, dot3_comm f2_0 f0, dot3_comm f2_0 f1_0]
          have h0' : dot3 f0 f0 = 3 := hqf0
          have h1' : dot3 f1_0 f1_0 = 3 := hqf1_0
          have h2' : dot3 f2_0 f2_0 = 1 := hqf2_0
          rw [h0', h1', h2']; ring
        have hxy_p : dot3 x.1 y.1 = 3 * rx * p0 := by
          dsimp only [p0, f0]; rw [hqf0, dot3_vsmul_right, dot3_comm]
          have h3ne : (3 : ZMod 7) ≠ 0 := by decide
          field_simp [hrx0, h3ne]
        have hcross_eq : Q3 x.1 * Q3 y.1 - dot3 x.1 y.1 ^ 2 = 0 := by rw [← Q3_cross3]; exact hqw0
        rw [hrx, hqy_e, hxy_p] at hcross_eq
        have hp12 : 3 * (p1 * p1) + p2 * p2 = 0 := by
          have : 3 * (rx * rx) * (3 * (p1 * p1) + p2 * p2) = 0 := by linear_combination hcross_eq
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by decide) (mul_ne_zero hrx0 hrx0))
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
      let s1 : ZMod 7 := if (c1 = 1 ∨ c1 = 2 ∨ c1 = 3) then 1 else -1
      let c : ZMod 7 := s1 * c1
      have hs1_sq : s1 * s1 = 1 := by dsimp only [s1]; split_ifs <;> decide
      have hc_mem : c = 1 ∨ c = 2 ∨ c = 3 := by
        have haux : ∀ z : ZMod 7, z ≠ 0 →
            (if z = 1 ∨ z = 2 ∨ z = 3 then (1 : ZMod 7) else -1) * z = 1 ∨
            (if z = 1 ∨ z = 2 ∨ z = 3 then (1 : ZMod 7) else -1) * z = 2 ∨
            (if z = 1 ∨ z = 2 ∨ z = 3 then (1 : ZMod 7) else -1) * z = 3 := by decide
        exact haux c1 hc1_ne
      have hc2_cases : c2 = 2 * c ∨ c2 = -(2 * c) := by
        have hsq' : c2 * c2 = (2 * c) * (2 * c) := by
          dsimp only [c]
          have h4 : (4 : ZMod 7) = -3 := by decide
          calc c2 * c2 = -(3 * (c1 * c1)) := by linear_combination hc_sq
            _ = (-3) * (c1 * c1) := by ring
            _ = 4 * ((s1 * s1) * (c1 * c1)) := by rw [← h4, hs1_sq, one_mul]
            _ = (2 * (s1 * c1)) * (2 * (s1 * c1)) := by ring
        have hfac : (c2 - 2 * c) * (c2 + 2 * c) = 0 := by linear_combination hsq'
        rcases mul_eq_zero.mp hfac with h0 | h0
        · exact Or.inl (sub_eq_zero.mp h0)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h0)
      let s2 : ZMod 7 := if c2 = 2 * c then 1 else -1
      have hs2_sq : s2 * s2 = 1 := by dsimp only [s2]; split_ifs <;> decide
      have hs2_c2 : s2 * c2 = 2 * c := by
        dsimp only [s2]; split_ifs with h0
        · rw [one_mul, h0]
        · rw [hc2_cases.resolve_left h0]; ring
      let f1 := vsmul s1 f1_0; let f2 := vsmul s2 f2_0
      have hqf1 : Q3 f1 = 3 := by rw [Q3_vsmul, hs1_sq, hqf1_0, one_mul]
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
      rcases hc_mem with hc_eq | hc_eq | hc_eq
      · rw [hc_eq, show (2 : ZMod 7) * 1 = 2 by decide] at hy_f
        exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 1, 2) (0, 1, 1) (1, 6, 0) (1, 1, 4)
          (1, 0, 0) (0, 0, 1) (0, 1, 0) (1, 0, 1) (1, 1, 4) (1, 3, 4) (1, 0, 6) (1, 1, 3) (1, 3, 3)
          ⟨rx, hrx0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · rw [hc_eq, show (2 : ZMod 7) * 2 = 4 by decide] at hy_f
        exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 2, 4) (0, 1, 0) (1, 5, 4) (1, 0, 1)
          (1, 0, 6) (1, 6, 3) (1, 4, 3) (1, 0, 6) (1, 6, 3) (1, 4, 3) (0, 0, 1) (1, 4, 0) (1, 5, 0)
          ⟨rx, hrx0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · rw [hc_eq, show (2 : ZMod 7) * 3 = 6 by decide] at hy_f
        exact pair_eq_two_of_orth_chain h2 hh hf01 hf02 hf12 hqf0 hqf1 hqf2
          (1, 0, 0) (1, 3, 6) (0, 1, 0) (1, 5, 6) (1, 0, 3)
          (1, 0, 0) (0, 1, 1) (0, 1, 4) (1, 2, 2) (1, 5, 1) (1, 6, 5) (1, 0, 1) (1, 1, 4) (1, 3, 4)
          ⟨rx, hrx0, hx_f⟩ ⟨p0, hp0, hy_f⟩
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Headline Theorem 3 (`symPG2_pair_eq_two_all_odd`):**
For **EVERY** odd-characteristic finite field `K` with `5 ≤ Fintype.card K`, EVERY normalized
dual polymatroid `h` on `symPG2Graph K`, and EVERY distinct pair `x ≠ y : NonIsoPt K`,
**`h {x, y} = 2`**! -/
theorem symPG2_pair_eq_two_all_odd
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hchar : ringChar K ≠ 2) (hK5 : 5 ≤ Fintype.card K)
    {h : Finset (NonIsoPt K) → ℝ} (hh : IsSymPG2DualPoly K h)
    {x y : NonIsoPt K} (hxy_ne : x ≠ y) :
    h {x, y} = 2 := by
  by_cases h37 : 37 ≤ Fintype.card K
  · exact symPG2_pair_eq_two_of_card_ge_37 hchar h37 hh hxy_ne
  · push Not at h37
    have hp_pos : ringChar K ≠ 0 := by
      intro h0
      have hch0 : CharP K 0 := h0 ▸ ringChar.charP K
      have : CharZero K := CharP.charP_to_charZero K
      exact not_finite K
    have hprime : Nat.Prime (ringChar K) :=
      (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right hp_pos
    have : Fact (Nat.Prime (ringChar K)) := ⟨hprime⟩
    obtain ⟨r, _, hcardK⟩ := FiniteField.card K (ringChar K)
    set p := ringChar K with hp_def
    have hp_le : p ≤ Fintype.card K := by
      rw [hcardK]
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (r : ℕ) := Nat.pow_le_pow_right hprime.pos r.pos
    have hp_ge3 : 3 ≤ p := by
      have := hprime.two_le; omega
    have hp_lt37 : p < 37 := by omega
    -- Exhaust all odd primes `3 ≤ p < 37`: `{3, 5, 7, 11, 13, 17, 19, 23, 29, 31}`!
    interval_cases p
    all_goals
      try (exfalso; exact absurd hprime (by decide))
    · -- `p = 3`: `CharP K 3` and `5 ≤ 3^r` ⇒ `9 ≤ |K|` ⇒ `symPG2_pair_eq_two_char3`!
      have : CharP K 3 := hp_def ▸ ringChar.charP K
      have hK9 : 9 ≤ Fintype.card K := by
        rw [hcardK] at hK5 ⊢
        have hr2 : 2 ≤ (r : ℕ) := by
          by_contra hlt; push Not at hlt
          have : (r : ℕ) = 1 := by have := r.pos; omega
          rw [this] at hK5; norm_num at hK5
        exact le_trans (by norm_num : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by omega) hr2)
      exact symPG2_pair_eq_two_char3 hK9 hh hxy_ne
    · -- `p = 5`: `r = 1` (`|K| = 5`) or `r = 2` (`|K| = 25`)!
      have hr_le2 : (r : ℕ) ≤ 2 := by
        by_contra hgt; push Not at hgt
        have h3 : 3 ≤ (r : ℕ) := by omega
        have : 125 ≤ Fintype.card K := by
          rw [hcardK]; exact le_trans (by norm_num : 125 ≤ 5 ^ 3) (Nat.pow_le_pow_right (by omega) h3)
        omega
      have hr12 : (r : ℕ) = 1 ∨ (r : ℕ) = 2 := by have := r.pos; omega
      rcases hr12 with hr1 | hr2
      · have h5 : Fintype.card K = 5 := by rw [hcardK, hr1]; norm_num
        exact symPG2_pair_eq_two_of_ringEquiv (ringEquivZModOfCardPrime (p := 5) h5).symm
          (fun hh5 _ _ hne => symPG2_pair_eq_two_zmod5_local hh5 hne) hh hxy_ne
      · have h25 : Fintype.card K = 25 := by rw [hcardK, hr2]; norm_num
        exact symPG2_pair_eq_two_card25 h25 hh hxy_ne
    · -- `p = 7`: `r = 1` (`7^2 = 49 ≥ 37`)
      have hr1 : (r : ℕ) = 1 := by
        by_contra hne; have h2r : 2 ≤ (r : ℕ) := by have := r.pos; omega
        have : 49 ≤ Fintype.card K := by
          rw [hcardK]; exact le_trans (by norm_num : 49 ≤ 7 ^ 2) (Nat.pow_le_pow_right (by omega) h2r)
        omega
      have h7 : Fintype.card K = 7 := by rw [hcardK, hr1]; norm_num
      exact symPG2_pair_eq_two_of_ringEquiv (ringEquivZModOfCardPrime (p := 7) h7).symm
        (fun hh7 _ _ hne => symPG2_pair_eq_two_zmod7 hh7 hne) hh hxy_ne
    · -- `p = 11`
      have hr1 : (r : ℕ) = 1 := by
        by_contra hne; have h2r : 2 ≤ (r : ℕ) := by have := r.pos; omega
        have : 121 ≤ Fintype.card K := by
          rw [hcardK]; exact le_trans (by norm_num : 121 ≤ 11 ^ 2) (Nat.pow_le_pow_right (by omega) h2r)
        omega
      exact symPG2_pair_eq_two_card11 (by rw [hcardK, hr1]; norm_num) hh hxy_ne
    · -- `p = 13`
      have hr1 : (r : ℕ) = 1 := by
        by_contra hne; have h2r : 2 ≤ (r : ℕ) := by have := r.pos; omega
        have : 169 ≤ Fintype.card K := by
          rw [hcardK]; exact le_trans (by norm_num : 169 ≤ 13 ^ 2) (Nat.pow_le_pow_right (by omega) h2r)
        omega
      exact symPG2_pair_eq_two_card13 (by rw [hcardK, hr1]; norm_num) hh hxy_ne
    · -- `p = 17`
      have hr1 : (r : ℕ) = 1 := by
        by_contra hne; have h2r : 2 ≤ (r : ℕ) := by have := r.pos; omega
        have : 289 ≤ Fintype.card K := by
          rw [hcardK]; exact le_trans (by norm_num : 289 ≤ 17 ^ 2) (Nat.pow_le_pow_right (by omega) h2r)
        omega
      exact symPG2_pair_eq_two_card17 (by rw [hcardK, hr1]; norm_num) hh hxy_ne
    · -- `p = 19`
      have hr1 : (r : ℕ) = 1 := by
        by_contra hne; have h2r : 2 ≤ (r : ℕ) := by have := r.pos; omega
        have : 361 ≤ Fintype.card K := by
          rw [hcardK]; exact le_trans (by norm_num : 361 ≤ 19 ^ 2) (Nat.pow_le_pow_right (by omega) h2r)
        omega
      exact symPG2_pair_eq_two_card19 (by rw [hcardK, hr1]; norm_num) hh hxy_ne
    · -- `p = 23`
      have hr1 : (r : ℕ) = 1 := by
        by_contra hne; have h2r : 2 ≤ (r : ℕ) := by have := r.pos; omega
        have : 529 ≤ Fintype.card K := by
          rw [hcardK]; exact le_trans (by norm_num : 529 ≤ 23 ^ 2) (Nat.pow_le_pow_right (by omega) h2r)
        omega
      exact symPG2_pair_eq_two_card23 (by rw [hcardK, hr1]; norm_num) hh hxy_ne
    · -- `p = 29`
      have hr1 : (r : ℕ) = 1 := by
        by_contra hne; have h2r : 2 ≤ (r : ℕ) := by have := r.pos; omega
        have : 841 ≤ Fintype.card K := by
          rw [hcardK]; exact le_trans (by norm_num : 841 ≤ 29 ^ 2) (Nat.pow_le_pow_right (by omega) h2r)
        omega
      exact symPG2_pair_eq_two_card29 (by rw [hcardK, hr1]; norm_num) hh hxy_ne
    · -- `p = 31`
      have hr1 : (r : ℕ) = 1 := by
        by_contra hne; have h2r : 2 ≤ (r : ℕ) := by have := r.pos; omega
        have : 961 ≤ Fintype.card K := by
          rw [hcardK]; exact le_trans (by norm_num : 961 ≤ 31 ^ 2) (Nat.pow_le_pow_right (by omega) h2r)
        omega
      exact symPG2_pair_eq_two_card31 (by rw [hcardK, hr1]; norm_num) hh hxy_ne

end SmallOddFields

/-!
==============================================================================
SECTION 4: Characteristic-Free Super-Frame Field-Action Extraction &
Complete All-Odd Quantization (`5 ≤ Fintype.card K`)
==============================================================================
-/

section AllOddFieldExtraction

/-! ### Part 4A: Number-Theoretic, Quadratic & Group-Action Helpers -/

private lemma card_eq_prime_pow_of_nsmul_eq_zero'
    {S : Type*} [Fintype S] [AddCommGroup S] {p : ℕ} (hp : Nat.Prime p)
    (hpx : ∀ x : S, p • x = 0) :
    ∃ m : ℕ, Fintype.card S = p ^ m := by
  have hprime_dvd : ∀ q : ℕ, Nat.Prime q → q ∣ Fintype.card S → q = p := by
    intro q hq hdvd
    have : Fact (Nat.Prime q) := ⟨hq⟩
    rcases exists_prime_addOrderOf_dvd_card q hdvd with ⟨x, hx⟩
    have hqdvd : q ∣ p := by rw [← hx]; exact addOrderOf_dvd_of_nsmul_eq_zero (hpx x)
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqdvd
  set m := (Fintype.card S).factorization p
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

private lemma dvd_of_pow_sub_one_dvd' {p r m : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r)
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

private lemma card_group_dvd_of_free_action'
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

private lemma Q3_ne_zero_of_int' {K : Type*} [Field K] {u : Vec3 K} (hu : ¬ IsSquare (-Q3 u)) :
    Q3 u ≠ 0 :=
  fun h0 => hu ⟨0, by rw [h0, neg_zero, mul_zero]⟩

private lemma Q3_lincomb_ne_zero_of_passant' {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) {v1 v2 : Vec3 K} (hpass : ¬ IsSquare (-Q3 (cross3 v1 v2)))
    (a b : K) (hab : a ≠ 0 ∨ b ≠ 0) :
    Q3 (vadd (vsmul a v1) (vsmul b v2)) ≠ 0 := by
  have hqcr : Q3 (cross3 v1 v2) ≠ 0 := Q3_ne_zero_of_int' hpass
  let u := mkNonIso (cross3 v1 v2) hqcr
  have hu_int : IsInterior u := by
    obtain ⟨c, hc, hsm⟩ := mkNonIso_spec (cross3 v1 v2) hqcr
    change ¬ IsSquare (-Q3 u.1)
    rw [hsm, Q3_vsmul]
    rintro ⟨r, hr⟩
    exact hpass ⟨r * c⁻¹, by
      have : -(c * c * Q3 (cross3 v1 v2)) = r * r := hr
      field_simp [hc]; linear_combination this⟩
  have hu_orth : dot3 u.1 (vadd (vsmul a v1) (vsmul b v2)) = 0 := by
    obtain ⟨c, _, hsm⟩ := mkNonIso_spec (cross3 v1 v2) hqcr
    rw [hsm, dot3_vsmul_left, dot3_vadd_right, dot3_vsmul_right, dot3_vsmul_right,
      dot3_comm _ v1, dot3_cross3_left, dot3_comm _ v2, dot3_cross3_right]
    ring
  have hne : vadd (vsmul a v1) (vsmul b v2) ≠ (0, 0, 0) := by
    intro h0
    have hcr0 : cross3 v1 v2 ≠ (0, 0, 0) := ne_zero_of_Q3_ne_zero hqcr
    rcases hab with ha | hb
    · apply hcr0
      have : v1 = vsmul (-b / a) v2 := by
        rcases v1 with ⟨x1, x2, x3⟩; rcases v2 with ⟨y1, y2, y3⟩
        simp only [vadd, vsmul, Prod.mk.injEq] at h0 ⊢
        exact ⟨by field_simp [ha]; linear_combination h0.1,
               by field_simp [ha]; linear_combination h0.2.1,
               by field_simp [ha]; linear_combination h0.2.2⟩
      rw [this, cross3_vsmul_left]
      simp only [cross3, vsmul, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩
    · apply hcr0
      have : v2 = vsmul (-a / b) v1 := by
        rcases v1 with ⟨x1, x2, x3⟩; rcases v2 with ⟨y1, y2, y3⟩
        simp only [vadd, vsmul, Prod.mk.injEq] at h0 ⊢
        exact ⟨by field_simp [hb]; linear_combination h0.1,
               by field_simp [hb]; linear_combination h0.2.1,
               by field_simp [hb]; linear_combination h0.2.2⟩
      rw [this, cross3_vsmul_right]
      simp only [cross3, vsmul, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩
  exact Q3_ne_zero_of_orth_interior_aux h2 hu_int hu_orth hne

private lemma card_units_iso_linear_le_two'
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (u w : Vec3 K) (hqw : Q3 w ≠ 0) :
    (Finset.univ.filter (fun s : Kˣ => Q3 (vadd u (vsmul s.1 w)) = 0)).card ≤ 2 := by
  let B := Finset.univ.filter (fun s : Kˣ => Q3 (vadd u (vsmul s.1 w)) = 0)
  let R := Finset.univ.filter (fun x : K => Q3 w * x ^ 2 + (2 * dot3 u w) * x + Q3 u = 0)
  have hR : R.card ≤ 2 := by
    let f : K[X] := Polynomial.C (Q3 w) * X ^ 2 + Polynomial.C (2 * dot3 u w) * X + Polynomial.C (Q3 u)
    have hf_ne : f ≠ 0 := by
      intro h0
      have h1 := congrArg (fun p : K[X] => p.coeff 2) h0
      simp only [f, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h1
      norm_num at h1; exact hqw h1
    have hdeg : f.natDegree ≤ 2 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      simp only [f, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      have hN0 : N ≠ 0 := by omega
      have h1N : (1 : ℕ) ≠ N := by omega
      have hN2 : N ≠ 2 := by omega
      simp [hN0, h1N, hN2]
    have hsub : R.val ⊆ f.roots := by
      intro x hx
      rw [Polynomial.mem_roots hf_ne, Polynomial.IsRoot]
      simpa [f] using (Finset.mem_filter.mp (Finset.mem_def.mpr hx)).2
    exact le_trans (Multiset.card_le_card ((Multiset.le_iff_subset R.nodup).mpr hsub))
      (le_trans (Polynomial.card_roots' f) hdeg)
  refine le_trans ?_ hR
  refine Finset.card_le_card_of_injOn (fun s : Kˣ => s.1) ?_ (fun _ _ _ _ h => Units.ext h)
  intro s hs
  have h0 : Q3 (vadd u (vsmul s.1 w)) = 0 := (Finset.mem_filter.mp hs).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [Q3_vadd, dot3_vsmul_right, Q3_vsmul] at h0
  linear_combination h0

private lemma isRecoverableCode_transport_alphabet'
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

/-! ### Part 4B: Characteristic-Free Super-Frame Code Extraction (`polarSpec_superFrame_extract_all`) -/

private noncomputable def uniqueCW'
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {S : Type*} [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C)
    (p1 p2 p3 : NonIsoPt K) (hdet : det3 p1.1 p2.1 p3.1 ≠ 0) (hq12 : Q3 (cross3 p1.1 p2.1) ≠ 0)
    (g : NonIsoPt K → S) : {c // c ∈ C} :=
  (Equiv.ofBijective _ (hspec.noncollinear_polar_bijective p1 p2 p3 hdet hq12)).symm (fun q => g q.1)

private lemma uniqueCW'_eq_of_notMem
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {S : Type*} [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C)
    (p1 p2 p3 : NonIsoPt K) (hdet : det3 p1.1 p2.1 p3.1 ≠ 0) (hq12 : Q3 (cross3 p1.1 p2.1) ≠ 0)
    (g : NonIsoPt K → S) {q : NonIsoPt K} (hq : q ∉ ({p1, p2, p3} : Finset (NonIsoPt K))) :
    (uniqueCW' hspec p1 p2 p3 hdet hq12 g).1 q = g q := by
  have h := (Equiv.ofBijective _ (hspec.noncollinear_polar_bijective p1 p2 p3 hdet hq12)).apply_symm_apply
    (fun r : {r : NonIsoPt K // r ∉ ({p1, p2, p3} : Finset (NonIsoPt K))} => g r.1)
  exact congrFun h ⟨q, hq⟩

private lemma uniqueCW'_unique
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {S : Type*} [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C)
    (p1 p2 p3 : NonIsoPt K) (hdet : det3 p1.1 p2.1 p3.1 ≠ 0) (hq12 : Q3 (cross3 p1.1 p2.1) ≠ 0)
    (g : NonIsoPt K → S) {c : NonIsoPt K → S} (hc : c ∈ C)
    (hag : ∀ q ∉ ({p1, p2, p3} : Finset (NonIsoPt K)), c q = g q) :
    c = (uniqueCW' hspec p1 p2 p3 hdet hq12 g).1 := by
  have hbij := hspec.noncollinear_polar_bijective p1 p2 p3 hdet hq12
  have hEq : (⟨c, hc⟩ : {y // y ∈ C}) = uniqueCW' hspec p1 p2 p3 hdet hq12 g := by
    apply hbij.1; funext ⟨q, hq⟩; dsimp only
    rw [uniqueCW'_eq_of_notMem hspec p1 p2 p3 hdet hq12 g hq]; exact hag q hq
  exact congrArg Subtype.val hEq

private lemma polarSpec_superFrame_f7_setup'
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
  let cw4 (a b c d : S) : {x // x ∈ C} :=
    uniqueCW' hspec P1 P2 P3 hdet123 hq12 (fun p =>
      if p = Q3m then a else if p = Q1 then b else if p = Q2 then c else if p = R then d else c0 p)
  have hcw4_Q3m : ∀ a b c d, (cw4 a b c d).1 Q3m = a := fun a b c d => by
    rw [uniqueCW'_eq_of_notMem hspec _ _ _ _ _ _ (by simp [hQ3m_ne])]; simp
  have hcw4_Q1 : ∀ a b c d, (cw4 a b c d).1 Q1 = b := fun a b c d => by
    rw [uniqueCW'_eq_of_notMem hspec _ _ _ _ _ _ (by simp [hQ1_ne])]; simp [hQ1_ne.2.2.2]
  have hcw4_Q2 : ∀ a b c d, (cw4 a b c d).1 Q2 = c := fun a b c d => by
    rw [uniqueCW'_eq_of_notMem hspec _ _ _ _ _ _ (by simp [hQ2_ne])]; simp [hQ2_ne.2.2.2.1, hQ2_ne.2.2.2.2]
  have hcw4_R : ∀ a b c d, (cw4 a b c d).1 R = d := fun a b c d => by
    rw [uniqueCW'_eq_of_notMem hspec _ _ _ _ _ _ (by simp [hR_ne])]
    simp [hR_ne.2.2.2.1, hR_ne.2.2.2.2.1, hR_ne.2.2.2.2.2]
  have hcw4_out : ∀ a b c d (p : NonIsoPt K),
      p ∉ ({P1, P2, P3, Q3m, Q1, Q2, R} : Finset (NonIsoPt K)) → (cw4 a b c d).1 p = c0 p := by
    intro a b c d p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    rw [uniqueCW'_eq_of_notMem hspec _ _ _ _ _ _ (by simp [hp.1, hp.2.1, hp.2.2.1])]
    simp [hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2]
  have hcw4_c0 : (cw4 (c0 Q3m) (c0 Q1) (c0 Q2) (c0 R)).1 = c0 := by
    symm; apply uniqueCW'_unique hspec P1 P2 P3 hdet123 hq12 _ hc0
    intro q _; split_ifs with h1 h2' h3' h4' <;> simp_all
  let u12 := SuperFrame.lineOfInt P1 P2 F.ptP1_int hP1P2
  let u23 := SuperFrame.lineOfInt P2 P3 F.ptP2_int hP2P3
  let u13 := SuperFrame.lineOfInt P1 P3 F.ptP1_int hP1P3
  let u5 := SuperFrame.lineOfInt P1 R F.ptP1_int hR_ne.1.symm
  let u6 := SuperFrame.lineOfInt P2 R F.ptP2_int hR_ne.2.1.symm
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
  have hfin_bij : ∀ g : S → S, Function.Injective g → Function.Bijective g := fun g hg =>
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, rfl⟩
  have hf1_c : ∀ a d, Function.Bijective (fun c => f1 a c d) := fun a d => hfin_bij _ (fun c1 c2 hEq => by
    have hdet' : det3 Q2.1 P3.1 P2.1 ≠ 0 := F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])
    have hq' : Q3 (cross3 Q2.1 P3.1) ≠ 0 := F.Q3_cross3_of_comb_on_L13 _ _ (by ring_nf; exact one_ne_zero)
    have hcw_eq : (cw4 a b0 c1 d).1 = (cw4 a b0 c2 d).1 := by
      have h1 := uniqueCW'_unique hspec Q2 P3 P2 hdet' hq' (cw4 a b0 c2 d).1 (cw4 a b0 c1 d).2 (fun q hq => by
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
      have h2' := uniqueCW'_unique hspec Q2 P3 P2 hdet' hq' (cw4 a b0 c2 d).1 (cw4 a b0 c2 d).2 (fun _ _ => rfl)
      exact h1.trans h2'.symm
    have := congrFun hcw_eq Q2; rwa [hcw4_Q2, hcw4_Q2] at this)
  have hf2_a : ∀ b d, Function.Bijective (fun a => f2 a b d) := fun b d => hfin_bij _ (fun a1 a2 hEq => by
    have hdet' : det3 Q3m.1 P1.1 P3.1 ≠ 0 := F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])
    have hq' : Q3 (cross3 Q3m.1 P1.1) ≠ 0 := F.Q3_cross3_of_comb_on_L12 _ _ (by ring_nf; exact one_ne_zero)
    have hcw_eq : (cw4 a1 b c0v d).1 = (cw4 a2 b c0v d).1 := by
      have h1 := uniqueCW'_unique hspec Q3m P1 P3 hdet' hq' (cw4 a2 b c0v d).1 (cw4 a1 b c0v d).2 (fun q hq => by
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
      have h2' := uniqueCW'_unique hspec Q3m P1 P3 hdet' hq' (cw4 a2 b c0v d).1 (cw4 a2 b c0v d).2 (fun _ _ => rfl)
      exact h1.trans h2'.symm
    have := congrFun hcw_eq Q3m; rwa [hcw4_Q3m, hcw4_Q3m] at this)
  have hf2_b : ∀ a d, Function.Bijective (fun b => f2 a b d) := fun a d => hfin_bij _ (fun b1 b2 hEq => by
    have hdet' : det3 Q1.1 P3.1 P1.1 ≠ 0 := F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])
    have hq' : Q3 (cross3 Q1.1 P3.1) ≠ 0 := F.Q3_cross3_of_comb_on_L23 _ _ (by ring_nf; exact one_ne_zero)
    have hcw_eq : (cw4 a b1 c0v d).1 = (cw4 a b2 c0v d).1 := by
      have h1 := uniqueCW'_unique hspec Q1 P3 P1 hdet' hq' (cw4 a b2 c0v d).1 (cw4 a b1 c0v d).2 (fun q hq => by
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
      have h2' := uniqueCW'_unique hspec Q1 P3 P1 hdet' hq' (cw4 a b2 c0v d).1 (cw4 a b2 c0v d).2 (fun _ _ => rfl)
      exact h1.trans h2'.symm
    have := congrFun hcw_eq Q1; rwa [hcw4_Q1, hcw4_Q1] at this)
  have hf3_b : ∀ c d, Function.Bijective (fun b => f3 b c d) := fun c d => hfin_bij _ (fun b1 b2 hEq => by
    have hdet' : det3 Q1.1 P2.1 P1.1 ≠ 0 := F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])
    have hq' : Q3 (cross3 Q1.1 P2.1) ≠ 0 := F.Q3_cross3_of_comb_on_L23 _ _ (by ring_nf; exact neg_ne_zero.mpr one_ne_zero)
    have hcw_eq : (cw4 a0 b1 c d).1 = (cw4 a0 b2 c d).1 := by
      have h1 := uniqueCW'_unique hspec Q1 P2 P1 hdet' hq' (cw4 a0 b2 c d).1 (cw4 a0 b1 c d).2 (fun q hq => by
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
      have h2' := uniqueCW'_unique hspec Q1 P2 P1 hdet' hq' (cw4 a0 b2 c d).1 (cw4 a0 b2 c d).2 (fun _ _ => rfl)
      exact h1.trans h2'.symm
    have := congrFun hcw_eq Q1; rwa [hcw4_Q1, hcw4_Q1] at this)
  have hf3_c : ∀ b d, Function.Bijective (fun c => f3 b c d) := fun b d => hfin_bij _ (fun c1 c2 hEq => by
    have hdet' : det3 Q2.1 P1.1 P2.1 ≠ 0 := F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])
    have hq' : Q3 (cross3 Q2.1 P1.1) ≠ 0 := F.Q3_cross3_of_comb_on_L13 _ _ (by ring_nf; exact neg_ne_zero.mpr one_ne_zero)
    have hcw_eq : (cw4 a0 b c1 d).1 = (cw4 a0 b c2 d).1 := by
      have h1 := uniqueCW'_unique hspec Q2 P1 P2 hdet' hq' (cw4 a0 b c2 d).1 (cw4 a0 b c1 d).2 (fun q hq => by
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
      have h2' := uniqueCW'_unique hspec Q2 P1 P2 hdet' hq' (cw4 a0 b c2 d).1 (cw4 a0 b c2 d).2 (fun _ _ => rfl)
      exact h1.trans h2'.symm
    have := congrFun hcw_eq Q2; rwa [hcw4_Q2, hcw4_Q2] at this)
  have hf3_d : ∀ b c, Function.Bijective (fun d => f3 b c d) := fun b c => hfin_bij _ (fun d1 d2 hEq => by
    have hdet' : det3 P1.1 P2.1 R.1 ≠ 0 := F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])
    have hcw_eq : (cw4 a0 b c d1).1 = (cw4 a0 b c d2).1 := by
      have h1 := uniqueCW'_unique hspec P1 P2 R hdet' hq12 (cw4 a0 b c d2).1 (cw4 a0 b c d1).2 (fun q hq => by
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
      have h2' := uniqueCW'_unique hspec P1 P2 R hdet' hq12 (cw4 a0 b c d2).1 (cw4 a0 b c d2).2 (fun _ _ => rfl)
      exact h1.trans h2'.symm
    have := congrFun hcw_eq R; rwa [hcw4_R, hcw4_R] at this)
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

private lemma sf_ne_comb' {K : Type*} [Field K] [Fintype K] [DecidableEq K] {F : SuperFrame K}
    {a1 b1 c1 a2 b2 c2 : K} {h1 : Q3 (F.comb a1 b1 c1) ≠ 0} {h2' : Q3 (F.comb a2 b2 c2) ≠ 0}
    (hcr : cross3 (a1, b1, c1) (a2, b2, c2) ≠ (0, 0, 0)) :
    mkNonIso (F.comb a1 b1 c1) h1 ≠ mkNonIso (F.comb a2 b2 c2) h2' :=
  fun hEq => hcr ((F.mkNonIso_comb_eq_iff h1 h2').mp hEq)

private lemma sf_P1_ne_P2' {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : SuperFrame K) : F.ptP1 ≠ F.ptP2 :=
  sf_ne_comb' (fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.2) h))
private lemma sf_P1_ne_P3' {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : SuperFrame K) : F.ptP1 ≠ F.ptP3 :=
  sf_ne_comb' (fun h => (neg_ne_zero.mpr one_ne_zero : (-1 : K) ≠ 0) (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h))
private lemma sf_P2_ne_P3' {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : SuperFrame K) : F.ptP2 ≠ F.ptP3 :=
  sf_ne_comb' (fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa [cross3] using congrArg (fun p : Vec3 K => p.1) h))
private lemma sf_A_ne_P1' {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : SuperFrame K) (a : Kˣ) : F.ptA a.1 ≠ F.ptP1 :=
  sf_ne_comb' (fun h => a.ne_zero (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.2) h))
private lemma sf_C_ne_P1' {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : SuperFrame K) (b : Kˣ) : F.ptC b.1 ≠ F.ptP1 :=
  sf_ne_comb' (fun h => b.ne_zero (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h))
private lemma sf_B_ne_P3' {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : SuperFrame K) (c : Kˣ) : F.ptB c.1 ≠ F.ptP3 :=
  sf_ne_comb' (fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa [cross3] using congrArg (fun p : Vec3 K => p.1) h))
private lemma sf_q23' {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : SuperFrame K) :
    Q3 (cross3 F.ptP2.1 F.ptP3.1) ≠ 0 :=
  F.Q3_cross3_of_comb_on_L23 _ _ (by ring_nf; exact one_ne_zero)
private lemma sf_q12' {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : SuperFrame K) :
    Q3 (cross3 F.ptP1.1 F.ptP2.1) ≠ 0 :=
  F.Q3_cross3_of_comb_on_L12 _ _ (by ring_nf; exact one_ne_zero)
private lemma sf_detA' {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : SuperFrame K) (a : Kˣ) :
    det3 F.ptP2.1 F.ptP3.1 (F.ptA a.1).1 ≠ 0 :=
  F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])
private lemma sf_detC' {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : SuperFrame K) (b : Kˣ) :
    det3 F.ptP2.1 F.ptP3.1 (F.ptC b.1).1 ≠ 0 :=
  F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])
private lemma sf_detB' {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : SuperFrame K) (c : Kˣ) :
    det3 F.ptP1.1 F.ptP2.1 (F.ptB c.1).1 ≠ 0 :=
  F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3, c.ne_zero])

private noncomputable def sfSinglePt'
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (Z : NonIsoPt K) (hdetZ : det3 F.ptP2.1 F.ptP3.1 Z.1 ≠ 0) (s : S) :
    {x // x ∈ C} :=
  uniqueCW' hspec F.ptP2 F.ptP3 Z hdetZ (sf_q23' F) (fun p => if p = F.ptP1 then s else c0 p)

private lemma sfSinglePt'_P1
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (Z : NonIsoPt K) (hdetZ : det3 F.ptP2.1 F.ptP3.1 Z.1 ≠ 0)
    (hZP1 : Z ≠ F.ptP1) (s : S) :
    (sfSinglePt' hspec F c0 Z hdetZ s).1 F.ptP1 = s := by
  dsimp only [sfSinglePt']
  rw [uniqueCW'_eq_of_notMem hspec _ _ _ _ _ _ (by simp [sf_P1_ne_P2' F, sf_P1_ne_P3' F, hZP1.symm])]; simp

private lemma sfSinglePt'_out
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (Z : NonIsoPt K) (hdetZ : det3 F.ptP2.1 F.ptP3.1 Z.1 ≠ 0)
    (s : S) (p : NonIsoPt K) (hp : p ∉ ({F.ptP1, F.ptP2, F.ptP3, Z} : Finset (NonIsoPt K))) :
    (sfSinglePt' hspec F c0 Z hdetZ s).1 p = c0 p := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  dsimp only [sfSinglePt']
  rw [uniqueCW'_eq_of_notMem hspec _ _ _ _ _ _ (by simp [hp.2.1, hp.2.2.1, hp.2.2.2])]; simp [hp.1]

private lemma sfSinglePt'_c0
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (hc0 : c0 ∈ C) (Z : NonIsoPt K) (hdetZ : det3 F.ptP2.1 F.ptP3.1 Z.1 ≠ 0) :
    (sfSinglePt' hspec F c0 Z hdetZ (c0 F.ptP1)).1 = c0 := by
  symm; dsimp only [sfSinglePt']
  apply uniqueCW'_unique hspec F.ptP2 F.ptP3 Z hdetZ (sf_q23' F) _ hc0
  intro q _; split_ifs with h <;> simp_all

private noncomputable abbrev sfSingleA'
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (a : Kˣ) (s : S) : {x // x ∈ C} :=
  sfSinglePt' hspec F c0 (F.ptA a.1) (sf_detA' F a) s

private noncomputable abbrev sfSingleC'
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (b : Kˣ) (s : S) : {x // x ∈ C} :=
  sfSinglePt' hspec F c0 (F.ptC b.1) (sf_detC' F b) s

private noncomputable def sfSingleB'
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (c : Kˣ) (s : S) : {x // x ∈ C} :=
  uniqueCW' hspec F.ptP1 F.ptP2 (F.ptB c.1) (sf_detB' F c) (sf_q12' F)
    (fun p => if p = F.ptP3 then s else c0 p)

private lemma sfSingleB'_P3
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (c : Kˣ) (s : S) :
    (sfSingleB' hspec F c0 c s).1 F.ptP3 = s := by
  dsimp only [sfSingleB']
  rw [uniqueCW'_eq_of_notMem hspec _ _ _ _ _ _ (by simp [(sf_P1_ne_P3' F).symm, (sf_P2_ne_P3' F).symm, (sf_B_ne_P3' F c).symm])]; simp

private lemma sfSingleB'_out
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (c : Kˣ) (s : S) (p : NonIsoPt K)
    (hp : p ∉ ({F.ptP1, F.ptP2, F.ptP3, F.ptB c.1} : Finset (NonIsoPt K))) :
    (sfSingleB' hspec F c0 c s).1 p = c0 p := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  dsimp only [sfSingleB']
  rw [uniqueCW'_eq_of_notMem hspec _ _ _ _ _ _ (by simp [hp.1, hp.2.1, hp.2.2.2])]; simp [hp.2.2.1]

private lemma sfSingleB'_c0
    {K S : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) (F : SuperFrame K)
    (c0 : NonIsoPt K → S) (hc0 : c0 ∈ C) (c : Kˣ) :
    (sfSingleB' hspec F c0 c (c0 F.ptP3)).1 = c0 := by
  symm; dsimp only [sfSingleB']
  apply uniqueCW'_unique hspec F.ptP1 F.ptP2 (F.ptB c.1) _ _ _ hc0
  intro q _; split_ifs with h <;> simp_all

/-- **Public Characteristic-Free Super-Frame Extraction (`polarSpec_superFrame_extract_all`):**
For ANY odd-characteristic finite field `K`, ANY `SymPG2PolarSpec K C` (`2 ≤ |S|`), and ANY
`F : SuperFrame K`, extracts an `AddCommGroup S` and three `Kˣ`-indexed families `α, β, γ : Kˣ → (S ≃ S)`
obeying `α 1 = β 1 = γ 1 = 1`, `α (-1) x = -x`, `α u 0 = β u 0 = γ u 0 = 0`,
the `W_q` 3-line law `α a x = β (a⁻¹ * b) (γ b x)`, and the `L_4` affine law `γ (1 + t) x = x + α t x`. -/
theorem polarSpec_superFrame_extract_all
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
    polarSpec_superFrame_f7_setup' hspec F c0 hc0
  let := inst
  have hα_bij : ∀ a : Kˣ, Function.Bijective (fun x : S => e2 ((sfSingleA' hspec F c0 a (e1.symm x)).1 F.ptP2)) := by
    intro a; apply (Fintype.bijective_iff_injective_and_card _).mpr; refine ⟨?_, rfl⟩
    intro x1 x2 hEq
    have hP2_eq := e2.injective hEq
    have hdet' : det3 F.ptP1.1 F.ptP3.1 (F.ptA a.1).1 ≠ 0 :=
      F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3, a.ne_zero])
    have hq13 : Q3 (cross3 F.ptP1.1 F.ptP3.1) ≠ 0 := F.Q3_cross3_of_comb_on_L13 _ _ (by ring_nf; exact one_ne_zero)
    have hcw_eq : (sfSingleA' hspec F c0 a (e1.symm x1)).1 = (sfSingleA' hspec F c0 a (e1.symm x2)).1 := by
      have h1 := uniqueCW'_unique hspec F.ptP1 F.ptP3 (F.ptA a.1) hdet' hq13
        (sfSingleA' hspec F c0 a (e1.symm x2)).1 (sfSingleA' hspec F c0 a (e1.symm x1)).2 (fun q hq => by
          by_cases hmem : q ∈ ({F.ptP1, F.ptP2, F.ptP3, F.ptA a.1} : Finset (NonIsoPt K))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl | rfl
            · exact absurd (by simp) hq
            · exact hP2_eq
            · exact absurd (by simp) hq
            · exact absurd (by simp) hq
          · rw [sfSinglePt'_out hspec F c0 _ _ _ q hmem, sfSinglePt'_out hspec F c0 _ _ _ q hmem])
      have h2' := uniqueCW'_unique hspec F.ptP1 F.ptP3 (F.ptA a.1) hdet' hq13
        (sfSingleA' hspec F c0 a (e1.symm x2)).1 (sfSingleA' hspec F c0 a (e1.symm x2)).2 (fun _ _ => rfl)
      exact h1.trans h2'.symm
    have hP1 := congrFun hcw_eq F.ptP1
    rw [sfSinglePt'_P1 hspec F c0 _ _ (sf_A_ne_P1' F a), sfSinglePt'_P1 hspec F c0 _ _ (sf_A_ne_P1' F a)] at hP1
    exact e1.symm.injective hP1
  have hγ_bij : ∀ b : Kˣ, Function.Bijective (fun x : S => (sfSingleC' hspec F c0 b (e1.symm x)).1 F.ptP3) := by
    intro b; apply (Fintype.bijective_iff_injective_and_card _).mpr; refine ⟨?_, rfl⟩
    intro x1 x2 hEq
    have hdet' : det3 F.ptP1.1 F.ptP2.1 (F.ptC b.1).1 ≠ 0 :=
      F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3, b.ne_zero])
    have hq12 : Q3 (cross3 F.ptP1.1 F.ptP2.1) ≠ 0 := F.Q3_cross3_of_comb_on_L12 _ _ (by ring_nf; exact one_ne_zero)
    have hcw_eq : (sfSingleC' hspec F c0 b (e1.symm x1)).1 = (sfSingleC' hspec F c0 b (e1.symm x2)).1 := by
      have h1 := uniqueCW'_unique hspec F.ptP1 F.ptP2 (F.ptC b.1) hdet' hq12
        (sfSingleC' hspec F c0 b (e1.symm x2)).1 (sfSingleC' hspec F c0 b (e1.symm x1)).2 (fun q hq => by
          by_cases hmem : q ∈ ({F.ptP1, F.ptP2, F.ptP3, F.ptC b.1} : Finset (NonIsoPt K))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl | rfl
            · exact absurd (by simp) hq
            · exact absurd (by simp) hq
            · exact hEq
            · exact absurd (by simp) hq
          · rw [sfSinglePt'_out hspec F c0 _ _ _ q hmem, sfSinglePt'_out hspec F c0 _ _ _ q hmem])
      have h2' := uniqueCW'_unique hspec F.ptP1 F.ptP2 (F.ptC b.1) hdet' hq12
        (sfSingleC' hspec F c0 b (e1.symm x2)).1 (sfSingleC' hspec F c0 b (e1.symm x2)).2 (fun _ _ => rfl)
      exact h1.trans h2'.symm
    have hP1 := congrFun hcw_eq F.ptP1
    rw [sfSinglePt'_P1 hspec F c0 _ _ (sf_C_ne_P1' F b), sfSinglePt'_P1 hspec F c0 _ _ (sf_C_ne_P1' F b)] at hP1
    exact e1.symm.injective hP1
  have hβ_bij : ∀ c : Kˣ, Function.Bijective (fun x : S => e2 ((sfSingleB' hspec F c0 c x).1 F.ptP2)) := by
    intro c; apply (Fintype.bijective_iff_injective_and_card _).mpr; refine ⟨?_, rfl⟩
    intro x1 x2 hEq
    have hP2_eq := e2.injective hEq
    have hdet' : det3 F.ptP1.1 F.ptP3.1 (F.ptB c.1).1 ≠ 0 :=
      F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])
    have hq13 : Q3 (cross3 F.ptP1.1 F.ptP3.1) ≠ 0 := F.Q3_cross3_of_comb_on_L13 _ _ (by ring_nf; exact one_ne_zero)
    have hcw_eq : (sfSingleB' hspec F c0 c x1).1 = (sfSingleB' hspec F c0 c x2).1 := by
      have h1 := uniqueCW'_unique hspec F.ptP1 F.ptP3 (F.ptB c.1) hdet' hq13
        (sfSingleB' hspec F c0 c x2).1 (sfSingleB' hspec F c0 c x1).2 (fun q hq => by
          by_cases hmem : q ∈ ({F.ptP1, F.ptP2, F.ptP3, F.ptB c.1} : Finset (NonIsoPt K))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl | rfl
            · exact absurd (by simp) hq
            · exact hP2_eq
            · exact absurd (by simp) hq
            · exact absurd (by simp) hq
          · rw [sfSingleB'_out hspec F c0 _ _ q hmem, sfSingleB'_out hspec F c0 _ _ q hmem])
      have h2' := uniqueCW'_unique hspec F.ptP1 F.ptP3 (F.ptB c.1) hdet' hq13
        (sfSingleB' hspec F c0 c x2).1 (sfSingleB' hspec F c0 c x2).2 (fun _ _ => rfl)
      exact h1.trans h2'.symm
    have hP3 := congrFun hcw_eq F.ptP3
    rw [sfSingleB'_P3, sfSingleB'_P3] at hP3; exact hP3
  let α : Kˣ → (S ≃ S) := fun a => Equiv.ofBijective _ (hα_bij a)
  let γ : Kˣ → (S ≃ S) := fun b => Equiv.ofBijective _ (hγ_bij b)
  let β : Kˣ → (S ≃ S) := fun c => Equiv.ofBijective _ (hβ_bij c)
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  have hm10 : (-1 : K) ≠ 0 := neg_ne_zero.mpr h10
  have hQ3m_ne1 : F.ptQ3m ≠ F.ptP1 := sf_ne_comb' (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.2) h))
  have hQ3m_ne3 : F.ptQ3m ≠ F.ptP3 := sf_ne_comb' (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.1) h))
  have hQ1_ne1 : F.ptQ1 ≠ F.ptP1 := sf_ne_comb' (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h))
  have hQ2_ne1 : F.ptQ2 ≠ F.ptP1 := sf_ne_comb' (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h))
  have hQ2_ne3 : F.ptQ2 ≠ F.ptP3 := sf_ne_comb' (fun h => hm10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h))
  have hR_ne1 : F.ptR ≠ F.ptP1 := sf_ne_comb' (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h))
  have hR_ne2 : F.ptR ≠ F.ptP2 := sf_ne_comb' (fun h => hm10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.1) h))
  have hR_ne3 : F.ptR ≠ F.ptP3 := sf_ne_comb' (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.1) h))
  have hzero_all : ∀ u : Kˣ, α u 0 = 0 ∧ β u 0 = 0 ∧ γ u 0 = 0 := fun u => by
    have he10 : e1.symm 0 = c0 F.ptP1 := by apply e1.injective; rw [e1.apply_symm_apply, hc0_P1]
    refine ⟨?_, ?_, ?_⟩
    · change e2 ((sfSingleA' hspec F c0 u (e1.symm 0)).1 F.ptP2) = 0
      rw [he10, sfSinglePt'_c0 hspec F c0 hc0]; exact hc0_P2
    · change e2 ((sfSingleB' hspec F c0 u 0).1 F.ptP2) = 0
      have h0 := sfSingleB'_c0 hspec F c0 hc0 u; rw [hc0_P3] at h0; rw [h0]; exact hc0_P2
    · change (sfSingleC' hspec F c0 u (e1.symm 0)).1 F.ptP3 = 0
      rw [he10, sfSinglePt'_c0 hspec F c0 hc0]; exact hc0_P3
  have hWq : ∀ (a b : Kˣ), Q3 (F.comb 1 a.1 b.1) ≠ 0 → ∀ x : S, α a x = β (a⁻¹ * b) (γ b x) := by
    intro a b hqR2 x
    change e2 ((sfSingleA' hspec F c0 a (e1.symm x)).1 F.ptP2) =
      e2 ((sfSingleB' hspec F c0 (a⁻¹ * b) ((sfSingleC' hspec F c0 b (e1.symm x)).1 F.ptP3)).1 F.ptP2)
    let R2 := F.ptR2 a.1 b.1 hqR2
    have hdetR2 : det3 F.ptP2.1 F.ptP3.1 R2.1 ≠ 0 :=
      F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])
    have hR2_neP1 : R2 ≠ F.ptP1 := sf_ne_comb' (fun h => b.ne_zero (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h))
    have hR2_neP2 : R2 ≠ F.ptP2 := sf_ne_comb' (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.2) h))
    have hR2_neP3 : R2 ≠ F.ptP3 := sf_ne_comb' (fun h => hm10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h))
    let cR := sfSinglePt' hspec F c0 R2 hdetR2 (e1.symm x)
    let l3 := SuperFrame.lineOfInt F.ptP3 R2 F.ptP3_int hR2_neP3.symm
    have hP2_eq : cR.1 F.ptP2 = (sfSingleA' hspec F c0 a (e1.symm x)).1 F.ptP2 := by
      apply hspec.polar_line_recovery l3 F.ptP2 (by
        rw [SuperFrame.mem_polarLine_lineOfInt_iff]
        exact F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])) _ cR.2 _ (sfSingleA' hspec F c0 a (e1.symm x)).2
      intro p hp
      by_cases hmem : p ∈ ({F.ptP1, F.ptP2, F.ptP3, R2, F.ptA a.1} : Finset (NonIsoPt K))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl
        · rw [sfSinglePt'_P1 hspec F c0 _ _ hR2_neP1, sfSinglePt'_P1 hspec F c0 _ _ (sf_A_ne_P1' F a)]
        · exact absurd (Finset.mem_insert_self _ _) hp
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP3_int hR2_neP3.symm (by simp [det3, dot3, cross3]))) hp
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP3_int hR2_neP3.symm (by simp [det3, dot3, cross3]))) hp
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP3_int hR2_neP3.symm (by simp [det3, dot3, cross3]))) hp
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        rw [sfSinglePt'_out hspec F c0 _ _ _ p (by simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1]),
            sfSinglePt'_out hspec F c0 _ _ _ p (by simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.2])]
    let l2 := SuperFrame.lineOfInt F.ptP2 R2 F.ptP2_int hR2_neP2.symm
    have hP3_eq : cR.1 F.ptP3 = (sfSingleC' hspec F c0 b (e1.symm x)).1 F.ptP3 := by
      apply hspec.polar_line_recovery l2 F.ptP3 (by
        rw [SuperFrame.mem_polarLine_lineOfInt_iff]
        exact F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])) _ cR.2 _ (sfSingleC' hspec F c0 b (e1.symm x)).2
      intro p hp
      by_cases hmem : p ∈ ({F.ptP1, F.ptP2, F.ptP3, R2, F.ptC b.1} : Finset (NonIsoPt K))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl
        · rw [sfSinglePt'_P1 hspec F c0 _ _ hR2_neP1, sfSinglePt'_P1 hspec F c0 _ _ (sf_C_ne_P1' F b)]
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP2_int hR2_neP2.symm (by simp [det3, dot3, cross3]))) hp
        · exact absurd (Finset.mem_insert_self _ _) hp
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP2_int hR2_neP2.symm (by simp [det3, dot3, cross3]))) hp
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP2_int hR2_neP2.symm (by simp [det3, dot3, cross3]))) hp
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        rw [sfSinglePt'_out hspec F c0 _ _ _ p (by simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1]),
            sfSinglePt'_out hspec F c0 _ _ _ p (by simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.2])]
    let l1 := SuperFrame.lineOfInt F.ptP1 R2 F.ptP1_int hR2_neP1.symm
    have hP2_B : cR.1 F.ptP2 = (sfSingleB' hspec F c0 (a⁻¹ * b) (cR.1 F.ptP3)).1 F.ptP2 := by
      apply hspec.polar_line_recovery l1 F.ptP2 (by
        rw [SuperFrame.mem_polarLine_lineOfInt_iff]
        exact F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3, b.ne_zero]))
        _ cR.2 _ (sfSingleB' hspec F c0 (a⁻¹ * b) (cR.1 F.ptP3)).2
      intro p hp
      by_cases hmem : p ∈ ({F.ptP1, F.ptP2, F.ptP3, R2, F.ptB (a⁻¹ * b).1} : Finset (NonIsoPt K))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP1_int hR2_neP1.symm (by simp [det3, dot3, cross3]))) hp
        · exact absurd (Finset.mem_insert_self _ _) hp
        · rw [sfSingleB'_P3]
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP1_int hR2_neP1.symm (by simp [det3, dot3, cross3]; ring))) hp
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP1_int hR2_neP1.symm (by
            simp only [det3, dot3, cross3, Units.val_mul, Units.val_inv_eq_inv_val]
            have ha0 : a.1 ≠ 0 := a.ne_zero
            field_simp [ha0]; ring))) hp
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        rw [sfSinglePt'_out hspec F c0 _ _ _ p (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1⟩),
            sfSingleB'_out hspec F c0 _ _ p (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.2⟩)]
    rw [← hP2_eq, ← hP3_eq, hP2_B]
  have hβ1 : β 1 = Equiv.refl S := by
    ext x
    change e2 ((sfSingleB' hspec F c0 1 x).1 F.ptP2) = x
    have hcw_eq : (sfSingleB' hspec F c0 1 x).1 = (cw4 (c0 F.ptQ3m) (eB.symm x) (c0 F.ptQ2) (c0 F.ptR)).1 := by
      symm; dsimp only [sfSingleB']
      apply uniqueCW'_unique hspec F.ptP1 F.ptP2 (F.ptB (1 : Kˣ).1) _ _ _ (cw4 _ _ _ _).2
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
    change (sfSingleC' hspec F c0 1 (e1.symm x)).1 F.ptP3 = x
    have hcw_eq : (sfSingleC' hspec F c0 1 (e1.symm x)).1 = (cw4 (c0 F.ptQ3m) (c0 F.ptQ1) (eC.symm x) (c0 F.ptR)).1 := by
      symm; dsimp only [sfSingleC', sfSinglePt']
      apply uniqueCW'_unique hspec F.ptP2 F.ptP3 (F.ptC (1 : Kˣ).1) _ _ _ (cw4 _ _ _ _).2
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
    rw [inv_one, one_mul, hβ1, hγ1] at h1; exact h1
  have hα_neg1 : ∀ x : S, α (-1) x = -x := fun x => by
    change e2 ((sfSingleA' hspec F c0 (-1) (e1.symm x)).1 F.ptP2) = -x
    have hcw_eq : (sfSingleA' hspec F c0 (-1) (e1.symm x)).1 = (cw4 (eA.symm (-x)) (c0 F.ptQ1) (c0 F.ptQ2) (c0 F.ptR)).1 := by
      symm; dsimp only [sfSingleA', sfSinglePt']
      apply uniqueCW'_unique hspec F.ptP2 F.ptP3 (F.ptA (-1 : Kˣ).1) _ _ _ (cw4 _ _ _ _).2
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
      γ (Units.mk0 (1 + t.1) ht1) x = x + α t x := by
    intro t ht1 x
    change (sfSingleC' hspec F c0 (Units.mk0 (1 + t.1) ht1) (e1.symm x)).1 F.ptP3 =
      x + e2 ((sfSingleA' hspec F c0 t (e1.symm x)).1 F.ptP2)
    let Pt := F.ptL4 t.1
    let u1t := Units.mk0 (1 + t.1) ht1
    have hdetPt : det3 F.ptP2.1 F.ptP3.1 Pt.1 ≠ 0 :=
      F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])
    have hPt_neP1 : Pt ≠ F.ptP1 := sf_ne_comb' (fun h => ht1 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h))
    have hPt_neP2 : Pt ≠ F.ptP2 := sf_ne_comb' (fun h => h10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.2) h))
    have hPt_neP3 : Pt ≠ F.ptP3 := sf_ne_comb' (fun h => hm10 (by simpa [cross3] using congrArg (fun p : Vec3 K => p.2.1) h))
    let cM := sfSinglePt' hspec F c0 Pt hdetPt (e1.symm x)
    let cAdd := cw4 (c0 F.ptQ3m) (eB.symm (e2 ((sfSingleA' hspec F c0 t (e1.symm x)).1 F.ptP2))) (eC.symm x) (c0 F.ptR)
    let l3 := SuperFrame.lineOfInt F.ptP3 Pt F.ptP3_int hPt_neP3.symm
    have hM_P2 : cM.1 F.ptP2 = (sfSingleA' hspec F c0 t (e1.symm x)).1 F.ptP2 := by
      apply hspec.polar_line_recovery l3 F.ptP2 (by
        rw [SuperFrame.mem_polarLine_lineOfInt_iff]
        exact F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])) _ cM.2 _ (sfSingleA' hspec F c0 t (e1.symm x)).2
      intro p hp
      by_cases hmem : p ∈ ({F.ptP1, F.ptP2, F.ptP3, Pt, F.ptA t.1} : Finset (NonIsoPt K))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl
        · rw [sfSinglePt'_P1 hspec F c0 _ _ hPt_neP1, sfSinglePt'_P1 hspec F c0 _ _ (sf_A_ne_P1' F t)]
        · exact absurd (Finset.mem_insert_self _ _) hp
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP3_int hPt_neP3.symm (by simp [det3, dot3, cross3]))) hp
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP3_int hPt_neP3.symm (by simp [det3, dot3, cross3]))) hp
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP3_int hPt_neP3.symm (by simp [det3, dot3, cross3]))) hp
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        rw [sfSinglePt'_out hspec F c0 _ _ _ p (by simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1]),
            sfSinglePt'_out hspec F c0 _ _ _ p (by simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.2])]
    let l2 := SuperFrame.lineOfInt F.ptP2 Pt F.ptP2_int hPt_neP2.symm
    have hM_P3 : cM.1 F.ptP3 = (sfSingleC' hspec F c0 u1t (e1.symm x)).1 F.ptP3 := by
      apply hspec.polar_line_recovery l2 F.ptP3 (by
        rw [SuperFrame.mem_polarLine_lineOfInt_iff]
        exact F.det3_mkNonIso_comb_ne_zero _ _ _ (by simp [det3, dot3, cross3])) _ cM.2 _ (sfSingleC' hspec F c0 u1t (e1.symm x)).2
      intro p hp
      by_cases hmem : p ∈ ({F.ptP1, F.ptP2, F.ptP3, Pt, F.ptC u1t.1} : Finset (NonIsoPt K))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl
        · rw [sfSinglePt'_P1 hspec F c0 _ _ hPt_neP1, sfSinglePt'_P1 hspec F c0 _ _ (sf_C_ne_P1' F u1t)]
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP2_int hPt_neP2.symm (by simp [det3, dot3, cross3]))) hp
        · exact absurd (Finset.mem_insert_self _ _) hp
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP2_int hPt_neP2.symm (by simp [det3, dot3, cross3]))) hp
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_lineOfInt_comb _ _ _ F.ptP2_int hPt_neP2.symm (by simp [det3, dot3, cross3, u1t]))) hp
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        rw [sfSinglePt'_out hspec F c0 _ _ _ p (by simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1]),
            sfSinglePt'_out hspec F c0 _ _ _ p (by simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.2])]
    have hM_Add : cM.1 F.ptP3 = cAdd.1 F.ptP3 := by
      apply hspec.polar_line_recovery F.ptU4 F.ptP3
        (F.notMem_polarLine_ptU4_of_comb _ (by ring_nf; exact neg_ne_zero.mpr one_ne_zero))
        _ cM.2 _ cAdd.2
      intro p hp
      by_cases hmem : p ∈ ({F.ptP1, F.ptP2, F.ptP3, F.ptQ3m, F.ptQ1, F.ptQ2, F.ptR, Pt} : Finset (NonIsoPt K))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [sfSinglePt'_P1 hspec F c0 _ _ hPt_neP1]
          apply e1.injective; rw [e1.apply_symm_apply]
          dsimp only [cAdd]; rw [hf1_eq, heA0, heD0, eC.apply_symm_apply]; simp
        · rw [hM_P2]
          apply e2.injective
          dsimp only [cAdd]; rw [hf2_eq, eB.apply_symm_apply, heD0, heA0]; simp
        · exact absurd (Finset.mem_insert_self _ _) hp
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_ptU4_of_comb _ (by ring))) hp
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_ptU4_of_comb _ (by ring))) hp
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_ptU4_of_comb _ (by ring))) hp
        · have hRnePt : F.ptR ≠ Pt := sf_ne_comb' (fun h => by
            have h1 := congrArg Prod.fst h
            simp only [cross3] at h1; exact one_ne_zero (by linear_combination h1))
          rw [sfSinglePt'_out hspec F c0 _ _ _ F.ptR (by simp [hR_ne1, hR_ne2, hR_ne3, hRnePt]), hcw4_R]
        · exact absurd (Finset.mem_insert_of_mem (F.mem_polarLine_ptU4_of_comb _ (by ring))) hp
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        rw [sfSinglePt'_out hspec F c0 _ _ _ p (by simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.2.2.2.2]),
            hcw4_out _ _ _ _ p (by simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1, hmem.2.2.2.2.1,
              hmem.2.2.2.2.2.1, hmem.2.2.2.2.2.2.1])]
    rw [← hM_P3, hM_Add]
    dsimp only [cAdd]; rw [hf3_eq, eB.apply_symm_apply, heD0, eC.apply_symm_apply]
    simp [add_comm]
  exact ⟨inst, α, β, γ, ⟨hα1, hβ1, hγ1⟩, hα_neg1, hzero_all, hWq, hL4_aff⟩

/-! ### Part 4C: General Characteristic-`p` Exponent Induction & Prime-Field Action Lift -/

/-- **General Characteristic-`p` Exponent Lemma:**
In ANY odd finite field `K`, if `α : Kˣ → (S ≃ S)` satisfies `α 1 = 1`, `α (-1) x = -x`,
and the affine law `α (1 + t) x = x + α t x` (valid for ALL `7 ≤ |K|` immediately from
`exists_superFrame_L5_passant`!), then `∀ x : S, (ringChar K) • x = 0`! -/
lemma nsmul_ringChar_eq_zero_of_aff
    {K S : Type*} [Field K] [Fintype K] [AddCommGroup S]
    (hchar : ringChar K ≠ 2)
    (α : Kˣ → (S ≃ S))
    (h1 : α 1 = Equiv.refl S)
    (hneg1 : ∀ x : S, α (-1) x = -x)
    (haff : ∀ (t : Kˣ) (ht1 : (1 : K) + t.1 ≠ 0) (x : S),
      α (Units.mk0 (1 + t.1) ht1) x = x + α t x) :
    ∀ x : S, (ringChar K) • x = 0 := by
  have hp_pos : ringChar K ≠ 0 := by
    intro h0
    have hch0 : CharP K 0 := h0 ▸ ringChar.charP K
    have : CharZero K := CharP.charP_to_charZero K
    exact not_finite K
  have hprime : Nat.Prime (ringChar K) :=
    (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right hp_pos
  set p := ringChar K
  have hp3 : 3 ≤ p := by have := hprime.two_le; omega
  have hcast_ne : ∀ k : ℕ, 1 ≤ k → k < p → (k : K) ≠ 0 := by
    intro k hk1 hkp h0
    have hdvd : p ∣ k := (CharP.cast_eq_zero_iff K p k).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hind : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hkp : k < p) → ∀ x : S,
      α (Units.mk0 (k : K) (hcast_ne k hk1 hkp)) x = k • x := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ k ih =>
      intro hk1 hkp x
      by_cases hk0 : k = 0
      · subst hk0
        have hu1 : Units.mk0 ((1 : ℕ) : K) (hcast_ne 1 hk1 hkp) = 1 := Units.ext (by simp)
        rw [hu1, h1, Equiv.refl_apply, one_nsmul]
      · have hk_ge1 : 1 ≤ k := by omega
        have hk_lt : k < p := by omega
        have hstep := haff (Units.mk0 (k : K) (hcast_ne k hk_ge1 hk_lt))
          (by simpa [add_comm] using hcast_ne (k + 1) hk1 hkp) x
        have hu_eq : Units.mk0 (1 + (Units.mk0 (k : K) (hcast_ne k hk_ge1 hk_lt)).1)
            (by simpa [add_comm] using hcast_ne (k + 1) hk1 hkp) =
            Units.mk0 ((k + 1 : ℕ) : K) (hcast_ne (k + 1) hk1 hkp) := by
          apply Units.ext; simp [add_comm]
        rw [hu_eq, ih hk_ge1 hk_lt x] at hstep
        rw [hstep, succ_nsmul, add_comm]
  intro x
  have hpm1_ge1 : 1 ≤ p - 1 := by omega
  have hpm1_lt : p - 1 < p := by omega
  have hpm1_val : ((p - 1 : ℕ) : K) = -1 := by
    have h0 : ((p : ℕ) : K) = 0 := CharP.cast_eq_zero K p
    have hadd : ((p - 1 : ℕ) : K) + 1 = ((p : ℕ) : K) := by
      simpa using congrArg (fun n : ℕ => (n : K)) (Nat.sub_add_cancel (by omega : 1 ≤ p))
    exact eq_neg_of_add_eq_zero_left (hadd.trans h0)
  have hu_neg : Units.mk0 ((p - 1 : ℕ) : K) (hcast_ne (p - 1) hpm1_ge1 hpm1_lt) = -1 :=
    Units.ext (by simpa using hpm1_val)
  have hlast := hind (p - 1) hpm1_ge1 hpm1_lt x
  rw [hu_neg, hneg1] at hlast
  have hsplit : p • x = x + (p - 1) • x := by
    have : p = (p - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [succ_nsmul, add_comm]
  rw [hsplit, ← hlast, add_neg_cancel]

/-- **Prime-Field Canonical `Kˣ`-Action Lift:**
For ANY finite field `K` of prime cardinality `p = Fintype.card K` and ANY `AddCommGroup S`
of exponent `p` (`∀ x : S, p • x = 0`), there exists a multiplicative action `α : Kˣ →* Equiv.Perm S`
fixing `0`, acting fixed-point-freely on `S \ {0}`, and obeying `α (1 + t) x = x + α t x`! -/
private lemma prime_field_action_of_nsmul_eq_zero
    {K S : Type*} [Field K] [Fintype K] [AddCommGroup S]
    {p : ℕ} [Fact p.Prime] (hcard : Fintype.card K = p)
    (hpx : ∀ x : S, p • x = 0) :
    ∃ α : Kˣ →* Equiv.Perm S,
      (∀ u : Kˣ, α u 0 = 0) ∧
      (∀ u : Kˣ, u ≠ 1 → ∀ x : S, x ≠ 0 → α u x ≠ x) ∧
      (∀ (t : Kˣ) (ht1 : (1 : K) + t.1 ≠ 0) (x : S),
        α (Units.mk0 (1 + t.1) ht1) x = x + α t x) := by
  let e : ZMod p ≃+* K := ringEquivZModOfCardPrime hcard
  have hmod_nsmul : ∀ (n : ℕ) (x : S), (n % p) • x = n • x := fun n x => by
    have hdiv : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
    conv_rhs => rw [hdiv]
    rw [add_nsmul, mul_nsmul, hpx, smul_zero, zero_add]
  let sm : K → S → S := fun c x => (e.symm c).val • x
  have hsm_zero_x : ∀ c : K, sm c 0 = 0 := fun c => smul_zero _
  have hsm_zero : ∀ x : S, sm 0 x = 0 := fun x => by simp [sm]
  have hsm_one : ∀ x : S, sm 1 x = x := fun x => by
    have hval1 : (1 : ZMod p).val = 1 := ZMod.val_one p
    simp only [sm, map_one, hval1, one_nsmul]
  have hsm_add : ∀ a b : K, ∀ x : S, sm (a + b) x = sm a x + sm b x := fun a b x => by
    simp only [sm, map_add, ZMod.val_add, hmod_nsmul, add_nsmul]
  have hsm_mul : ∀ a b : K, ∀ x : S, sm (a * b) x = sm a (sm b x) := fun a b x => by
    simp only [sm, map_mul, ZMod.val_mul, hmod_nsmul]
    rw [mul_comm, mul_nsmul]
  let α : Kˣ →* Equiv.Perm S :=
    { toFun := fun u =>
        { toFun := fun x => sm u.1 x
          invFun := fun x => sm u⁻¹.1 x
          left_inv := fun x => by
            dsimp only; rw [← hsm_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, hsm_one]
          right_inv := fun x => by
            dsimp only; rw [← hsm_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, hsm_one] }
      map_one' := by ext x; exact hsm_one x
      map_mul' := fun u v => by ext x; exact hsm_mul u.1 v.1 x }
  refine ⟨α, fun u => hsm_zero_x u.1, ?_, ?_⟩
  · intro u hu x hx hfix
    have hu1 : u.1 - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hu (Units.ext h))
    have hdiff : sm (u.1 - 1) x = 0 := by
      have h1 : sm (u.1 - 1) x + sm 1 x = sm u.1 x := by rw [← hsm_add, sub_add_cancel]
      rw [hsm_one] at h1
      have h2' : sm u.1 x = x := hfix
      rw [h2'] at h1
      exact add_right_cancel (by rw [h1, zero_add])
    have hx0 : x = 0 := by
      calc x = sm 1 x := (hsm_one x).symm
        _ = sm ((u.1 - 1)⁻¹ * (u.1 - 1)) x := by rw [inv_mul_cancel₀ hu1]
        _ = sm (u.1 - 1)⁻¹ (sm (u.1 - 1) x) := hsm_mul _ _ _
        _ = sm (u.1 - 1)⁻¹ 0 := by rw [hdiff]
        _ = 0 := hsm_zero_x _
    exact hx hx0
  · intro t ht1 x
    change sm (1 + t.1) x = x + sm t.1 x
    rw [hsm_add, hsm_one]

/-- Explicit `SuperFrame (ZMod 5)` (replicated cleanly for genuine code-based `q = 5` extraction). -/
private def superFrameZMod5' : SuperFrame (ZMod 5) where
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

/-- Transport a `SymPG2PolarSpec` along any ring isomorphism `e : K ≃+* L`. -/
private lemma polarSpec_transport_ringEquiv
    {K L S : Type*} [Field K] [Fintype K] [DecidableEq K] [Field L] [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S]
    (e : K ≃+* L) {C : Finset (NonIsoPt K → S)} (hspec : SymPG2PolarSpec K C) :
    ∃ C' : Finset (NonIsoPt L → S), SymPG2PolarSpec L C' := by
  let mapV : Vec3 K → Vec3 L := fun v => (e v.1, e v.2.1, e v.2.2)
  let invV : Vec3 L → Vec3 K := fun v => (e.symm v.1, e.symm v.2.1, e.symm v.2.2)
  have hdot : ∀ u v : Vec3 K, dot3 (mapV u) (mapV v) = e (dot3 u v) := fun u v => by simp [mapV, dot3]
  have hQ : ∀ u : Vec3 K, Q3 (mapV u) = e (Q3 u) := fun u => hdot u u
  have hrep : ∀ u : Vec3 K, IsPG2Rep (mapV u) ↔ IsPG2Rep u := fun u => by
    simp only [IsPG2Rep, mapV]
    constructor
    · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inl (e.injective (by simpa using h1))
      · exact Or.inr (Or.inl ⟨e.injective (by simpa using h1), e.injective (by simpa using h2)⟩)
      · exact Or.inr (Or.inr ⟨e.injective (by simpa using h1), e.injective (by simpa using h2),
          e.injective (by simpa using h3)⟩)
    · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inl (by simp [h1])
      · exact Or.inr (Or.inl ⟨by simp [h1], by simp [h2]⟩)
      · exact Or.inr (Or.inr ⟨by simp [h1], by simp [h2], by simp [h3]⟩)
  have hrep_inv : ∀ u : Vec3 L, IsPG2Rep (invV u) ↔ IsPG2Rep u := fun u => by
    have h1 : mapV (invV u) = u := by rcases u with ⟨a, b, c⟩; simp [mapV, invV]
    rw [← hrep (invV u), h1]
  have hQ_inv : ∀ u : Vec3 L, Q3 (invV u) = e.symm (Q3 u) := fun u => by simp [invV, Q3, dot3]
  let eqPt : NonIsoPt K ≃ NonIsoPt L :=
    { toFun := fun p => ⟨mapV p.1, (hrep p.1).mpr p.2.1, fun h0 => p.2.2 (e.injective (by rw [← hQ, h0, map_zero]))⟩
      invFun := fun p => ⟨invV p.1, (hrep_inv p.1).mpr p.2.1, fun h0 => p.2.2 (e.symm.injective (by rw [← hQ_inv, h0, map_zero]))⟩
      left_inv := fun ⟨⟨a, b, c⟩, _, _⟩ => Subtype.ext (by simp [mapV, invV])
      right_inv := fun ⟨⟨a, b, c⟩, _, _⟩ => Subtype.ext (by simp [mapV, invV]) }
  let pushCW : (NonIsoPt K → S) → (NonIsoPt L → S) := fun c p => c (eqPt.symm p)
  have hpush_inj : Function.Injective pushCW := fun c1 c2 h => by
    funext p; have := congrFun h (eqPt p); simpa [pushCW] using this
  let C' : Finset (NonIsoPt L → S) := C.image pushCW
  have hcardKL : Fintype.card K = Fintype.card L := Fintype.card_congr e.toEquiv
  refine ⟨C', ⟨?_, ?_, ?_⟩⟩
  · rw [Finset.card_image_of_injective C hpush_inj, hspec.card_eq, hcardKL]
  · intro a b c hdet hqab
    have hdet' : det3 (eqPt.symm a).1 (eqPt.symm b).1 (eqPt.symm c).1 ≠ 0 := by
      intro h0; apply hdet
      have : det3 (eqPt.symm a).1 (eqPt.symm b).1 (eqPt.symm c).1 = e.symm (det3 a.1 b.1 c.1) := by
        change det3 (invV a.1) (invV b.1) (invV c.1) = _
        simp [invV, det3, dot3, cross3]
      rw [this] at h0; exact e.symm.injective (by rw [h0, map_zero])
    have hqab' : Q3 (cross3 (eqPt.symm a).1 (eqPt.symm b).1) ≠ 0 := by
      intro h0; apply hqab
      have : Q3 (cross3 (eqPt.symm a).1 (eqPt.symm b).1) = e.symm (Q3 (cross3 a.1 b.1)) := by
        change Q3 (cross3 (invV a.1) (invV b.1)) = _
        simp [invV, Q3, dot3, cross3]
      rw [this] at h0; exact e.symm.injective (by rw [h0, map_zero])
    have hbijK := hspec.noncollinear_polar_bijective (eqPt.symm a) (eqPt.symm b) (eqPt.symm c) hdet' hqab'
    let eC : {y // y ∈ C} ≃ {y // y ∈ C'} :=
      { toFun := fun ⟨y, hy⟩ => ⟨pushCW y, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
        invFun := fun ⟨y, hy⟩ => ⟨fun p => y (eqPt p), by
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          convert hx using 1; funext p; simp [pushCW]⟩
        left_inv := fun ⟨y, _⟩ => Subtype.ext (by funext p; simp [pushCW])
        right_inv := fun ⟨y, _⟩ => Subtype.ext (by funext p; simp [pushCW]) }
    let eDom : {q : NonIsoPt L // q ∉ ({a, b, c} : Finset (NonIsoPt L))} ≃
        {q : NonIsoPt K // q ∉ ({eqPt.symm a, eqPt.symm b, eqPt.symm c} : Finset (NonIsoPt K))} :=
      { toFun := fun ⟨q, hq⟩ => ⟨eqPt.symm q, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq ⊢
          exact ⟨eqPt.symm.injective.ne hq.1, eqPt.symm.injective.ne hq.2.1, eqPt.symm.injective.ne hq.2.2⟩⟩
        invFun := fun ⟨q, hq⟩ => ⟨eqPt q, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq ⊢
          exact ⟨fun h => hq.1 (by rw [← h, eqPt.symm_apply_apply]),
                 fun h => hq.2.1 (by rw [← h, eqPt.symm_apply_apply]),
                 fun h => hq.2.2 (by rw [← h, eqPt.symm_apply_apply])⟩⟩
        left_inv := fun ⟨q, _⟩ => Subtype.ext (eqPt.apply_symm_apply q)
        right_inv := fun ⟨q, _⟩ => Subtype.ext (eqPt.symm_apply_apply q) }
    have hcomp : (fun x : {y // y ∈ C'} => fun p : {q : NonIsoPt L // q ∉ ({a, b, c} : Finset (NonIsoPt L))} => x.1 p.1) =
        (Equiv.arrowCongr eDom (Equiv.refl S)).symm ∘
          (fun x : {y // y ∈ C} => fun p : {q : NonIsoPt K // q ∉ ({eqPt.symm a, eqPt.symm b, eqPt.symm c} : Finset (NonIsoPt K))} => x.1 p.1) ∘
          eC.symm := by
      funext ⟨x, hx⟩ ⟨p, hp⟩
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      simp [eC, eDom, pushCW]
    rw [hcomp]
    exact ((Equiv.arrowCongr eDom (Equiv.refl S)).symm.bijective.comp hbijK).comp eC.symm.bijective
  · intro u z hz x1 hx1 x2 hx2 hag
    rcases Finset.mem_image.mp hx1 with ⟨y1, hy1, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨y2, hy2, rfl⟩
    have hz' : eqPt.symm z ∉ polarLine (eqPt.symm u) := by
      intro hm; apply hz
      rw [mem_polarLine_iff] at hm ⊢
      have hd : dot3 (eqPt.symm u).1 (eqPt.symm z).1 = e.symm (dot3 u.1 z.1) := by
        change dot3 (invV u.1) (invV z.1) = _; simp [invV, dot3]
      rw [hd] at hm; exact e.symm.injective (by rw [hm, map_zero])
    exact hspec.polar_line_recovery (eqPt.symm u) (eqPt.symm z) hz' y1 hy1 y2 hy2 (fun p hp => by
      have hp' : eqPt p ∉ insert z (polarLine u) := by
        intro hm; apply hp
        rcases Finset.mem_insert.mp hm with h1 | h2
        · exact Finset.mem_insert_of_mem (by exfalso; apply hp; rw [← h1, eqPt.symm_apply_apply]; exact Finset.mem_insert_self _ _)
        · refine Finset.mem_insert_of_mem ?_
          rw [mem_polarLine_iff] at h2 ⊢
          have hd : dot3 (eqPt.symm u).1 p.1 = e.symm (dot3 u.1 (eqPt p).1) := by
            have := congrArg e.symm (show dot3 u.1 (eqPt p).1 = e (dot3 (eqPt.symm u).1 p.1) by
              have h1 : eqPt (eqPt.symm u) = u := eqPt.apply_symm_apply u
              conv_lhs => rw [← h1]
              exact hdot _ _)
            simpa using this.symm
          rw [hd, h2, map_zero]
      have h := hag (eqPt p) hp'
      simpa [pushCW] using h)

private lemma z5_2ne : (2 : ZMod 5) ≠ 0 := by decide
private lemma z5_3ne : (3 : ZMod 5) ≠ 0 := by decide
private lemma z5_11ne : (1 : ZMod 5) + 1 ≠ 0 := by decide
private lemma z5_13ne : (1 : ZMod 5) + 3 ≠ 0 := by decide
private lemma z5_11eq : (1 : ZMod 5) + 1 = 2 := by decide
private lemma z5_13eq : (1 : ZMod 5) + 3 = -1 := by decide
private lemma z5_m12 : (-1 : ZMod 5) * 2 = 3 := by decide
private lemma z5_33 : (3 : ZMod 5) * 3 = -1 := by decide
private lemma sf5_q12 : Q3 (superFrameZMod5'.comb 1 1 2) ≠ 0 := by decide
private lemma sf5_q13 : Q3 (superFrameZMod5'.comb 1 1 3) ≠ 0 := by decide
private lemma sf5_q33 : Q3 (superFrameZMod5'.comb 1 3 3) ≠ 0 := by decide
private lemma sf5_q34 : Q3 (superFrameZMod5'.comb 1 3 (-1)) ≠ 0 := by decide
private lemma sf5_q43 : Q3 (superFrameZMod5'.comb 1 (-1) 3) ≠ 0 := by decide

/-- Genuine code-extracted `AddCommGroup S` of exponent `5` from any `SymPG2PolarSpec (ZMod 5) C`. -/
private lemma polarSpec_zmod5_nsmul_eq_zero
    {S : Type*} [Fintype S] [DecidableEq S] (hS2 : 2 ≤ Fintype.card S)
    {C5 : Finset (NonIsoPt (ZMod 5) → S)} (hspec5 : SymPG2PolarSpec (ZMod 5) C5) :
    ∃ inst : AddCommGroup S, letI := inst; ∀ x : S, 5 • x = 0 := by
  obtain ⟨inst, α, β, γ, ⟨hα1, hβ1, _⟩, hneg1, _, hWq, hL4_aff⟩ :=
    polarSpec_superFrame_extract_all z5_2ne hS2 hspec5 superFrameZMod5'
  let := inst
  let u1 : (ZMod 5)ˣ := 1
  let u2 : (ZMod 5)ˣ := Units.mk0 2 z5_2ne
  let u3 : (ZMod 5)ˣ := Units.mk0 3 z5_3ne
  let u4 : (ZMod 5)ˣ := -1
  have hW12 : ∀ x : S, α u1 x = β (u1⁻¹ * u2) (γ u2 x) := hWq u1 u2 sf5_q12
  have hW13 : ∀ x : S, α u1 x = β (u1⁻¹ * u3) (γ u3 x) := hWq u1 u3 sf5_q13
  have hW33 : ∀ x : S, α u3 x = β (u3⁻¹ * u3) (γ u3 x) := hWq u3 u3 sf5_q33
  have hW34 : ∀ x : S, α u3 x = β (u3⁻¹ * u4) (γ u4 x) := hWq u3 u4 sf5_q34
  have hW43 : ∀ x : S, α u4 x = β (u4⁻¹ * u3) (γ u3 x) := hWq u4 u3 sf5_q43
  have h11_eq : Units.mk0 ((1 : ZMod 5) + u1.1) z5_11ne = u2 :=
    Units.ext (by simpa [u1, u2] using z5_11eq)
  have hγ2 : ∀ x : S, γ u2 x = x + x := fun x => by
    have hstep := hL4_aff u1 z5_11ne x
    rw [h11_eq, hα1, Equiv.refl_apply] at hstep; exact hstep
  have hu43 : u4⁻¹ * u3 = u2 := by
    apply mul_left_cancel (a := u4)
    rw [← mul_assoc, mul_inv_cancel, one_mul]
    exact Units.ext (by simpa [u4, u3, u2] using z5_m12.symm)
  have hγ3 : ∀ x : S, γ u3 x = -x + -x := fun x => by
    have h1 : β u2 (γ u2 (-x)) = -x := by
      have h := hW12 (-x); rw [inv_one, one_mul, hα1, Equiv.refl_apply] at h; exact h.symm
    have h2' : β u2 (γ u3 x) = -x := by
      have h := hW43 x; rw [hu43, hneg1] at h; exact h.symm
    have h3' : γ u3 x = γ u2 (-x) := (β u2).injective (h2'.trans h1.symm)
    rw [h3', hγ2]
  have hα3 : ∀ x : S, α u3 x = -x + -x := fun x => by
    have h := hW33 x; rw [inv_mul_cancel, hβ1, Equiv.refl_apply, hγ3] at h; exact h
  have h13_eq : Units.mk0 ((1 : ZMod 5) + u3.1) z5_13ne = u4 :=
    Units.ext (by simpa [u3, u4] using z5_13eq)
  have hγ4 : ∀ x : S, γ u4 x = -x := fun x => by
    have hstep := hL4_aff u3 z5_13ne x
    rw [h13_eq, hα3] at hstep
    rw [hstep, ← add_assoc, add_neg_cancel, zero_add]
  have hu34 : u3⁻¹ * u4 = u3 := by
    apply mul_left_cancel (a := u3)
    rw [← mul_assoc, mul_inv_cancel, one_mul]
    exact Units.ext (by simpa [u4, u3] using z5_33.symm)
  refine ⟨inst, fun x => ?_⟩
  have h1 : β u3 (γ u3 (α u3 x)) = α u3 x := by
    have h := hW13 (α u3 x); rw [inv_one, one_mul, hα1, Equiv.refl_apply] at h; exact h.symm
  have h2' : β u3 (-x) = α u3 x := by
    have h := hW34 x; rw [hu34, hγ4] at h; exact h.symm
  have h3' : γ u3 (α u3 x) = -x := (β u3).injective (h1.trans h2'.symm)
  rw [hγ3, hα3, neg_add, neg_neg] at h3'
  have h5 : 5 • x = x + ((x + x) + (x + x)) := by simp only [succ_nsmul, zero_nsmul, zero_add]; abel
  rw [h5, h3', add_neg_cancel]

/-- **Headline Theorem 5 (`symPG2_all_odd_optimal_code_forces_field_action`):**
For **EVERY** odd-characteristic finite field `K` with `5 ≤ Fintype.card K`, **EVERY** finite
nonempty alphabet `S`, and **EVERY** locally recoverable code `C` on `symPG2Graph K` attaining the
universal nonlinear ceiling `C.card = (Fintype.card S) ^ ((Fintype.card K)^2 - 3)`, there exist:
- an `AddCommGroup S` of prime exponent `ringChar K` (`∀ x : S, (ringChar K) • x = 0`),
- a multiplicative group action `α : Kˣ →* Equiv.Perm S` fixing `0` (`∀ u, α u 0 = 0`),
  acting fixed-point-freely on `S \ {0}` (`∀ u ≠ 1, ∀ x ≠ 0, α u x ≠ x`), and satisfying the
  exact affine field-addition law `α (1 + t) x = x + α t x` for all `t ∈ Kˣ \ {-1}`, and
- an integer `d : ℕ` such that `Fintype.card S = (Fintype.card K) ^ d`! -/
theorem symPG2_all_odd_optimal_code_forces_field_action
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hchar : ringChar K ≠ 2) (hK5 : 5 ≤ Fintype.card K)
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (C : Finset (NonIsoPt K → S))
    (hrec : IsRecoverableCode (symPG2Graph K) C)
    (hcard : C.card = (Fintype.card S) ^ ((Fintype.card K) ^ 2 - 3)) :
    ∃ (inst : AddCommGroup S) (α : Kˣ →* Equiv.Perm S) (d : ℕ),
      letI := inst
      (∀ x : S, (ringChar K) • x = 0) ∧
      (∀ u : Kˣ, α u 0 = 0) ∧
      (∀ u : Kˣ, u ≠ 1 → ∀ x : S, x ≠ 0 → α u x ≠ x) ∧
      (∀ (t : Kˣ) (ht1 : (1 : K) + t.1 ≠ 0) (x : S),
        α (Units.mk0 (1 + t.1) ht1) x = x + α t x) ∧
      Fintype.card S = (Fintype.card K) ^ d := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  have hp_pos : ringChar K ≠ 0 := by
    intro h0
    have hch0 : CharP K 0 := h0 ▸ ringChar.charP K
    have : CharZero K := CharP.charP_to_charZero K
    exact not_finite K
  have hprime : Nat.Prime (ringChar K) :=
    (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right hp_pos
  have : Fact (Nat.Prime (ringChar K)) := ⟨hprime⟩
  by_cases hS1 : Fintype.card S = 1
  · have hsub : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rcases ‹Nonempty S› with ⟨s0⟩
    let inst : AddCommGroup S :=
      { add := fun _ _ => s0, add_assoc := fun _ _ _ => rfl, zero := s0,
        zero_add := fun a => hsub.elim s0 a, add_zero := fun a => hsub.elim s0 a,
        nsmul := fun _ _ => s0, nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl,
        neg := fun _ => s0, zsmul := fun _ _ => s0, zsmul_zero' := fun _ => rfl,
        zsmul_succ' := fun _ _ => rfl, zsmul_neg' := fun _ _ => rfl,
        neg_add_cancel := fun _ => rfl, add_comm := fun _ _ => rfl }
    refine ⟨inst, 1, 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro _; exact hsub.elim _ _
    · intro _; rfl
    · intro _ _ x hx; exact absurd (hsub.elim x s0) hx
    · intro _ _ _; exact hsub.elim _ _
    · rw [hS1, pow_zero]
  · have hS2 : 2 ≤ Fintype.card S := by have : 0 < Fintype.card S := Fintype.card_pos; omega
    have hspec : SymPG2PolarSpec K C :=
      symPG2_optimal_code_to_polarSpec hchar hK5 hS2 C hrec hcard
        (fun h hh _ _ hne => symPG2_pair_eq_two_all_odd hchar hK5 hh hne)
    -- Split odd `|K| ≥ 5` into `{5, 7, 9}` and `11 ≤ |K|`!
    have hcases : Fintype.card K = 5 ∨ Fintype.card K = 7 ∨ Fintype.card K = 9 ∨ 11 ≤ Fintype.card K := by
      have hodd : Odd (Fintype.card K) := card_odd_of_ringChar_ne_two hchar
      rcases hodd with ⟨k, hk⟩
      omega
    rcases hcases with hK_eq5 | hK_eq7 | hK_eq9 | hK11
    · -- Case `|K| = 5`: genuine code-extracted `AddCommGroup S` of exponent 5 via `superFrameZMod5'`!
      have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      have hchar5 : ringChar K = 5 := by
        obtain ⟨r, _, hK⟩ := FiniteField.card K (ringChar K)
        rw [hK_eq5] at hK
        have hdvd : ringChar K ∣ 5 := by rw [hK]; exact dvd_pow_self _ r.pos.ne'
        exact (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_five).mp hdvd
      let e : ZMod 5 ≃+* K := ringEquivZModOfCardPrime hK_eq5
      obtain ⟨C5, hspec5⟩ := polarSpec_transport_ringEquiv e.symm hspec
      obtain ⟨inst, h5x⟩ := polarSpec_zmod5_nsmul_eq_zero hS2 hspec5
      let := inst
      obtain ⟨d, hd⟩ := card_eq_prime_pow_of_nsmul_eq_zero' Nat.prime_five h5x
      obtain ⟨αK, hα0, hfpf, haff⟩ := prime_field_action_of_nsmul_eq_zero hK_eq5 h5x
      exact ⟨inst, αK, d, fun x => by rw [hchar5]; exact h5x x, hα0, hfpf, haff, by rw [hd, hK_eq5]⟩
    · -- Case `|K| = 7`: `exists_superFrame_L5_passant` + `nsmul_ringChar_eq_zero_of_aff` ⇒ `7 • x = 0`!
      have : Fact (Nat.Prime 7) := ⟨by decide⟩
      have hchar7 : ringChar K = 7 := by
        obtain ⟨r, _, hK⟩ := FiniteField.card K (ringChar K)
        rw [hK_eq7] at hK
        have hdvd : ringChar K ∣ 7 := by rw [hK]; exact dvd_pow_self _ r.pos.ne'
        exact (Nat.prime_dvd_prime_iff_eq hprime Fact.out).mp hdvd
      obtain ⟨F, hL5⟩ := exists_superFrame_L5_passant h2 (by omega)
      obtain ⟨inst, α, β, γ, ⟨hα1, hβ1, _⟩, hneg1, _, hWq, hL4_aff⟩ :=
        polarSpec_superFrame_extract_all h2 hS2 hspec F
      let := inst
      have hαγ : ∀ a : Kˣ, ∀ x : S, α a x = γ a x := fun a x => by
        have hqaa : Q3 (F.comb 1 a.1 a.1) ≠ 0 := by
          have : F.comb 1 a.1 a.1 = vadd (vsmul 1 F.v1) (vsmul a.1 (vadd F.v2 F.v3)) := by
            simp only [SuperFrame.comb, vadd, vsmul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
          rw [this]; exact Q3_lincomb_ne_zero_of_passant' h2 hL5 1 a.1 (Or.inl one_ne_zero)
        have h := hWq a a hqaa x
        rw [inv_mul_cancel, hβ1, Equiv.refl_apply] at h; exact h
      have hpx : ∀ x : S, (ringChar K) • x = 0 :=
        nsmul_ringChar_eq_zero_of_aff hchar α hα1 hneg1
          (fun t ht1 x => by rw [hαγ _ x]; exact hL4_aff t ht1 x)
      have h7x : ∀ x : S, 7 • x = 0 := fun x => by rw [← hchar7]; exact hpx x
      obtain ⟨d, hd⟩ := card_eq_prime_pow_of_nsmul_eq_zero' Fact.out h7x
      obtain ⟨αK, hα0, hfpf, haff⟩ := prime_field_action_of_nsmul_eq_zero hK_eq7 h7x
      exact ⟨inst, αK, d, hpx, hα0, hfpf, haff, by rw [hd, hK_eq7]⟩
    · -- Case `|K| = 9`: `CharP K 3`, dispatch directly to `symPG2_char3_optimal_code_forces_field_action`!
      have hchar3 : ringChar K = 3 := by
        obtain ⟨r, _, hK⟩ := FiniteField.card K (ringChar K)
        rw [hK_eq9] at hK
        have hdvd : ringChar K ∣ 3 ^ 2 := by rw [show (3 ^ 2 : ℕ) = 9 by norm_num, hK]; exact dvd_pow_self _ r.pos.ne'
        exact (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).mp (hprime.dvd_of_dvd_pow hdvd)
      have : CharP K 3 := hchar3 ▸ ringChar.charP K
      obtain ⟨inst, α, d, hexp3, hα0, hfpf, haff, hd⟩ :=
        symPG2_char3_optimal_code_forces_field_action (by omega) C hrec hcard
      let := inst
      refine ⟨inst, α, d, fun x => ?_, hα0, hfpf, haff, hd⟩
      rw [hchar3, show 3 • x = x + x + x by simp [succ_nsmul]]
      exact hexp3 x
    · -- Case `11 ≤ |K|`: `exists_superFrame_L5_passant` + 4-condition pigeonhole (`8 < 10 ≤ |Kˣ|`)!
      obtain ⟨F, hL5⟩ := exists_superFrame_L5_passant h2 (by omega)
      obtain ⟨inst, α_eq, β, γ, ⟨hα1, hβ1, hγ1⟩, hneg1, h0_all, hWq, hL4_aff⟩ :=
        polarSpec_superFrame_extract_all h2 hS2 hspec F
      let := inst
      have hαγ : ∀ a : Kˣ, ∀ x : S, α_eq a x = γ a x := fun a x => by
        have hqaa : Q3 (F.comb 1 a.1 a.1) ≠ 0 := by
          have : F.comb 1 a.1 a.1 = vadd (vsmul 1 F.v1) (vsmul a.1 (vadd F.v2 F.v3)) := by
            simp only [SuperFrame.comb, vadd, vsmul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
          rw [this]; exact Q3_lincomb_ne_zero_of_passant' h2 hL5 1 a.1 (Or.inl one_ne_zero)
        have h := hWq a a hqaa x
        rw [inv_mul_cancel, hβ1, Equiv.refl_apply] at h; exact h
      have hmul : ∀ a t : Kˣ, ∀ x : S, α_eq (a * t) x = α_eq a (α_eq t x) := by
        intro a t x
        let B1 := Finset.univ.filter (fun s : Kˣ => Q3 (vadd (F.comb 1 0 1) (vsmul s.1 F.v2)) = 0)
        let B2 := Finset.univ.filter (fun s : Kˣ => Q3 (vadd (F.comb 1 (a * t).1 0) (vsmul s.1 (vsmul t.1 F.v3))) = 0)
        let B3 := Finset.univ.filter (fun s : Kˣ => Q3 (vadd (F.comb 1 a.1 0) (vsmul s.1 F.v3)) = 0)
        let B4 := Finset.univ.filter (fun s : Kˣ => Q3 (vadd (F.comb 1 0 t.1) (vsmul s.1 (vsmul t.1 F.v2))) = 0)
        have hB1 : B1.card ≤ 2 := card_units_iso_linear_le_two' _ F.v2 (Q3_ne_zero_of_int' F.hv2_int)
        have hB2 : B2.card ≤ 2 := card_units_iso_linear_le_two' _ (vsmul t.1 F.v3)
          (by rw [Q3_vsmul]; exact mul_ne_zero (mul_ne_zero t.ne_zero t.ne_zero) (Q3_ne_zero_of_int' F.hv3_int))
        have hB3 : B3.card ≤ 2 := card_units_iso_linear_le_two' _ F.v3 (Q3_ne_zero_of_int' F.hv3_int)
        have hB4 : B4.card ≤ 2 := card_units_iso_linear_le_two' _ (vsmul t.1 F.v2)
          (by rw [Q3_vsmul]; exact mul_ne_zero (mul_ne_zero t.ne_zero t.ne_zero) (Q3_ne_zero_of_int' F.hv2_int))
        have hex : (Finset.univ \ ((B1 ∪ B2) ∪ (B3 ∪ B4))).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hemp
          have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          have hu0 := Finset.card_union_le (B1 ∪ B2) (B3 ∪ B4)
          have hu1 := Finset.card_union_le B1 B2
          have hu2 := Finset.card_union_le B3 B4
          have hc : 10 ≤ (Finset.univ : Finset Kˣ).card := by rw [Finset.card_univ, Fintype.card_units]; omega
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
        have hstep1 : ∀ y : S, β s⁻¹ y = α_eq s y := fun y => by
          have h := hWq s 1 hq1 y; rw [mul_one, hγ1, Equiv.refl_apply] at h; exact h.symm
        have hstep2 : ∀ y : S, α_eq (s * t) y = α_eq s (α_eq t y) := fun y => by
          have h := hWq (s * t) t hq4 y
          have hsimp : (s * t)⁻¹ * t = s⁻¹ := by rw [mul_inv, mul_assoc, inv_mul_cancel, mul_one]
          rw [hsimp, hstep1, ← hαγ t y] at h; exact h
        have hstep3 : ∀ y : S, α_eq a y = β (a⁻¹ * s) (α_eq s y) := fun y => by
          have h := hWq a s hq3 y; rw [← hαγ s y] at h; exact h
        have hstep4 := hWq (a * t) (s * t) hq2 x
        have hsimp2 : (a * t)⁻¹ * (s * t) = a⁻¹ * s := by
          apply Units.ext; simp only [Units.val_mul, Units.val_inv_eq_inv_val]
          have ha0 : a.1 ≠ 0 := a.ne_zero; have ht0 : t.1 ≠ 0 := t.ne_zero
          field_simp [ha0, ht0]
        rw [hsimp2, ← hαγ (s * t) x, hstep2 x, ← hstep3 (α_eq t x)] at hstep4
        exact hstep4
      let α : Kˣ →* Equiv.Perm S :=
        { toFun := α_eq, map_one' := hα1, map_mul' := fun a t => by ext x; exact hmul a t x }
      have haff : ∀ (t : Kˣ) (ht1 : (1 : K) + t.1 ≠ 0) (x : S),
          α (Units.mk0 (1 + t.1) ht1) x = x + α t x := fun t ht1 x => by
        change α_eq _ x = x + α_eq t x; rw [hαγ _ x]; exact hL4_aff t ht1 x
      have hpx : ∀ x : S, (ringChar K) • x = 0 :=
        nsmul_ringChar_eq_zero_of_aff hchar α_eq hα1 hneg1 haff
      have hα0 : ∀ u : Kˣ, α u 0 = 0 := fun u => (h0_all u).1
      have hfpf : ∀ u : Kˣ, u ≠ 1 → ∀ x : S, x ≠ 0 → α u x ≠ x := by
        intro u hu1 x hx hfix
        have hneg_u : α (-u) x = -x := by
          have : -u = (-1 : Kˣ) * u := by ext; simp
          rw [this, map_mul, Equiv.Perm.mul_apply, hfix]; exact hneg1 x
        have h1nu : (1 : K) + (-u).1 ≠ 0 := by
          intro h0'; apply hu1; apply Units.ext
          change u.1 = 1; have : (1 : K) + (-u.1) = 0 := h0'; linear_combination -this
        have hstep := haff (-u) h1nu x
        rw [hneg_u, add_neg_cancel] at hstep
        have h0_eq : α (Units.mk0 (1 + (-u).1) h1nu) x = α (Units.mk0 (1 + (-u).1) h1nu) 0 := by
          rw [hstep, hα0]
        exact hx ((α (Units.mk0 (1 + (-u).1) h1nu)).injective h0_eq)
      obtain ⟨m, hm⟩ := card_eq_prime_pow_of_nsmul_eq_zero' hprime hpx
      obtain ⟨r, _, hK_eq⟩ := FiniteField.card K (ringChar K)
      let S0 := {x : S // x ≠ 0}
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
      have hdvd_raw : Fintype.card Kˣ ∣ Fintype.card S0 := card_group_dvd_of_free_action' act0 hfree0
      have hcard_S0 : Fintype.card S0 = Fintype.card S - 1 := by
        have : Fintype.card S0 = (Finset.univ.erase (0 : S)).card := by
          rw [Fintype.card_subtype]; congr 1; ext x; simp
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      rw [Fintype.card_units, hK_eq, hcard_S0, hm] at hdvd_raw
      obtain ⟨d, hd⟩ := dvd_of_pow_sub_one_dvd' hprime.two_le r.pos hdvd_raw
      refine ⟨inst, α, d, hpx, hα0, hfpf, haff, ?_⟩
      rw [hm, hd, pow_mul, ← hK_eq]

/-- **Headline Theorem 6 (`symPG2_all_odd_optimal_code_exists_iff_pow`):**
Exact if-and-only-if alphabet characterization for **EVERY** odd-characteristic finite field `K`
with `5 ≤ Fintype.card K` and **EVERY** finite nonempty alphabet `S`:
an optimal nonlinear recoverable code on `symPG2Graph K` of size `|S| ^ (|K|^2 - 3)` exists
**if and only if** `∃ d : ℕ, Fintype.card S = (Fintype.card K) ^ d`! -/
theorem symPG2_all_odd_optimal_code_exists_iff_pow
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hchar : ringChar K ≠ 2) (hK5 : 5 ≤ Fintype.card K)
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] :
    (∃ C : Finset (NonIsoPt K → S),
      IsRecoverableCode (symPG2Graph K) C ∧
      C.card = (Fintype.card S) ^ ((Fintype.card K) ^ 2 - 3)) ↔
    (∃ d : ℕ, Fintype.card S = (Fintype.card K) ^ d) := by
  constructor
  · rintro ⟨C, hrec, hcard⟩
    obtain ⟨_, _, d, _, _, _, _, hd⟩ :=
      symPG2_all_odd_optimal_code_forces_field_action hchar hK5 C hrec hcard
    exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩
    obtain ⟨C₁, hrec₁, hcard₁⟩ := symPG2Graph_linear_attainment K hchar d
    have hcard_eq : Fintype.card (Fin d → K) = Fintype.card S := by
      rw [Fintype.card_fun, Fintype.card_fin, hd]
    obtain ⟨C₂, hrec₂, hcard₂⟩ :=
      isRecoverableCode_transport_alphabet' hrec₁ (Fintype.equivOfCardEq hcard_eq)
    refine ⟨C₂, hrec₂, ?_⟩
    rw [hcard₂, hcard₁, hcard_eq]

/-- **Headline Theorem 4 (`symPG2_f7_49v_exists_iff_pow_seven`):**
On the explicit **49-vertex** simple undirected graph `symPG2Graph (ZMod 7)`, for EVERY finite
nonempty alphabet `S`, an optimal nonlinear locally recoverable code of size `(Fintype.card S) ^ 46`
exists **if and only if** `∃ d : ℕ, Fintype.card S = 7 ^ d`! -/
theorem symPG2_f7_49v_exists_iff_pow_seven
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] :
    (∃ C : Finset (NonIsoPt (ZMod 7) → S),
      IsRecoverableCode (symPG2Graph (ZMod 7)) C ∧
      C.card = (Fintype.card S) ^ 46) ↔
    (∃ d : ℕ, Fintype.card S = 7 ^ d) := by
  have hchar : ringChar (ZMod 7) ≠ 2 := ringChar_ne_two_of_two_ne_zero (by decide : (2 : ZMod 7) ≠ 0)
  have hcard7 : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  have hiff := symPG2_all_odd_optimal_code_exists_iff_pow (K := ZMod 7) hchar (by rw [hcard7]; omega) (S := S)
  rw [hcard7] at hiff
  simpa using hiff

end AllOddFieldExtraction

/-!
==============================================================================
SECTION 5: Unified All-Odd-Prime-Power Oscillation & Complete All-Prime-Power
Pure-Graph Finite-Field Forcing (`p^r ≥ 4`, EVERY Prime `p`!)
==============================================================================
-/

section UnifiedAllPrimePowers

/-- **Headline Theorem 7 (`universal_all_odd_prime_power_oscillation`):**
For **EVERY** odd prime `p` (`Fact p.Prime`, `p ≠ 2`) and **EVERY** `r : ℕ` with `5 ≤ p ^ r`,
on the explicit `p ^ (2 * r)`-vertex simple undirected graph `symPG2Graph (GaloisField p r)`,
for **EVERY** `k : ℕ`, an optimal nonlinear locally recoverable code over `Fin (p ^ k)` attaining
the universal ceiling `(p ^ k) ^ (p ^ (2 * r) - 3)` exists **if and only if `r ∣ k`**! -/
theorem universal_all_odd_prime_power_oscillation
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (r : ℕ) (hpr5 : 5 ≤ p ^ r) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      Fintype.card V = p ^ (2 * r) ∧
      (∀ (S : Type) [Fintype S] [DecidableEq S] (C : Finset (V → S)),
        IsRecoverableCode G C → C.card ≤ (Fintype.card S) ^ (p ^ (2 * r) - 3)) ∧
      (∀ k : ℕ,
        (∃ C : Finset (V → Fin (p ^ k)),
          IsRecoverableCode G C ∧ C.card = (p ^ k) ^ (p ^ (2 * r) - 3)) ↔ r ∣ k) := by
  classical
  have hp_prime : Nat.Prime p := Fact.out
  have hr_ne0 : r ≠ 0 := fun h0 => by rw [h0, pow_zero] at hpr5; omega
  let K := GaloisField p r
  have hnc : Nat.card K = p ^ r := GaloisField.card p r hr_ne0
  have hfin : Finite K := Nat.finite_of_card_ne_zero (by rw [hnc]; exact pow_ne_zero r hp_prime.ne_zero)
  let : Fintype K := Fintype.ofFinite K
  have hK_card : Fintype.card K = p ^ r := by rw [Fintype.card_eq_nat_card, hnc]
  have hchar : ringChar K ≠ 2 := by
    have hch : ringChar K = p := ringChar.eq K p
    omega
  have hK5 : 5 ≤ Fintype.card K := by rw [hK_card]; exact hpr5
  have hK2 : (Fintype.card K) ^ 2 = p ^ (2 * r) := by
    rw [hK_card, ← pow_mul, mul_comm]
  have hV_card : Fintype.card (NonIsoPt K) = p ^ (2 * r) := by
    rw [card_nonIsoPt K hchar, hK2]
  refine ⟨NonIsoPt K, inferInstance, inferInstance, symPG2Graph K, hV_card, ?_, fun k => ?_⟩
  · intro S _ _ C hrec
    have := symPG2Graph_card_le K hchar C hrec
    rwa [hK2] at this
  · have hpos : 0 < p ^ k := pow_pos hp_prime.pos k
    have : Nonempty (Fin (p ^ k)) := ⟨⟨0, hpos⟩⟩
    have hiff := symPG2_all_odd_optimal_code_exists_iff_pow (K := K) hchar hK5 (S := Fin (p ^ k))
    rw [Fintype.card_fin, hK2] at hiff
    rw [hiff]
    constructor
    · rintro ⟨d, hd⟩
      rw [hK_card, ← pow_mul] at hd
      exact ⟨d, Nat.pow_right_injective hp_prime.two_le hd⟩
    · rintro ⟨d, rfl⟩
      exact ⟨d, by rw [hK_card, ← pow_mul]⟩

/-- **Headline Theorem 8 (`universal_all_prime_power_pure_graph_forcing`):**
**Complete All-Prime-Power Pure-Graph Finite-Field Forcing (`p^r ≥ 4`):**
Combining `UniversalBinaryGraphFields` (`p = 2, r ≥ 2`, `ag3Graph`) and `UniversalAllOddGraphFields`
(`p ≥ 3, p^r ≥ 5`, `symPG2Graph`), for **EVERY prime `p`** (`Fact p.Prime`) and **EVERY `r : ℕ`**
with `4 ≤ p ^ r`, there exist a finite vertex set `V`, a simple undirected graph `G : SimpleGraph V`,
and a ceiling exponent `m : ℕ` (`0 < m`) such that:
1. **Universal Nonlinear Ceiling:** For every finite alphabet `S` and every locally recoverable code
   `C` on `G`, `C.card ≤ (Fintype.card S) ^ m`.
2. **Exact Alphabet-Cardinality Quantization:** For every finite nonempty alphabet `S`, an optimal
   nonlinear recoverable code of size `(Fintype.card S) ^ m` exists **if and only if**
   `∃ d : ℕ, Fintype.card S = (p ^ r) ^ d`.
3. **Arbitrary-Period Prime-Power Oscillation:** For every `k : ℕ`, an optimal nonlinear recoverable
   code over `Fin (p ^ k)` of size `(p ^ k) ^ m` exists **if and only if `r ∣ k`**! -/
theorem universal_all_prime_power_pure_graph_forcing
    (p : ℕ) [Fact p.Prime] (r : ℕ) (hpr4 : 4 ≤ p ^ r) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (m : ℕ),
      0 < m ∧
      (∀ (S : Type) [Fintype S] [DecidableEq S] (C : Finset (V → S)),
        IsRecoverableCode G C → C.card ≤ (Fintype.card S) ^ m) ∧
      (∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S],
        (∃ C : Finset (V → S), IsRecoverableCode G C ∧ C.card = (Fintype.card S) ^ m) ↔
          ∃ d : ℕ, Fintype.card S = (p ^ r) ^ d) ∧
      (∀ k : ℕ,
        (∃ C : Finset (V → Fin (p ^ k)), IsRecoverableCode G C ∧ C.card = (p ^ k) ^ m) ↔ r ∣ k) := by
  classical
  have hp_prime : Nat.Prime p := Fact.out
  have hr_ne0 : r ≠ 0 := fun h0 => by rw [h0, pow_zero] at hpr4; omega
  by_cases hp2 : p = 2
  · subst hp2
    let K := GaloisField 2 r
    have hnc : Nat.card K = 2 ^ r := GaloisField.card 2 r hr_ne0
    have hfin : Finite K := Nat.finite_of_card_ne_zero (by rw [hnc]; positivity)
    let : Fintype K := Fintype.ofFinite K
    have hK_card : Fintype.card K = 2 ^ r := by rw [Fintype.card_eq_nat_card, hnc]
    have hK4 : 4 ≤ Fintype.card K := by rw [hK_card]; exact hpr4
    have hm_pos : 0 < (2 ^ r) ^ 3 - 4 := by
      have : 4 ^ 3 ≤ (2 ^ r) ^ 3 := Nat.pow_le_pow_left hpr4 3
      omega
    refine ⟨AG3Pt K, inferInstance, inferInstance, ag3Graph K, (2 ^ r) ^ 3 - 4, hm_pos, ?_, ?_, ?_⟩
    · intro S _ _ C hrec
      have := (ag3Graph_card_le_and_attainment.{0, 0} K).1 S C hrec
      rwa [hK_card] at this
    · intro S _ _ _
      have hiff := ag3Graph_optimal_code_exists_iff_pow K hK4 S
      rwa [hK_card] at hiff
    · intro k
      have : Nonempty (Fin (2 ^ k)) := ⟨⟨0, pow_pos (by omega) k⟩⟩
      have hiff := ag3Graph_optimal_code_exists_iff_pow K hK4 (Fin (2 ^ k))
      rw [hK_card, Fintype.card_fin] at hiff
      rw [hiff]
      constructor
      · rintro ⟨d, hd⟩
        rw [← pow_mul] at hd
        exact ⟨d, Nat.pow_right_injective (by omega : 2 ≤ 2) hd⟩
      · rintro ⟨d, rfl⟩
        exact ⟨d, by rw [← pow_mul]⟩
  · -- Odd prime `p ≥ 3`: since `p ^ r` is odd and `4 ≤ p ^ r`, we have `5 ≤ p ^ r`!
    have hpr5 : 5 ≤ p ^ r := by
      have hodd_p : Odd p := hp_prime.odd_of_ne_two hp2
      have hodd_pr : Odd (p ^ r) := hodd_p.pow
      rcases hodd_pr with ⟨k, hk⟩
      omega
    let K := GaloisField p r
    have hnc : Nat.card K = p ^ r := GaloisField.card p r hr_ne0
    have hfin : Finite K := Nat.finite_of_card_ne_zero (by rw [hnc]; exact pow_ne_zero r hp_prime.ne_zero)
    let : Fintype K := Fintype.ofFinite K
    have hK_card : Fintype.card K = p ^ r := by rw [Fintype.card_eq_nat_card, hnc]
    have hchar : ringChar K ≠ 2 := by
      have hch : ringChar K = p := ringChar.eq K p
      omega
    have hK5 : 5 ≤ Fintype.card K := by rw [hK_card]; exact hpr5
    have hm_pos : 0 < (p ^ r) ^ 2 - 3 := by
      have : 5 ^ 2 ≤ (p ^ r) ^ 2 := Nat.pow_le_pow_left hpr5 2
      omega
    refine ⟨NonIsoPt K, inferInstance, inferInstance, symPG2Graph K, (p ^ r) ^ 2 - 3, hm_pos, ?_, ?_, ?_⟩
    · intro S _ _ C hrec
      have := symPG2Graph_card_le K hchar C hrec
      rwa [hK_card] at this
    · intro S _ _ _
      have hiff := symPG2_all_odd_optimal_code_exists_iff_pow (K := K) hchar hK5 (S := S)
      rwa [hK_card] at hiff
    · intro k
      have : Nonempty (Fin (p ^ k)) := ⟨⟨0, pow_pos hp_prime.pos k⟩⟩
      have hiff := symPG2_all_odd_optimal_code_exists_iff_pow (K := K) hchar hK5 (S := Fin (p ^ k))
      rw [hK_card, Fintype.card_fin] at hiff
      rw [hiff]
      constructor
      · rintro ⟨d, hd⟩
        rw [← pow_mul] at hd
        exact ⟨d, Nat.pow_right_injective hp_prime.two_le hd⟩
      · rintro ⟨d, rfl⟩
        exact ⟨d, by rw [← pow_mul]⟩

end UnifiedAllPrimePowers

end UniversalAllOddGraphFields
end AgreementCalculus
