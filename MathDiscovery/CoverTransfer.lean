import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moving the free weight of two incompatible assertions

In the weighted sum of reports, leave a fixed weight at every vertex.
Only transfer the residual weight. The multipliers may depend on the report.
-/
namespace CoverTransfer
open Finset

variable {V X : Type*} [DecidableEq V]

/-- Free mass at two positions after resetting the two amounts. -/
noncomputable def reset (p : V → ℝ) (i j : V) (a b : ℝ) (k : V) : ℝ :=
  if k = i then a else if k = j then b else p k

/-- The weight polynomial with arbitrary fixed amounts and report coefficients. -/
noncomputable def value (A : Finset X) (S : X → Finset V) (c : X → ℝ)
    (f p : V → ℝ) : ℝ :=
  ∑ x ∈ A, c x * ∏ k ∈ S x, (f k + p k)

private theorem mono_identity (s : Finset V) (f p : V → ℝ) (i j : V) (hne : i ≠ j)
    (hex : i ∈ s → j ∉ s) :
    (p i + p j) * (∏ k ∈ s, (f k + p k)) =
    p i * (∏ k ∈ s, (f k + reset p i j (p i + p j) 0 k)) +
    p j * (∏ k ∈ s, (f k + reset p i j 0 (p i + p j) k)) := by
  have heq (T : Finset V) (hi : i ∉ T) (hj : j ∉ T) (a b : ℝ) :
      (∏ k ∈ T, (f k + reset p i j a b k)) = ∏ k ∈ T, (f k + p k) := by
    refine prod_congr rfl fun k hk => ?_
    have ki : k ≠ i := by rintro rfl; contradiction
    have kj : k ≠ j := by rintro rfl; contradiction
    simp [reset, ki, kj]
  by_cases hi : i ∈ s
  · have hj : j ∉ s.erase i := fun h => hex hi (mem_erase.mp h).2
    rw [← prod_erase_mul s _ hi, ← prod_erase_mul s (fun k => f k + reset p i j (p i + p j) 0 k) hi,
      ← prod_erase_mul s (fun k => f k + reset p i j 0 (p i + p j) k) hi,
      heq _ (notMem_erase _ _) hj, heq _ (notMem_erase _ _) hj]
    simp only [reset, ↓reduceIte]
    ring
  by_cases hj : j ∈ s
  · have hk : i ∉ s.erase j := fun h => hi (mem_erase.mp h).2
    rw [← prod_erase_mul s _ hj, ← prod_erase_mul s (fun k => f k + reset p i j (p i + p j) 0 k) hj,
      ← prod_erase_mul s (fun k => f k + reset p i j 0 (p i + p j) k) hj,
      heq _ hk (notMem_erase _ _), heq _ hk (notMem_erase _ _)]
    simp only [reset, hne.symm, ↓reduceIte]
    ring
  rw [heq _ hi hj, heq _ hi hj]
  ring

/-- At least one of the two transfers of the entire free mass is nondecreasing. -/
theorem move (A : Finset X) (S : X → Finset V) (c : X → ℝ)
    (f p : V → ℝ) (i j : V) (hne : i ≠ j) (hi : 0 < p i) (hj : 0 < p j)
    (hex : ∀ x ∈ A, i ∈ S x → j ∉ S x) :
    value A S c f p ≤ value A S c f (reset p i j (p i + p j) 0) ∨
    value A S c f p ≤ value A S c f (reset p i j 0 (p i + p j)) := by
  have hid : (p i + p j) * value A S c f p =
      p i * value A S c f (reset p i j (p i + p j) 0) +
      p j * value A S c f (reset p i j 0 (p i + p j)) := by
    simp only [value, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    linarith only [congrArg (fun z => c x * z) (mono_identity (S x) f p i j hne (hex x hx))]
  by_contra! bad
  linarith only [hid, mul_lt_mul_of_pos_left bad.1 hi, mul_lt_mul_of_pos_left bad.2 hj]

end CoverTransfer
