import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pairwise tests from rational recovery
A transversal satisfying local linear recovery cannot have a second
compatible vector at a position with a prescribed squared length.
-/
namespace FrozenReports
open Finset
variable {D V : Type*} [Fintype D]

def pairing (x y : D → ℚ) : ℚ := ∑ d, x d * y d

theorem unique (N : Finset V) (c : V → ℚ) (v : V → D → ℚ) (x y : D → ℚ)
    (recover : ∀ d, x d = ∑ j ∈ N, c j * v j d)
    (length : pairing y y = pairing x x)
    (edge : ∀ j ∈ N, pairing y (v j) = pairing x (v j)) :
    y = x := by
  have calcPair (z : D → ℚ) : pairing z x = ∑ j ∈ N, c j * pairing z (v j) := by
    unfold pairing
    conv_lhs =>
      arg 2
      ext i
      rw [recover i]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun d _ => by ring
  have h : pairing y x = pairing x x := by
    rw [calcPair y, calcPair x]
    exact sum_congr rfl fun j hj => by rw [edge j hj]
  have hz : ∑ d, (y d - x d)^2 = 0 := by
    calc
      _ = pairing y y - 2 * pairing y x + pairing x x := by
        unfold pairing
        rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun d _ => by ring
      _ = 0 := by rw [length, h]; ring
  funext i
  have zz := (sum_eq_zero_iff_of_nonneg (fun d _ => sq_nonneg (y d - x d))).mp hz i (mem_univ i)
  nlinarith

/-- For every distinct allowed alternative there is an incident conflict.
The vector family x is the selected independent transversal. -/
theorem maximal (N : V → Finset V) (c : V → V → ℚ) (x : V → D → ℚ)
    (recover : ∀ i d, x i d = ∑ j ∈ N i, c i j * x j d)
    (i : V) (y : D → ℚ) (length : pairing y y = pairing (x i) (x i))
    (other : y ≠ x i) :
    ∃ j ∈ N i, pairing y (x j) ≠ pairing (x i) (x j) := by
  by_contra! h
  exact other (unique (N i) (c i) x (x i) y (recover i) length h)

private theorem diagonal (N : V → Finset V) (c : V → V → ℚ) (x : V → D → ℚ)
    (recover : ∀ i d, x i d = ∑ j ∈ N i, c i j * x j d)
    (i : V) : pairing (x i) (x i) = ∑ j ∈ N i, c i j * pairing (x i) (x j) := by
  unfold pairing
  conv_lhs =>
    arg 2
    ext d
    rhs
    rw [recover i]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j hj => sum_congr rfl fun d _ => by ring

/-- Two recovered tuples with the same incident products cannot supply distinct
symbols at i compatible with the same selected tuple. No norm input is required. -/
theorem profileMaximal (N : V → Finset V) (c : V → V → ℚ) (x y : V → D → ℚ)
    (rx : ∀ i d, x i d = ∑ j ∈ N i, c i j * x j d)
    (ry : ∀ i d, y i d = ∑ j ∈ N i, c i j * y j d)
    (i : V) (profile : ∀ j ∈ N i, pairing (y i) (y j) = pairing (x i) (x j))
    (other : y i ≠ x i) :
    ∃ j ∈ N i, pairing (y i) (x j) ≠ pairing (x i) (x j) := by
  apply maximal N c x rx i (y i) _ other
  rw [diagonal N c y ry, diagonal N c x rx]
  exact sum_congr rfl fun j hj => by rw [profile j hj]

end FrozenReports
