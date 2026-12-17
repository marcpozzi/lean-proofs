import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Order.Monotone.Basic

/-! A syntax of resource envelopes with an ordinary single-monomial bound.
No closure under arbitrary composition or hidden bounds is assumed. -/
namespace GroupMaps.Machine

inductive Poly : (ℕ → ℕ) → Prop
  | c (k : ℕ) : Poly fun _ => k
  | n : Poly fun x => x
  | add {f g} : Poly f → Poly g → Poly fun x => f x + g x
  | mul {f g} : Poly f → Poly g → Poly fun x => f x * g x

namespace Poly
theorem pow {f} (h : Poly f) (k : ℕ) : Poly fun x => (f x)^k := by
  induction k with
  | zero => simp only [pow_zero]; exact c 1
  | succ k ih => simp only [pow_succ]; exact mul ih h

theorem mono {f} (h : Poly f) : Monotone f := by
  induction h with
  | c => exact fun _ _ _ => le_rfl
  | n => exact fun _ _ h => h
  | add _ _ i j => exact fun _ _ h => Nat.add_le_add (i h) (j h)
  | mul _ _ i j => exact fun _ _ h => Nat.mul_le_mul (i h) (j h)

theorem bound {f} (h : Poly f) : ∃ c d : ℕ, ∀ x, f x ≤ c * (x+1)^d := by
  induction h with
  | c k => exact ⟨k,0,by simp⟩
  | n => exact ⟨1,1,by simp⟩
  | add _ _ i j =>
    obtain ⟨a,b,h⟩ := i
    obtain ⟨c,d,g⟩ := j
    refine ⟨a+c,b+d,fun x => ?_⟩
    rw [Nat.add_mul]
    exact Nat.add_le_add ((h x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by omega) (by omega)))) ((g x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by omega) (by omega))))
  | mul _ _ i j =>
    obtain ⟨a,b,h⟩ := i
    obtain ⟨c,d,g⟩ := j
    refine ⟨a*c,b+d,fun x => ?_⟩
    rw [pow_add,Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul (h x) (g x)

end Poly
end GroupMaps.Machine
