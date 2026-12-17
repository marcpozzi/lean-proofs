import MathDiscovery.GroupMaps.Counting
import Mathlib.Data.Nat.Size

/-! Magnitude bounds for all partial oracle sums and all intermediate powers
in the signed decoder. Size counts binary digits, excluding a possible sign. -/
namespace GroupMaps
variable {I T G : Type} [Group G] [Group T] [Finite I] [Finite T] [Finite G]

theorem Input.answer (P : Input) (G : Type) [Group G] [Finite G] (flag : Bool) :
    P.value G flag ≤ Nat.card G ^ P.size := by
  let _ := P.fin
  let f : Maps (PresentedGroup (Sparse.rels P.words)) G flag → (P.X → G) :=
    fun h => (Sparse.asSolution P.words G h.val).val
  have hi : Function.Injective f :=
    Subtype.val_injective.comp ((Sparse.asSolution P.words G).injective.comp Subtype.val_injective)
  have h := Nat.card_le_card_of_injective f hi
  rw [Nat.card_fun] at h
  refine h.trans (Nat.pow_le_pow_right Nat.card_pos ?_)
  simp [size,Sparse.size,Nat.card_eq_fintype_card]
  omega

theorem digits {r a b n : ℕ} (h : r ≤ a*b^n) :
    r.size ≤ a.size + b.size * n + 1 := by
  have h1 : a * b^n ≤ 2^(a.size + b.size*n) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul (Nat.lt_size_self _).le (Nat.pow_le_pow_left (Nat.lt_size_self _).le _)
  exact (Nat.size_le_size (h.trans h1)).trans Nat.size_pow.le

theorem wires_le (φ : Clauses I) : wireCount φ ≤ budget φ := by
  have h : (Formula.cnf φ).output.complexity ≤ budget φ :=
    ((Formula.cnf φ).output_cost).trans
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Formula.work_cnf φ)) _) _)
  unfold Network.complexity at h
  exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans h)

namespace Plan
variable (D : Plan T) (φ : Clauses I)

omit [Finite T] in
theorem scale_bits {n : ℕ} (hn : n ≤ wireCount φ) :
    (D.scale n).size ≤ (Nat.card (MulAut T)).size + D.c.size * budget φ + 1 :=
  digits (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right D.positive (hn.trans (wires_le φ))))

theorem partial_bits (G : Type) [Group G] [Finite G] (flag : Bool)
    (J : Finset (Finset T)) (hj : J ⊆ D.R.powerset) :
    (∑ S ∈ J, (-1 : ℤ) ^ S.card * (D.query φ S).value G flag).natAbs.size ≤
      (2 ^ Nat.card (MinNormal T) : ℕ).size +
        (Nat.card G).size * (25 * Network.bound (Nat.card T) D.m (budget φ)) + 1 := by
  let K := 25 * Network.bound (Nat.card T) D.m (budget φ)
  apply digits
  refine (Int.natAbs_sum_le _ _).trans ?_
  have hc := (Finset.card_le_card hj).trans D.queries
  refine le_trans ?_ (Nat.mul_le_mul_right (Nat.card G ^ K) hc)
  rw [← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ (fun S _ => ?_)
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow,
    one_mul, Int.natAbs_natCast]
  exact ((D.query φ S).answer G flag).trans (Nat.pow_le_pow_right Nat.card_pos (D.query_bound φ S).2)

end Plan
end GroupMaps
