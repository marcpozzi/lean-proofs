import Mathlib.GroupTheory.Commutator.Basic

/-! Two-coordinate Boolean wires in arbitrary groups. -/
open scoped commutatorElement
namespace CommutatorNand
variable {G : Type*} [Group G] {a b u v t s w r : G}

def Central (u : G) : Prop := ∀ x, Commute u x

def Maximal (a : G) : Prop :=
  ∀ t : G, (∀ x, Commute a x → Commute t x) → ¬ Central t →
    ∀ x, Commute t x → Commute a x

def Wire (a b u v : G) : Prop :=
  (∀ x, Commute a x → Commute u x) ∧ Commute u v ∧ Commute (u⁻¹ * a) (b * v⁻¹)

theorem rectangles (ha : Maximal a) (hab : ¬ Commute a b)
    (hu : ∀ x, Commute a x → Commute u x) :
    Wire a b u v ↔
      (Central u ∧ Commute a (b * v⁻¹)) ∨ (Central (u⁻¹ * a) ∧ Commute a v) := by
  constructor
  · rintro ⟨_, huv, hk⟩
    by_cases h : Central u
    · exact Or.inl ⟨h, by simpa using (h _).mul_left hk⟩
    · have hav := ha u hu h v huv
      refine Or.inr ⟨?_, hav⟩
      by_contra hn
      have hy := ha _ (fun x hx => (hu x hx).inv_left.mul_left hx) hn _ hk
      exact hab (by simpa using hy.mul_right hav)
  · rintro (⟨h,k⟩ | ⟨h,k⟩)
    · exact ⟨hu, h v, (h _).inv_left.mul_left k⟩
    · exact ⟨hu, hu _ k, h _⟩

private theorem active (ha : Maximal a) (hab : ¬ Commute a b)
    (hw : Wire a b u v) (h : ¬ Central u) :
    Central (u⁻¹ * a) ∧ Commute a v :=
  ((rectangles ha hab hw.1).mp hw).resolve_left (fun k => h k.1)

private theorem inactive (hw : Wire a b u v) (h : Central u) :
    Commute a (b * v⁻¹) := by simpa using (h _).mul_left hw.2.2

private theorem erase_left (x : G) {y z : G} (h : Commute y z) :
    ⁅x * y, z⁆ = ⁅x,z⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, h.commutator_eq]
  simp

private theorem erase_right {x z : G} (y : G) (h : Commute x z) :
    ⁅x, y * z⁆ = ⁅x,y⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj, h.commutator_eq]
  simp

theorem nand (ha : Maximal a) (hab : ¬ Commute a b)
    (hi : Wire a b u v) (hj : Wire a b t s) (hk : Wire a b w r) :
    ⁅u, b * s⁻¹⁆ = ⁅w⁻¹ * a, b⁆ ↔ (¬ Central w ↔ ¬ (¬ Central u ∧ ¬ Central t)) := by
  classical
  have hn : ⁅a,b⁆ ≠ 1 := mt commutatorElement_eq_one_iff_commute.mp hab
  have lhs : ⁅u, b * s⁻¹⁆ = if ¬ Central u ∧ ¬ Central t then ⁅a,b⁆ else 1 := by
    split
    · next h =>
      have hc := (active ha hab hi h.1).1
      have hs := (active ha hab hj h.2).2
      have eq := erase_left u (hc (b * s⁻¹))
      have eq' := erase_right (b * s⁻¹) hs
      simp only [mul_inv_cancel_left, inv_mul_cancel_right] at eq eq'
      exact eq.symm.trans eq'.symm
    · next h =>
      by_cases h' : Central u
      · exact (h' _).commutator_eq
      · have ht : Central t := by by_contra he; exact h ⟨h',he⟩
        exact (hi.1 _ (inactive hj ht)).commutator_eq
  have rhs : ⁅w⁻¹ * a,b⁆ = if Central w then ⁅a,b⁆ else 1 := by
    split
    · next h => rw [(h a).inv_left.eq, erase_left a (h b).inv_left]
    · next h => exact ((active ha hab hk h).1 _).commutator_eq
  rw [lhs, rhs]
  by_cases hx : ¬ Central u ∧ ¬ Central t <;> by_cases hy : Central w <;>
    simp [hx, hy, hn, Ne.symm hn]

end CommutatorNand

