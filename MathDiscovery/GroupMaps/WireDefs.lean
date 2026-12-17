import MathDiscovery.CommutatorNand
import Mathlib.SetTheory.Cardinal.Finite

/-! Named-constant equations for one two-coordinate Boolean wire. -/
namespace GroupMaps
open CommutatorNand

variable {T : Type*} [Group T]

/-- The first centralizer condition and the two commutations are in
    `CommutatorNand.Wire`. Both coordinates must also pass the power test. -/
def ValidWire (a b : T) (m : ℕ) (w : T × T) : Prop :=
  Wire a b w.1 w.2 ∧ (∀ x, Commute b x → Commute w.2 x) ∧
    w.1 ^ m = 1 ∧ w.2 ^ m = 1

noncomputable def wireBit (w : T × T) : Bool := by
  classical
  exact decide (¬ Central w.1)

@[simp] theorem wireBit_eq_true (w : T × T) :
    wireBit w = true ↔ ¬ Central w.1 := by
  classical
  simp [wireBit]

@[simp] theorem wireBit_eq_false (w : T × T) :
    wireBit w = false ↔ Central w.1 := by
  classical
  simp [wireBit]

/-- Each of the two Boolean states admits exactly c representatives. -/
def Balanced (a b : T) (m c : ℕ) : Prop :=
  ∀ i : Bool, Nat.card {w : T × T // ValidWire a b m w ∧ wireBit w = i} = c

end GroupMaps
