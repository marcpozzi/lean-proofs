import Mathlib.Data.Fintype.Pi

/-! A finite alphabet local simulation, numbered by distance from the head.
A list of choices stores the most recent transition first. -/
namespace GroupMaps.Machine
structure Local (A : Type) where
  start : List Bool → ℕ → A
  advance : Bool → Bool → A → A → A → A → A
  accept : A → Bool

namespace Local
variable {A : Type} (L : Local A) (x : List Bool)

def row : List Bool → ℕ → A
  | [], j => L.start x j
  | b :: bs, j => L.advance (decide (j = 0)) b
      (row bs 0) (row bs (j-1)) (row bs j) (row bs (j+1))

def test (bs : List Bool) := L.accept (L.row x bs 0)

end Local
end GroupMaps.Machine
