module
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.GCongr

@[expose] public section
namespace GroupMaps.Decision.SAT
open scoped commutatorElement
variable {I A G : Type} [Group A] [Group G]
def depth (G : Type) [Fintype G] : ℕ := 2 * Fintype.card G + 3
def Agrees (t : I → Bool) (s : Finset (I × Bool)) := ∀ w ∈ s, t w.1 = w.2
def ok (s : Finset (I × Bool)) := ∃ t, Agrees t s
def Satisfiable (C : Set (Finset (I × Bool))) := ∃ t, ∀ c ∈ C, ¬Agrees t c

variable [DecidableEq I]
abbrev Row (I : Type) := Finset (I × Bool)
structure Laws (d : ℕ) (C : Set (Row I)) (f : Row I → A → G) : Prop where
  mul : ∀ s, s.card ≤ d → ∀ a b, f s (a * b) = f s a * f s b
  bad : ∀ s t, s.card ≤ d → t.card ≤ d → ¬ok (s ∪ t) → ∀ a b, ⁅f s a, f t b⁆ = 1
  same : ∀ s t u v, s.card ≤ d → t.card ≤ d → u.card ≤ d → v.card ≤ d →
    s ∪ t = u ∪ v → ∀ a b, ⁅f s a, f t b⁆ = ⁅f u a, f v b⁆
  kill : ∀ s, s.card ≤ d → (∃ c ∈ C, c ⊆ s) → ∀ a b, ⁅f s a, f s b⁆ = 1
  split : ∀ s, s.card < d → ∀ i : I, (∀ j : Bool, (i,j) ∉ s) → ∀ a b,
    ⁅f s a, f s b⁆ = ⁅f (insert (i,false) s) a, f (insert (i,false) s) b⁆ *
      ⁅f (insert (i,true) s) a, f (insert (i,true) s) b⁆
end GroupMaps.Decision.SAT
