module
public import MathDiscovery.GroupMaps.Decision.SATDefs

@[expose] public section
/-!
A satisfying assignment activates exactly the rows with which it agrees.
Their commutators depend only on the union of the two rows.
-/
namespace GroupMaps.Decision.SAT
open scoped commutatorElement

variable {I A G : Type} [DecidableEq I] [Group A] [Group G] {C : Set (Row I)}

theorem yes (d : ℕ) (c : A →* G) (h : Satisfiable C) :
    ∃ f : Row I → A → G, Laws d C f ∧ ∀ a, f ∅ a = c a := by
  classical
  obtain ⟨v, hv⟩ := h
  let f (s : Row I) (a : A) := if Agrees v s then c a else 1
  have un (s t : Row I) : Agrees v (s ∪ t) ↔ Agrees v s ∧ Agrees v t := by
    constructor
    · intro H
      exact ⟨fun w hw => H w (Finset.mem_union_left _ hw),
        fun w hw => H w (Finset.mem_union_right _ hw)⟩
    · rintro ⟨hs,ht⟩ w hw
      exact (Finset.mem_union.mp hw).elim (hs w) (ht w)
  have ins (s : Row I) (i : I) (j : Bool) :
      Agrees v (insert (i,j) s) ↔ v i = j ∧ Agrees v s := by
    simp [Agrees]
  have joint (s t : Row I) (a b : A) :
      ⁅f s a, f t b⁆ = if Agrees v (s ∪ t) then ⁅c a, c b⁆ else 1 := by
    by_cases hs : Agrees v s <;> by_cases ht : Agrees v t <;> simp [un, f, hs, ht]
  refine ⟨f, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro s _ a b
    by_cases hs : Agrees v s <;> simp [f, hs]
  · intro s t _ _ hb a b
    rw [joint, ite_eq_right (fun H => hb ⟨v,H⟩)]
  · intro s t u w _ _ _ _ he a b
    rw [joint, joint, he]
  · rintro s _ ⟨r,hr,sub⟩ a b
    have hs : ¬Agrees v s := fun H => hv r hr (fun w hw => H w (sub hw))
    simp [f,hs]
  · intro s _ i _ a b
    cases hi : v i <;> simp [f, ins, hi]
  · intro a
    simp [f, Agrees]

/-- A multiplicative map with commuting image annihilates the commutator
subgroup, which for a perfect group is the entire domain. -/
theorem trivial_of_commuting [Group.IsPerfect A] (u : A → G)
    (hm : ∀ a b, u (a*b) = u a * u b) (hc : ∀ a b, Commute (u a) (u b)) :
    ∀ a, u a = 1 := by
  let f : A →* G := {
    toFun := u
    map_mul' := hm
    map_one' := mul_left_cancel (a := u 1) (by rw [← hm, one_mul, mul_one])
  }
  have sub : commutator A ≤ f.ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    intro x hx
    obtain ⟨a,b,rfl⟩ := mem_commutatorSet_iff.mp hx
    change f ⁅a,b⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact hc a b
  intro a
  exact sub (Group.IsPerfect.mem_commutator (g := a))

end GroupMaps.Decision.SAT
