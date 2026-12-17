module
public import MathDiscovery.GroupMaps.Decision.Growth
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
/-!
A noncommuting pair of least union size gives separated left images on
the entire middle layer of its union. This bounds the union by the binary logarithm
of the order of the target and permits a diagonal witness.
-/
namespace GroupMaps.Decision.SAT

open Finset

theorem minUnion {W G : Type} [DecidableEq W] [Group G] [Fintype G]
    {d : ℕ} {ok : Finset W → Prop}
    (hered : ∀ {s t}, s ⊆ t → ok t → ok s)
    (hd : budget G < d) (a b : Finset W → G)
    (bad : ∀ s t, s.card ≤ d → t.card ≤ d → ¬ok (s ∪ t) → Commute (a s) (b t))
    (same : ∀ s t u v, s.card ≤ d → t.card ≤ d → u.card ≤ d → v.card ≤ d →
      s ∪ t = u ∪ v → (Commute (a s) (b t) ↔ Commute (a u) (b v)))
    (existsPair : ∃ s t, s.card ≤ d ∧ t.card ≤ d ∧ ¬Commute (a s) (b t)) :
    ∃ s, s.card ≤ budget G ∧ ok s ∧ ¬Commute (a s) (b s) := by
  classical
  have ex : ∃ n : ℕ, ∃ s t : Finset W, s.card ≤ d ∧ t.card ≤ d ∧
      ¬Commute (a s) (b t) ∧ (s ∪ t).card = n := by
    obtain ⟨s, t, hs, ht, h⟩ := existsPair
    exact ⟨_, s, t, hs, ht, h, rfl⟩
  obtain ⟨s, t, hs, ht, hn, hmin⟩ := Nat.find_spec ex
  let U := s ∪ t
  have hU : U.card ≤ d + d := (card_union_le s t).trans (Nat.add_le_add hs ht)
  let M := U.powersetCard (U.card / 2)
  have sep : ∀ x ∈ M, ∀ y ∈ M, ¬ Commute (a y) (b (U \ x)) ↔ x = y := by
    intro x hx y hy
    obtain ⟨hxU, hxcard⟩ := mem_powersetCard.mp (show x ∈ M from hx)
    obtain ⟨hyU, hycard⟩ := mem_powersetCard.mp (show y ∈ M from hy)
    have hdx : x.card ≤ d := by omega
    have hdy : y.card ≤ d := by omega
    have hdc : (U \ x).card ≤ d := by rw [card_sdiff_of_subset hxU]; omega
    constructor
    swap
    ·
      rintro rfl
      exact fun h => hn ((same s t x (U \ x) hs ht hdx hdc
        (union_sdiff_of_subset hxU).symm).mpr h)
    intro hf
    have hsize : U.card ≤ (y ∪ U \ x).card :=
      hmin.le.trans (Nat.find_min' ex ⟨y, U \ x, hdy, hdc, hf, rfl⟩)
    have hfull : y ∪ U \ x = U :=
      eq_of_subset_of_card_le (union_subset hyU sdiff_subset) hsize
    apply eq_of_subset_of_card_le _ (hycard.trans hxcard.symm).le
    intro w hw
    have hw' : w ∈ y ∪ U \ x := hfull.symm ▸ hxU hw
    exact (mem_union.mp hw').resolve_right fun hc => (mem_sdiff.mp hc).2 hw
  have hbound : U.card ≤ budget G := by
    calc
      _ = U.card.choose 1 := (Nat.choose_one_right _).symm
      _ ≤ U.card.choose (U.card / 2) := Nat.choose_le_middle 1 _
      _ = M.card := (card_powersetCard _ _).symm
      _ ≤ _ := separated_bound M a (fun x => b (U \ x)) sep
  have hsmall := hbound.trans hd.le
  have hdiag : ¬Commute (a U) (b U) :=
    fun h => hn ((same s t U U hs ht hsmall hsmall (union_idempotent U).symm).mpr h)
  exact ⟨U, hbound, hered subset_union_left (by_contra fun h =>
    hdiag (bad U U hsmall hsmall h)), hdiag⟩


end GroupMaps.Decision.SAT
