import MathDiscovery.GroupMaps.SparsePrograms
import MathDiscovery.GroupMaps.Filter

/-! Literal signed relators as actual presentations. The range computation links
    the solution bijection to the surjectivity test in the counting reduction. -/

namespace GroupMaps.Sparse

variable {X Y G : Type} [Group G]

theorem image_range (P : Pres X) (f : PresentedGroup (rels P) →* G) :
    image (asSolution P G f).val = f.range := by
  change Subgroup.closure (Set.range (f ∘ PresentedGroup.of)) = f.range
  rw [Set.range_comp,← MonoidHom.map_closure,PresentedGroup.closure_range_of,Subgroup.map_top]

def asRestricted (P : Pres X) (G : Type) [Group G] (b : Bool) :
    Maps (PresentedGroup (rels P)) G b ≃
      {s : Solutions G P // b = true → image s.val = ⊤} :=
  (asSolution P G).subtypeEquiv (fun f => by
    simp only [Accept,image_range,MonoidHom.range_eq_top])

theorem Same.maps {P : Pres X} {Q : Pres Y} (h : Same P Q) (b : Bool) :
    Nat.card (Maps (PresentedGroup (rels P)) G b) =
      Nat.card (Maps (PresentedGroup (rels Q)) G b) := by
  rw [Nat.card_congr (asRestricted P G b), Nat.card_congr (asRestricted Q G b)]
  exact h.count (fun K : Subgroup G => b = true → K = ⊤)

theorem sparse_hom [DecidableEq X] [Fintype X] (P : Pres X)
    (h : Quadratic P ∨ ∀ w ∈ P, w.length ≤ 2) :
    ∃ ops : List Op, ops.length ≤ 3 * size P ∧
      ∀ (T : Type) [Group T] [Fintype T] [DecidableEq T],
        Nat.card (PresentedGroup (rels P) →* T) = run ops (seed T (Fintype.card X)) 1 := by
  obtain ⟨ops, ho, hh⟩ := sparse_count P h
  exact ⟨ops, ho, fun T _ _ _ => (Nat.card_congr (asSolution P T)).trans (hh T)⟩

end GroupMaps.Sparse
