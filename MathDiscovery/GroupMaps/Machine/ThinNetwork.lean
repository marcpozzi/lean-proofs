import MathDiscovery.GroupMaps.Machine.ThinCount

/-! A concrete list representation of a NAND network on numbered wires.
The lists may contain repeats. The sizes charge every occurrence. -/
namespace GroupMaps.Machine.Thin

structure Layout (n : ℕ) where
  gates : List (Fin n × Fin n × Fin n)
  pins : List (Fin n × Bool)

variable {n : ℕ}

def Layout.network (L : Layout n) : Network (Fin n) :=
  ⟨L.gates.toFinset,L.pins.toFinset⟩

def Layout.mass (L : Layout n) := n + L.gates.length + L.pins.length

theorem Layout.bound (L : Layout n) : L.network.complexity ≤ L.mass := by
  simp only [mass,Network.complexity,network,Nat.card_fin]
  exact Nat.add_le_add (Nat.add_le_add_left (List.toFinset_card_le _) _)
    (List.toFinset_card_le _)

end GroupMaps.Machine.Thin
