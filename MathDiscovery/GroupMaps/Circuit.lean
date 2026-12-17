import MathDiscovery.GroupMaps.WireDefs
import MathDiscovery.GroupMaps.Filter

/-! Boolean NAND constraints with listed wires, repeated indices and explicit pins.
Each gate is one equality, and each Boolean solution lifts independently at every wire. -/
noncomputable section
open scoped Classical commutatorElement
namespace GroupMaps
open CommutatorNand

structure Network (I : Type) where
  gates : Finset (I × I × I)
  pins : Finset (I × Bool)

variable {I T : Type} [Group T] {a b : T} {m c : ℕ}

def Network.Sat (N : Network I) (x : I → Bool) : Prop :=
  (∀ e ∈ N.gates, x e.2.2 = !(x e.1 && x e.2.1)) ∧ (∀ p ∈ N.pins, x p.1 = p.2)

def Network.count (N : Network I) : ℕ := Nat.card {x : I → Bool // N.Sat x}

def Encoded (N : Network I) (a b : T) (m : ℕ) (w : I → T × T) : Prop :=
  (∀ i, ValidWire a b m (w i)) ∧ N.Sat (fun i => wireBit (w i))

def decodeEquiv (N : Network I) (a b : T) (m : ℕ) :
    {w : I → T × T // Encoded N a b m w} ≃
      (Σ x : {x : I → Bool // N.Sat x}, ∀ i,
        {w : T × T // ValidWire a b m w ∧ wireBit w = x.val i}) where
  toFun w := ⟨⟨fun i => wireBit (w.val i),w.property.2⟩,
    fun i => ⟨w.val i,w.property.1 i,rfl⟩⟩
  invFun u := ⟨fun i => (u.2 i).val,fun i => (u.2 i).property.1,by
    rw [show (fun i => wireBit (u.2 i).val) = u.1.val from
      funext (fun i => (u.2 i).property.2)]
    exact u.1.property⟩
  left_inv _ := rfl
  right_inv u := by
    apply Sigma.ext
    · exact Subtype.ext (funext fun i => (u.2 i).property.2)
    · apply Function.hfunext
      · rfl
      intro i j he
      obtain rfl := eq_of_heq he
      refine (Subtype.heq_iff_coe_eq ?_).mpr rfl
      intro x
      dsimp
      rw [(u.2 i).property.2]

theorem encoded_card [Finite I] [Finite T] (N : Network I) (h : Balanced a b m c) :
    Nat.card {w : I → T × T // Encoded N a b m w} = c ^ Nat.card I * N.count := by
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite {x : I → Bool // N.Sat x}
  rw [Nat.card_congr (decodeEquiv N a b m), Nat.card_sigma]
  simp only [Nat.card_pi, h _, Finset.prod_const, Finset.card_univ, Finset.sum_const,
    smul_eq_mul, Network.count, Nat.card_eq_fintype_card]
  exact Nat.mul_comm _ _

theorem gate_iff (ha : Maximal a) (hab : ¬Commute a b)
    {u v w : T × T} (hu : ValidWire a b m u) (hv : ValidWire a b m v)
    (hw : ValidWire a b m w) :
    ⁅u.1, b * v.2⁻¹⁆ = ⁅w.1⁻¹ * a,b⁆ ↔ wireBit w = !(wireBit u && wireBit v) := by
  rw [nand ha hab hu.1 hv.1 hw.1]
  rw [← wireBit_eq_true w, ← wireBit_eq_true u, ← wireBit_eq_true v]
  cases wireBit w <;> cases wireBit u <;> cases wireBit v <;> decide

theorem pin_iff (ha : Maximal a) (hab : ¬Commute a b)
    {w : T × T} (hw : ValidWire a b m w) (x : Bool) :
    Commute (if x then w.1⁻¹ * a else w.1) b ↔ wireBit w = x := by
  have eqv := (rectangles ha hab hw.1.1).mp hw.1
  cases x
  · simp only [Bool.false_eq_true, ite_false, wireBit_eq_false]
    exact ⟨fun h => by
      by_contra hn
      exact hab (ha _ hw.1.1 hn b h),fun h => h b⟩
  · simp only [ite_true, wireBit_eq_true]
    exact ⟨fun h hz => hab (by simpa using (hz b).mul_left h),
      fun hn => (eqv.resolve_left (fun h => hn h.1)).1 b⟩

end GroupMaps
end
