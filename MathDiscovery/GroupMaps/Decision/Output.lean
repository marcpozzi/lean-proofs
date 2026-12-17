module
public import MathDiscovery.GroupMaps.Decision.Costs

/-! Numerical bounds for the actual oracle answer. -/
@[expose] public section
namespace GroupMaps.Decision.Epi
variable {n : ℕ} (G : Type) [Group G] [Finite G]

/-- The number of homomorphisms is bounded by the number of possible
generator tuples, hence has at most one plus n times the ceiling log of
the target order many binary digits. -/
theorem count_bound {X : Type} [Finite X] (R : Set (FreeGroup X)) :
    Finite (PresentedGroup R →* G) ∧
    Nat.card (PresentedGroup R →* G) ≤ Nat.card G ^ Nat.card X ∧
    Nat.card G ^ Nat.card X ≤ 2 ^ (Nat.card X * Nat.clog 2 (Nat.card G)) := by
  let eval : (PresentedGroup R →* G) → X → G := fun f i => f (PresentedGroup.of i)
  have he : Function.Injective eval := fun _ _ h => PresentedGroup.ext (congrFun h)
  refine ⟨Finite.of_injective eval he,?_,?_⟩
  · simpa only [Nat.card_fun] using Nat.card_le_card_of_injective eval he
  · rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by decide) _) _

/-- The query and integer division use finite counts. The deficit between
all extensions and onto extensions is at most half of a single block. -/
theorem one_query (R : Set (FreeGroup (Fin n))) (hR : R.Finite) :
    let g := Nat.card G
    let k := padding g n
    let h := Nat.card (PresentedGroup R →* G)
    let E := Nat.card (Surjections (PresentedGroup (enlarged R k)) G)
    (enlarged R k).Finite ∧
    Finite (Surjections (PresentedGroup (enlarged R k)) G) ∧
    E ≤ 2 ^ ((n + k) * Nat.clog 2 g) ∧
    E ≤ h * g ^ k ∧ 2 * (h * g ^ k - E) ≤ g ^ k ∧
    (E + g ^ k - 1) / g ^ k = h := by
  intro g k h E
  obtain ⟨hf,hsize,hbits⟩ := count_bound G (enlarged R k)
  have hx := PresentedGroup.closure_range_of R
  let X := allowed G (PresentedGroup.of (rels := R))
  have hX : Nat.card X = h := (Nat.card_congr (onGenerators G hx)).symm
  have hE : Nat.card (Good X k) = E :=
    (Nat.card_congr (surjectionsEquiv G hx k)).trans
      (Nat.card_congr (surjCongr G (presentationEquiv R k))).symm
  have hs := total X k
  rw [hX,hE] at hs
  refine ⟨enlarged_finite hR k, inferInstance, ?_, ?_, ?_, presentation_recovery G R⟩
  · have he : E ≤ Nat.card (PresentedGroup (enlarged R k) →* G) :=
      Nat.card_le_card_of_injective (fun s : Surjections (PresentedGroup (enlarged R k)) G =>
        s.val) Subtype.val_injective
    simpa only [(padding_size R hR k).1] using he.trans (hsize.trans hbits)
  · exact Nat.le.intro hs
  · change 2 * (h * Nat.card G ^ k - E) ≤ _
    rw [← hs, Nat.add_sub_cancel_left]
    exact half_bound X

end GroupMaps.Decision.Epi
