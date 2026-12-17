import MathDiscovery.GroupMaps.WireDefs
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Nat.Factorization.Basic

/-!
Finite-group parameters and the exact multiplicity of Boolean states.
The power restrictions keep the multiplicity invertible modulo the prime
even if the target itself has order divisible by that prime.
-/

namespace GroupMaps
open CommutatorNand
variable {T : Type*} [Group T] {a b : T} {m : ℕ}

/-- Central elements of exponent dividing m. -/
def wireA (T : Type*) [Group T] (m : ℕ) : Subgroup T where
  carrier := {z | Central z ∧ z ^ m = 1}
  one_mem' := ⟨fun x => Commute.one_left x, one_pow m⟩
  mul_mem' := by
    rintro z w ⟨hz, ez⟩ ⟨hw, ew⟩
    refine ⟨fun x => (hz x).mul_left (hw x), ?_⟩
    rw [(hz w).mul_pow, ez, ew, one_mul]
  inv_mem' := by
    rintro z ⟨hz, ez⟩
    exact ⟨fun x => (hz x).inv_left, by rw [inv_pow, ez, inv_one]⟩

/-- Elements of the second coordinate domain that commute with a. -/
def wireB (a b : T) (m : ℕ) : Subgroup T where
  carrier := {v | Commute a v ∧ (∀ x, Commute b x → Commute v x) ∧ v ^ m = 1}
  one_mem' := ⟨Commute.one_right a, fun x _ => Commute.one_left x, one_pow m⟩
  mul_mem' := by
    rintro v w ⟨hv, hvb, ev⟩ ⟨hw, hwb, ew⟩
    refine ⟨hv.mul_right hw, fun x hx => (hvb x hx).mul_left (hwb x hx), ?_⟩
    rw [(hvb w (hwb b (Commute.refl b)).symm).mul_pow, ev, ew, one_mul]
  inv_mem' := by
    rintro v ⟨hv, hvb, ev⟩
    exact ⟨hv.inv_right, fun x hx => (hvb x hx).inv_left, by rw [inv_pow, ev, inv_one]⟩

/-- Both bits have this many representatives. -/
noncomputable def wireWeight (a b : T) (m : ℕ) : ℕ :=
  Nat.card (wireA T m) * Nat.card (wireB a b m)

private def zeroEquiv (ha : CommutatorNand.Maximal a) (hab : ¬ Commute a b)
    (eb : b ^ m = 1) :
    {w : T × T // ValidWire a b m w ∧ wireBit w = false} ≃
      wireA T m × wireB a b m where
  toFun := by
    rintro ⟨⟨u,v⟩, ⟨hw,hv,eu,ev⟩, hbit⟩
    have hz : Central u := (wireBit_eq_false _).mp hbit
    have hk : Commute a (b * v⁻¹) := by
      simpa using (hz _).mul_left hw.2.2
    have hvb : Commute v b := hv b (Commute.refl b)
    refine (⟨u,hz,eu⟩, ⟨b * v⁻¹, hk, fun x hx => hx.mul_left (hv x hx).inv_left, ?_⟩)
    change v ^ m = 1 at ev
    rw [hvb.symm.inv_right.mul_pow, eb, inv_pow, ev, inv_one, one_mul]
  invFun := by
    rintro ⟨⟨z,hz,ez⟩, ⟨w,hw,hwb,ew⟩⟩
    have hu : ∀ x, Commute a x → Commute z x := fun x _ => hz x
    refine ⟨(z,w⁻¹ * b), ⟨?_, fun x hx => (hwb x hx).inv_left.mul_left hx, ez, ?_⟩,
      (wireBit_eq_false _).mpr hz⟩
    · apply (rectangles ha hab hu).mpr
      exact Or.inl ⟨hz, by simpa using hw⟩
    · change (w⁻¹ * b) ^ m = 1
      rw [(hwb b (Commute.refl b)).inv_left.mul_pow, inv_pow, ew, eb, inv_one, one_mul]
  left_inv := by
    rintro ⟨⟨u,v⟩, _⟩
    apply Subtype.ext
    change (u, (b * v⁻¹)⁻¹ * b) = (u,v)
    simp
  right_inv := by
    rintro ⟨⟨z,_⟩, ⟨w,_⟩⟩
    refine Prod.ext rfl (Subtype.ext ?_)
    change b * (w⁻¹ * b)⁻¹ = w
    simp

private def oneEquiv (ha : CommutatorNand.Maximal a) (hab : ¬ Commute a b)
    (ea : a ^ m = 1) :
    {w : T × T // ValidWire a b m w ∧ wireBit w = true} ≃
      wireA T m × wireB a b m where
  toFun := by
    rintro ⟨⟨u,v⟩, ⟨hw,hv,eu,ev⟩, hbit⟩
    have hnc : ¬ Central u := (wireBit_eq_true _).mp hbit
    have hu : ∀ x, Commute a x → Commute u x := hw.1
    have hk : Central (u⁻¹ * a) ∧ Commute a v :=
      ((rectangles ha hab hu).mp hw).resolve_left (fun h => hnc h.1)
    refine (⟨u⁻¹ * a, hk.1, ?_⟩, ⟨v, hk.2, hv, ev⟩)
    change u ^ m = 1 at eu
    rw [(hu a (Commute.refl a)).inv_left.mul_pow, inv_pow, eu, ea, inv_one, one_mul]
  invFun := by
    rintro ⟨⟨z,hz,ez⟩, ⟨w,hw,hwb,ew⟩⟩
    have hu : ∀ x, Commute a x → Commute (a * z⁻¹) x :=
      fun x hx => hx.mul_left (hz x).inv_left
    refine ⟨(a * z⁻¹,w), ⟨?_,hwb,?_,ew⟩, (wireBit_eq_true _).mpr ?_⟩
    · apply (rectangles ha hab hu).mpr
      exact Or.inr ⟨by simpa using hz, hw⟩
    · change (a * z⁻¹) ^ m = 1
      rw [(hz a).symm.inv_right.mul_pow, inv_pow, ez, ea, inv_one, one_mul]
    · intro hc
      apply hab
      simpa using (hc b).mul_left (hz b)
  left_inv := by
    rintro ⟨⟨u,v⟩, _⟩
    apply Subtype.ext
    change (a * (u⁻¹ * a)⁻¹, v) = (u,v)
    simp
  right_inv := by
    rintro ⟨⟨z,_⟩, ⟨w,_⟩⟩
    refine Prod.ext (Subtype.ext ?_) rfl
    change (a * z⁻¹)⁻¹ * a = z
    simp

theorem balanced_of_powers (ha : CommutatorNand.Maximal a) (hab : ¬ Commute a b)
    (ea : a ^ m = 1) (eb : b ^ m = 1) : Balanced a b m (wireWeight a b m) := by
  intro i
  unfold wireWeight
  rw [← Nat.card_prod]
  cases i
  · exact Nat.card_congr (zeroEquiv ha hab eb)
  · exact Nat.card_congr (oneEquiv ha hab ea)

/-! Powering by an integer prime to the automorphism group order
    preserves each element centralizer. -/

private theorem central_aut_power (x : T) : Central (x ^ Nat.card (MulAut T)) := by
  intro y
  have h : MulAut.conj (x ^ Nat.card (MulAut T)) = 1 := by
    rw [map_pow, pow_card_eq_one']
  have k := congrArg (fun f : MulAut T => f y) h
  change MulAut.conj _ y = (1 : MulAut T) y at k
  rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at k
  exact k

theorem commute_pow_iff_of_coprime_aut {d : ℕ}
    (hd : d.Coprime (Nat.card (MulAut T))) (x y : T) :
    Commute (x ^ d) y ↔ Commute x y := by
  refine ⟨fun h => ?_, fun h => h.pow_left d⟩
  let n := Nat.card (MulAut T)
  have key := (h.zpow_left (Nat.gcdA d n)).mul_left
    ((central_aut_power x y).zpow_left (Nat.gcdB d n))
  change Commute ((x ^ d) ^ Nat.gcdA d n * (x ^ n) ^ Nat.gcdB d n) y at key
  rw [← zpow_natCast x d, ← zpow_natCast x n, ← zpow_mul, ← zpow_mul,
    ← zpow_add, ← Nat.gcd_eq_gcd_ab, show d.gcd n = 1 from hd, zpow_natCast,
    pow_one] at key
  exact key

variable [Finite T]

private theorem exists_maximal_pair (hna : ∃ a b : T, ¬ Commute a b) :
    ∃ a b : T, CommutatorNand.Maximal a ∧ ¬ Commute a b := by
  let S : Set T := {x | ¬ Central x}
  obtain ⟨x,y,hxy⟩ := hna
  have hs : S.Nonempty := ⟨x, fun h => hxy (h y)⟩
  obtain ⟨a,ha,hmax⟩ := Set.Finite.exists_maximalFor
    (fun z : T => {t | Commute z t}) S (Set.toFinite S) hs
  obtain ⟨b,hb⟩ := not_forall.mp (show ¬ ∀ t, Commute a t from ha)
  refine ⟨a,b,?_,hb⟩
  intro t ht hnc u hu
  have hi : {z | Commute a z} ⊆ {z | Commute t z} := fun {_} h => ht _ h
  exact hmax hnc hi hu

/-- Remove the full p-part of the group order while retaining a maximal
    proper centralizer and an element outside it. -/
theorem exists_wire_parameters_mod (p : ℕ) (hp : p.Prime)
    (hrig : ¬ p ∣ Nat.card (MulAut T)) (hna : ∃ a b : T, ¬ Commute a b) :
    ∃ (a b : T) (k m : ℕ), Nat.card T = p ^ k * m ∧ ¬ p ∣ m ∧
      CommutatorNand.Maximal a ∧ ¬ Commute a b ∧ a ^ m = 1 ∧ b ^ m = 1 := by
  obtain ⟨k,m,hm,hcard⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := T)).ne' p hp.ne_one
  obtain ⟨a,b,ha,hab⟩ := exists_maximal_pair hna
  have he := commute_pow_iff_of_coprime_aut
    (T := T) ((hp.coprime_iff_not_dvd.mpr hrig).pow_left k)
  have hpw (x : T) : (x ^ (p ^ k)) ^ m = 1 := by
    rw [← pow_mul, ← hcard, pow_card_eq_one']
  refine ⟨a ^ (p ^ k), b ^ (p ^ k), k, m, hcard, hm, ?_, ?_, hpw a, hpw b⟩
  · intro t ht hnc u hu
    exact (he a u).mpr (ha t (fun z hz => ht z ((he a z).mpr hz)) hnc u hu)
  · intro h
    exact hab ((he b a).mp ((he a _).mp h).symm).symm

private theorem card_unit_of_power (K : Subgroup T) {p : ℕ}
    (hp : p.Prime) (hm : ¬ p ∣ m) (hk : ∀ x ∈ K, x ^ m = 1) :
    ¬ p ∣ Nat.card K := by
  intro h
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p h
  have hpow : x ^ m = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    exact hk x x.property
  exact hm (hx ▸ orderOf_dvd_of_pow_eq_one hpow)

theorem wireWeight_unit (a b : T) {p : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) :
    ¬ p ∣ wireWeight a b m := by
  have hA := card_unit_of_power (wireA T m) hp hm (fun _ hx => hx.2)
  have hB := card_unit_of_power (wireB a b m) hp hm (fun _ hx => hx.2.2)
  exact fun h => (hp.dvd_mul.mp h).elim hA hB

theorem wireWeight_pos (a b : T) (m : ℕ) : 0 < wireWeight a b m :=
  Nat.mul_pos Nat.card_pos Nat.card_pos

/-- Exact counting takes the group order as exponent, without rigidity. -/
theorem exists_wires (hna : ∃ a b : T, ¬ Commute a b) :
    ∃ (a b : T) (c : ℕ), CommutatorNand.Maximal a ∧ ¬ Commute a b ∧
      Balanced a b (Nat.card T) c ∧ 0 < c := by
  obtain ⟨a,b,ha,hab⟩ := exists_maximal_pair hna
  exact ⟨a,b,_,ha,hab,balanced_of_powers ha hab pow_card_eq_one' pow_card_eq_one',
    wireWeight_pos a b _⟩

/-- Modular counting has a positive, invertible common multiplicity. -/
theorem exists_wires_mod (p : ℕ) (hp : p.Prime)
    (hrig : ¬ p ∣ Nat.card (MulAut T)) (hna : ∃ a b : T, ¬ Commute a b) :
    ∃ (a b : T) (m c : ℕ), CommutatorNand.Maximal a ∧ ¬ Commute a b ∧
      Balanced a b m c ∧ 0 < c ∧ ¬ p ∣ c := by
  obtain ⟨a,b,_,m,_,hm,ha,hab,ea,eb⟩ := exists_wire_parameters_mod p hp hrig hna
  exact ⟨a,b,m,_,ha,hab,balanced_of_powers ha hab ea eb,wireWeight_pos a b m,
    wireWeight_unit a b hp hm⟩

end GroupMaps
