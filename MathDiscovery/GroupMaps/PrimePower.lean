import MathDiscovery.GroupMaps.Endpoints
import MathDiscovery.GroupMaps.AbelianImages
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.ZMod.Units

/-!
# Prime-Power Complexity of Homomorphisms and Surjections to Finite Groups

This module formalizes the prime-power (`mod p^a`) theory for `#Hom(-, G)` and `#Epi(-, G)`:

1. **Central-twisting divisibility (`central_p_divides_hom`)**:
   Whenever `p ∣ |Z(G)|`, the cardinality `|Hom(P, C_p)|` divides `|Hom(P, G)|` for every
   finitely generated group `P`. In particular, `p^a ≤ |Hom(P, C_p)|` forces `p^a ∣ |Hom(P, G)|`.
2. **Frattini-central twisting for surjections (`frattini_central_divides_epi`)**:
   Whenever `G` has a central element `z` of order `p` lying in every maximal subgroup
   (`z ∈ Z(G) ∩ Φ(G)`), twisting preserves surjectivity, so `|Hom(P, C_p)|` divides `|Epi(P, G)|`.
   We prove that every non-abelian finite `p`-group satisfies this hypothesis, and also
   instantiate it for `D_8`, `Q_8`, and the non-nilpotent dicyclic group `Dic_3 = QuaternionGroup 3`.
3. **Automorphism-valuation jump (`prime_power_jump`)**:
   For any finite group `T`, wire plan `D : Plan T` with `p ∤ D.c`, and exponent
   `a > v_p(|Aut T|)`, the signed filter modulo `p^a` recovers `C.paths mod p^{a - v_p(|Aut T|)}`
   (hence `mod p`) from either `Hom` or `Epi` oracle queries modulo `p^a`.
4. **Bounded-lifting & 1-cocycle fiber decomposition (`central_p_extension_hom_mod_bound`)**:
   For any finite `p`-group `Q` of order `p^r`, `|Hom(P, Q)| ≤ |Hom(P, C_p)|^r`. Combined with
   central-twisting and exact 1-cocycle fiber decomposition for `A ⋊ Q`, either `h_G(P) ≡ 0 (mod p^a)`
   or `|Hom(P, Q)| ≤ p^{(a-1)r}` with every fiber an abelian 1-cocycle group (and an explicit
   `ZMod 3`-linear kernel for `S_3 × C_2`).
5. **Reverse Separation Theorem (`reverse_separation_S3xC2`)**:
   For `S_3 × C_2` at `p = 2`: exact subgroup identity, `Hom mod 2^a` divisibility and bounded
   `F_3`-linear decomposition for all `a ≥ 1`, and the exact 2-query surjection identity
   `e_{S_3 × C_2}(Q_∅) - e_{S_3 × C_2}(Q_{r}) = 12 (4^{|I|} - 1) · #SAT`,
   recovering `C.paths mod 2^{a-2}` (hence `mod 2`) from just 2 queries to `e_{S_3 × C_2} mod 2^a`
   for every `a ≥ 3`.
-/

noncomputable section
open scoped Classical commutatorElement

namespace GroupMaps.PrimePower

/-! ## Section 1: Free-Action Divisibility and Central Twisting -/

section CentralDivisibility

/-- If a finite group `H` acts freely on a finite type `X`, then `|H|` divides `|X|`. -/
theorem card_dvd_of_free_action {H X : Type*} [Group H] [Finite H] [Finite X]
    [MulAction H X] (hfree : ∀ (h : H) (x : X), h • x = x → h = 1) :
    Nat.card H ∣ Nat.card X := by
  let Q := MulAction.orbitRel.Quotient H X
  let rep : Q → X := Quotient.out
  let F : Q × H → X := fun qh => qh.2 • rep qh.1
  have hbij : Function.Bijective F := by
    refine ⟨?_, ?_⟩
    · rintro ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ heq
      dsimp only [F] at heq
      have hrel : MulAction.orbitRel H X (rep q₁) (rep q₂) := by
        refine ⟨h₁⁻¹ * h₂, ?_⟩
        change (h₁⁻¹ * h₂) • rep q₂ = rep q₁
        rw [mul_smul, ← heq, inv_smul_smul]
      have hq : q₁ = q₂ := by
        rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
        exact Quotient.sound hrel
      subst hq
      have hstab : (h₂⁻¹ * h₁) • rep q₁ = rep q₁ := by
        rw [mul_smul, heq, inv_smul_smul]
      have h1 : h₂⁻¹ * h₁ = 1 := hfree _ _ hstab
      exact Prod.ext rfl (inv_mul_eq_one.mp h1).symm
    · intro x
      let q : Q := Quotient.mk (MulAction.orbitRel H X) x
      have hrel : MulAction.orbitRel H X x (rep q) :=
        Quotient.exact (Quotient.out_eq q).symm
      obtain ⟨h, hh⟩ := hrel
      exact ⟨(q, h), hh⟩
  have hcard : Nat.card X = Nat.card Q * Nat.card H := by
    rw [← Nat.card_prod]
    exact (Nat.card_congr (Equiv.ofBijective F hbij)).symm
  exact ⟨Nat.card Q, by rw [hcard, mul_comm]⟩

/-- Pointwise multiplication by homomorphisms into a central image `ι : A →* G` defines a
homomorphism `P →* G`. -/
def centralTwistHom {P A G : Type*} [Group P] [CommGroup A] [Group G]
    (ι : A →* G) (hZ : ∀ a : A, ∀ g : G, Commute (ι a) g)
    (χ : P →* A) (f : P →* G) : P →* G where
  toFun x := ι (χ x) * f x
  map_one' := by simp
  map_mul' x y := by
    have hcomm : Commute (ι (χ y)) (f x) := hZ (χ y) (f x)
    calc
      ι (χ (x * y)) * f (x * y)
          = (ι (χ x) * ι (χ y)) * (f x * f y) := by simp
      _ = ι (χ x) * (ι (χ y) * f x) * f y := by simp [mul_assoc]
      _ = ι (χ x) * (f x * ι (χ y)) * f y := by rw [hcomm.eq]
      _ = (ι (χ x) * f x) * (ι (χ y) * f y) := by simp [mul_assoc]

/-- Pointwise multiplication action of `P →* A` on `P →* G` via a central map `ι : A →* G`. -/
@[instance_reducible]
def centralTwistAction {P A G : Type*} [Group P] [CommGroup A] [Group G]
    (ι : A →* G) (hZ : ∀ a : A, ∀ g : G, Commute (ι a) g) :
    MulAction (P →* A) (P →* G) where
  smul χ f := centralTwistHom ι hZ χ f
  one_smul f := MonoidHom.ext fun x => by
    change ι ((1 : P →* A) x) * f x = f x
    simp
  mul_smul χ₁ χ₂ f := MonoidHom.ext fun x => by
    change ι ((χ₁ * χ₂) x) * f x = ι (χ₁ x) * (ι (χ₂ x) * f x)
    simp [mul_assoc]

theorem centralTwist_free {P A G : Type*} [Group P] [CommGroup A] [Group G]
    (ι : A →* G) (hZ : ∀ a : A, ∀ g : G, Commute (ι a) g) (hinj : Function.Injective ι)
    (χ : P →* A) (f : P →* G) (heq : centralTwistHom ι hZ χ f = f) : χ = 1 := by
  ext x
  have hx : ι (χ x) * f x = f x := DFunLike.congr_fun heq x
  have h1 : ι (χ x) = 1 := mul_right_cancel (hx.trans (one_mul (f x)).symm)
  exact hinj (h1.trans (map_one ι).symm)

/-- For any finite abelian group `A` embedding centrally into `G`, `|Hom(P, A)|` divides
`|Hom(P, G)|`. -/
theorem central_embed_divides_hom {P A G : Type} [Group P] [Group.FG P]
    [CommGroup A] [Finite A] [Group G] [Finite G]
    (ι : A →* G) (hZ : ∀ a : A, ∀ g : G, Commute (ι a) g) (hinj : Function.Injective ι) :
    Nat.card (P →* A) ∣ Nat.card (P →* G) := by
  let _ : Finite (P →* G) := homFinite
  let _ : Finite (P →* A) := homFinite
  let _ : MulAction (P →* A) (P →* G) := centralTwistAction ι hZ
  exact card_dvd_of_free_action (fun χ f h => centralTwist_free ι hZ hinj χ f h)

/-- Canonical embedding `Multiplicative (ZMod n) →* G` sending `1 ↦ z` when `orderOf z = n > 0`. -/
def zmodEmbed {G : Type*} [Group G] {z : G} {n : ℕ} [NeZero n] (hord : orderOf z = n) :
    Multiplicative (ZMod n) →* G where
  toFun k := z ^ (Multiplicative.toAdd k).val
  map_one' := by simp
  map_mul' a b := by
    change z ^ ((Multiplicative.toAdd a + Multiplicative.toAdd b).val) =
      z ^ (Multiplicative.toAdd a).val * z ^ (Multiplicative.toAdd b).val
    rw [← pow_add, ZMod.val_add]
    have h := pow_mod_orderOf z ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val)
    rwa [hord] at h

theorem zmodEmbed_injective {G : Type*} [Group G] {z : G} {n : ℕ} [NeZero n]
    (hord : orderOf z = n) :
    Function.Injective (zmodEmbed hord) := by
  intro a b hab
  have hmod : (Multiplicative.toAdd a).val % orderOf z =
      (Multiplicative.toAdd b).val % orderOf z :=
    pow_eq_pow_iff_modEq.mp hab
  rw [hord, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
  exact Multiplicative.toAdd.injective (ZMod.val_injective n hmod)

/-- `Hom(P, C_p)` is a finite `p`-group, so its cardinality is a power of `p`. -/
theorem isPGroup_hom_zmod (P : Type) [Group P] [Group.FG P] (p : ℕ) [Fact p.Prime] :
    IsPGroup p (P →* Multiplicative (ZMod p)) := by
  intro χ
  refine ⟨1, ?_⟩
  rw [pow_one]
  ext x
  change Multiplicative.ofAdd (p • Multiplicative.toAdd (χ x)) = Multiplicative.ofAdd 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem card_hom_zmod_eq_pow (P : Type) [Group P] [Group.FG P] (p : ℕ) [Fact p.Prime] :
    ∃ b : ℕ, Nat.card (P →* Multiplicative (ZMod p)) = p ^ b := by
  let _ : Finite (P →* Multiplicative (ZMod p)) := homFinite
  exact IsPGroup.iff_card.mp (isPGroup_hom_zmod P p)

/-- **Theorem D1 (Divisibility Core):** For any finite group `G`, prime `p`, and finitely
generated group `P`, if `p ∣ |Z(G)|`, then `|Hom(P, C_p)|` divides `|Hom(P, G)|`. -/
theorem central_p_divides_hom (P G : Type) [Group P] [Group.FG P] [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime] (hz : p ∣ Nat.card (Subgroup.center G)) :
    Nat.card (P →* Multiplicative (ZMod p)) ∣ Nat.card (P →* G) := by
  obtain ⟨z, hzord⟩ := exists_prime_orderOf_dvd_card' p hz
  have hord : orderOf (z : G) = p := by
    rw [← Subgroup.orderOf_coe] at hzord
    exact hzord
  have hcomm : ∀ a : Multiplicative (ZMod p), ∀ g : G, Commute (zmodEmbed hord a) g := by
    intro a g
    change Commute ((z : G) ^ (Multiplicative.toAdd a).val) g
    exact Commute.pow_left (show Commute (z : G) g from (Subgroup.mem_center_iff.mp z.property g).symm) _
  exact central_embed_divides_hom (zmodEmbed hord) hcomm (zmodEmbed_injective hord)

/-- Whenever `p ∣ |Z(G)|` and `|Hom(P, C_p)| ≥ p^a` (i.e. `b_1(P; F_p) ≥ a`),
`p^a` divides `|Hom(P, G)|`. -/
theorem central_p_hom_mod_eq_zero (P G : Type) [Group P] [Group.FG P] [Group G] [Finite G]
    (p a : ℕ) [Fact p.Prime] (hz : p ∣ Nat.card (Subgroup.center G))
    (hb : p ^ a ≤ Nat.card (P →* Multiplicative (ZMod p))) :
    p ^ a ∣ Nat.card (P →* G) ∧ Nat.card (P →* G) % p ^ a = 0 := by
  obtain ⟨b, hbcard⟩ := card_hom_zmod_eq_pow P p
  have hab : a ≤ b := by
    rw [hbcard] at hb
    exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hb
  have hdvd : p ^ a ∣ Nat.card (P →* G) :=
    (Nat.pow_dvd_pow p hab).trans (hbcard ▸ central_p_divides_hom P G p hz)
  exact ⟨hdvd, Nat.mod_eq_zero_of_dvd hdvd⟩

end CentralDivisibility

/-! ## Section 2: Frattini-Central Twisting for Surjections -/

section FrattiniDivisibility

/-- An element lies in the Frattini subgroup iff it belongs to every maximal proper subgroup. -/
def InFrattini {G : Type*} [Group G] (z : G) : Prop :=
  ∀ M : Subgroup G, IsCoatom M → z ∈ M

/-- Twisting a surjection by a central map whose image lies in the Frattini subgroup
preserves surjectivity. -/
theorem centralTwist_surjective_of_frattini {P A G : Type*} [Group P] [CommGroup A]
    [Group G] [Finite G]
    (ι : A →* G) (hZ : ∀ a : A, ∀ g : G, Commute (ι a) g)
    (hΦ : ∀ a : A, InFrattini (ι a))
    (χ : P →* A) {f : P →* G} (hf : Function.Surjective f) :
    Function.Surjective (centralTwistHom ι hZ χ f) := by
  rw [← MonoidHom.range_eq_top]
  by_contra hne
  let H := (centralTwistHom ι hZ χ f).range
  let S : Set (Subgroup G) := {K | H ≤ K ∧ K ≠ ⊤}
  have hfin : S.Finite := by
    let _ : Finite (Subgroup G) :=
      Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
    exact Set.toFinite S
  obtain ⟨M, ⟨hHM, hMne⟩, hMmax⟩ := hfin.exists_maximal ⟨H, le_rfl, hne⟩
  have hcoat : IsCoatom M := by
    refine ⟨hMne, fun K hMK => ?_⟩
    by_contra hKne
    exact hMK.not_ge (hMmax ⟨hHM.trans hMK.le, hKne⟩ hMK.le)
  have htop : M = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨x, rfl⟩ := hf g
    have h1 : ι (χ x) * f x ∈ M := hHM ⟨x, rfl⟩
    have h2 : ι (χ x) ∈ M := hΦ (χ x) M hcoat
    have h3 : (ι (χ x))⁻¹ * (ι (χ x) * f x) ∈ M := M.mul_mem (M.inv_mem h2) h1
    simpa [mul_assoc] using h3
  exact hMne htop

/-- **Theorem D1 (Surjection Extension):** If `G` contains a central element `z` of order `p`
belonging to every maximal subgroup (`z ∈ Z(G) ∩ Φ(G)`), then `|Hom(P, C_p)|` divides
`|Epi(P, G)|` for every finitely generated group `P`. -/
theorem frattini_central_divides_epi (P G : Type) [Group P] [Group.FG P] [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime]
    (hz : ∃ z ∈ Subgroup.center G, orderOf z = p ∧ InFrattini z) :
    Nat.card (P →* Multiplicative (ZMod p)) ∣ Nat.card (Maps P G true) := by
  obtain ⟨z, hzC, hord, hΦz⟩ := hz
  let ι := zmodEmbed hord
  have hZ : ∀ a : Multiplicative (ZMod p), ∀ g : G, Commute (ι a) g := by
    intro a g
    change Commute (z ^ (Multiplicative.toAdd a).val) g
    exact Commute.pow_left (show Commute z g from (Subgroup.mem_center_iff.mp hzC g).symm) _
  have hΦ : ∀ a : Multiplicative (ZMod p), InFrattini (ι a) := by
    intro a M hM
    exact M.pow_mem (hΦz M hM) _
  let _ : Finite (P →* G) := homFinite
  let _ : Finite (P →* Multiplicative (ZMod p)) := homFinite
  let _ : MulAction (P →* Multiplicative (ZMod p)) (Maps P G true) :=
    { smul := fun χ f =>
        ⟨centralTwistHom ι hZ χ f.val, fun _ =>
          centralTwist_surjective_of_frattini ι hZ hΦ χ (f.property rfl)⟩
      one_smul := fun f => Subtype.ext (MonoidHom.ext fun x => by
        change ι ((1 : P →* Multiplicative (ZMod p)) x) * f.val x = f.val x; simp)
      mul_smul := fun χ₁ χ₂ f => Subtype.ext (MonoidHom.ext fun x => by
        change ι ((χ₁ * χ₂) x) * f.val x = ι (χ₁ x) * (ι (χ₂ x) * f.val x)
        simp [mul_assoc]) }
  have hfree : ∀ (χ : P →* Multiplicative (ZMod p)) (f : Maps P G true),
      χ • f = f → χ = 1 := fun χ f h =>
    centralTwist_free ι hZ (zmodEmbed_injective hord) χ f.val (congrArg Subtype.val h)
  exact card_dvd_of_free_action hfree

private theorem one_lt_nat_card_iff {α : Type*} [Finite α] :
    1 < Nat.card α ↔ ∃ a b : α, a ≠ b := by
  let _ := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff]

/-- Every nontrivial normal subgroup of a finite `p`-group intersects the center nontrivially. -/
theorem pgroup_normal_inf_center_ne_bot {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hP : IsPGroup p G) (N : Subgroup G) [hNorm : N.Normal] (hN : N ≠ ⊥) :
    N ⊓ Subgroup.center G ≠ ⊥ := by
  let _ : MulAction G ↥N :=
    { smul := fun g n => ⟨g * n.val * g⁻¹, hNorm.conj_mem n.val n.property g⟩
      one_smul := fun n => Subtype.ext (by change (1 : G) * n.val * 1⁻¹ = n.val; simp)
      mul_smul := fun g₁ g₂ n => Subtype.ext (by
        change (g₁ * g₂) * n.val * (g₁ * g₂)⁻¹ = g₁ * (g₂ * n.val * g₂⁻¹) * g₁⁻¹
        group) }
  have hmod := hP.card_modEq_card_fixedPoints ↥N
  have hNpg : IsPGroup p ↥N := hP.to_subgroup N
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hNpg
  have hNgt1 : 1 < Nat.card ↥N := by
    rw [one_lt_nat_card_iff]
    obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN
    exact ⟨x, 1, hx⟩
  have hkpos : 0 < k := by
    by_contra hk0
    have : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [this, pow_zero] at hk
    omega
  have hpN : p ∣ Nat.card ↥N := by
    rw [hk]
    exact dvd_pow_self p hkpos.ne'
  have hpFix : p ∣ Nat.card (MulAction.fixedPoints G ↥N) :=
    Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hpN))
  have hFixPos : 0 < Nat.card (MulAction.fixedPoints G ↥N) := by
    apply Nat.card_pos_iff.mpr
    refine ⟨⟨⟨1, fun g => Subtype.ext (by change g * 1 * g⁻¹ = 1; simp)⟩⟩, inferInstance⟩
  have hFixGt1 : 1 < Nat.card (MulAction.fixedPoints G ↥N) :=
    lt_of_lt_of_le (Fact.out : p.Prime).one_lt (Nat.le_of_dvd hFixPos hpFix)
  obtain ⟨a, b, hab⟩ := one_lt_nat_card_iff.mp hFixGt1
  have hex : ∃ u : MulAction.fixedPoints G ↥N, u.val ≠ 1 := by
    by_cases ha : a.val = 1
    · exact ⟨b, fun hb => hab (Subtype.ext (ha.trans hb.symm))⟩
    · exact ⟨a, ha⟩
  obtain ⟨⟨⟨x, hxN⟩, hxFix⟩, hxne1⟩ := hex
  have hxC : x ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hfg := congrArg Subtype.val (MulAction.mem_fixedPoints.mp hxFix g)
    change g * x * g⁻¹ = x at hfg
    exact mul_inv_eq_iff_eq_mul.mp hfg
  intro hbot
  have hxmem : x ∈ N ⊓ Subgroup.center G := ⟨hxN, hxC⟩
  rw [hbot, Subgroup.mem_bot] at hxmem
  exact hxne1 (Subtype.ext hxmem)

/-- Every maximal proper subgroup of a finite `p`-group contains the commutator subgroup. -/
theorem pgroup_commutator_le_coatom {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hP : IsPGroup p G) {M : Subgroup G} (hM : IsCoatom M) :
    commutator G ≤ M := by
  have hNorm : M.Normal := by
    have _ : Group.IsNilpotent G := hP.isNilpotent
    have hlt : M < Subgroup.normalizer M :=
      Group.normalizerCondition_of_isNilpotent M (lt_top_iff_ne_top.mpr hM.1)
    exact Subgroup.normalizer_eq_top_iff.mp (hM.2 (Subgroup.normalizer M) hlt)
  have hQpg : IsPGroup p (G ⧸ M) := hP.to_quotient M
  have hQgt1 : 1 < Nat.card (G ⧸ M) := by
    rw [one_lt_nat_card_iff]
    have hne : ∃ g : G, g ∉ M := by
      by_contra hall
      push Not at hall
      exact hM.1 (eq_top_iff.mpr fun g _ => hall g)
    obtain ⟨g, hg⟩ := hne
    exact ⟨QuotientGroup.mk g, 1, fun he => hg ((QuotientGroup.eq_one_iff g).mp he)⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQpg
  have hkpos : 0 < k := by
    by_contra hk0
    rw [Nat.eq_zero_of_not_pos hk0, pow_zero] at hk
    omega
  have hpQ : p ∣ Nat.card (G ⧸ M) := hk ▸ dvd_pow_self p hkpos.ne'
  obtain ⟨q, hqord⟩ := exists_prime_orderOf_dvd_card' p hpQ
  let H : Subgroup G := (Subgroup.zpowers q).comap (QuotientGroup.mk' M)
  have hMH : M < H := by
    refine lt_of_le_of_ne (fun x hx => ?_) (fun heq => ?_)
    · change QuotientGroup.mk x ∈ Subgroup.zpowers q
      rw [(QuotientGroup.eq_one_iff x).mpr hx]
      exact Subgroup.one_mem _
    · obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective M q
      have hgH : g ∈ H := by
        change QuotientGroup.mk' M g ∈ Subgroup.zpowers q
        rw [hg]
        exact Subgroup.mem_zpowers q
      rw [← heq] at hgH
      have hq1 : q = 1 := hg.symm.trans ((QuotientGroup.eq_one_iff g).mpr hgH)
      exact (Fact.out : p.Prime).ne_one (hqord.symm.trans (orderOf_eq_one_iff.mpr hq1))
  have hHtop : H = ⊤ := hM.2 H hMH
  have hQcyc : ∀ y : G ⧸ M, y ∈ Subgroup.zpowers q := by
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M y
    have : g ∈ H := hHtop ▸ Subgroup.mem_top g
    exact this
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨x, y, rfl⟩
  change ⁅x, y⁆ ∈ M
  rw [← QuotientGroup.eq_one_iff]
  change QuotientGroup.mk' M (⁅x, y⁆) = 1
  rw [map_commutatorElement]
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hQcyc (QuotientGroup.mk' M x))
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hQcyc (QuotientGroup.mk' M y))
  rw [← hi, ← hj, commutatorElement_eq_one_iff_commute]
  exact Commute.zpow_zpow_self q i j

/-- Every finite non-abelian `p`-group has a central element of order `p` in its Frattini subgroup. -/
theorem nonabelian_pgroup_frattini_central (G : Type) [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime] (hP : IsPGroup p G) (hna : ∃ a b : G, ¬ Commute a b) :
    ∃ z ∈ Subgroup.center G, orderOf z = p ∧ InFrattini z := by
  have hcomm_ne : commutator G ≠ ⊥ := by
    obtain ⟨a, b, hab⟩ := hna
    intro hbot
    have hmem : ⁅a, b⁆ ∈ commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [hbot, Subgroup.mem_bot, commutatorElement_eq_one_iff_commute] at hmem
    exact hab hmem
  let N₀ : Subgroup G := commutator G ⊓ Subgroup.center G
  have hN₀_ne : N₀ ≠ ⊥ := pgroup_normal_inf_center_ne_bot hP (commutator G) hcomm_ne
  have hN₀_pg : IsPGroup p ↥N₀ := hP.to_subgroup N₀
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hN₀_pg
  have hN₀_gt1 : 1 < Nat.card ↥N₀ := by
    rw [one_lt_nat_card_iff]
    obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN₀_ne
    exact ⟨x, 1, hx⟩
  have hkpos : 0 < k := by
    by_contra hk0
    rw [Nat.eq_zero_of_not_pos hk0, pow_zero] at hk
    omega
  have hpN₀ : p ∣ Nat.card ↥N₀ := hk ▸ dvd_pow_self p hkpos.ne'
  obtain ⟨z, hzord⟩ := exists_prime_orderOf_dvd_card' p hpN₀
  refine ⟨z.val, z.property.2, ?_, ?_⟩
  · rw [← Subgroup.orderOf_coe] at hzord; exact hzord
  · intro M hM
    exact pgroup_commutator_le_coatom hP hM z.property.1

/-- For every finite non-abelian `p`-group `G` and every finitely generated group `P`,
`|Hom(P, C_p)|` divides `|Epi(P, G)|`. -/
theorem nonabelian_pgroup_divides_epi (P G : Type) [Group P] [Group.FG P] [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime] (hP : IsPGroup p G) (hna : ∃ a b : G, ¬ Commute a b) :
    Nat.card (P →* Multiplicative (ZMod p)) ∣ Nat.card (Maps P G true) :=
  frattini_central_divides_epi P G p (nonabelian_pgroup_frattini_central G p hP hna)

/-- Concrete instantiation: `D_8 = DihedralGroup 4` at `p = 2`. -/
theorem D8_divides_epi (P : Type) [Group P] [Group.FG P] :
    Nat.card (P →* Multiplicative (ZMod 2)) ∣ Nat.card (Maps P (DihedralGroup 4) true) := by
  have hP : IsPGroup 2 (DihedralGroup 4) := IsPGroup.of_card (n := 3) (by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]; norm_num)
  have hna : ∃ a b : DihedralGroup 4, ¬ Commute a b := by
    refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0, fun h => ?_⟩
    have heq : DihedralGroup.sr (-1 : ZMod 4) = DihedralGroup.sr (1 : ZMod 4) := by
      simpa [Commute, SemiconjBy, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] using h
    have h1 : (-1 : ZMod 4) = 1 := DihedralGroup.sr.inj heq
    exact absurd h1 (by decide)
  exact nonabelian_pgroup_divides_epi P (DihedralGroup 4) 2 hP hna

/-- Concrete instantiation: `Q_8 = QuaternionGroup 2` at `p = 2`. -/
theorem Q8_divides_epi (P : Type) [Group P] [Group.FG P] :
    Nat.card (P →* Multiplicative (ZMod 2)) ∣ Nat.card (Maps P (QuaternionGroup 2) true) := by
  have hP : IsPGroup 2 (QuaternionGroup 2) := IsPGroup.of_card (n := 3) (by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; norm_num)
  have hna : ∃ a b : QuaternionGroup 2, ¬ Commute a b := by
    refine ⟨QuaternionGroup.a 1, QuaternionGroup.xa 0, fun h => ?_⟩
    have heq : QuaternionGroup.xa (-1 : ZMod (2 * 2)) = QuaternionGroup.xa (1 : ZMod (2 * 2)) := by
      simpa [Commute, SemiconjBy, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a] using h
    have h1 : (-1 : ZMod (2 * 2)) = 1 := QuaternionGroup.xa.inj heq
    exact absurd h1 (by decide)
  exact nonabelian_pgroup_divides_epi P (QuaternionGroup 2) 2 hP hna

/-- Concrete non-nilpotent instantiation: `Dic_3 = QuaternionGroup 3` (order 12) at `p = 2`
has unique element of order 2 (`a 3 ∈ Z(Dic_3) ∩ Φ(Dic_3)`), so `|Hom(P, C_2)|` divides
both `|Hom(P, Dic_3)|` and `|Epi(P, Dic_3)|`. -/
theorem Dic3_frattini_central :
    ∃ z ∈ Subgroup.center (QuaternionGroup 3), orderOf z = 2 ∧ InFrattini z := by
  let z : QuaternionGroup 3 := QuaternionGroup.a 3
  have hzC : z ∈ Subgroup.center (QuaternionGroup 3) := by
    rw [Subgroup.mem_center_iff]
    intro g
    rcases g with i | i
    · change QuaternionGroup.a i * QuaternionGroup.a 3 = QuaternionGroup.a 3 * QuaternionGroup.a i
      simp [QuaternionGroup.a_mul_a, add_comm]
    · change QuaternionGroup.xa i * QuaternionGroup.a 3 = QuaternionGroup.a 3 * QuaternionGroup.xa i
      simp only [QuaternionGroup.xa_mul_a, QuaternionGroup.a_mul_xa]
      congr 1
      have h3 : (3 : ZMod (2 * 3)) = -(3 : ZMod (2 * 3)) := by decide
      rw [sub_eq_add_neg, ← h3]
  have hz2 : z ^ 2 = 1 := by decide
  have hzne1 : z ≠ 1 := by decide
  have hord : orderOf z = 2 := orderOf_eq_prime hz2 hzne1
  have huniq : ∀ x : QuaternionGroup 3, orderOf x = 2 → x = z := by
    intro x hx
    have hx2 : x ^ 2 = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
    have hxne : x ≠ 1 := fun h => by rw [h, orderOf_one] at hx; omega
    rcases x with i | i
    · have hi : i + i = 0 := by
        have hsq : QuaternionGroup.a (i + i) = QuaternionGroup.a 0 := by
          simpa [sq, QuaternionGroup.a_mul_a] using hx2
        exact QuaternionGroup.a.inj hsq
      have hine : i ≠ 0 := fun h => hxne (by rw [h]; rfl)
      fin_cases i
      · exact absurd rfl hine
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
      · rfl
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
    · exfalso
      have hsq : (QuaternionGroup.xa i) ^ 2 = z := by
        rw [sq, QuaternionGroup.xa_mul_xa]
        simp [z]
      exact hzne1 (hsq.symm.trans hx2)
  have hΦ : InFrattini z := by
    intro M hM
    by_cases h2 : 2 ∣ Nat.card ↥M
    · obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 h2
      have hxord : orderOf (x : QuaternionGroup 3) = 2 := by
        rw [← Subgroup.orderOf_coe] at hx; exact hx
      rw [← huniq x.val hxord]
      exact x.property
    · exfalso
      let C6 : Subgroup (QuaternionGroup 3) := Subgroup.zpowers (QuaternionGroup.a 1)
      have ha_pow : ∀ n : ℕ, (QuaternionGroup.a (1 : ZMod (2 * 3))) ^ n =
          QuaternionGroup.a (n : ZMod (2 * 3)) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ, ih, QuaternionGroup.a_mul_a, Nat.cast_succ]
      have ha_zpow : ∀ m : ℤ, (QuaternionGroup.a (1 : ZMod (2 * 3))) ^ m =
          QuaternionGroup.a (m : ZMod (2 * 3)) := by
        intro m
        induction m using Int.induction_on with
        | zero => rfl
        | succ n ih =>
          rw [zpow_add, ih, zpow_one, QuaternionGroup.a_mul_a, Int.cast_add, Int.cast_one]
        | pred n ih =>
          have hinv : (QuaternionGroup.a (1 : ZMod (2 * 3)))⁻¹ =
              QuaternionGroup.a (-1 : ZMod (2 * 3)) :=
            inv_eq_of_mul_eq_one_right (by rw [QuaternionGroup.a_mul_a]; simp)
          rw [zpow_sub, ih, zpow_one, hinv, QuaternionGroup.a_mul_a]
          congr 1
          push_cast
          ring
      have hC6_ne : C6 ≠ ⊤ := by
        intro htop
        have hmem : QuaternionGroup.xa 0 ∈ C6 := htop ▸ Subgroup.mem_top _
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
        rw [ha_zpow k] at hk
        cases hk
      have hM_le_C6 : M ≤ C6 := by
        intro x hxM
        have hxodd : ¬ 2 ∣ orderOf x := by
          intro h2x
          let _ := Fintype.ofFinite ↥M
          have hdvd : orderOf x ∣ Nat.card ↥M := by
            have h1 := orderOf_dvd_card (x := (⟨x, hxM⟩ : ↥M))
            rw [Nat.card_eq_fintype_card]
            rwa [← Subgroup.orderOf_coe (⟨x, hxM⟩ : ↥M)] at h1
          exact h2 (h2x.trans hdvd)
        rcases x with i | i
        · refine Subgroup.mem_zpowers_iff.mpr ⟨(i.val : ℤ), ?_⟩
          rw [zpow_natCast, ha_pow i.val, ZMod.natCast_zmod_val]
        · exfalso
          apply hxodd
          have hsq : (QuaternionGroup.xa i) ^ 2 = z := by
            rw [sq, QuaternionGroup.xa_mul_xa]
            simp [z]
          have h4 : (QuaternionGroup.xa i) ^ 4 = 1 := by
            calc (QuaternionGroup.xa i) ^ 4 = ((QuaternionGroup.xa i) ^ 2) ^ 2 := by rw [← pow_mul]
            _ = z ^ 2 := by rw [hsq]
            _ = 1 := hz2
          have hne1 : QuaternionGroup.xa i ≠ 1 := by
            intro h; change QuaternionGroup.xa i = QuaternionGroup.a 0 at h; cases h
          have hne2 : (QuaternionGroup.xa i) ^ 2 ≠ 1 := by rw [hsq]; exact hzne1
          have hdiv : orderOf (QuaternionGroup.xa i) ∣ 4 := orderOf_dvd_of_pow_eq_one h4
          have ho_ne1 : orderOf (QuaternionGroup.xa i) ≠ 1 := by
            rwa [ne_eq, orderOf_eq_one_iff]
          have ho_ne2 : orderOf (QuaternionGroup.xa i) ≠ 2 := by
            intro ho2; exact hne2 (ho2 ▸ pow_orderOf_eq_one _)
          have hle : orderOf (QuaternionGroup.xa i) ≤ 4 := Nat.le_of_dvd (by decide) hdiv
          interval_cases h : orderOf (QuaternionGroup.xa i) <;> simp_all
      have hM_lt_C6 : M < C6 := by
        refine lt_of_le_of_ne hM_le_C6 ?_
        intro heq
        apply h2
        rw [heq]
        have hzC6 : z ∈ C6 := ⟨3, by decide⟩
        let _ := Fintype.ofFinite ↥C6
        have hdvd : orderOf z ∣ Nat.card ↥C6 := by
          have h1 := orderOf_dvd_card (x := (⟨z, hzC6⟩ : ↥C6))
          rw [Nat.card_eq_fintype_card]
          rwa [← Subgroup.orderOf_coe (⟨z, hzC6⟩ : ↥C6)] at h1
        rwa [hord] at hdvd
      exact hC6_ne (hM.2 C6 hM_lt_C6)
  exact ⟨z, hzC, hord, hΦ⟩

theorem Dic3_divides_epi (P : Type) [Group P] [Group.FG P] :
    Nat.card (P →* Multiplicative (ZMod 2)) ∣ Nat.card (Maps P (QuaternionGroup 3) true) :=
  frattini_central_divides_epi P (QuaternionGroup 3) 2 Dic3_frattini_central

end FrattiniDivisibility

/-! ## Section 3: Prime-Power Automorphism-Valuation Jump (Theorem D2) -/

section PrimePowerJump

/-- The `p`-adic valuation `v_p(|Aut T|)`. -/
def autVal (T : Type) [Group T] [Finite T] (p : ℕ) : ℕ :=
  (Nat.card (MulAut T)).factorization p

/-- The `p`-free part `|Aut T| / p^{v_p(|Aut T|)}`. -/
def autUnit (T : Type) [Group T] [Finite T] (p : ℕ) : ℕ :=
  Nat.card (MulAut T) / p ^ autVal T p

theorem autVal_mul_autUnit (T : Type) [Group T] [Finite T] (p : ℕ) :
    p ^ autVal T p * autUnit T p = Nat.card (MulAut T) :=
  Nat.ordProj_mul_ordCompl_eq_self (Nat.card (MulAut T)) p

theorem autUnit_coprime (T : Type) [Group T] [Finite T] (p : ℕ) [Fact p.Prime] :
    p.Coprime (autUnit T p) :=
  Nat.coprime_ordCompl Fact.out (Nat.card_pos (α := MulAut T)).ne'

theorem primePower_unit_coprime {T : Type} [Group T] [Finite T] (D : Plan T)
    (p a n : ℕ) [Fact p.Prime] (hu : ¬ p ∣ D.c) :
    Nat.Coprime (autUnit T p * D.c ^ n) (p ^ (a - autVal T p)) := by
  have hp : p.Prime := Fact.out
  have h1 : (autUnit T p).Coprime p := (autUnit_coprime T p).symm
  have h2 : (D.c ^ n).Coprime p := ((hp.coprime_iff_not_dvd.mpr hu).symm).pow_left n
  exact (h1.mul_left h2).pow_right (a - autVal T p)

/-- Lifting division by `p^v` from `ZMod (p^a)` to `ZMod (p^(a - v))`. -/
theorem val_div_pow_mod {p v a k : ℕ} [Fact p.Prime] (hva : v ≤ a) :
    ((((p ^ v * k : ℕ) : ZMod (p ^ a)).val / p ^ v : ℕ) : ZMod (p ^ (a - v))) =
      (k : ZMod (p ^ (a - v))) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ a) := ⟨(pow_pos hp a).ne'⟩
  have hpa : p ^ a = p ^ v * p ^ (a - v) := by
    rw [← pow_add, Nat.add_sub_of_le hva]
  rw [ZMod.val_natCast, hpa, Nat.mul_mod_mul_left,
    Nat.mul_div_cancel_left _ (pow_pos hp v), ZMod.natCast_mod]

/-- Explicit decoder recovering a count modulo `p^(a - v_p(|Aut T|))` solely from
the `2^|R|` signed-filter oracle answers modulo `p^a`. -/
def primePowerDecoder {T : Type} [Group T] [Finite T] (D : Plan T)
    (p a n : ℕ) [Fact p.Prime] (hu : ¬ p ∣ D.c)
    (answers : Finset T → ZMod (p ^ a)) : ZMod (p ^ (a - autVal T p)) :=
  let s : ZMod (p ^ a) :=
    ∑ S ∈ D.R.powerset, (-1 : ZMod (p ^ a)) ^ S.card * answers S
  let u := ZMod.unitOfCoprime (autUnit T p * D.c ^ n)
    (primePower_unit_coprime D p a n hu)
  ((u⁻¹ : (ZMod (p ^ (a - autVal T p)))ˣ) : ZMod (p ^ (a - autVal T p))) *
    ((s.val / p ^ autVal T p : ℕ) : ZMod (p ^ (a - autVal T p)))

/-- Algebraic recovery on any signed filter whose integer sum equals `D.scale n * count`. -/
theorem primePowerDecoder_spec {T : Type} [Group T] [Finite T] (D : Plan T)
    (p a n count : ℕ) [Fact p.Prime] (hu : ¬ p ∣ D.c) (ha : autVal T p ≤ a)
    (ans : Finset T → ℕ)
    (hsum : (∑ S ∈ D.R.powerset, (-1 : ℤ) ^ S.card * (ans S : ℤ)) =
      (D.scale n : ℤ) * (count : ℤ)) :
    primePowerDecoder D p a n hu (fun S => (ans S : ZMod (p ^ a))) =
      (count : ZMod (p ^ (a - autVal T p))) := by
  have hcast :
      (∑ S ∈ D.R.powerset, (-1 : ZMod (p ^ a)) ^ S.card * (ans S : ZMod (p ^ a))) =
        ((p ^ autVal T p * (autUnit T p * D.c ^ n * count) : ℕ) : ZMod (p ^ a)) := by
    have h1 := congrArg (fun z : ℤ => (z : ZMod (p ^ a))) hsum
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast] at h1
    rw [h1, Plan.scale, ← autVal_mul_autUnit T p]
    push_cast
    ring
  unfold primePowerDecoder
  dsimp only
  rw [hcast, val_div_pow_mod ha]
  set u := ZMod.unitOfCoprime (autUnit T p * D.c ^ n) (primePower_unit_coprime D p a n hu)
  have hu_coe : (u : ZMod (p ^ (a - autVal T p))) =
      ((autUnit T p * D.c ^ n : ℕ) : ZMod (p ^ (a - autVal T p))) := rfl
  rw [Nat.cast_mul, ← hu_coe, ← mul_assoc, Units.inv_mul, one_mul]

/-- **Theorem D2 (Network Level):** For any finite group `T`, plan `D : Plan T` with `p ∤ D.c`,
and `a > v_p(|Aut T|)`, the signed filter modulo `p^a` recovers `N.count mod p^(a - v_p(|Aut T|))`
(and hence `mod p`) from either `Hom` (`flag = false`) or `Epi` (`flag = true`) counts mod `p^a`. -/
theorem prime_power_jump_network {I T : Type} [Finite I] [Group T] [Finite T]
    (D : Plan T) (N : Network I) (p a : ℕ) [Fact p.Prime]
    (hu : ¬ p ∣ D.c) (ha : autVal T p < a) (flag : Bool) :
    primePowerDecoder D p a (Nat.card I) hu
      (fun S => (Nat.card (Maps (D.Source N S) T flag) : ZMod (p ^ a))) =
      (N.count : ZMod (p ^ (a - autVal T p))) := by
  apply primePowerDecoder_spec D p a (Nat.card I) N.count hu ha.le
  have h := N.signed_presentation D.maximal D.nc D.balanced D.detects flag
  simpa only [Plan.scale, Nat.cast_mul, Nat.cast_pow] using h

/-- **Theorem D2 (Packet-Level Circuit Reduction):** For any finite group `T`, prime `p`,
plan `D : Plan T` with `p ∤ D.c`, and any `a > v_p(|Aut T|)`, for EVERY Boolean circuit
`C : Paths.Circuit m n` and BOTH `flag : Bool` (`false` = Hom, `true` = Epi):
- every query packet satisfies `Endpoints.small D C` (polynomial bit-length),
- `primePowerDecoder` recovers `C.paths mod p^(a - v_p(|Aut T|))` from the oracle values mod `p^a`,
- and projecting modulo `p` recovers `C.paths mod p`. -/
theorem prime_power_jump {T : Type} [Group T] [Fintype T]
    (D : Plan T) (p a : ℕ) [Fact p.Prime] (hu : ¬ p ∣ D.c) (ha : autVal T p < a)
    {m n : ℕ} (C : Paths.Circuit m n) (flag : Bool) :
    Endpoints.small D C ∧
      primePowerDecoder D p a (wireCount C.encode) hu
        (fun S => (Endpoints.oracle T flag (Endpoints.packet (D.query C.encode S)) : ZMod (p ^ a))) =
        (C.paths : ZMod (p ^ (a - autVal T p))) ∧
      ZMod.castHom (dvd_pow_self p (Nat.sub_ne_zero_of_lt ha)) (ZMod p)
        (primePowerDecoder D p a (wireCount C.encode) hu
          (fun S => (Endpoints.oracle T flag (Endpoints.packet (D.query C.encode S)) : ZMod (p ^ a)))) =
        (C.paths : ZMod p) := by
  have hrec :
      primePowerDecoder D p a (wireCount C.encode) hu
        (fun S => (Endpoints.oracle T flag (Endpoints.packet (D.query C.encode S)) : ZMod (p ^ a))) =
        (C.paths : ZMod (p ^ (a - autVal T p))) := by
    apply primePowerDecoder_spec D p a (wireCount C.encode) C.paths hu ha.le
    have hs := D.signed_cnf C.encode flag
    rw [C.count] at hs
    simpa only [Endpoints.value] using hs
  refine ⟨Endpoints.packet_bound D C, hrec, ?_⟩
  rw [hrec, map_natCast]

/-! ### Concrete Prime-Power Jump Instantiations: `S_3`, `A_4`, and `S_3 × C_3` -/

section ConcreteJumps

/-- Concrete wire target `S_3 = DihedralGroup 3` with `a = sr 0`, `b = sr 1`, `m = 2`, `c = 1`,
and unique pin `R = {r 1}` (giving only 2 queries!). -/
abbrev S3 := DihedralGroup 3

theorem S3_center_trivial (x : S3) (hx : CommutatorNand.Central x) : x = 1 := by
  rcases x with i | i
  · have h := (hx (DihedralGroup.sr 0)).eq
    simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at h
    have hi : (0 : ZMod 3) - i = 0 + i := DihedralGroup.sr.inj h
    fin_cases i
    · rfl
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
  · have h := (hx (DihedralGroup.r 1)).eq
    simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr] at h
    have hi : i + (1 : ZMod 3) = i - 1 := DihedralGroup.sr.inj h
    fin_cases i <;> exact absurd hi (by decide)

theorem S3_commute_sr0_iff (x : S3) :
    Commute (DihedralGroup.sr 0) x ↔ x = DihedralGroup.r 0 ∨ x = DihedralGroup.sr 0 := by
  constructor
  · intro h
    rcases x with i | i
    · left
      have heq := h.eq
      simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr] at heq
      have hi : (0 : ZMod 3) + i = 0 - i := DihedralGroup.sr.inj heq
      fin_cases i
      · rfl
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
    · right
      have heq := h.eq
      simp only [DihedralGroup.sr_mul_sr] at heq
      have hi : i - (0 : ZMod 3) = 0 - i := DihedralGroup.r.inj heq
      fin_cases i
      · rfl
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
  · rintro (rfl | rfl)
    · exact Commute.one_right _
    · exact Commute.refl _

theorem S3_maximal_sr0 : CommutatorNand.Maximal (DihedralGroup.sr (0 : ZMod 3)) := by
  intro t ht hnc u hu
  have ht0 : Commute (DihedralGroup.sr 0) t := (ht _ (Commute.refl _)).symm
  rcases (S3_commute_sr0_iff t).mp ht0 with rfl | rfl
  · exact absurd (fun y => Commute.one_left y) hnc
  · exact hu

theorem S3_not_commute : ¬ Commute (DihedralGroup.sr (0 : ZMod 3)) (DihedralGroup.sr 1) := by
  intro h
  have heq := h.eq
  simp only [DihedralGroup.sr_mul_sr] at heq
  have h1 : (1 : ZMod 3) - 0 = 0 - 1 := DihedralGroup.r.inj heq
  exact absurd h1 (by decide)

theorem S3_wireWeight_eq_one :
    wireWeight (DihedralGroup.sr (0 : ZMod 3)) (DihedralGroup.sr 1) 2 = 1 := by
  have hA : Nat.card (wireA S3 2) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => Subtype.ext ((S3_center_trivial x.val x.property.1).trans
      (S3_center_trivial y.val y.property.1).symm)⟩, ⟨1⟩⟩
  have hB : Nat.card (wireB (DihedralGroup.sr (0 : ZMod 3)) (DihedralGroup.sr 1) 2) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨1⟩⟩
    have hx1 : ∀ z : wireB (DihedralGroup.sr (0 : ZMod 3)) (DihedralGroup.sr 1) 2, z.val = 1 := by
      intro z
      rcases (S3_commute_sr0_iff z.val).mp z.property.1 with h0 | hsr
      · exact h0
      · exfalso
        have hcb : Commute z.val (DihedralGroup.sr 1) := z.property.2.1 _ (Commute.refl _)
        rw [hsr] at hcb
        exact S3_not_commute hcb
    exact (hx1 x).trans (hx1 y).symm
  rw [wireWeight, hA, hB, mul_one]

theorem S3_detects_r1 : Detects ({DihedralGroup.r (1 : ZMod 3)} : Finset S3) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [Finset.mem_singleton.mp ht]
    intro h
    change DihedralGroup.r (1 : ZMod 3) = DihedralGroup.r 0 at h
    exact absurd (DihedralGroup.r.inj h) (by decide)
  · intro K hK hne
    refine ⟨DihedralGroup.r 1, Finset.mem_singleton_self _, ?_⟩
    obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
    rcases hx_eq : x.val with i | i
    · have hi : i ≠ 0 := fun h0 => hx (Subtype.ext (by rw [hx_eq, h0]; rfl))
      fin_cases i
      · exact absurd rfl hi
      · exact hx_eq ▸ x.property
      · have hinv : (DihedralGroup.r (2 : ZMod 3))⁻¹ = DihedralGroup.r 1 := by decide
        rw [← hinv]
        exact K.inv_mem (hx_eq ▸ x.property)
    · have hconj : DihedralGroup.r 1 * x.val * (DihedralGroup.r 1)⁻¹ ∈ K :=
        hK.conj_mem x.val x.property (DihedralGroup.r 1)
      have hprod : (DihedralGroup.r 1 * x.val * (DihedralGroup.r 1)⁻¹) * x.val⁻¹ ∈ K :=
        K.mul_mem hconj (K.inv_mem x.property)
      have hcalc : (DihedralGroup.r (1 : ZMod 3) * DihedralGroup.sr i *
          (DihedralGroup.r 1)⁻¹) * (DihedralGroup.sr i)⁻¹ = DihedralGroup.r 2 := by
        fin_cases i <;> decide
      rw [hx_eq, hcalc] at hprod
      have hinv : (DihedralGroup.r (2 : ZMod 3))⁻¹ = DihedralGroup.r 1 := by decide
      rw [← hinv]
      exact K.inv_mem hprod

theorem S3_aut_card : Nat.card (MulAut S3) = 6 := by
  have hge : 6 ≤ Nat.card (MulAut S3) := by
    have hinj : Function.Injective (MulAut.conj (G := S3)) := by
      intro x y hxy
      have hyx : y⁻¹ * x = 1 := S3_center_trivial (y⁻¹ * x) (fun u => by
        have hgu := congrArg (fun f : MulAut S3 => f u) hxy
        change x * u * x⁻¹ = y * u * y⁻¹ at hgu
        show (y⁻¹ * x) * u = u * (y⁻¹ * x)
        calc (y⁻¹ * x) * u = y⁻¹ * (x * u * x⁻¹) * x := by group
        _ = y⁻¹ * (y * u * y⁻¹) * x := by rw [hgu]
        _ = u * (y⁻¹ * x) := by group)
      exact (inv_mul_eq_one.mp hyx).symm
    have hcard : Nat.card S3 = 6 := by
      rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    rw [← hcard]
    exact Nat.card_le_card_of_injective _ hinj
  have hle : Nat.card (MulAut S3) ≤ 6 := by
    let T3 := {x : S3 // x = DihedralGroup.r 1 ∨ x = DihedralGroup.r 2}
    let T2 := {y : S3 // y = DihedralGroup.sr 0 ∨ y = DihedralGroup.sr 1 ∨ y = DihedralGroup.sr 2}
    have hT3 : ∀ f : MulAut S3, f (DihedralGroup.r 1) = DihedralGroup.r 1 ∨
        f (DihedralGroup.r 1) = DihedralGroup.r 2 := by
      intro f
      have hne : f (DihedralGroup.r 1) ≠ 1 := by
        intro h
        have h1 : DihedralGroup.r (1 : ZMod 3) = 1 := f.injective (h.trans (map_one f).symm)
        exact absurd (DihedralGroup.r.inj h1) (by decide)
      have h3 : (f (DihedralGroup.r 1)) ^ 3 = 1 := by
        rw [← map_pow, show (DihedralGroup.r (1 : ZMod 3)) ^ 3 = 1 by decide, map_one]
      rcases hx : f (DihedralGroup.r 1) with i | i
      · fin_cases i
        · exact absurd hx hne
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exfalso
        rw [hx] at h3
        have : (DihedralGroup.sr i) ^ 3 ≠ 1 := by fin_cases i <;> decide
        exact this h3
    have hT2 : ∀ f : MulAut S3, f (DihedralGroup.sr 0) = DihedralGroup.sr 0 ∨
        f (DihedralGroup.sr 0) = DihedralGroup.sr 1 ∨
        f (DihedralGroup.sr 0) = DihedralGroup.sr 2 := by
      intro f
      have hne : f (DihedralGroup.sr 0) ≠ 1 := by
        intro h
        have h1 : DihedralGroup.sr (0 : ZMod 3) = 1 := f.injective (h.trans (map_one f).symm)
        cases h1
      have h2 : (f (DihedralGroup.sr 0)) ^ 2 = 1 := by
        rw [← map_pow, show (DihedralGroup.sr (0 : ZMod 3)) ^ 2 = 1 by decide, map_one]
      rcases hx : f (DihedralGroup.sr 0) with i | i
      · exfalso
        rw [hx] at h2 hne
        fin_cases i
        · exact hne rfl
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
      · fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    let Φ : MulAut S3 → T3 × T2 := fun f =>
      (⟨f (DihedralGroup.r 1), hT3 f⟩, ⟨f (DihedralGroup.sr 0), hT2 f⟩)
    have hΦ_inj : Function.Injective Φ := by
      intro f g hfg
      have hr : f (DihedralGroup.r 1) = g (DihedralGroup.r 1) :=
        congrArg (fun p : T3 × T2 => p.1.val) hfg
      have hs : f (DihedralGroup.sr 0) = g (DihedralGroup.sr 0) :=
        congrArg (fun p : T3 × T2 => p.2.val) hfg
      apply DFunLike.ext
      intro x
      rcases x with i | i <;> fin_cases i
      · exact (map_one f).trans (map_one g).symm
      · exact hr
      · change f (DihedralGroup.r 1 * DihedralGroup.r 1) = g (DihedralGroup.r 1 * DihedralGroup.r 1)
        rw [map_mul, map_mul, hr]
      · exact hs
      · change f (DihedralGroup.sr (1 : ZMod 3)) = g (DihedralGroup.sr (1 : ZMod 3))
        have hsr1 : DihedralGroup.sr (1 : ZMod 3) = DihedralGroup.sr 0 * DihedralGroup.r 1 := by decide
        rw [hsr1, map_mul, map_mul, hs, hr]
      · change f (DihedralGroup.sr (2 : ZMod 3)) = g (DihedralGroup.sr (2 : ZMod 3))
        have hsr2 : DihedralGroup.sr (2 : ZMod 3) =
            DihedralGroup.sr 0 * (DihedralGroup.r 1 * DihedralGroup.r 1) := by decide
        rw [hsr2, map_mul, map_mul, map_mul, map_mul, hs, hr]
    have hcardT3 : Nat.card T3 = 2 := by
      rw [Nat.card_eq_fintype_card]; decide
    have hcardT2 : Nat.card T2 = 3 := by
      rw [Nat.card_eq_fintype_card]; decide
    have hbound := Nat.card_le_card_of_injective Φ hΦ_inj
    rw [Nat.card_prod, hcardT3, hcardT2] at hbound
    exact hbound
  exact le_antisymm hle hge

theorem S3_autVal_two : autVal S3 2 = 1 := by
  unfold autVal
  rw [S3_aut_card]
  have h6 : (6 : ℕ) = 2 ^ 1 * 3 := by norm_num
  rw [h6, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
    Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by decide)]

theorem S3_autVal_three : autVal S3 3 = 1 := by
  unfold autVal
  rw [S3_aut_card]
  have h6 : (6 : ℕ) = 3 ^ 1 * 2 := by norm_num
  rw [h6, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
    Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by decide)]

/-- Fixed 2-query wire plan for `S_3` (`a = sr 0`, `b = sr 1`, `m = 2`, `c = 1`, `R = {r 1}`). -/
def S3_plan : Plan S3 where
  a := DihedralGroup.sr 0
  b := DihedralGroup.sr 1
  m := 2
  c := 1
  R := {DihedralGroup.r 1}
  maximal := S3_maximal_sr0
  nc := S3_not_commute
  balanced := by
    have h := balanced_of_powers S3_maximal_sr0 S3_not_commute
      (show (DihedralGroup.sr (0 : ZMod 3)) ^ 2 = 1 by decide)
      (show (DihedralGroup.sr (1 : ZMod 3)) ^ 2 = 1 by decide)
    rwa [S3_wireWeight_eq_one] at h
  positive := Nat.one_pos
  detects := S3_detects_r1
  pins := by
    rw [Finset.card_singleton]
    have hne : Nonempty (MinNormal S3) := by
      let A : Set (Subgroup S3) := {H | H.Normal ∧ H ≠ ⊥}
      have hfin : A.Finite := by
        let _ : Finite (Subgroup S3) :=
          Finite.of_injective (fun K : Subgroup S3 => (K : Set S3)) SetLike.coe_injective
        exact Set.toFinite A
      have htop : (⊤ : Subgroup S3) ∈ A := ⟨inferInstance, fun h => by
        have : DihedralGroup.r (1 : ZMod 3) ∈ (⊥ : Subgroup S3) := h ▸ Subgroup.mem_top _
        rw [Subgroup.mem_bot] at this
        exact absurd (DihedralGroup.r.inj this) (by decide)⟩
      obtain ⟨H, hH⟩ := hfin.exists_minimal ⟨⊤, htop⟩
      exact ⟨⟨H, hH⟩⟩
    exact Nat.card_pos

/-- **Corollary (S_3 jump at mod 4):** For every `a ≥ 2` (`mod 4, 8, 16, …`), both `Hom` and
`Epi` into `S_3` modulo `2^a` recover `C.paths mod 2^(a-1)` (and hence `mod 2`) via 2 queries. -/
theorem S3_prime_power_jump_mod4 (a : ℕ) (ha : 2 ≤ a) {m n : ℕ} (C : Paths.Circuit m n)
    (flag : Bool) :
    Endpoints.small S3_plan C ∧
      primePowerDecoder S3_plan 2 a (wireCount C.encode) (by decide)
        (fun S => (Endpoints.oracle S3 flag (Endpoints.packet (S3_plan.query C.encode S)) : ZMod (2 ^ a))) =
        (C.paths : ZMod (2 ^ (a - autVal S3 2))) ∧
      ZMod.castHom (dvd_pow_self 2 (by rw [S3_autVal_two]; omega)) (ZMod 2)
        (primePowerDecoder S3_plan 2 a (wireCount C.encode) (by decide)
          (fun S => (Endpoints.oracle S3 flag (Endpoints.packet (S3_plan.query C.encode S)) : ZMod (2 ^ a)))) =
        (C.paths : ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact prime_power_jump S3_plan 2 a (by decide) (by rw [S3_autVal_two]; omega) C flag

/-- **Corollary (S_3 jump at mod 9):** For every `a ≥ 2` (`mod 9, 27, …`), both `Hom` and
`Epi` into `S_3` modulo `3^a` recover `C.paths mod 3^(a-1)` (and hence `mod 3`) via 2 queries. -/
theorem S3_prime_power_jump_mod9 (a : ℕ) (ha : 2 ≤ a) {m n : ℕ} (C : Paths.Circuit m n)
    (flag : Bool) :
    Endpoints.small S3_plan C ∧
      primePowerDecoder S3_plan 3 a (wireCount C.encode) (by decide)
        (fun S => (Endpoints.oracle S3 flag (Endpoints.packet (S3_plan.query C.encode S)) : ZMod (3 ^ a))) =
        (C.paths : ZMod (3 ^ (a - autVal S3 3))) ∧
      ZMod.castHom (dvd_pow_self 3 (by rw [S3_autVal_three]; omega)) (ZMod 3)
        (primePowerDecoder S3_plan 3 a (wireCount C.encode) (by decide)
          (fun S => (Endpoints.oracle S3 flag (Endpoints.packet (S3_plan.query C.encode S)) : ZMod (3 ^ a)))) =
        (C.paths : ZMod 3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact prime_power_jump S3_plan 3 a (by decide) (by rw [S3_autVal_three]; omega) C flag

/-- **Boundary Proof (`S_3 × C_3` at `p = 3`):** Even though `3 ∣ |Z(S_3 × C_3)|`, the
2-query `S_3` presentations (`m = 2`) have trivial `Hom(-, C_3)` (`b_1(-; F_3) = 0`), so
`h_{S_3 × C_3}(Q_S) = h_{S_3}(Q_S)`, and `h_{S_3 × C_3} mod 3^a` STILL recovers
`C.paths mod 3^(a-1)` (hence `mod 3`) for every `a ≥ 2` (starting at `mod 9`)! -/
theorem S3_query_hom_C3_trivial {I : Type} (N : Network I) (S : Finset S3) :
    Nat.card (S3_plan.Source N S →* Multiplicative (ZMod 3)) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun f g => PresentedGroup.ext fun x => ?_⟩, ⟨1⟩⟩
  have htriv : ∀ (h : S3_plan.Source N S →* Multiplicative (ZMod 3))
      (x : Network.Name I S3), h (PresentedGroup.of x) = 1 := by
    intro h x
    have hpow2 : ∀ y : Multiplicative (ZMod 3), y ^ 2 = 1 → y = 1 := by
      intro y hy
      have hadd : (2 : ℕ) • Multiplicative.toAdd y = 0 := by
        simpa using congrArg Multiplicative.toAdd hy
      have hy0 : Multiplicative.toAdd y = 0 := by
        have h2 : (2 : ZMod 3) * Multiplicative.toAdd y = 0 := by
          simpa [nsmul_eq_mul] using hadd
        have h2ne : (2 : ZMod 3) ≠ 0 := by decide
        exact (mul_eq_zero.mp h2).resolve_left h2ne
      exact Multiplicative.toAdd.injective hy0
    rcases x with t | ⟨i, b⟩
    · -- `t ↦ h (PresentedGroup.of (.inl t))` is a hom `S3 →* C3`, hence trivial!
      have hlaw : ∀ s₁ s₂ : S3,
          h (PresentedGroup.of (Sum.inl (s₁ * s₂))) =
            h (PresentedGroup.of (Sum.inl s₁)) * h (PresentedGroup.of (Sum.inl s₂)) := by
        intro s₁ s₂
        have hrel : (N.law S3_plan.a S3_plan.b S3_plan.m (Sum.inl (s₁, s₂))).raw ∈
            N.queryRels S3_plan.a S3_plan.b S3_plan.m S :=
          Or.inl (Set.mem_range_self (Sum.inl (s₁, s₂)))
        have h1 := congrArg h (PresentedGroup.one_of_mem hrel)
        rw [map_one] at h1
        have hev := Word.eval (h.comp (PresentedGroup.mk _))
          (N.law S3_plan.a S3_plan.b S3_plan.m (Sum.inl (s₁, s₂)))
        rw [MonoidHom.comp_apply] at hev
        rw [hev] at h1
        simpa [Network.law, Network.z, Word.val, PresentedGroup.of, MonoidHom.comp_apply] using h1
      have hsr : ∀ j : ZMod 3, h (PresentedGroup.of (.inl (DihedralGroup.sr j))) = 1 := by
        intro j
        apply hpow2
        have hsq : DihedralGroup.sr j * DihedralGroup.sr j = 1 := by fin_cases j <;> decide
        have h1 := hlaw (DihedralGroup.sr j) (DihedralGroup.sr j)
        rw [hsq] at h1
        have hone : h (PresentedGroup.of (.inl (1 : S3))) = 1 := by
          have := hlaw 1 1
          rw [mul_one] at this
          exact mul_left_cancel (this.symm.trans (mul_one _).symm)
        rw [hone] at h1
        rw [sq, ← h1]
      rcases t with j | j
      · have hprod : DihedralGroup.r j = DihedralGroup.sr 0 * DihedralGroup.sr j := by
          simp [DihedralGroup.sr_mul_sr]
        rw [hprod, hlaw, hsr 0, hsr j, mul_one]
      · exact hsr j
    · apply hpow2
      cases b
      · have hrel : (N.law S3_plan.a S3_plan.b S3_plan.m (.inr (.inr (.inl (i, false, false))))).raw ∈
            N.queryRels S3_plan.a S3_plan.b S3_plan.m S :=
          Or.inl (Set.mem_range_self _)
        have h1 := congrArg h (PresentedGroup.one_of_mem hrel)
        rw [map_one] at h1
        have hev := Word.eval (h.comp (PresentedGroup.mk _))
          (N.law S3_plan.a S3_plan.b S3_plan.m (.inr (.inr (.inl (i, false, false)))))
        rw [MonoidHom.comp_apply] at hev
        rw [hev] at h1
        simp only [Network.law, Network.u, Word.val, S3_plan] at h1
        exact h1
      · have hrel : (N.law S3_plan.a S3_plan.b S3_plan.m (.inr (.inr (.inl (i, false, true))))).raw ∈
            N.queryRels S3_plan.a S3_plan.b S3_plan.m S :=
          Or.inl (Set.mem_range_self _)
        have h1 := congrArg h (PresentedGroup.one_of_mem hrel)
        rw [map_one] at h1
        have hev := Word.eval (h.comp (PresentedGroup.mk _))
          (N.law S3_plan.a S3_plan.b S3_plan.m (.inr (.inr (.inl (i, false, true)))))
        rw [MonoidHom.comp_apply] at hev
        rw [hev] at h1
        simp only [Network.law, Network.v, Word.val, S3_plan] at h1
        exact h1
  exact (htriv f x).trans (htriv g x).symm

/-- `h_{S_3 × C_3}` agrees identically with `h_{S_3}` on the 2-query `S_3` presentations,
hence `h_{S_3 × C_3} mod 3^a` recovers `C.paths mod 3^(a-1)` (and `mod 3`) for every `a ≥ 2`! -/
theorem S3xC3_hom_jump_mod9 (a : ℕ) (ha : 2 ≤ a) {m n : ℕ} (C : Paths.Circuit m n) :
    Endpoints.small S3_plan C ∧
      primePowerDecoder S3_plan 3 a (wireCount C.encode) (by decide)
        (fun S => (Endpoints.oracle (S3 × Multiplicative (ZMod 3)) false
          (Endpoints.packet (S3_plan.query C.encode S)) : ZMod (3 ^ a))) =
        (C.paths : ZMod (3 ^ (a - autVal S3 3))) ∧
      ZMod.castHom (dvd_pow_self 3 (by rw [S3_autVal_three]; omega)) (ZMod 3)
        (primePowerDecoder S3_plan 3 a (wireCount C.encode) (by decide)
          (fun S => (Endpoints.oracle (S3 × Multiplicative (ZMod 3)) false
            (Endpoints.packet (S3_plan.query C.encode S)) : ZMod (3 ^ a)))) =
        (C.paths : ZMod 3) := by
  have hEq : ∀ S,
      Endpoints.oracle (S3 × Multiplicative (ZMod 3)) false
        (Endpoints.packet (S3_plan.query C.encode S)) =
      Endpoints.oracle S3 false (Endpoints.packet (S3_plan.query C.encode S)) := by
    intro S
    rw [Endpoints.value, Endpoints.value, Plan.query_value, Plan.query_value, allMaps, allMaps]
    have eProd :
        (S3_plan.Source (Formula.cnf C.encode).output S →* S3 × Multiplicative (ZMod 3)) ≃
        (S3_plan.Source (Formula.cnf C.encode).output S →* S3) ×
        (S3_plan.Source (Formula.cnf C.encode).output S →* Multiplicative (ZMod 3)) :=
      { toFun := fun f => ((MonoidHom.fst _ _).comp f, (MonoidHom.snd _ _).comp f)
        invFun := fun fg => MonoidHom.prod fg.1 fg.2
        left_inv := fun f => MonoidHom.ext fun x => Prod.ext rfl rfl
        right_inv := fun fg => Prod.ext (MonoidHom.ext fun _ => rfl) (MonoidHom.ext fun _ => rfl) }
    rw [Nat.card_congr eProd, Nat.card_prod, S3_query_hom_C3_trivial, mul_one]
  simpa only [hEq] using S3_prime_power_jump_mod9 a ha C false

/-- Concrete wire target `A_4 = alternatingGroup (Fin 4)` with `m = 3`, `c = 1`, `|Aut A_4| = 24`,
`v_2(|Aut A_4|) = 3`, jumping to `#_2 P`-hard at `mod 16` (`a ≥ 4`). -/
abbrev A4 := alternatingGroup (Fin 4)

private def A4_a : A4 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]
    decide⟩

private def A4_b : A4 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 3, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3)]
    decide⟩

private def A4_pin : A4 := ⁅A4_a, A4_b⁆

/-- Explicit 12-element enumeration of `A_4` as short words in `A4_a` and `A4_b`. -/
private def A4_elem : Fin 12 → A4
  | 0 => 1
  | 1 => A4_a
  | 2 => A4_a ^ 2
  | 3 => A4_b
  | 4 => A4_b ^ 2
  | 5 => A4_a * A4_b
  | 6 => A4_b * A4_a
  | 7 => A4_a ^ 2 * A4_b
  | 8 => A4_a * A4_b ^ 2
  | 9 => A4_b ^ 2 * A4_a
  | 10 => A4_b * A4_a ^ 2
  | 11 => A4_a * A4_b ^ 2 * A4_a

/-- Computable 4-tuple signature of a permutation on `Fin 4`. -/
private def permSig (σ : Equiv.Perm (Fin 4)) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (σ 0, σ 1, σ 2, σ 3)

private theorem permSig_injective : Function.Injective permSig := by
  intro σ τ h
  apply Equiv.ext
  intro i
  have h0 : σ 0 = τ 0 := congrArg Prod.fst h
  have h1 : σ 1 = τ 1 := congrArg (fun p => p.2.1) h
  have h2 : σ 2 = τ 2 := congrArg (fun p => p.2.2.1) h
  have h3 : σ 3 = τ 3 := congrArg (fun p => p.2.2.2) h
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private def A4_sig : Fin 12 → Fin 4 × Fin 4 × Fin 4 × Fin 4
  | 0 => (0, 1, 2, 3)
  | 1 => (1, 2, 0, 3)
  | 2 => (2, 0, 1, 3)
  | 3 => (1, 3, 2, 0)
  | 4 => (3, 0, 2, 1)
  | 5 => (2, 3, 0, 1)
  | 6 => (3, 2, 1, 0)
  | 7 => (0, 3, 1, 2)
  | 8 => (3, 1, 0, 2)
  | 9 => (0, 2, 3, 1)
  | 10 => (2, 1, 3, 0)
  | 11 => (1, 0, 3, 2)

private theorem A4_elem_sig (i : Fin 12) : permSig (A4_elem i).val = A4_sig i := by
  fin_cases i <;>
    simp [A4_elem, A4_sig, A4_a, A4_b, permSig, sq, Equiv.Perm.mul_apply, Equiv.swap_apply_def]

private theorem A4_card_eq_twelve : Nat.card A4 = 12 := by
  have hS4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have hsurj : Function.Surjective (Equiv.Perm.sign (α := Fin 4)) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨Equiv.swap 0 1, Equiv.Perm.sign_swap (by decide)⟩
  have hquot : Nat.card (Equiv.Perm (Fin 4) ⧸ alternatingGroup (Fin 4)) = 2 := by
    have e := QuotientGroup.quotientKerEquivOfSurjective (Equiv.Perm.sign (α := Fin 4)) hsurj
    change Nat.card (Equiv.Perm (Fin 4) ⧸ Equiv.Perm.sign.ker) = 2
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
    decide
  have hlag := Subgroup.card_mul_index (alternatingGroup (Fin 4))
  rw [Subgroup.index_eq_card, hquot, hS4] at hlag
  change Nat.card A4 * 2 = 24 at hlag
  omega

private theorem A4_elem_bijective : Function.Bijective A4_elem := by
  have hinj : Function.Injective A4_elem := by
    intro i j hij
    have hsig : A4_sig i = A4_sig j := by
      rw [← A4_elem_sig i, ← A4_elem_sig j, hij]
    have hdec : ∀ u v : Fin 12, A4_sig u = A4_sig v → u = v := by decide
    exact hdec i j hsig
  have hcard : Nat.card (Fin 12) = Nat.card A4 := by
    rw [Nat.card_fin, A4_card_eq_twelve]
  exact (Nat.bijective_iff_injective_and_card A4_elem).mpr ⟨hinj, hcard⟩

private def A4_equiv : Fin 12 ≃ A4 := Equiv.ofBijective A4_elem A4_elem_bijective

/-- Computable multiplication of `Fin 4` 4-tuples (representing permutation composition). -/
private def sigApply (s : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 4 → Fin 4
  | 0 => s.1
  | 1 => s.2.1
  | 2 => s.2.2.1
  | 3 => s.2.2.2

private def sigMul (s t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (sigApply s t.1, sigApply s t.2.1, sigApply s t.2.2.1, sigApply s t.2.2.2)

private theorem permSig_mul (σ τ : Equiv.Perm (Fin 4)) :
    permSig (σ * τ) = sigMul (permSig σ) (permSig τ) := by
  have hval : ∀ i : Fin 4, sigApply (σ 0, σ 1, σ 2, σ 3) i = σ i := fun i => by
    fin_cases i <;> rfl
  simp only [permSig, sigMul, Equiv.Perm.mul_apply, hval]

private theorem A4_elem_mul_sig (i j : Fin 12) :
    permSig (A4_elem i * A4_elem j).val = sigMul (A4_sig i) (A4_sig j) := by
  change permSig ((A4_elem i).val * (A4_elem j).val) = _
  rw [permSig_mul, A4_elem_sig, A4_elem_sig]

private theorem A4_comm_iff_sig (i j : Fin 12) :
    Commute (A4_elem i) (A4_elem j) ↔ sigMul (A4_sig i) (A4_sig j) = sigMul (A4_sig j) (A4_sig i) := by
  constructor
  · intro h
    have := congrArg (fun x : A4 => permSig x.val) h.eq
    rwa [A4_elem_mul_sig, A4_elem_mul_sig] at this
  · intro h
    change A4_elem i * A4_elem j = A4_elem j * A4_elem i
    apply Subtype.ext
    apply permSig_injective
    rw [A4_elem_mul_sig, A4_elem_mul_sig, h]

theorem A4_center_trivial (x : A4) (hx : CommutatorNand.Central x) : x = 1 := by
  obtain ⟨i, rfl⟩ := A4_equiv.surjective x
  have ha : sigMul (A4_sig i) (A4_sig 1) = sigMul (A4_sig 1) (A4_sig i) :=
    (A4_comm_iff_sig i 1).mp (hx A4_a)
  have hb : sigMul (A4_sig i) (A4_sig 3) = sigMul (A4_sig 3) (A4_sig i) :=
    (A4_comm_iff_sig i 3).mp (hx A4_b)
  have hdec : ∀ k : Fin 12,
      sigMul (A4_sig k) (A4_sig 1) = sigMul (A4_sig 1) (A4_sig k) →
      sigMul (A4_sig k) (A4_sig 3) = sigMul (A4_sig 3) (A4_sig k) → k = 0 := by decide
  rw [hdec i ha hb]
  rfl

theorem A4_maximal_a : CommutatorNand.Maximal A4_a := by
  intro t ht hnc u hu
  obtain ⟨i, rfl⟩ := A4_equiv.surjective t
  have ha : sigMul (A4_sig i) (A4_sig 1) = sigMul (A4_sig 1) (A4_sig i) :=
    (A4_comm_iff_sig i 1).mp (ht A4_a (Commute.refl A4_a))
  have hdec : ∀ k : Fin 12,
      sigMul (A4_sig k) (A4_sig 1) = sigMul (A4_sig 1) (A4_sig k) →
      k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases hdec i ha with rfl | rfl | rfl
  · exact absurd (fun y => Commute.one_left y) hnc
  · exact hu
  · have ha_eq : A4_a = (A4_elem 2) ^ 2 := by
      apply Subtype.ext
      apply permSig_injective
      change permSig (A4_elem 1).val = permSig (A4_elem 2 * A4_elem 2).val
      rw [A4_elem_sig, A4_elem_mul_sig]
      decide
    rw [ha_eq]
    exact hu.pow_left 2

theorem A4_not_commute : ¬ Commute A4_a A4_b := by
  intro h
  have hs := (A4_comm_iff_sig 1 3).mp h
  exact absurd hs (by decide)

theorem A4_wireWeight_eq_one : wireWeight A4_a A4_b 3 = 1 := by
  have hA : Nat.card (wireA A4 3) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => Subtype.ext ((A4_center_trivial x.val x.property.1).trans
      (A4_center_trivial y.val y.property.1).symm)⟩, ⟨1⟩⟩
  have hB : Nat.card (wireB A4_a A4_b 3) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨1⟩⟩
    have hx1 : ∀ z : wireB A4_a A4_b 3, z.val = 1 := by
      intro z
      obtain ⟨i, hi⟩ := A4_equiv.surjective z.val
      have hi' : A4_elem i = z.val := hi
      have ha : sigMul (A4_sig i) (A4_sig 1) = sigMul (A4_sig 1) (A4_sig i) :=
        (A4_comm_iff_sig i 1).mp (hi' ▸ z.property.1.symm)
      have hb : sigMul (A4_sig i) (A4_sig 3) = sigMul (A4_sig 3) (A4_sig i) :=
        (A4_comm_iff_sig i 3).mp (hi' ▸ z.property.2.1 A4_b (Commute.refl A4_b))
      have hdec : ∀ k : Fin 12,
          sigMul (A4_sig k) (A4_sig 1) = sigMul (A4_sig 1) (A4_sig k) →
          sigMul (A4_sig k) (A4_sig 3) = sigMul (A4_sig 3) (A4_sig k) → k = 0 := by decide
      rw [← hi', hdec i ha hb]
      rfl
    exact (hx1 x).trans (hx1 y).symm
  rw [wireWeight, hA, hB, mul_one]

private theorem A4_pin_eq_elem11 : A4_pin = A4_elem 11 := by
  apply Subtype.ext
  apply permSig_injective
  have ha3 : A4_a ^ 3 = 1 := by
    apply Subtype.ext; apply permSig_injective
    change permSig (A4_elem 1 * A4_elem 2).val = permSig (A4_elem 0).val
    rw [A4_elem_mul_sig, A4_elem_sig]; decide
  have hb3 : A4_b ^ 3 = 1 := by
    apply Subtype.ext; apply permSig_injective
    change permSig (A4_elem 3 * A4_elem 4).val = permSig (A4_elem 0).val
    rw [A4_elem_mul_sig, A4_elem_sig]; decide
  have ha_inv : A4_a⁻¹ = A4_a ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', ha3])
  have hb_inv : A4_b⁻¹ = A4_b ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hb3])
  change permSig (A4_a * A4_b * A4_a⁻¹ * A4_b⁻¹).val = permSig (A4_elem 11).val
  rw [ha_inv, hb_inv, A4_elem_sig]
  change permSig ((((A4_elem 1 * A4_elem 3) * A4_elem 2) * A4_elem 4).val) = _
  simp only [Subgroup.coe_mul, permSig_mul, A4_elem_sig]
  decide

theorem A4_detects_pin : Detects ({A4_pin} : Finset A4) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [Finset.mem_singleton.mp ht, A4_pin_eq_elem11]
    intro h
    have := congrArg (fun x : A4 => permSig x.val) h
    change permSig (A4_elem 11).val = permSig (A4_elem 0).val at this
    rw [A4_elem_sig, A4_elem_sig] at this
    exact absurd this (by decide)
  · intro K hK hne
    refine ⟨A4_pin, Finset.mem_singleton_self _, ?_⟩
    rw [A4_pin_eq_elem11]
    obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
    obtain ⟨i, hi⟩ := A4_equiv.surjective x.val
    have hi' : A4_elem i = x.val := hi
    have hine0 : i ≠ 0 := fun h0 => hx (Subtype.ext (by rw [← hi', h0]; rfl))
    have hreach : ∀ k : Fin 12, k ≠ 0 →
        (∃ g gi : Fin 12, sigMul (A4_sig g) (A4_sig gi) = A4_sig 0 ∧
          sigMul (sigMul (A4_sig g) (A4_sig k)) (A4_sig gi) = A4_sig 11) ∨
        (∃ g₁ g₁i ki g₂ g₂i : Fin 12,
          sigMul (A4_sig g₁) (A4_sig g₁i) = A4_sig 0 ∧
          sigMul (A4_sig k) (A4_sig ki) = A4_sig 0 ∧
          sigMul (A4_sig g₂) (A4_sig g₂i) = A4_sig 0 ∧
          sigMul (sigMul (A4_sig g₂)
            (sigMul (sigMul (sigMul (A4_sig g₁) (A4_sig k)) (A4_sig g₁i)) (A4_sig ki)))
            (A4_sig g₂i) = A4_sig 11) := by
      intro k hk
      fin_cases k
      · exact absurd rfl hk
      · exact Or.inr ⟨3, 4, 2, 0, 0, by decide, by decide, by decide, by decide⟩
      · exact Or.inr ⟨3, 4, 1, 1, 2, by decide, by decide, by decide, by decide⟩
      · exact Or.inr ⟨1, 2, 4, 0, 0, by decide, by decide, by decide, by decide⟩
      · exact Or.inr ⟨1, 2, 3, 2, 1, by decide, by decide, by decide, by decide⟩
      · exact Or.inl ⟨1, 2, by decide, by decide⟩
      · exact Or.inl ⟨2, 1, by decide, by decide⟩
      · exact Or.inr ⟨1, 2, 9, 1, 2, by decide, by decide, by decide, by decide⟩
      · exact Or.inr ⟨1, 2, 10, 1, 2, by decide, by decide, by decide, by decide⟩
      · exact Or.inr ⟨1, 2, 7, 2, 1, by decide, by decide, by decide, by decide⟩
      · exact Or.inr ⟨1, 2, 8, 0, 0, by decide, by decide, by decide, by decide⟩
      · exact Or.inl ⟨0, 0, by decide, by decide⟩
    have hmem_i : A4_elem i ∈ K := hi' ▸ x.property
    rcases hreach i hine0 with ⟨g, gi, hggi, hEq⟩ | ⟨g₁, g₁i, ki, g₂, g₂i, hg1, hki, hg2, hEq⟩
    · have hginv : (A4_elem g)⁻¹ = A4_elem gi := inv_eq_of_mul_eq_one_right (by
        apply Subtype.ext; apply permSig_injective
        change permSig (A4_elem g * A4_elem gi).val = permSig (A4_elem 0).val
        rw [A4_elem_mul_sig, A4_elem_sig, hggi])
      have hconj : A4_elem g * A4_elem i * (A4_elem g)⁻¹ ∈ K := hK.conj_mem _ hmem_i (A4_elem g)
      have heq11 : A4_elem g * A4_elem i * (A4_elem g)⁻¹ = A4_elem 11 := by
        rw [hginv]; apply Subtype.ext; apply permSig_injective
        simp only [Subgroup.coe_mul, permSig_mul, A4_elem_sig]
        exact hEq
      rwa [heq11] at hconj
    · have hg1inv : (A4_elem g₁)⁻¹ = A4_elem g₁i := inv_eq_of_mul_eq_one_right (by
        apply Subtype.ext; apply permSig_injective
        change permSig (A4_elem g₁ * A4_elem g₁i).val = permSig (A4_elem 0).val
        rw [A4_elem_mul_sig, A4_elem_sig, hg1])
      have hiinv : (A4_elem i)⁻¹ = A4_elem ki := inv_eq_of_mul_eq_one_right (by
        apply Subtype.ext; apply permSig_injective
        change permSig (A4_elem i * A4_elem ki).val = permSig (A4_elem 0).val
        rw [A4_elem_mul_sig, A4_elem_sig, hki])
      have hg2inv : (A4_elem g₂)⁻¹ = A4_elem g₂i := inv_eq_of_mul_eq_one_right (by
        apply Subtype.ext; apply permSig_injective
        change permSig (A4_elem g₂ * A4_elem g₂i).val = permSig (A4_elem 0).val
        rw [A4_elem_mul_sig, A4_elem_sig, hg2])
      have h1 : A4_elem g₁ * A4_elem i * (A4_elem g₁)⁻¹ * (A4_elem i)⁻¹ ∈ K :=
        K.mul_mem (hK.conj_mem _ hmem_i (A4_elem g₁)) (K.inv_mem hmem_i)
      have h2 := hK.conj_mem _ h1 (A4_elem g₂)
      have heq11 : A4_elem g₂ * (A4_elem g₁ * A4_elem i * (A4_elem g₁)⁻¹ * (A4_elem i)⁻¹) *
          (A4_elem g₂)⁻¹ = A4_elem 11 := by
        rw [hg1inv, hiinv, hg2inv]; apply Subtype.ext; apply permSig_injective
        simp only [Subgroup.coe_mul, permSig_mul, A4_elem_sig]
        exact hEq
      rwa [heq11] at h2

private def isGoodA4Pair (i j : Fin 12) : Bool :=
  let si := A4_sig i
  let sj := A4_sig j
  let id4 := A4_sig 0
  let s12 := sigMul si sj
  decide (sigMul si (sigMul si si) = id4 ∧ si ≠ id4 ∧
    sigMul sj (sigMul sj sj) = id4 ∧ sj ≠ id4 ∧
    sigMul s12 s12 = id4 ∧ s12 ≠ id4)

theorem A4_aut_card : Nat.card (MulAut A4) = 24 := by
  have hge : 24 ≤ Nat.card (MulAut A4) := by
    let conjAct (σ : Equiv.Perm (Fin 4)) : MulAut A4 :=
      { toFun := fun x =>
          ⟨σ * x.val * σ⁻¹, (alternatingGroup.normal (α := Fin 4)).conj_mem x.val x.property σ⟩
        invFun := fun x =>
          ⟨σ⁻¹ * x.val * σ, by
            have := (alternatingGroup.normal (α := Fin 4)).conj_mem x.val x.property σ⁻¹
            simpa using this⟩
        left_inv := fun x => Subtype.ext (by group)
        right_inv := fun x => Subtype.ext (by group)
        map_mul' := fun x y => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
    have hinj : Function.Injective conjAct := by
      intro σ τ hστ
      let ρ := τ⁻¹ * σ
      have hcomm : ∀ x : A4, ρ * x.val = x.val * ρ := by
        intro x
        have hx := congrArg Subtype.val (congrArg (fun f : MulAut A4 => f x) hστ)
        change σ * x.val * σ⁻¹ = τ * x.val * τ⁻¹ at hx
        calc ρ * x.val = τ⁻¹ * (σ * x.val * σ⁻¹) * σ := by simp [ρ, mul_assoc]
        _ = τ⁻¹ * (τ * x.val * τ⁻¹) * σ := by rw [hx]
        _ = x.val * ρ := by simp [ρ, mul_assoc]
      have heval : ∀ (i : Fin 12) (j : Fin 4), (A4_elem i).val j = sigApply (A4_sig i) j := by
        intro i j
        have hsig := A4_elem_sig i
        rw [← hsig]
        fin_cases j <;> rfl
      have hfix : ∀ (i : Fin 12) (k : Fin 4), sigApply (A4_sig i) k = k →
          (∀ j : Fin 4, sigApply (A4_sig i) j = j → j = k) → ρ k = k := by
        intro i k hfk huniq
        apply huniq (ρ k)
        rw [← heval i (ρ k)]
        have hc := Equiv.Perm.ext_iff.mp (hcomm (A4_elem i)) k
        simp only [Equiv.Perm.mul_apply] at hc
        rw [heval i k, hfk] at hc
        exact hc.symm
      have h0 : ρ 0 = 0 := hfix 7 0 (by decide) (by decide)
      have h1 : ρ 1 = 1 := hfix 8 1 (by decide) (by decide)
      have h2 : ρ 2 = 2 := hfix 3 2 (by decide) (by decide)
      have h3 : ρ 3 = 3 := hfix 1 3 (by decide) (by decide)
      have hρ1 : ρ = 1 := by
        apply Equiv.ext
        intro j
        fin_cases j
        · exact h0
        · exact h1
        · exact h2
        · exact h3
      exact (inv_mul_eq_one.mp hρ1).symm
    have hS4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
    rw [← hS4]
    exact Nat.card_le_card_of_injective conjAct hinj
  have hle : Nat.card (MulAut A4) ≤ 24 := by
    let GoodIdx := {p : Fin 12 × Fin 12 // isGoodA4Pair p.1 p.2 = true}
    have ha3 : A4_a ^ 3 = 1 := by
      apply Subtype.ext; apply permSig_injective
      change permSig (A4_elem 1 * A4_elem 2).val = permSig (A4_elem 0).val
      rw [A4_elem_mul_sig, A4_elem_sig]; decide
    have hb3 : A4_b ^ 3 = 1 := by
      apply Subtype.ext; apply permSig_injective
      change permSig (A4_elem 3 * A4_elem 4).val = permSig (A4_elem 0).val
      rw [A4_elem_mul_sig, A4_elem_sig]; decide
    have hab2 : (A4_a * A4_b) ^ 2 = 1 := by
      apply Subtype.ext; apply permSig_injective
      change permSig ((A4_elem 5) * (A4_elem 5)).val = permSig (A4_elem 0).val
      rw [A4_elem_mul_sig, A4_elem_sig]; decide
    have hane : A4_a ≠ 1 := fun h => absurd (congrArg (fun x : A4 => permSig x.val) h) (by
      change permSig (A4_elem 1).val ≠ permSig (A4_elem 0).val
      rw [A4_elem_sig, A4_elem_sig]; decide)
    have hbne : A4_b ≠ 1 := fun h => absurd (congrArg (fun x : A4 => permSig x.val) h) (by
      change permSig (A4_elem 3).val ≠ permSig (A4_elem 0).val
      rw [A4_elem_sig, A4_elem_sig]; decide)
    have habne : A4_a * A4_b ≠ 1 := fun h => absurd (congrArg (fun x : A4 => permSig x.val) h) (by
      change permSig (A4_elem 5).val ≠ permSig (A4_elem 0).val
      rw [A4_elem_sig, A4_elem_sig]; decide)
    have hgood : ∀ f : MulAut A4,
        isGoodA4Pair (A4_equiv.symm (f A4_a)) (A4_equiv.symm (f A4_b)) = true := by
      intro f
      set i := A4_equiv.symm (f A4_a)
      set j := A4_equiv.symm (f A4_b)
      have hi : A4_elem i = f A4_a := A4_equiv.apply_symm_apply (f A4_a)
      have hj : A4_elem j = f A4_b := A4_equiv.apply_symm_apply (f A4_b)
      have h1 : A4_elem i ^ 3 = 1 := by rw [hi, ← map_pow, ha3, map_one]
      have h2 : A4_elem i ≠ 1 := by
        rw [hi]; intro h; exact hane (f.injective (h.trans (map_one f).symm))
      have h3 : A4_elem j ^ 3 = 1 := by rw [hj, ← map_pow, hb3, map_one]
      have h4 : A4_elem j ≠ 1 := by
        rw [hj]; intro h; exact hbne (f.injective (h.trans (map_one f).symm))
      have h5 : (A4_elem i * A4_elem j) ^ 2 = 1 := by
        rw [hi, hj, ← map_mul, ← map_pow, hab2, map_one]
      have h6 : A4_elem i * A4_elem j ≠ 1 := by
        rw [hi, hj, ← map_mul]; intro h; exact habne (f.injective (h.trans (map_one f).symm))
      have hcube : ∀ k : Fin 12, A4_elem k ^ 3 = 1 →
          sigMul (A4_sig k) (sigMul (A4_sig k) (A4_sig k)) = A4_sig 0 := fun k hk => by
        have := congrArg (fun x : A4 => permSig x.val) hk
        change permSig (A4_elem k * (A4_elem k * A4_elem k)).val = permSig (A4_elem 0).val at this
        simpa only [Subgroup.coe_mul, permSig_mul, A4_elem_sig] using this
      have hne_sig : ∀ k : Fin 12, A4_elem k ≠ 1 → A4_sig k ≠ A4_sig 0 := fun k hk hs =>
        hk (Subtype.ext (permSig_injective (by
          change permSig (A4_elem k).val = permSig (A4_elem 0).val
          rw [A4_elem_sig, A4_elem_sig, hs])))
      have hsq : sigMul (sigMul (A4_sig i) (A4_sig j)) (sigMul (A4_sig i) (A4_sig j)) = A4_sig 0 := by
        have := congrArg (fun x : A4 => permSig x.val) h5
        change permSig ((A4_elem i * A4_elem j) * (A4_elem i * A4_elem j)).val =
          permSig (A4_elem 0).val at this
        simpa only [Subgroup.coe_mul, permSig_mul, A4_elem_sig] using this
      have hne_ij : sigMul (A4_sig i) (A4_sig j) ≠ A4_sig 0 := fun hs =>
        h6 (Subtype.ext (permSig_injective (by
          change permSig (A4_elem i * A4_elem j).val = permSig (A4_elem 0).val
          rw [A4_elem_mul_sig, A4_elem_sig, hs])))
      unfold isGoodA4Pair
      exact decide_eq_true ⟨hcube i h1, hne_sig i h2, hcube j h3, hne_sig j h4, hsq, hne_ij⟩
    let Φ : MulAut A4 → GoodIdx := fun f =>
      ⟨(A4_equiv.symm (f A4_a), A4_equiv.symm (f A4_b)), hgood f⟩
    have hgen : Subgroup.closure ({A4_a, A4_b} : Set A4) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨i, rfl⟩ := A4_equiv.surjective x
      have ha : A4_a ∈ Subgroup.closure ({A4_a, A4_b} : Set A4) :=
        Subgroup.subset_closure (Or.inl rfl)
      have hb : A4_b ∈ Subgroup.closure ({A4_a, A4_b} : Set A4) :=
        Subgroup.subset_closure (Or.inr rfl)
      fin_cases i
      · exact Subgroup.one_mem _
      · exact ha
      · exact Subgroup.pow_mem _ ha 2
      · exact hb
      · exact Subgroup.pow_mem _ hb 2
      · exact Subgroup.mul_mem _ ha hb
      · exact Subgroup.mul_mem _ hb ha
      · exact Subgroup.mul_mem _ (Subgroup.pow_mem _ ha 2) hb
      · exact Subgroup.mul_mem _ ha (Subgroup.pow_mem _ hb 2)
      · exact Subgroup.mul_mem _ (Subgroup.pow_mem _ hb 2) ha
      · exact Subgroup.mul_mem _ hb (Subgroup.pow_mem _ ha 2)
      · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ ha (Subgroup.pow_mem _ hb 2)) ha
    have hΦ_inj : Function.Injective Φ := by
      intro f g hfg
      have ha_eq : f A4_a = g A4_a :=
        A4_equiv.symm.injective (congrArg (fun p : GoodIdx => p.val.1) hfg)
      have hb_eq : f A4_b = g A4_b :=
        A4_equiv.symm.injective (congrArg (fun p : GoodIdx => p.val.2) hfg)
      have heqOn : Set.EqOn f.toMonoidHom g.toMonoidHom ({A4_a, A4_b} : Set A4) := by
        rintro x (rfl | rfl)
        · exact ha_eq
        · exact hb_eq
      exact DFunLike.ext _ _ (fun x => DFunLike.congr_fun (MonoidHom.eq_of_eqOn_dense hgen heqOn) x)
    have hcardGood : Nat.card GoodIdx = 24 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      decide
    exact (Nat.card_le_card_of_injective Φ hΦ_inj).trans hcardGood.le
  exact le_antisymm hle hge

theorem A4_autVal_two : autVal A4 2 = 3 := by
  unfold autVal
  rw [A4_aut_card]
  have h24 : (24 : ℕ) = 2 ^ 3 * 3 := by norm_num
  rw [h24, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
    Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by decide)]

/-- Fixed 2-query wire plan for `A_4` (`m = 3`, `c = 1`, `R = {A4_pin}`). -/
def A4_plan : Plan A4 where
  a := A4_a
  b := A4_b
  m := 3
  c := 1
  R := {A4_pin}
  maximal := A4_maximal_a
  nc := A4_not_commute
  balanced := by
    have ha3 : A4_a ^ 3 = 1 := by
      apply Subtype.ext; apply permSig_injective
      change permSig (A4_elem 1 * A4_elem 2).val = permSig (A4_elem 0).val
      rw [A4_elem_mul_sig, A4_elem_sig]; decide
    have hb3 : A4_b ^ 3 = 1 := by
      apply Subtype.ext; apply permSig_injective
      change permSig (A4_elem 3 * A4_elem 4).val = permSig (A4_elem 0).val
      rw [A4_elem_mul_sig, A4_elem_sig]; decide
    have h := balanced_of_powers A4_maximal_a A4_not_commute ha3 hb3
    rwa [A4_wireWeight_eq_one] at h
  positive := Nat.one_pos
  detects := A4_detects_pin
  pins := by
    rw [Finset.card_singleton]
    have hne : Nonempty (MinNormal A4) := by
      let A : Set (Subgroup A4) := {H | H.Normal ∧ H ≠ ⊥}
      have hfin : A.Finite := by
        let _ : Finite (Subgroup A4) :=
          Finite.of_injective (fun K : Subgroup A4 => (K : Set A4)) SetLike.coe_injective
        exact Set.toFinite A
      have htop : (⊤ : Subgroup A4) ∈ A := ⟨inferInstance, fun h => by
        have hmem : A4_a ∈ (⊥ : Subgroup A4) := h ▸ Subgroup.mem_top _
        rw [Subgroup.mem_bot] at hmem
        have hs := congrArg (fun x : A4 => permSig x.val) hmem
        change permSig (A4_elem 1).val = permSig (A4_elem 0).val at hs
        rw [A4_elem_sig, A4_elem_sig] at hs
        exact absurd hs (by decide)⟩
      obtain ⟨H, hH⟩ := hfin.exists_minimal ⟨⊤, htop⟩
      exact ⟨⟨H, hH⟩⟩
    exact Nat.card_pos

/-- **Corollary (A_4 jump at mod 16):** Since `v_2(|Aut A_4|) = 3`, for every `a ≥ 4`
(`mod 16, 32, …`), both `Hom` and `Epi` into `A_4` modulo `2^a` recover `C.paths mod 2^(a-3)`
(and hence `mod 2`) via 2 polynomial-size queries! -/
theorem A4_prime_power_jump_mod16 (a : ℕ) (ha : 4 ≤ a) {m n : ℕ} (C : Paths.Circuit m n)
    (flag : Bool) :
    Endpoints.small A4_plan C ∧
      primePowerDecoder A4_plan 2 a (wireCount C.encode) (by decide)
        (fun S => (Endpoints.oracle A4 flag (Endpoints.packet (A4_plan.query C.encode S)) : ZMod (2 ^ a))) =
        (C.paths : ZMod (2 ^ (a - autVal A4 2))) ∧
      ZMod.castHom (dvd_pow_self 2 (by rw [A4_autVal_two]; omega)) (ZMod 2)
        (primePowerDecoder A4_plan 2 a (wireCount C.encode) (by decide)
          (fun S => (Endpoints.oracle A4 flag (Endpoints.packet (A4_plan.query C.encode S)) : ZMod (2 ^ a)))) =
        (C.paths : ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact prime_power_jump A4_plan 2 a (by decide) (by rw [A4_autVal_two]; omega) C flag

end ConcreteJumps

end PrimePowerJump

/-! ## Section 4: Bounded-Lifting & 1-Cocycle Decomposition (Theorem D1) -/

section BoundedLifting

/-- **Bounded Lifting for Finite `p`-Groups:** For any finite `p`-group `Q` of order `p^r`
and any finitely generated group `P`, `|Hom(P, Q)| ≤ |Hom(P, C_p)|^r`. -/
theorem pgroup_hom_card_le_pow (P : Type) [Group P] [Group.FG P] (p : ℕ) [Fact p.Prime] :
    ∀ (r : ℕ) (Q : Type) [Group Q] [Finite Q],
      Nat.card Q = p ^ r →
      Nat.card (P →* Q) ≤ (Nat.card (P →* Multiplicative (ZMod p))) ^ r := by
  intro r
  induction r with
  | zero =>
    intro Q _ _ hcard
    rw [pow_zero] at hcard ⊢
    have hsub : Subsingleton Q := (Nat.card_eq_one_iff_unique.mp hcard).1
    have hsubHom : Subsingleton (P →* Q) := ⟨fun f g => MonoidHom.ext fun x => Subsingleton.elim _ _⟩
    let _ : Finite (P →* Q) := homFinite
    have : Nat.card (P →* Q) = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hsubHom, ⟨1⟩⟩
    exact this.le
  | succ s ih =>
    intro Q _ _ hcard
    have hp : p.Prime := Fact.out
    have hQpg : IsPGroup p Q := IsPGroup.of_card hcard
    have hQgt1 : 1 < Nat.card Q := by
      rw [hcard]
      exact lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (Nat.succ_ne_zero s) p)
    have : Nontrivial Q := by
      obtain ⟨x, y, hxy⟩ := one_lt_nat_card_iff.mp hQgt1
      exact ⟨⟨x, y, hxy⟩⟩
    have hZne : Subgroup.center Q ≠ ⊥ := (hQpg.bot_lt_center).ne'
    have hZpg : IsPGroup p ↥(Subgroup.center Q) := hQpg.to_subgroup (Subgroup.center Q)
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hZpg
    have hZgt1 : 1 < Nat.card ↥(Subgroup.center Q) := by
      rw [one_lt_nat_card_iff]
      obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hZne
      exact ⟨x, 1, hx⟩
    have hkpos : 0 < k := by
      by_contra hk0
      rw [Nat.eq_zero_of_not_pos hk0, pow_zero] at hk
      omega
    have hpZ : p ∣ Nat.card ↥(Subgroup.center Q) := hk ▸ dvd_pow_self p hkpos.ne'
    obtain ⟨z, hzord⟩ := exists_prime_orderOf_dvd_card' p hpZ
    have hord : orderOf (z : Q) = p := by
      rw [← Subgroup.orderOf_coe] at hzord; exact hzord
    let Z₀ : Subgroup Q := Subgroup.zpowers (z : Q)
    have hZ₀_le : Z₀ ≤ Subgroup.center Q := Subgroup.zpowers_le.mpr z.property
    have hZ₀_norm : Z₀.Normal := Subgroup.normal_of_le_center hZ₀_le
    have hZ₀_card : Nat.card ↥Z₀ = p := by
      rw [Nat.card_zpowers, hord]
    have hQbar_card : Nat.card (Q ⧸ Z₀) = p ^ s := by
      have hlag := Subgroup.card_mul_index Z₀
      rw [Subgroup.index_eq_card, hZ₀_card, hcard, pow_succ'] at hlag
      exact Nat.eq_of_mul_eq_mul_left hp.pos hlag
    -- Build MulEquiv `Multiplicative (ZMod p) ≃* Z₀` from `zmodEmbed hord`.
    have hEmbed_mem : ∀ a : Multiplicative (ZMod p), zmodEmbed hord a ∈ Z₀ := fun a =>
      Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
    let embZ : Multiplicative (ZMod p) →* ↥Z₀ := (zmodEmbed hord).codRestrict Z₀ hEmbed_mem
    have hembZ_inj : Function.Injective embZ := fun a b hab =>
      zmodEmbed_injective hord (congrArg Subtype.val hab)
    have hembZ_bij : Function.Bijective embZ := by
      refine (Nat.bijective_iff_injective_and_card embZ).mpr ⟨hembZ_inj, ?_⟩
      rw [hZ₀_card, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    let eZ : ↥Z₀ ≃* Multiplicative (ZMod p) := (MulEquiv.ofBijective embZ hembZ_bij).symm
    -- Fiber bound over `π : (P →* Q) → (P →* Q ⧸ Z₀)`.
    let π : (P →* Q) → (P →* (Q ⧸ Z₀)) := fun f => (QuotientGroup.mk' Z₀).comp f
    let _ : Finite (P →* Q) := homFinite
    let _ : Finite (P →* (Q ⧸ Z₀)) := homFinite
    let _ : Finite (P →* Multiplicative (ZMod p)) := homFinite
    let _ : Fintype (P →* Q) := Fintype.ofFinite _
    let _ : Fintype (P →* (Q ⧸ Z₀)) := Fintype.ofFinite _
    have hfiber : ∀ g : (P →* (Q ⧸ Z₀)),
        Nat.card {f : P →* Q // π f = g} ≤ Nat.card (P →* Multiplicative (ZMod p)) := by
      intro g
      by_cases hne : Nonempty {f : P →* Q // π f = g}
      · obtain ⟨⟨f₀, hf₀⟩⟩ := hne
        let diff (f : {f : P →* Q // π f = g}) : P →* ↥Z₀ :=
          { toFun := fun x => ⟨f.val x * (f₀ x)⁻¹, by
              rw [← QuotientGroup.eq_one_iff]
              change (QuotientGroup.mk' Z₀) (f.val x * (f₀ x)⁻¹) = 1
              rw [map_mul, map_inv]
              have h1 : (QuotientGroup.mk' Z₀) (f.val x) = g x := DFunLike.congr_fun f.property x
              have h2 : (QuotientGroup.mk' Z₀) (f₀ x) = g x := DFunLike.congr_fun hf₀ x
              rw [h1, h2, mul_inv_cancel]⟩
            map_one' := Subtype.ext (by simp)
            map_mul' := fun x y => Subtype.ext (by
              change f.val (x * y) * (f₀ (x * y))⁻¹ = (f.val x * (f₀ x)⁻¹) * (f.val y * (f₀ y)⁻¹)
              have hmem : f.val y * (f₀ y)⁻¹ ∈ Subgroup.center Q := by
                apply hZ₀_le
                rw [← QuotientGroup.eq_one_iff]
                change (QuotientGroup.mk' Z₀) (f.val y * (f₀ y)⁻¹) = 1
                rw [map_mul, map_inv]
                have h1 : (QuotientGroup.mk' Z₀) (f.val y) = g y := DFunLike.congr_fun f.property y
                have h2 : (QuotientGroup.mk' Z₀) (f₀ y) = g y := DFunLike.congr_fun hf₀ y
                rw [h1, h2, mul_inv_cancel]
              have hcomm : f.val x * (f.val y * (f₀ y)⁻¹) = (f.val y * (f₀ y)⁻¹) * f.val x :=
                (Subgroup.mem_center_iff.mp hmem (f.val x))
              have hcomm2 : (f₀ x)⁻¹ * (f.val y * (f₀ y)⁻¹) = (f.val y * (f₀ y)⁻¹) * (f₀ x)⁻¹ :=
                (Subgroup.mem_center_iff.mp hmem (f₀ x)⁻¹)
              calc
                f.val (x * y) * (f₀ (x * y))⁻¹
                    = f.val x * (f.val y * (f₀ y)⁻¹) * (f₀ x)⁻¹ := by
                      rw [map_mul, map_mul, mul_inv_rev]; simp [mul_assoc]
                _ = (f.val y * (f₀ y)⁻¹) * f.val x * (f₀ x)⁻¹ := by rw [hcomm]
                _ = (f.val y * (f₀ y)⁻¹) * (f.val x * (f₀ x)⁻¹) := by simp [mul_assoc]
                _ = f.val x * ((f.val y * (f₀ y)⁻¹) * (f₀ x)⁻¹) := by
                      rw [← mul_assoc, ← hcomm, mul_assoc]
                _ = f.val x * ((f₀ x)⁻¹ * (f.val y * (f₀ y)⁻¹)) := by rw [← hcomm2]
                _ = (f.val x * (f₀ x)⁻¹) * (f.val y * (f₀ y)⁻¹) := by simp [mul_assoc]) }
        have hdiff_inj : Function.Injective (fun f => eZ.toMonoidHom.comp (diff f)) := by
          intro f₁ f₂ heq
          apply Subtype.ext
          apply MonoidHom.ext
          intro x
          have hx := DFunLike.congr_fun heq x
          have hx' : diff f₁ x = diff f₂ x := eZ.injective hx
          have hval : f₁.val x * (f₀ x)⁻¹ = f₂.val x * (f₀ x)⁻¹ := congrArg Subtype.val hx'
          exact mul_right_cancel hval
        exact Nat.card_le_card_of_injective _ hdiff_inj
      · have : IsEmpty {f : P →* Q // π f = g} := not_nonempty_iff.mp hne
        simp
    -- Sum fiber cardinalities over `g : P →* Q ⧸ Z₀`.
    have hsum : Nat.card (P →* Q) = ∑ g : (P →* (Q ⧸ Z₀)), Nat.card {f : P →* Q // π f = g} := by
      rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π), Nat.card_eq_fintype_card,
        Fintype.card_sigma]
      exact Finset.sum_congr rfl fun g _ => (Nat.card_eq_fintype_card).symm
    calc
      Nat.card (P →* Q)
          = ∑ g : (P →* (Q ⧸ Z₀)), Nat.card {f : P →* Q // π f = g} := hsum
      _ ≤ ∑ _g : (P →* (Q ⧸ Z₀)), Nat.card (P →* Multiplicative (ZMod p)) :=
          Finset.sum_le_sum fun g _ => hfiber g
      _ = Nat.card (P →* (Q ⧸ Z₀)) * Nat.card (P →* Multiplicative (ZMod p)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      _ ≤ (Nat.card (P →* Multiplicative (ZMod p))) ^ s *
            Nat.card (P →* Multiplicative (ZMod p)) :=
          Nat.mul_le_mul_right _ (ih (Q ⧸ Z₀) hQbar_card)
      _ = (Nat.card (P →* Multiplicative (ZMod p))) ^ (s + 1) := by
          rw [pow_succ]

/-- **Theorem D1 (`p`-Group Specialization):** For any nontrivial finite `p`-group `G` of order
`p^r`, any finitely generated group `P`, and any prime-power exponent `a`:
either `p^a ∣ |Hom(P, G)|` (and `p^a ∣ |Epi(P, G)|` when `G` is non-abelian), OR
`|Hom(P, G)| ≤ p^((a - 1) * r)` (bounded by a constant depending only on `G` and `a`). -/
theorem prime_power_p_group_hom_mod_tractable (P G : Type) [Group P] [Group.FG P]
    [Group G] [Finite G] (p r a : ℕ) [Fact p.Prime]
    (hcard : Nat.card G = p ^ r) (hr : 0 < r) :
    (p ^ a ∣ Nat.card (P →* G) ∧ Nat.card (P →* G) % p ^ a = 0 ∧
      ((∃ x y : G, ¬ Commute x y) →
        p ^ a ∣ Nat.card (Maps P G true) ∧ Nat.card (Maps P G true) % p ^ a = 0)) ∨
    Nat.card (P →* G) ≤ p ^ ((a - 1) * r) := by
  have hp : p.Prime := Fact.out
  have hP : IsPGroup p G := IsPGroup.of_card hcard
  have hGgt1 : 1 < Nat.card G := by
    rw [hcard]
    exact lt_of_lt_of_le hp.one_lt (Nat.le_self_pow hr.ne' p)
  have : Nontrivial G := by
    obtain ⟨x, y, hxy⟩ := one_lt_nat_card_iff.mp hGgt1
    exact ⟨⟨x, y, hxy⟩⟩
  have hZne : Subgroup.center G ≠ ⊥ := hP.bot_lt_center.ne'
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hP.to_subgroup (Subgroup.center G))
  have hZgt1 : 1 < Nat.card ↥(Subgroup.center G) := by
    rw [one_lt_nat_card_iff]
    obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hZne
    exact ⟨x, 1, hx⟩
  have hkpos : 0 < k := by
    by_contra hk0
    rw [Nat.eq_zero_of_not_pos hk0, pow_zero] at hk
    omega
  have hpZ : p ∣ Nat.card (Subgroup.center G) := hk ▸ dvd_pow_self p hkpos.ne'
  obtain ⟨b, hb⟩ := card_hom_zmod_eq_pow P p
  by_cases hab : a ≤ b
  · left
    have hpow : p ^ a ≤ Nat.card (P →* Multiplicative (ZMod p)) := by
      rw [hb]
      exact Nat.pow_le_pow_right hp.pos hab
    obtain ⟨hd1, hm1⟩ := central_p_hom_mod_eq_zero P G p a hpZ hpow
    refine ⟨hd1, hm1, fun hna => ?_⟩
    have hd2 : p ^ a ∣ Nat.card (Maps P G true) :=
      (Nat.pow_dvd_pow p hab).trans (hb ▸ nonabelian_pgroup_divides_epi P G p hP hna)
    exact ⟨hd2, Nat.mod_eq_zero_of_dvd hd2⟩
  · right
    have hba : b ≤ a - 1 := by omega
    calc
      Nat.card (P →* G)
          ≤ (Nat.card (P →* Multiplicative (ZMod p))) ^ r := pgroup_hom_card_le_pow P p r G hcard
      _ = (p ^ b) ^ r := by rw [hb]
      _ ≤ (p ^ (a - 1)) ^ r := Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.pos hba) r
      _ = p ^ ((a - 1) * r) := by rw [← pow_mul]

/-- Concrete instantiation for `D_8 = DihedralGroup 4` at `p = 2`: for every `a`, either
`2^a` divides both `h_{D_8}(P)` and `e_{D_8}(P)`, or `h_{D_8}(P) ≤ 2^(3 * (a - 1))`. -/
theorem D8_prime_power_tractable (P : Type) [Group P] [Group.FG P] (a : ℕ) :
    (2 ^ a ∣ Nat.card (P →* DihedralGroup 4) ∧ 2 ^ a ∣ Nat.card (Maps P (DihedralGroup 4) true)) ∨
    Nat.card (P →* DihedralGroup 4) ≤ 2 ^ ((a - 1) * 3) := by
  have hcard : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]; norm_num
  have hna : ∃ x y : DihedralGroup 4, ¬ Commute x y := by
    refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0, fun h => ?_⟩
    have heq : DihedralGroup.sr (-1 : ZMod 4) = DihedralGroup.sr (1 : ZMod 4) := by
      simpa [Commute, SemiconjBy, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] using h
    exact absurd (DihedralGroup.sr.inj heq) (by decide)
  rcases prime_power_p_group_hom_mod_tractable P (DihedralGroup 4) 2 3 a hcard (by decide) with
    ⟨hd, _, hepi⟩ | hle
  · exact Or.inl ⟨hd, (hepi hna).1⟩
  · exact Or.inr hle

/-- Concrete instantiation for `Q_8 = QuaternionGroup 2` at `p = 2`: for every `a`, either
`2^a` divides both `h_{Q_8}(P)` and `e_{Q_8}(P)`, or `h_{Q_8}(P) ≤ 2^(3 * (a - 1))`. -/
theorem Q8_prime_power_tractable (P : Type) [Group P] [Group.FG P] (a : ℕ) :
    (2 ^ a ∣ Nat.card (P →* QuaternionGroup 2) ∧ 2 ^ a ∣ Nat.card (Maps P (QuaternionGroup 2) true)) ∨
    Nat.card (P →* QuaternionGroup 2) ≤ 2 ^ ((a - 1) * 3) := by
  have hcard : Nat.card (QuaternionGroup 2) = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; norm_num
  have hna : ∃ x y : QuaternionGroup 2, ¬ Commute x y := by
    refine ⟨QuaternionGroup.a 1, QuaternionGroup.xa 0, fun h => ?_⟩
    have heq : QuaternionGroup.xa (-1 : ZMod (2 * 2)) = QuaternionGroup.xa (1 : ZMod (2 * 2)) := by
      simpa [Commute, SemiconjBy, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a] using h
    exact absurd (QuaternionGroup.xa.inj heq) (by decide)
  rcases prime_power_p_group_hom_mod_tractable P (QuaternionGroup 2) 2 3 a hcard (by decide) with
    ⟨hd, _, hepi⟩ | hle
  · exact Or.inl ⟨hd, (hepi hna).1⟩
  · exact Or.inr hle

/-! ### 1-Cocycle Fiber Decomposition for Semidirect Products `A ⋊_φ Q` -/

/-- A 1-cocycle `c : P → A` twisted by `φ ∘ ψ : P → MulAut A`. -/
@[ext]
structure Cocycle1 {P A Q : Type*} [Group P] [CommGroup A] [Group Q]
    (φ : Q →* MulAut A) (ψ : P →* Q) where
  toFun : P → A
  map_mul' : ∀ x y : P, toFun (x * y) = toFun x * (φ (ψ x)) (toFun y)

namespace Cocycle1

variable {P A Q : Type*} [Group P] [CommGroup A] [Group Q]
  {φ : Q →* MulAut A} {ψ : P →* Q}

theorem map_one (c : Cocycle1 φ ψ) : c.toFun 1 = 1 := by
  have h := c.map_mul' 1 1
  rw [mul_one, MonoidHom.map_one ψ, MonoidHom.map_one φ, MulAut.one_apply] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

/-- Pointwise multiplication makes `Cocycle1 φ ψ` into an abelian group. -/
instance : CommGroup (Cocycle1 φ ψ) where
  one := ⟨fun _ => 1, fun _ _ => by simp⟩
  mul c₁ c₂ := ⟨fun x => c₁.toFun x * c₂.toFun x, fun x y => by
    rw [c₁.map_mul', c₂.map_mul', map_mul]
    ac_rfl⟩
  inv c := ⟨fun x => (c.toFun x)⁻¹, fun x y => by
    rw [c.map_mul', mul_inv, map_inv]⟩
  mul_assoc a b c := by ext x; exact mul_assoc _ _ _
  one_mul a := by ext x; exact one_mul _
  mul_one a := by ext x; exact mul_one _
  inv_mul_cancel a := by ext x; exact inv_mul_cancel _
  mul_comm a b := by ext x; exact mul_comm _ _

end Cocycle1

/-- Every homomorphism into a semidirect product `A ⋊_φ Q` splits uniquely into a quotient map
`ψ : P →* Q` and a twisted 1-cocycle `c : Cocycle1 φ ψ`. -/
def semidirectHomEquiv {P A Q : Type*} [Group P] [CommGroup A] [Group Q]
    (φ : Q →* MulAut A) :
    (P →* SemidirectProduct A Q φ) ≃ Σ ψ : (P →* Q), Cocycle1 φ ψ where
  toFun f :=
    ⟨SemidirectProduct.rightHom.comp f,
      ⟨fun x => (f x).left, fun x y => by
        have hm := congrArg SemidirectProduct.left (map_mul f x y)
        simp [SemidirectProduct.mul_left, MonoidHom.comp_apply,
          SemidirectProduct.rightHom_eq_right]⟩⟩
  invFun p :=
    { toFun := fun x => ⟨p.2.toFun x, p.1 x⟩
      map_one' := by
        apply SemidirectProduct.ext
        · exact p.2.map_one
        · exact map_one p.1
      map_mul' := fun x y => by
        apply SemidirectProduct.ext
        · exact p.2.map_mul' x y
        · exact map_mul p.1 x y }
  left_inv f := MonoidHom.ext fun x => SemidirectProduct.ext rfl rfl
  right_inv p := by
    rcases p with ⟨ψ, c⟩
    refine Sigma.ext (MonoidHom.ext fun _ => rfl) (heq_of_eq ?_)
    ext x
    rfl

private theorem finite_semidirect {A Q : Type*} [Group A] [Finite A] [Group Q] [Finite Q]
    (φ : Q →* MulAut A) : Finite (SemidirectProduct A Q φ) :=
  Finite.of_injective (fun x : SemidirectProduct A Q φ => (x.left, x.right))
    fun _ _ h => SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Exact fiber-sum identity for `|Hom(P, A ⋊_φ Q)|`. -/
theorem semidirect_hom_fiber_decomposition {P A Q : Type} [Group P] [Group.FG P]
    [CommGroup A] [Finite A] [Group Q] [Finite Q] (φ : Q →* MulAut A) :
    let _ : Finite (P →* Q) := homFinite
    let _ : Fintype (P →* Q) := Fintype.ofFinite _
    Nat.card (P →* SemidirectProduct A Q φ) =
      ∑ ψ : (P →* Q), Nat.card (Cocycle1 φ ψ) := by
  let _ : Finite (SemidirectProduct A Q φ) := finite_semidirect φ
  let _ : Finite (P →* Q) := homFinite
  let _ : Fintype (P →* Q) := Fintype.ofFinite _
  let _ : Finite (P →* SemidirectProduct A Q φ) := homFinite
  have hfinC : ∀ ψ : (P →* Q), Finite (Cocycle1 φ ψ) := fun ψ => by
    apply Finite.of_injective (fun c : Cocycle1 φ ψ =>
      (semidirectHomEquiv φ).symm ⟨ψ, c⟩)
    intro c₁ c₂ h
    have h' := congrArg (semidirectHomEquiv φ) h
    simp only [Equiv.apply_symm_apply] at h'
    exact eq_of_heq (Sigma.mk.inj h').2
  let _ : ∀ ψ : (P →* Q), Fintype (Cocycle1 φ ψ) := fun ψ => Fintype.ofFinite _
  rw [Nat.card_congr (semidirectHomEquiv φ), Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun ψ _ => (Nat.card_eq_fintype_card (α := Cocycle1 (P := P) φ ψ)).symm

/-- **Theorem D1 (General Abelian-by-`p`-Group Bound):** Let `G = A ⋊_φ Q` where `A` is finite
abelian, `Q` is a finite `p`-group of order `p^r`, and `p ∣ |Z(G)|`. Then for EVERY finitely
generated group `P` and EVERY prime-power exponent `a`:
either `p^a ∣ |Hom(P, G)|` (giving `0 mod p^a`), OR `|Hom(P, Q)| ≤ p^((a - 1) * r)` and
`|Hom(P, G)|` decomposes as the sum of at most `p^((a - 1) * r)` finite abelian 1-cocycle group
cardinalities `|Cocycle1 φ ψ|`. -/
theorem central_p_extension_hom_mod_bound {P A Q : Type} [Group P] [Group.FG P]
    [CommGroup A] [Finite A] [Group Q] [Finite Q]
    (φ : Q →* MulAut A) (p r a : ℕ) [Fact p.Prime]
    (hQcard : Nat.card Q = p ^ r)
    (hz : p ∣ Nat.card (Subgroup.center (SemidirectProduct A Q φ))) :
    let _ : Finite (P →* Q) := homFinite
    let _ : Fintype (P →* Q) := Fintype.ofFinite _
    (p ^ a ∣ Nat.card (P →* SemidirectProduct A Q φ) ∧
      Nat.card (P →* SemidirectProduct A Q φ) % p ^ a = 0) ∨
    (Nat.card (P →* Q) ≤ p ^ ((a - 1) * r) ∧
      Nat.card (P →* SemidirectProduct A Q φ) =
        ∑ ψ : (P →* Q), Nat.card (Cocycle1 φ ψ)) := by
  let _ : Finite (SemidirectProduct A Q φ) := finite_semidirect φ
  let _ : Finite (P →* Q) := homFinite
  let _ : Fintype (P →* Q) := Fintype.ofFinite _
  have hp : p.Prime := Fact.out
  obtain ⟨b, hb⟩ := card_hom_zmod_eq_pow P p
  by_cases hab : a ≤ b
  · left
    have hpow : p ^ a ≤ Nat.card (P →* Multiplicative (ZMod p)) := by
      rw [hb]; exact Nat.pow_le_pow_right hp.pos hab
    exact central_p_hom_mod_eq_zero P (SemidirectProduct A Q φ) p a hz hpow
  · right
    have hba : b ≤ a - 1 := by omega
    refine ⟨?_, semidirect_hom_fiber_decomposition φ⟩
    calc
      Nat.card (P →* Q)
          ≤ (Nat.card (P →* Multiplicative (ZMod p))) ^ r := pgroup_hom_card_le_pow P p r Q hQcard
      _ = (p ^ b) ^ r := by rw [hb]
      _ ≤ (p ^ (a - 1)) ^ r := Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.pos hba) r
      _ = p ^ ((a - 1) * r) := by rw [← pow_mul]

/-! ### Explicit `ZMod 3`-Linear Cocycle Kernel for `S_3 = C_3 ⋊ C_2` and `S_3 × C_2` -/

abbrev C2 := Multiplicative (ZMod 2)
abbrev C3 := Multiplicative (ZMod 3)
abbrev S3C2 := S3 × C2

/-- Inversion automorphism of `C_3`. -/
def C3_invAut : MulAut C3 where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv x := inv_inv x
  right_inv x := inv_inv x
  map_mul' x y := mul_inv x y

/-- Action `C_2 →* MulAut C_3` defining `S_3 = C_3 ⋊ C_2`. -/
def S3_act : C2 →* MulAut C3 where
  toFun b := if Multiplicative.toAdd b = 0 then 1 else C3_invAut
  map_one' := by simp
  map_mul' a b := by
    have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hz2 (Multiplicative.toAdd a) with ha | ha <;>
      rcases hz2 (Multiplicative.toAdd b) with hb | hb
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [toAdd_mul, ha, hb, h11, ite_true, h10, ite_false]
      ext x
      exact (inv_inv x).symm

/-- Explicit isomorphism `S_3 ≃* C_3 ⋊ C_2`. -/
def S3_mulEquiv_semidirect : S3 ≃* SemidirectProduct C3 C2 S3_act where
  toFun
    | DihedralGroup.r i => ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 0⟩
    | DihedralGroup.sr i => ⟨Multiplicative.ofAdd (-i), Multiplicative.ofAdd 1⟩
  invFun x :=
    if Multiplicative.toAdd x.right = 0 then
      DihedralGroup.r (Multiplicative.toAdd x.left)
    else
      DihedralGroup.sr (-(Multiplicative.toAdd x.left))
  left_inv x := by
    rcases x with i | i
    · simp
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [h10]
  right_inv x := by
    rcases x with ⟨l, r⟩
    have hz2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
    rcases hz2 (Multiplicative.toAdd r) with hr | hr
    · have hr0 : r = Multiplicative.ofAdd 0 := Multiplicative.toAdd.injective hr
      simp [hr0]
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have hr1 : r = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hr
      simp [hr1, h10]
  map_mul' x y := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases x with i | i <;> rcases y with j | j
    · apply SemidirectProduct.ext
      · change Multiplicative.ofAdd (i + j) =
          Multiplicative.ofAdd i * (S3_act (Multiplicative.ofAdd 0)) (Multiplicative.ofAdd j)
        simp [S3_act, ofAdd_add]
      · simp [DihedralGroup.r_mul_r]
    · apply SemidirectProduct.ext
      · change Multiplicative.ofAdd (-(j - i)) =
          Multiplicative.ofAdd i * (S3_act (Multiplicative.ofAdd 0)) (Multiplicative.ofAdd (-j))
        simp [S3_act, sub_eq_add_neg]
      · change Multiplicative.ofAdd (1 : ZMod 2) =
          Multiplicative.ofAdd 0 * Multiplicative.ofAdd 1
        simp
    · apply SemidirectProduct.ext
      · change Multiplicative.ofAdd (-(i + j)) =
          Multiplicative.ofAdd (-i) * (S3_act (Multiplicative.ofAdd 1)) (Multiplicative.ofAdd j)
        simp [S3_act, h10, C3_invAut, add_comm]
      · simp [DihedralGroup.sr_mul_r]
    · apply SemidirectProduct.ext
      · change Multiplicative.ofAdd (j - i) =
          Multiplicative.ofAdd (-i) * (S3_act (Multiplicative.ofAdd 1)) (Multiplicative.ofAdd (-j))
        simp [S3_act, h10, C3_invAut, sub_eq_add_neg, mul_comm]
      · change Multiplicative.ofAdd (0 : ZMod 2) =
          Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1
        rw [← ofAdd_add, h11]

/-- Free-group lift of a generator assignment `c : X → ZMod 3` twisted by `ψ : PresentedGroup R →* C_2`. -/
def S3_liftFree {X : Type} {R : Set (FreeGroup X)} (ψ : PresentedGroup R →* C2)
    (c : X → ZMod 3) : FreeGroup X →* SemidirectProduct C3 C2 S3_act :=
  FreeGroup.lift fun x => ⟨Multiplicative.ofAdd (c x), ψ (PresentedGroup.of x)⟩

theorem S3_liftFree_right {X : Type} {R : Set (FreeGroup X)} (ψ : PresentedGroup R →* C2)
    (c : X → ZMod 3) (w : FreeGroup X) :
    (S3_liftFree ψ c w).right = ψ (PresentedGroup.mk R w) := by
  have h : SemidirectProduct.rightHom.comp (S3_liftFree ψ c) = ψ.comp (PresentedGroup.mk R) := by
    apply FreeGroup.ext_hom
    intro x
    simp [S3_liftFree, PresentedGroup.of]
  exact DFunLike.congr_fun h w

theorem S3_liftFree_left_add {X : Type} {R : Set (FreeGroup X)} (ψ : PresentedGroup R →* C2)
    (c₁ c₂ : X → ZMod 3) (w : FreeGroup X) :
    Multiplicative.toAdd (S3_liftFree ψ (c₁ + c₂) w).left =
      Multiplicative.toAdd (S3_liftFree ψ c₁ w).left +
      Multiplicative.toAdd (S3_liftFree ψ c₂ w).left := by
  let combine : FreeGroup X →* SemidirectProduct C3 C2 S3_act :=
    { toFun := fun u => ⟨(S3_liftFree ψ c₁ u).left * (S3_liftFree ψ c₂ u).left,
        ψ (PresentedGroup.mk R u)⟩
      map_one' := by
        apply SemidirectProduct.ext <;> simp
      map_mul' := fun u v => by
        apply SemidirectProduct.ext
        · change (S3_liftFree ψ c₁ (u * v)).left * (S3_liftFree ψ c₂ (u * v)).left =
            ((S3_liftFree ψ c₁ u).left * (S3_liftFree ψ c₂ u).left) *
              (S3_act (ψ (PresentedGroup.mk R u)))
                ((S3_liftFree ψ c₁ v).left * (S3_liftFree ψ c₂ v).left)
          rw [map_mul, map_mul, SemidirectProduct.mul_left, SemidirectProduct.mul_left,
            S3_liftFree_right, S3_liftFree_right, map_mul]
          ac_rfl
        · simp }
  have hEq : S3_liftFree ψ (c₁ + c₂) = combine := by
    apply FreeGroup.ext_hom
    intro x
    apply SemidirectProduct.ext
    · simp [S3_liftFree, combine, ofAdd_add]
    · simp [S3_liftFree, combine, PresentedGroup.of]
  have hw := congrArg (fun f : FreeGroup X →* _ => Multiplicative.toAdd (f w).left) hEq
  simpa [combine] using hw

/-- Explicit `ZMod 3`-linear twisted relator map `(X → ZMod 3) →ₗ[ZMod 3] (↥R → ZMod 3)`.
Its kernel is in bijection with the 1-cocycle fiber `Cocycle1 S3_act ψ`! -/
def S3_twistedRelators {X : Type} (R : Set (FreeGroup X)) (ψ : PresentedGroup R →* C2) :
    (X → ZMod 3) →ₗ[ZMod 3] (↥R → ZMod 3) where
  toFun c r := Multiplicative.toAdd (S3_liftFree ψ c r.val).left
  map_add' c₁ c₂ := funext fun r => S3_liftFree_left_add ψ c₁ c₂ r.val
  map_smul' s c := by
    let hadd : AddMonoidHom (X → ZMod 3) (↥R → ZMod 3) :=
      ⟨⟨fun f r => Multiplicative.toAdd (S3_liftFree ψ f r.val).left,
        funext fun r => by
          have h0 : S3_liftFree ψ 0 =
              SemidirectProduct.inr.comp (ψ.comp (PresentedGroup.mk R)) := by
            apply FreeGroup.ext_hom
            intro x
            apply SemidirectProduct.ext <;> simp [S3_liftFree, PresentedGroup.of]
          rw [h0]; simp⟩,
        fun c₁ c₂ => funext fun r => S3_liftFree_left_add ψ c₁ c₂ r.val⟩
    simp only [RingHom.id_apply]
    change hadd (s • c) = s • hadd c
    have hz3 : ∀ u : ZMod 3, u = 0 ∨ u = 1 ∨ u = 2 := by decide
    rcases hz3 s with rfl | rfl | rfl
    · simp
    · simp
    · have h2c : (2 : ZMod 3) • c = c + c := by
        rw [show (2 : ZMod 3) = 1 + 1 by decide, add_smul, one_smul]
      have h2h : (2 : ZMod 3) • hadd c = hadd c + hadd c := by
        rw [show (2 : ZMod 3) = 1 + 1 by decide, add_smul, one_smul]
      rw [h2c, h2h, map_add]

/-- Helper lifting `k ∈ ker (S3_twistedRelators R ψ)` to a homomorphism into `C_3 ⋊ C_2`. -/
private def S3_kerToHom {X : Type} {R : Set (FreeGroup X)} {ψ : PresentedGroup R →* C2}
    (k : LinearMap.ker (S3_twistedRelators R ψ)) :
    PresentedGroup R →* SemidirectProduct C3 C2 S3_act :=
  PresentedGroup.toGroup (by
    intro r hr
    apply SemidirectProduct.ext
    · have hker : S3_twistedRelators R ψ k.val ⟨r, hr⟩ = 0 :=
        congrFun (LinearMap.mem_ker.mp k.property) ⟨r, hr⟩
      exact Multiplicative.toAdd.injective hker
    · change (S3_liftFree ψ k.val r).right = 1
      rw [S3_liftFree_right, PresentedGroup.one_of_mem hr, map_one])

private theorem S3_kerToHom_of {X : Type} {R : Set (FreeGroup X)} {ψ : PresentedGroup R →* C2}
    (k : LinearMap.ker (S3_twistedRelators R ψ)) (x : X) :
    S3_kerToHom k (PresentedGroup.of x) =
      ⟨Multiplicative.ofAdd (k.val x), ψ (PresentedGroup.of x)⟩ := by
  unfold S3_kerToHom
  rw [PresentedGroup.toGroup.of]

private theorem S3_kerToHom_right {X : Type} {R : Set (FreeGroup X)} {ψ : PresentedGroup R →* C2}
    (k : LinearMap.ker (S3_twistedRelators R ψ)) :
    SemidirectProduct.rightHom.comp (S3_kerToHom k) = ψ := by
  apply PresentedGroup.ext
  intro x
  change (S3_kerToHom k (PresentedGroup.of x)).right = ψ (PresentedGroup.of x)
  rw [S3_kerToHom_of]

/-- The 1-cocycle fiber `Cocycle1 S3_act ψ` over `PresentedGroup R` is in exact bijection with
the kernel of the explicit `ZMod 3`-linear system `S3_twistedRelators R ψ`. -/
def S3_cocycle_equiv_ker {X : Type} (R : Set (FreeGroup X)) (ψ : PresentedGroup R →* C2) :
    Cocycle1 S3_act ψ ≃ LinearMap.ker (S3_twistedRelators R ψ) where
  toFun c :=
    ⟨fun x => Multiplicative.toAdd (c.toFun (PresentedGroup.of x)), by
      rw [LinearMap.mem_ker]
      funext r
      change Multiplicative.toAdd (S3_liftFree ψ
        (fun x => Multiplicative.toAdd (c.toFun (PresentedGroup.of x))) r.val).left = 0
      let f : PresentedGroup R →* SemidirectProduct C3 C2 S3_act :=
        (semidirectHomEquiv S3_act).symm ⟨ψ, c⟩
      have hlift : S3_liftFree ψ (fun x => Multiplicative.toAdd (c.toFun (PresentedGroup.of x))) =
          f.comp (PresentedGroup.mk R) := by
        apply FreeGroup.ext_hom
        intro x
        apply SemidirectProduct.ext <;> simp [S3_liftFree, f, semidirectHomEquiv, PresentedGroup.of]
      rw [hlift, MonoidHom.comp_apply, PresentedGroup.one_of_mem r.property, map_one]
      rfl⟩
  invFun k :=
    ⟨fun g => (S3_kerToHom k g).left, fun x y => by
      have hr : (S3_kerToHom k x).right = ψ x := DFunLike.congr_fun (S3_kerToHom_right k) x
      simp [SemidirectProduct.mul_left, hr]⟩
  left_inv c := by
    let k : LinearMap.ker (S3_twistedRelators R ψ) :=
      ⟨fun x => Multiplicative.toAdd (c.toFun (PresentedGroup.of x)), by
        rw [LinearMap.mem_ker]
        funext r
        change Multiplicative.toAdd (S3_liftFree ψ
          (fun x => Multiplicative.toAdd (c.toFun (PresentedGroup.of x))) r.val).left = 0
        let f0 : PresentedGroup R →* SemidirectProduct C3 C2 S3_act :=
          (semidirectHomEquiv S3_act).symm ⟨ψ, c⟩
        have hlift : S3_liftFree ψ (fun x => Multiplicative.toAdd (c.toFun (PresentedGroup.of x))) =
            f0.comp (PresentedGroup.mk R) := by
          apply FreeGroup.ext_hom; intro x
          apply SemidirectProduct.ext <;> simp [S3_liftFree, f0, semidirectHomEquiv, PresentedGroup.of]
        rw [hlift, MonoidHom.comp_apply, PresentedGroup.one_of_mem r.property, map_one]
        rfl⟩
    let f0 : PresentedGroup R →* SemidirectProduct C3 C2 S3_act :=
      (semidirectHomEquiv S3_act).symm ⟨ψ, c⟩
    have hEq : S3_kerToHom k = f0 := by
      apply PresentedGroup.ext
      intro x
      rw [S3_kerToHom_of]
      apply SemidirectProduct.ext <;> simp [k, f0, semidirectHomEquiv]
    ext g
    exact congrArg (fun h : PresentedGroup R →* SemidirectProduct C3 C2 S3_act => (h g).left) hEq
  right_inv k := by
    apply Subtype.ext
    funext x
    change Multiplicative.toAdd (S3_kerToHom k (PresentedGroup.of x)).left = k.val x
    rw [S3_kerToHom_of]
    rfl

private def homEquivRight {P G H : Type*} [Group P] [Group G] [Group H] (e : G ≃* H) :
    (P →* G) ≃ (P →* H) where
  toFun f := e.toMonoidHom.comp f
  invFun g := e.symm.toMonoidHom.comp g
  left_inv f := MonoidHom.ext fun x => e.symm_apply_apply (f x)
  right_inv g := MonoidHom.ext fun x => e.apply_symm_apply (g x)

/-- **Tractability Decomposition for `h_{S_3 × C_2} mod 2^a` (ALL `a ≥ 1`):**
For every finite presentation `P = PresentedGroup R` over a finite alphabet `X` and every `a`:
1. `|Hom(P, C_2)|` divides `|Hom(P, S_3 × C_2)|`;
2. Either `2^a ∣ |Hom(P, S_3 × C_2)|` (giving `0 mod 2^a`), OR
   `|Hom(P, C_2)| ≤ 2^(a - 1)` AND `|Hom(P, S_3 × C_2)|` equals `|Hom(P, C_2)|` times the sum
   over those `≤ 2^(a - 1)` maps `ψ : P →* C_2` of the explicit `ZMod 3`-linear kernel cardinality
   `Nat.card (LinearMap.ker (S3_twistedRelators R ψ))`! -/
theorem S3xC2_hom_tractability_bound {X : Type} [Finite X] (R : Set (FreeGroup X)) (a : ℕ) :
    let P := PresentedGroup R
    let _ : Group.FG P := pres_fg R
    let _ : Finite (P →* C2) := homFinite
    let _ : Fintype (P →* C2) := Fintype.ofFinite _
    Nat.card (P →* C2) ∣ Nat.card (P →* S3C2) ∧
      ((2 ^ a ∣ Nat.card (P →* S3C2) ∧ Nat.card (P →* S3C2) % 2 ^ a = 0) ∨
        (Nat.card (P →* C2) ≤ 2 ^ (a - 1) ∧
          Nat.card (P →* S3C2) =
            Nat.card (P →* C2) *
              ∑ ψ : (P →* C2), Nat.card (LinearMap.ker (S3_twistedRelators R ψ)))) := by
  let P := PresentedGroup R
  let _ : Group.FG P := pres_fg R
  let _ : Finite (P →* C2) := homFinite
  let _ : Fintype (P →* C2) := Fintype.ofFinite _
  have eProd : (P →* S3C2) ≃ (P →* S3) × (P →* C2) :=
    { toFun := fun f => ((MonoidHom.fst _ _).comp f, (MonoidHom.snd _ _).comp f)
      invFun := fun fg => MonoidHom.prod fg.1 fg.2
      left_inv := fun f => MonoidHom.ext fun _ => Prod.ext rfl rfl
      right_inv := fun _ => Prod.ext (MonoidHom.ext fun _ => rfl) (MonoidHom.ext fun _ => rfl) }
  have hprod : Nat.card (P →* S3C2) = Nat.card (P →* C2) * Nat.card (P →* S3) := by
    rw [Nat.card_congr eProd, Nat.card_prod, mul_comm]
  refine ⟨⟨Nat.card (P →* S3), hprod⟩, ?_⟩
  obtain ⟨b, hb⟩ := card_hom_zmod_eq_pow P 2
  by_cases hab : a ≤ b
  · left
    have hd : 2 ^ a ∣ Nat.card (P →* S3C2) := by
      rw [hprod, hb]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hab) _
    exact ⟨hd, Nat.mod_eq_zero_of_dvd hd⟩
  · right
    have hba : b ≤ a - 1 := by omega
    refine ⟨by rw [hb]; exact Nat.pow_le_pow_right (by decide) hba, ?_⟩
    rw [hprod]
    congr 1
    rw [Nat.card_congr (homEquivRight S3_mulEquiv_semidirect),
      semidirect_hom_fiber_decomposition S3_act]
    exact Finset.sum_congr rfl fun ψ _ => Nat.card_congr (S3_cocycle_equiv_ker R ψ)

end BoundedLifting

/-! ## Section 5: The Reverse Separation Theorem at `S_3 × C_2 mod 2^a` (Theorem D3) -/

section ReverseSeparation

private def epiEquivRight {P G H : Type} [Group P] [Group G] [Group H] (e : G ≃* H) :
    Maps P G true ≃ Maps P H true where
  toFun f := ⟨e.toMonoidHom.comp f.val, fun _ => e.surjective.comp (f.property rfl)⟩
  invFun g := ⟨e.symm.toMonoidHom.comp g.val, fun _ => e.symm.surjective.comp (g.property rfl)⟩
  left_inv f := Subtype.ext (MonoidHom.ext fun x => e.symm_apply_apply (f.val x))
  right_inv g := Subtype.ext (MonoidHom.ext fun x => e.apply_symm_apply (g.val x))

/-- Universal image-subgroup partition identity: for any finite group `G` and any finitely
generated group `P`, `|Hom(P, G)| = ∑_{K ≤ G} |Epi(P, K)|`. -/
theorem hom_eq_sum_epi_subgroups (P G : Type) [Group P] [Group.FG P] [Group G] [Finite G] :
    let _ : Finite (Subgroup G) :=
      Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
    let _ : Fintype (Subgroup G) := Fintype.ofFinite _
    Nat.card (P →* G) = ∑ K : Subgroup G, Nat.card (Maps P ↥K true) := by
  let _ : Finite (Subgroup G) :=
    Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
  let _ : Fintype (Subgroup G) := Fintype.ofFinite _
  let _ : Finite (P →* G) := homFinite
  let _ : Fintype (P →* G) := Fintype.ofFinite _
  have hfib : ∀ K : Subgroup G, {f : P →* G // f.range = K} ≃ Maps P ↥K true := fun K =>
    { toFun := fun f =>
        ⟨f.val.codRestrict K (fun x => (SetLike.ext_iff.mp f.property (f.val x)).mp ⟨x, rfl⟩),
         fun _ ⟨y, hy⟩ => by
          have hy' : y ∈ f.val.range := (SetLike.ext_iff.mp f.property y).mpr hy
          obtain ⟨x, hx⟩ := hy'
          exact ⟨x, Subtype.ext hx⟩⟩
      invFun := fun g =>
        ⟨K.subtype.comp g.val, by
          ext y
          constructor
          · rintro ⟨x, rfl⟩
            exact (g.val x).property
          · intro hy
            obtain ⟨x, hx⟩ := g.property rfl ⟨y, hy⟩
            exact ⟨x, congrArg Subtype.val hx⟩⟩
      left_inv := fun f => Subtype.ext (MonoidHom.ext fun _ => rfl)
      right_inv := fun g => Subtype.ext (MonoidHom.ext fun _ => Subtype.ext rfl) }
  have hsum : Nat.card (P →* G) = ∑ K : Subgroup G, Nat.card {f : P →* G // f.range = K} := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun f : P →* G => f.range)),
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun K _ => (Nat.card_eq_fintype_card).symm
  rw [hsum]
  exact Finset.sum_congr rfl fun K _ => Nat.card_congr (hfib K)

/-- Sign homomorphism `S_3 →* C_2` (`r i ↦ 1`, `sr i ↦ -1`). -/
def S3_sign : S3 →* C2 where
  toFun
    | DihedralGroup.r _ => 1
    | DihedralGroup.sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' x y := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases x with i | i <;> rcases y with j | j
    · simp [DihedralGroup.r_mul_r]
    · simp [DihedralGroup.r_mul_sr]
    · simp [DihedralGroup.sr_mul_r]
    · change (1 : C2) = Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1
      rw [← ofAdd_add, h11]
      rfl

/-- Every homomorphism `S_3 →* C_2` is either trivial or `S3_sign`. -/
theorem S3_hom_C2_eq (α : S3 →* C2) : α = 1 ∨ α = S3_sign := by
  have hpow2 : ∀ u : C2, u ^ 2 = 1 := fun u => by
    change Multiplicative.ofAdd ((2 : ℕ) • Multiplicative.toAdd u) = Multiplicative.ofAdd 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hr1 : α (DihedralGroup.r 1) = 1 := by
    have h3 : (α (DihedralGroup.r 1)) ^ 3 = 1 := by
      rw [← map_pow, show (DihedralGroup.r (1 : ZMod 3)) ^ 3 = 1 by decide, map_one]
    have h2 : (α (DihedralGroup.r 1)) ^ 2 = 1 := hpow2 _
    calc
      α (DihedralGroup.r 1) = (α (DihedralGroup.r 1)) ^ 2 * α (DihedralGroup.r 1) := by
        rw [h2, one_mul]
      _ = (α (DihedralGroup.r 1)) ^ 3 := by rw [← pow_succ]
      _ = 1 := h3
  have hval : ∀ (β : S3 →* C2), β (DihedralGroup.r 1) = 1 →
      α (DihedralGroup.sr 0) = β (DihedralGroup.sr 0) → α = β := by
    intro β hβr hsr
    apply MonoidHom.ext
    intro x
    rcases x with i | i <;> fin_cases i
    · exact (map_one α).trans (map_one β).symm
    · exact hr1.trans hβr.symm
    · change α (DihedralGroup.r 1 * DihedralGroup.r 1) = β (DihedralGroup.r 1 * DihedralGroup.r 1)
      rw [map_mul, map_mul, hr1, hβr]
    · exact hsr
    · change α (DihedralGroup.sr (1 : ZMod 3)) = β (DihedralGroup.sr (1 : ZMod 3))
      rw [show DihedralGroup.sr (1 : ZMod 3) = DihedralGroup.sr 0 * DihedralGroup.r 1 by decide,
        map_mul, map_mul, hsr, hr1, hβr]
    · change α (DihedralGroup.sr (2 : ZMod 3)) = β (DihedralGroup.sr (2 : ZMod 3))
      rw [show DihedralGroup.sr (2 : ZMod 3) =
          DihedralGroup.sr 0 * (DihedralGroup.r 1 * DihedralGroup.r 1) by decide,
        map_mul, map_mul, map_mul, map_mul, hsr, hr1, hβr]
  have hz2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases hz2 (Multiplicative.toAdd (α (DihedralGroup.sr 0))) with h0 | h1
  · left
    exact hval 1 rfl (Multiplicative.toAdd.injective h0)
  · right
    exact hval S3_sign rfl (Multiplicative.toAdd.injective h1)

/-- The first `S_3` copy inside `S_3 × C_2`: `S_3 × {1}`. -/
def S3_copy1 : Subgroup S3C2 where
  carrier := {p | p.2 = 1}
  one_mem' := rfl
  mul_mem' := fun ha hb => by change _ * _ = 1; rw [ha, hb, mul_one]
  inv_mem' := fun ha => by change _⁻¹ = 1; rw [ha, inv_one]

/-- The second (diagonal) `S_3` copy inside `S_3 × C_2`: `{(g, S3_sign g) | g ∈ S_3}`. -/
def S3_copy2 : Subgroup S3C2 where
  carrier := {p | p.2 = S3_sign p.1}
  one_mem' := rfl
  mul_mem' := fun ha hb => by change _ * _ = S3_sign (_ * _); rw [map_mul, ha, hb]
  inv_mem' := fun ha => by change _⁻¹ = S3_sign (_⁻¹); rw [map_inv, ha]

def S3_copy1_mulEquiv : ↥S3_copy1 ≃* S3 where
  toFun x := x.val.1
  invFun g := ⟨(g, 1), rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl x.property.symm)
  right_inv _ := rfl
  map_mul' _ _ := rfl

def S3_copy2_mulEquiv : ↥S3_copy2 ≃* S3 where
  toFun x := x.val.1
  invFun g := ⟨(g, S3_sign g), rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl x.property.symm)
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem S3_copy1_ne_copy2 : S3_copy1 ≠ S3_copy2 := by
  intro h
  have hmem : (DihedralGroup.sr (0 : ZMod 3), (1 : C2)) ∈ S3_copy1 := rfl
  rw [h] at hmem
  have h1 : (1 : C2) = Multiplicative.ofAdd 1 := hmem
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

theorem S3_copy1_ne_top : S3_copy1 ≠ ⊤ := by
  intro h
  have hmem : ((1 : S3), Multiplicative.ofAdd (1 : ZMod 2)) ∈ S3_copy1 := h ▸ Subgroup.mem_top _
  exact absurd (congrArg Multiplicative.toAdd hmem) (by decide)

theorem S3_copy2_ne_top : S3_copy2 ≠ ⊤ := by
  intro h
  have hmem : ((1 : S3), Multiplicative.ofAdd (1 : ZMod 2)) ∈ S3_copy2 := h ▸ Subgroup.mem_top _
  exact absurd (congrArg Multiplicative.toAdd hmem) (by decide)

theorem S3_copy1_not_abelian : ¬ (∀ x y : ↥S3_copy1, x * y = y * x) := by
  intro h
  have hcomm := congrArg (fun p : ↥S3_copy1 => p.val.1)
    (h ⟨(DihedralGroup.sr 0, 1), rfl⟩ ⟨(DihedralGroup.sr 1, 1), rfl⟩)
  exact S3_not_commute hcomm

theorem S3_copy2_not_abelian : ¬ (∀ x y : ↥S3_copy2, x * y = y * x) := by
  intro h
  have hcomm := congrArg (fun p : ↥S3_copy2 => p.val.1)
    (h ⟨(DihedralGroup.sr 0, S3_sign (DihedralGroup.sr 0)), rfl⟩
       ⟨(DihedralGroup.sr 1, S3_sign (DihedralGroup.sr 1)), rfl⟩)
  exact S3_not_commute hcomm

/-- Every proper subgroup of `S_3` has order `1, 2, 3`, hence is abelian. -/
theorem S3_proper_subgroup_abelian (H : Subgroup S3) (hH : H ≠ ⊤) :
    ∀ x y : ↥H, x * y = y * x := by
  have hS3 : Nat.card S3 = 6 := by rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  have hdvd : Nat.card ↥H ∣ 6 := hS3 ▸ H.card_subgroup_dvd_card
  have hlt : Nat.card ↥H < 6 := by
    let _ := Fintype.ofFinite ↥H
    rw [Nat.card_eq_fintype_card, ← hS3, Nat.card_eq_fintype_card]
    have hne : ∃ g : S3, g ∉ H := by
      by_contra hall; push Not at hall
      exact hH (eq_top_iff.mpr fun g _ => hall g)
    obtain ⟨g, hg⟩ := hne
    exact Fintype.card_lt_of_injective_of_notMem H.subtype H.subtype_injective
      (b := g) (fun ⟨u, hu⟩ => hg (hu ▸ u.property))
  have hpos : 0 < Nat.card ↥H := Nat.card_pos
  have hcases : Nat.card ↥H = 1 ∨ Nat.card ↥H = 2 ∨ Nat.card ↥H = 3 := by
    have hle : Nat.card ↥H ≤ 5 := by omega
    interval_cases h : Nat.card ↥H <;> simp_all
  rcases hcases with h1 | h2 | h3
  · have hsub : Subsingleton ↥H := (Nat.card_eq_one_iff_unique.mp h1).1
    intro x y; exact Subsingleton.elim _ _
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcyc : IsCyclic ↥H := isCyclic_of_prime_card h2
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    intro x y
    obtain ⟨i, rfl⟩ := hg x
    obtain ⟨j, rfl⟩ := hg y
    exact (Commute.zpow_zpow_self g i j).eq
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hcyc : IsCyclic ↥H := isCyclic_of_prime_card h3
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    intro x y
    obtain ⟨i, rfl⟩ := hg x
    obtain ⟨j, rfl⟩ := hg y
    exact (Commute.zpow_zpow_self g i j).eq

/-- **Subgroup Classification of `S_3 × C_2`:** The ONLY non-abelian proper subgroups of
`S_3 × C_2` are `S3_copy1` and `S3_copy2`. -/
theorem S3xC2_nonabelian_proper_eq (K : Subgroup S3C2) (hK : K ≠ ⊤)
    (hna : ¬ (∀ x y : ↥K, x * y = y * x)) :
    K = S3_copy1 ∨ K = S3_copy2 := by
  let H : Subgroup S3 := K.map (MonoidHom.fst S3 C2)
  have hHtop : H = ⊤ := by
    by_contra hHne
    apply hna
    intro x y
    have hxH : x.val.1 ∈ H := ⟨x.val, x.property, rfl⟩
    have hyH : y.val.1 ∈ H := ⟨y.val, y.property, rfl⟩
    have h1 := congrArg Subtype.val
      (S3_proper_subgroup_abelian H hHne ⟨x.val.1, hxH⟩ ⟨y.val.1, hyH⟩)
    exact Subtype.ext (Prod.ext h1 (mul_comm x.val.2 y.val.2))
  let π : ↥K →* S3 := (MonoidHom.fst S3 C2).comp K.subtype
  have hπ_surj : Function.Surjective π := by
    intro g
    have hg : g ∈ H := hHtop ▸ Subgroup.mem_top g
    obtain ⟨p, hpK, rfl⟩ := hg
    exact ⟨⟨p, hpK⟩, rfl⟩
  have hS3 : Nat.card S3 = 6 := by rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  have hS3C2 : Nat.card S3C2 = 12 := by
    rw [Nat.card_prod, hS3, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hK_dvd : Nat.card ↥K ∣ 12 := hS3C2 ▸ K.card_subgroup_dvd_card
  have hK_lt : Nat.card ↥K < 12 := by
    let _ := Fintype.ofFinite ↥K
    rw [Nat.card_eq_fintype_card, ← hS3C2, Nat.card_eq_fintype_card]
    have hne : ∃ p : S3C2, p ∉ K := by
      by_contra hall; push Not at hall
      exact hK (eq_top_iff.mpr fun p _ => hall p)
    obtain ⟨p, hp⟩ := hne
    exact Fintype.card_lt_of_injective_of_notMem K.subtype K.subtype_injective
      (b := p) (fun ⟨u, hu⟩ => hp (hu ▸ u.property))
  have h6_dvd : 6 ∣ Nat.card ↥K := by
    have e := QuotientGroup.quotientKerEquivOfSurjective π hπ_surj
    have hq : Nat.card (↥K ⧸ π.ker) = 6 := by rw [Nat.card_congr e.toEquiv, hS3]
    have hlag := Subgroup.card_mul_index π.ker
    rw [Subgroup.index_eq_card, hq] at hlag
    exact ⟨Nat.card ↥π.ker, by rw [← hlag, mul_comm]⟩
  have hK_card : Nat.card ↥K = 6 := by
    obtain ⟨m, hm⟩ := h6_dvd
    have hm_pos : 0 < m := by
      have : 0 < Nat.card ↥K := Nat.card_pos
      omega
    have hm_lt : m < 2 := by omega
    have hm1 : m = 1 := by omega
    omega
  have hπ_bij : Function.Bijective π :=
    (Nat.bijective_iff_surjective_and_card π).mpr ⟨hπ_surj, hK_card.trans hS3.symm⟩
  let e : ↥K ≃* S3 := MulEquiv.ofBijective π hπ_bij
  let α : S3 →* C2 := (MonoidHom.snd S3 C2).comp (K.subtype.comp e.symm.toMonoidHom)
  have hK_graph : ∀ p : S3C2, p ∈ K ↔ p.2 = α p.1 := by
    intro p
    constructor
    · intro hpK
      have he : e.symm p.1 = ⟨p, hpK⟩ := e.injective (by simp [e, π])
      change p.2 = ((e.symm p.1).val).2
      rw [he]
    · intro hp2
      have h1 : (e.symm p.1).val.1 = p.1 := e.apply_symm_apply p.1
      have h2 : (e.symm p.1).val.2 = p.2 := hp2.symm
      have hp_eq : p = (e.symm p.1).val := Prod.ext h1.symm h2.symm
      rw [hp_eq]
      exact (e.symm p.1).property
  rcases S3_hom_C2_eq α with hα | hα
  · left
    ext p
    rw [hK_graph p, hα]
    rfl
  · right
    ext p
    rw [hK_graph p, hα]
    rfl

/-- The finset of abelian proper subgroups of a finite group `G`. -/
def abelianProperSubgroups (G : Type) [Group G] [Finite G] : Finset (Subgroup G) :=
  (Abelian.proper G).filter fun K => ∀ x y : ↥K, x * y = y * x

theorem mem_abelianProperSubgroups {G : Type} [Group G] [Finite G] (K : Subgroup G) :
    K ∈ abelianProperSubgroups G ↔ K ≠ ⊤ ∧ ∀ x y : ↥K, x * y = y * x := by
  simp [abelianProperSubgroups]

/-- **Exact Subgroup Identity for `S_3 × C_2`:** For EVERY finitely generated group `P`,
`h_{S_3 × C_2}(P) = e_{S_3 × C_2}(P) + 2 · e_{S_3}(P) + ∑_{K < S_3 × C_2 abelian} e_K(P)`. -/
theorem S3xC2_subgroup_identity (P : Type) [Group P] [Group.FG P] :
    Nat.card (P →* S3C2) =
      Nat.card (Maps P S3C2 true) +
      2 * Nat.card (Maps P S3 true) +
      ∑ K ∈ abelianProperSubgroups S3C2, Nat.card (Maps P ↥K true) := by
  let _ : Finite (Subgroup S3C2) :=
    Finite.of_injective (fun K : Subgroup S3C2 => (K : Set S3C2)) SetLike.coe_injective
  let _ : Fintype (Subgroup S3C2) := Fintype.ofFinite _
  rw [hom_eq_sum_epi_subgroups P S3C2]
  have hunion : (Finset.univ : Finset (Subgroup S3C2)) =
      insert ⊤ (insert S3_copy1 (insert S3_copy2 (abelianProperSubgroups S3C2))) := by
    ext K
    simp only [Finset.mem_univ, Finset.mem_insert, mem_abelianProperSubgroups, true_iff]
    by_cases htop : K = ⊤
    · exact Or.inl htop
    · by_cases hab : ∀ x y : ↥K, x * y = y * x
      · exact Or.inr (Or.inr (Or.inr ⟨htop, hab⟩))
      · rcases S3xC2_nonabelian_proper_eq K htop hab with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
  have h1not : (⊤ : Subgroup S3C2) ∉
      insert S3_copy1 (insert S3_copy2 (abelianProperSubgroups S3C2)) := by
    simp only [Finset.mem_insert, mem_abelianProperSubgroups, not_or]
    exact ⟨S3_copy1_ne_top.symm, S3_copy2_ne_top.symm, fun h => h.1 rfl⟩
  have h2not : S3_copy1 ∉ insert S3_copy2 (abelianProperSubgroups S3C2) := by
    simp only [Finset.mem_insert, mem_abelianProperSubgroups, not_or]
    exact ⟨S3_copy1_ne_copy2, fun h => S3_copy1_not_abelian h.2⟩
  have h3not : S3_copy2 ∉ abelianProperSubgroups S3C2 := by
    rw [mem_abelianProperSubgroups]
    exact fun h => S3_copy2_not_abelian h.2
  rw [hunion, Finset.sum_insert h1not, Finset.sum_insert h2not, Finset.sum_insert h3not]
  have htop_card : Nat.card (Maps P ↥(⊤ : Subgroup S3C2) true) = Nat.card (Maps P S3C2 true) :=
    Nat.card_congr (epiEquivRight Subgroup.topEquiv)
  have hc1_card : Nat.card (Maps P ↥S3_copy1 true) = Nat.card (Maps P S3 true) :=
    Nat.card_congr (epiEquivRight S3_copy1_mulEquiv)
  have hc2_card : Nat.card (Maps P ↥S3_copy2 true) = Nat.card (Maps P S3 true) :=
    Nat.card_congr (epiEquivRight S3_copy2_mulEquiv)
  rw [htop_card, hc1_card, hc2_card]
  omega

/-- Because `r 1 = [sr 0, r 1]` is a commutator in `S_3`, every homomorphism from
`S3_plan.Source N ∅` to an abelian group kills the pin `r 1`, so abelian `Hom` and `Epi`
counts are identical on `S3_plan.Source N ∅` and `S3_plan.Source N {r 1}`! -/
theorem S3_query_abelian_eq {I A : Type} [Group A] (hcomm : ∀ x y : A, x * y = y * x)
    (N : Network I) (flag : Bool) :
    Nat.card (Maps (S3_plan.Source N ∅) A flag) =
      Nat.card (Maps (S3_plan.Source N {DihedralGroup.r 1}) A flag) := by
  have hr_comm : DihedralGroup.r (1 : ZMod 3) =
      ⁅DihedralGroup.sr (0 : ZMod 3), DihedralGroup.r 1⁆ := by decide
  have hkills : ∀ f : Maps (N.Base S3_plan.a S3_plan.b S3_plan.m) A flag,
      f.val (PresentedGroup.of (Sum.inl (DihedralGroup.r 1))) = 1 := by
    intro f
    let τ : S3 →* A := f.val.comp (N.table S3_plan.a S3_plan.b S3_plan.m)
    change τ (DihedralGroup.r 1) = 1
    rw [hr_comm, map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact hcomm _ _
  have e0 := extraEquiv (N.rels S3_plan.a S3_plan.b S3_plan.m) Sum.inl (∅ : Finset S3) A flag
  have e1 := extraEquiv (N.rels S3_plan.a S3_plan.b S3_plan.m) Sum.inl ({DihedralGroup.r 1} : Finset S3) A flag
  have eMid :
      {f : Maps (N.Base S3_plan.a S3_plan.b S3_plan.m) A flag //
        ∀ i ∈ (∅ : Finset S3), f.val (PresentedGroup.of (Sum.inl i)) = 1} ≃
      {f : Maps (N.Base S3_plan.a S3_plan.b S3_plan.m) A flag //
        ∀ i ∈ ({DihedralGroup.r 1} : Finset S3), f.val (PresentedGroup.of (Sum.inl i)) = 1} :=
    Equiv.subtypeEquivRight fun f => by
      simp [hkills f]
  exact Nat.card_congr ((e0.trans eMid).trans e1.symm)

/-- Exact count `|Hom(S3_plan.Source N ∅, C_2)| = 2^(2|I| + 1)`. -/
theorem S3_query_hom_C2_card {I : Type} [Finite I] (N : Network I) :
    Nat.card (S3_plan.Source N ∅ →* C2) = 2 ^ (2 * Nat.card I + 1) := by
  have e0 : (S3_plan.Source N ∅ →* C2) ≃ (N.Base S3_plan.a S3_plan.b S3_plan.m →* C2) := by
    have hsub := extraEquiv (N.rels S3_plan.a S3_plan.b S3_plan.m) Sum.inl (∅ : Finset S3) C2 false
    refine ((Equiv.subtypeUnivEquiv (fun _ h => (Bool.false_ne_true h).elim)).symm.trans
      (hsub.trans ?_))
    refine (Equiv.subtypeUnivEquiv (fun _ _ hi => (Finset.notMem_empty _ hi).elim)).trans
      (Equiv.subtypeUnivEquiv (fun _ h => (Bool.false_ne_true h).elim))
  have hpow2 : ∀ u : C2, u ^ 2 = 1 := fun u => by
    change Multiplicative.ofAdd ((2 : ℕ) • Multiplicative.toAdd u) = Multiplicative.ofAdd 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  let eSplit : (N.Base S3_plan.a S3_plan.b S3_plan.m →* C2) ≃
      (S3 →* C2) × (I → C2) × (I → C2) :=
    { toFun := fun f =>
        (f.comp (N.table S3_plan.a S3_plan.b S3_plan.m),
         fun i => f (PresentedGroup.of (.inr (i, false))),
         fun i => f (PresentedGroup.of (.inr (i, true))))
      invFun := fun ⟨α, u, v⟩ =>
        let g : Network.Name I S3 → C2
          | .inl t => α t
          | .inr (i, false) => u i
          | .inr (i, true) => v i
        PresentedGroup.toGroup (by
          rintro _ ⟨j, rfl⟩
          rw [Word.eval]
          have hlift : (fun x => FreeGroup.lift g (FreeGroup.of x)) = g :=
            funext fun _ => FreeGroup.lift_apply_of
          rw [hlift]
          rcases j with ⟨s, t⟩ | (⟨i, t, _ | _⟩ | (⟨i, (_ | _), (_ | _)⟩ | (e | e)))
          · simp [Network.law, Network.z, Word.val, g, map_mul]
          · by_cases ht : Commute S3_plan.a t <;>
              simp [Network.law, ht, Word.val, commutatorElement_eq_one_iff_commute, Commute.all]
          · by_cases ht : Commute S3_plan.b t <;>
              simp [Network.law, ht, Word.val, commutatorElement_eq_one_iff_commute, Commute.all]
          · simp [Network.law, Network.u, Word.val, S3_plan, g, hpow2]
          · simp [Network.law, Network.v, Word.val, S3_plan, g, hpow2]
          · simp [Network.law, commutatorElement_eq_one_iff_commute, Commute.all]
          · simp [Network.law, Word.val, commutatorElement_eq_one_iff_commute, Commute.all]
          · have hcomm1 : ∀ a b : C2, ⁅a, b⁆ = 1 := fun a b =>
              commutatorElement_eq_one_iff_commute.mpr (Commute.all a b)
            simp [Network.law, Word.val, hcomm1]
          · rcases e with ⟨⟨i, b⟩, _⟩
            cases b <;> simp [Network.law, Word.val, commutatorElement_eq_one_iff_commute, Commute.all])
      left_inv := fun f => by
        apply PresentedGroup.ext
        intro x
        rcases x with t | ⟨i, (_ | _)⟩ <;>
          exact PresentedGroup.toGroup.of _
      right_inv := fun ⟨α, u, v⟩ => by
        refine Prod.ext (MonoidHom.ext fun t => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
        · dsimp only [MonoidHom.comp_apply, Network.table]
          exact PresentedGroup.toGroup.of _
        · exact PresentedGroup.toGroup.of _
        · exact PresentedGroup.toGroup.of _ }
  have hC2card : Nat.card C2 = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hS3C2_hom : Nat.card (S3 →* C2) = 2 := by
    let e2 : (S3 →* C2) ≃ Bool :=
      { toFun := fun α => decide (α = S3_sign)
        invFun := fun b => if b then S3_sign else 1
        left_inv := fun α => by
          have hne : (1 : S3 →* C2) ≠ S3_sign := fun h => by
            have := DFunLike.congr_fun h (DihedralGroup.sr 0)
            exact absurd (congrArg Multiplicative.toAdd this) (by decide)
          rcases S3_hom_C2_eq α with rfl | rfl <;> simp [hne]
        right_inv := fun b => by
          have hne : (1 : S3 →* C2) ≠ S3_sign := fun h => by
            have := DFunLike.congr_fun h (DihedralGroup.sr 0)
            exact absurd (congrArg Multiplicative.toAdd this) (by decide)
          cases b <;> simp [hne] }
    rw [Nat.card_congr e2, Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [Nat.card_congr (e0.trans eSplit), Nat.card_prod, Nat.card_prod, hS3C2_hom,
    Nat.card_fun, hC2card]
  rw [← pow_add, ← two_mul, mul_comm 2 (2 ^ (2 * Nat.card I)), ← pow_succ]

/-- **Exact 2-Query Surjection Identity for `S_3 × C_2`:**
For EVERY Boolean network `N : Network I`, all 13 abelian proper subgroup terms cancel
identically over `ℤ`, leaving the closed-form 2-query identity:
`e_{S_3 × C_2}(Q_∅) - e_{S_3 × C_2}(Q_{r}) = 12 · (4^{|I|} - 1) · N.count`! -/
theorem S3xC2_epi_two_query_identity {I : Type} [Finite I] (N : Network I) :
    (Nat.card (Maps (S3_plan.Source N ∅) S3C2 true) : ℤ) -
      (Nat.card (Maps (S3_plan.Source N {DihedralGroup.r 1}) S3C2 true) : ℤ) =
      (12 * ((4 : ℤ) ^ Nat.card I - 1)) * (N.count : ℤ) := by
  let Q0 := S3_plan.Source N ∅
  let Q1 := S3_plan.Source N {DihedralGroup.r 1}
  let _ : Group.FG Q0 := pres_fg _
  let _ : Group.FG Q1 := pres_fg _
  have hsub0 := congrArg (fun n : ℕ => (n : ℤ)) (S3xC2_subgroup_identity Q0)
  have hsub1 := congrArg (fun n : ℕ => (n : ℤ)) (S3xC2_subgroup_identity Q1)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at hsub0 hsub1
  -- All abelian proper subgroup terms are identical on Q0 and Q1!
  have hab_eq :
      (∑ K ∈ abelianProperSubgroups S3C2, (Nat.card (Maps Q0 ↥K true) : ℤ)) =
      (∑ K ∈ abelianProperSubgroups S3C2, (Nat.card (Maps Q1 ↥K true) : ℤ)) := by
    refine Finset.sum_congr rfl fun K hK => ?_
    have hcomm : ∀ x y : ↥K, x * y = y * x := ((mem_abelianProperSubgroups K).mp hK).2
    rw [S3_query_abelian_eq hcomm N true]
  -- `h_{C_2}(Q0) = h_{C_2}(Q1) = 2^(2|I| + 1)`.
  have hC2_0 : Nat.card (Q0 →* C2) = 2 ^ (2 * Nat.card I + 1) := S3_query_hom_C2_card N
  have hC2_1 : Nat.card (Q1 →* C2) = 2 ^ (2 * Nat.card I + 1) := by
    rw [← allMaps, ← S3_query_abelian_eq (fun x y : C2 => mul_comm x y) N false, allMaps, hC2_0]
  have hprod : ∀ (Q : Type) [Group Q], Nat.card (Q →* S3C2) = Nat.card (Q →* C2) * Nat.card (Q →* S3) :=
    fun Q _ => by
      let e : (Q →* S3C2) ≃ (Q →* C2) × (Q →* S3) :=
        { toFun := fun f => ((MonoidHom.snd _ _).comp f, (MonoidHom.fst _ _).comp f)
          invFun := fun fg => MonoidHom.prod fg.2 fg.1
          left_inv := fun f => MonoidHom.ext fun _ => Prod.ext rfl rfl
          right_inv := fun _ => Prod.ext (MonoidHom.ext fun _ => rfl) (MonoidHom.ext fun _ => rfl) }
      rw [Nat.card_congr e, Nat.card_prod]
  -- Proposition 4.1 (`signed_presentation`) for `S3_plan` gives `h(Q0) - h(Q1) = e(Q0) - e(Q1) = 6 * N.count`.
  have hS3_diff : ∀ flag : Bool,
      (Nat.card (Maps Q0 S3 flag) : ℤ) - (Nat.card (Maps Q1 S3 flag) : ℤ) = 6 * (N.count : ℤ) := by
    intro flag
    have h := N.signed_presentation S3_plan.maximal S3_plan.nc S3_plan.balanced S3_plan.detects flag
    have hpow : S3_plan.R.powerset = {∅, {DihedralGroup.r 1}} := by
      change ({DihedralGroup.r (1 : ZMod 3)} : Finset S3).powerset = _
      ext S
      simp [Finset.mem_powerset, Finset.subset_singleton_iff]
    have hne : (∅ : Finset S3) ≠ {DihedralGroup.r 1} := (Finset.singleton_ne_empty _).symm
    rw [hpow, Finset.sum_pair hne, S3_aut_card] at h
    simpa [S3_plan, Q0, Q1, sub_eq_add_neg] using h
  have hS3_hom : (Nat.card (Q0 →* S3) : ℤ) - (Nat.card (Q1 →* S3) : ℤ) = 6 * (N.count : ℤ) := by
    simpa only [allMaps] using hS3_diff false
  have hS3_epi : (Nat.card (Maps Q0 S3 true) : ℤ) - (Nat.card (Maps Q1 S3 true) : ℤ) =
      6 * (N.count : ℤ) := hS3_diff true
  have hQ0_prod : (Nat.card (Q0 →* S3C2) : ℤ) =
      ((2 : ℤ) ^ (2 * Nat.card I + 1)) * (Nat.card (Q0 →* S3) : ℤ) := by
    rw [hprod Q0, hC2_0, Nat.cast_mul, Nat.cast_pow]; rfl
  have hQ1_prod : (Nat.card (Q1 →* S3C2) : ℤ) =
      ((2 : ℤ) ^ (2 * Nat.card I + 1)) * (Nat.card (Q1 →* S3) : ℤ) := by
    rw [hprod Q1, hC2_1, Nat.cast_mul, Nat.cast_pow]; rfl
  have h4 : ((2 : ℤ) ^ (2 * Nat.card I + 1)) = 2 * (4 : ℤ) ^ Nat.card I := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  calc
    (Nat.card (Maps Q0 S3C2 true) : ℤ) - (Nat.card (Maps Q1 S3C2 true) : ℤ)
        = ((Nat.card (Q0 →* S3C2) : ℤ) - (Nat.card (Q1 →* S3C2) : ℤ)) -
          2 * ((Nat.card (Maps Q0 S3 true) : ℤ) - (Nat.card (Maps Q1 S3 true) : ℤ)) := by
            linarith [hsub0, hsub1, hab_eq]
    _ = (2 * (4 : ℤ) ^ Nat.card I) * ((Nat.card (Q0 →* S3) : ℤ) - (Nat.card (Q1 →* S3) : ℤ)) -
          2 * (6 * (N.count : ℤ)) := by
            rw [hQ0_prod, hQ1_prod, h4, hS3_epi]; ring
    _ = (2 * (4 : ℤ) ^ Nat.card I) * (6 * (N.count : ℤ)) - 2 * (6 * (N.count : ℤ)) := by
            rw [hS3_hom]
    _ = (12 * ((4 : ℤ) ^ Nat.card I - 1)) * (N.count : ℤ) := by ring

/-- Every compiled CNF formula has at least one wire (`start.out`). -/
theorem wireCount_pos {I : Type} [Finite I] (φ : Clauses I) : 0 < wireCount φ := by
  let _ := (Formula.cnf φ).start.fin
  have : Nonempty (Formula.cnf φ).start.W := ⟨(Formula.cnf φ).start.out⟩
  exact Nat.card_pos

/-- For `w ≥ 1`, `3 * (4^w - 1)` is odd, hence coprime to `2^(a - 2)`. -/
theorem S3xC2_unit_coprime (a w : ℕ) (hw : 0 < w) :
    Nat.Coprime (3 * (4 ^ w - 1)) (2 ^ (a - 2)) := by
  have h4ge : 1 ≤ 4 ^ w := Nat.one_le_pow w 4 (by decide)
  have h4even : 2 ∣ 4 ^ w := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
    rw [pow_succ]
    exact dvd_mul_of_dvd_right (by decide : 2 ∣ 4) _
  have hodd : ¬ 2 ∣ (4 ^ w - 1) := by
    intro h2
    have hsum : 2 ∣ ((4 ^ w - 1) + 1) := by rwa [Nat.sub_add_cancel h4ge]
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2).mp hsum
    exact absurd h1 (by decide)
  have hcop1 : Nat.Coprime 3 2 := by decide
  have hcop2 : Nat.Coprime (4 ^ w - 1) 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm
  exact (hcop1.mul_left hcop2).pow_right (a - 2)

/-- Explicit 2-query decoder recovering `C.paths mod 2^(a - 2)` solely from the two
`e_{S_3 × C_2} mod 2^a` oracle answers on `S3_plan.query C.encode ∅` and `{r 1}`! -/
def S3xC2_epiDecoder (a w : ℕ) (hw : 0 < w) (e0 e1 : ZMod (2 ^ a)) : ZMod (2 ^ (a - 2)) :=
  let d : ZMod (2 ^ a) := e0 - e1
  let u := ZMod.unitOfCoprime (3 * (4 ^ w - 1)) (S3xC2_unit_coprime a w hw)
  ((u⁻¹ : (ZMod (2 ^ (a - 2)))ˣ) : ZMod (2 ^ (a - 2))) *
    ((d.val / 2 ^ 2 : ℕ) : ZMod (2 ^ (a - 2)))

/-- **THE HEADLINE REVERSE SEPARATION THEOREM (`S_3 × C_2` at `p = 2`, `m = 2^a`):**
1. **Exact Subgroup Identity:** For every finitely generated group `P`,
   `h_{S_3 × C_2}(P) = e_{S_3 × C_2}(P) + 2 · e_{S_3}(P) + ∑_{K < S_3 × C_2 abelian} e_K(P)`.
2. **Easy Side (`Hom mod 2^a` for ALL `a ≥ 1`):** For every finite presentation
   `P = PresentedGroup R` over a finite alphabet `X`, `|Hom(P, C_2)| ∣ |Hom(P, S_3 × C_2)|`,
   and either `h_{S_3 × C_2}(P) ≡ 0 (mod 2^a)`, OR `|Hom(P, C_2)| ≤ 2^(a - 1)` and
   `h_{S_3 × C_2}(P)` decomposes into `≤ 2^(a - 1)` explicit `ZMod 3`-linear kernel counts!
3. **Hard Side (`Epi mod 2^a` for EVERY `a ≥ 3`, starting at `mod 8`):** For every Boolean
   circuit `C : Paths.Circuit m n`, both `S_3`-plan query packets satisfy `Endpoints.small S3_plan C`,
   and `S3xC2_epiDecoder` takes ONLY the 2 oracle values `e_{S_3 × C_2}(Q_∅) mod 2^a` and
   `e_{S_3 × C_2}(Q_{r}) mod 2^a` and EXACTLY RECOVERS `C.paths mod 2^(a - 2)` (and hence
   `C.paths mod 2`)! -/
theorem reverse_separation_S3xC2 :
    (∀ (P : Type) [Group P] [Group.FG P],
      Nat.card (P →* S3C2) =
        Nat.card (Maps P S3C2 true) +
        2 * Nat.card (Maps P S3 true) +
        ∑ K ∈ abelianProperSubgroups S3C2, Nat.card (Maps P ↥K true)) ∧
    (∀ (X : Type) [Finite X] (R : Set (FreeGroup X)) (a : ℕ),
      let P := PresentedGroup R
      let _ : Group.FG P := pres_fg R
      let _ : Finite (P →* C2) := homFinite
      let _ : Fintype (P →* C2) := Fintype.ofFinite _
      Nat.card (P →* C2) ∣ Nat.card (P →* S3C2) ∧
        ((2 ^ a ∣ Nat.card (P →* S3C2) ∧ Nat.card (P →* S3C2) % 2 ^ a = 0) ∨
          (Nat.card (P →* C2) ≤ 2 ^ (a - 1) ∧
            Nat.card (P →* S3C2) =
              Nat.card (P →* C2) *
                ∑ ψ : (P →* C2), Nat.card (LinearMap.ker (S3_twistedRelators R ψ))))) ∧
    (∀ (a : ℕ) (ha : 3 ≤ a) (m n : ℕ) (C : Paths.Circuit m n),
      Endpoints.small S3_plan C ∧
        S3xC2_epiDecoder a (wireCount C.encode) (wireCount_pos C.encode)
          (Endpoints.oracle S3C2 true (Endpoints.packet (S3_plan.query C.encode ∅)) : ZMod (2 ^ a))
          (Endpoints.oracle S3C2 true
            (Endpoints.packet (S3_plan.query C.encode {DihedralGroup.r 1})) : ZMod (2 ^ a)) =
          (C.paths : ZMod (2 ^ (a - 2))) ∧
        ZMod.castHom (dvd_pow_self 2 (by omega : a - 2 ≠ 0)) (ZMod 2)
          (S3xC2_epiDecoder a (wireCount C.encode) (wireCount_pos C.encode)
            (Endpoints.oracle S3C2 true (Endpoints.packet (S3_plan.query C.encode ∅)) : ZMod (2 ^ a))
            (Endpoints.oracle S3C2 true
              (Endpoints.packet (S3_plan.query C.encode {DihedralGroup.r 1})) : ZMod (2 ^ a))) =
          (C.paths : ZMod 2)) := by
  refine ⟨fun P _ _ => S3xC2_subgroup_identity P,
    fun X _ R a => S3xC2_hom_tractability_bound R a, ?_⟩
  intro a ha m n C
  let _ := (Formula.cnf C.encode).start.fin
  have hwpos : 0 < wireCount C.encode := wireCount_pos C.encode
  have h1le : 1 ≤ 4 ^ wireCount C.encode := Nat.one_le_pow _ 4 (by decide)
  have hdiff_Z :
      (Endpoints.oracle S3C2 true (Endpoints.packet (S3_plan.query C.encode ∅)) : ℤ) -
        (Endpoints.oracle S3C2 true
          (Endpoints.packet (S3_plan.query C.encode {DihedralGroup.r 1})) : ℤ) =
        ((2 ^ 2 * (3 * (4 ^ wireCount C.encode - 1) * C.paths) : ℕ) : ℤ) := by
    rw [Endpoints.value, Endpoints.value, Plan.query_value, Plan.query_value]
    have hid := S3xC2_epi_two_query_identity (Formula.cnf C.encode).output
    rw [Formula.output_count, cnf_count, C.count] at hid
    change _ = _ at hid
    rw [hid]
    have hsub : ((4 ^ wireCount C.encode - 1 : ℕ) : ℤ) = (4 : ℤ) ^ wireCount C.encode - 1 := by
      rw [Nat.cast_sub h1le, Nat.cast_pow]
      rfl
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hsub]
    push_cast
    change 12 * ((4 : ℤ) ^ wireCount C.encode - 1) * (C.paths : ℤ) = _
    ring
  have hdiff_mod :
      (Endpoints.oracle S3C2 true (Endpoints.packet (S3_plan.query C.encode ∅)) : ZMod (2 ^ a)) -
        (Endpoints.oracle S3C2 true
          (Endpoints.packet (S3_plan.query C.encode {DihedralGroup.r 1})) : ZMod (2 ^ a)) =
        ((2 ^ 2 * (3 * (4 ^ wireCount C.encode - 1) * C.paths) : ℕ) : ZMod (2 ^ a)) := by
    have h1 := congrArg (fun z : ℤ => (z : ZMod (2 ^ a))) hdiff_Z
    simpa only [Int.cast_sub, Int.cast_natCast] using h1
  have hrec :
      S3xC2_epiDecoder a (wireCount C.encode) hwpos
        (Endpoints.oracle S3C2 true (Endpoints.packet (S3_plan.query C.encode ∅)) : ZMod (2 ^ a))
        (Endpoints.oracle S3C2 true
          (Endpoints.packet (S3_plan.query C.encode {DihedralGroup.r 1})) : ZMod (2 ^ a)) =
        (C.paths : ZMod (2 ^ (a - 2))) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    unfold S3xC2_epiDecoder
    dsimp only
    rw [hdiff_mod, val_div_pow_mod (p := 2) (v := 2) (a := a) (by omega)]
    set u := ZMod.unitOfCoprime (3 * (4 ^ wireCount C.encode - 1))
      (S3xC2_unit_coprime a (wireCount C.encode) hwpos)
    have hu_coe : (u : ZMod (2 ^ (a - 2))) =
        ((3 * (4 ^ wireCount C.encode - 1) : ℕ) : ZMod (2 ^ (a - 2))) := rfl
    rw [Nat.cast_mul, ← hu_coe, ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨Endpoints.packet_bound S3_plan C, hrec, ?_⟩
  rw [hrec, map_natCast]

end ReverseSeparation

end GroupMaps.PrimePower
end
