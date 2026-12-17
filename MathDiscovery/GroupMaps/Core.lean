import MathDiscovery.GroupMaps.Filter

/-! Adapted from the recovered AgreementPrimes AllOrbit development.
Only the Hom set needs to be finite. We extend the argument to finitely
generated sources, add surjections and identify all terminal groups. -/
noncomputable section
namespace GroupMaps
namespace Orbit

variable {G : Type} [Group G] (A : Subgroup (MulAut G))

def fixed : Subgroup G where
  carrier := {x | ∀ a : A, a.val x = x}
  one_mem' := fun a => map_one a.val
  mul_mem' := by
    intro x y hx hy a
    rw [map_mul, hx a, hy a]
  inv_mem' := by
    intro x hx a
    rw [map_inv, hx a]

variable (P : Type) [Group P]

@[instance_reducible] def post : MulAction A (P →* G) where
  smul a f := (MulEquiv.toMonoidHom a.val).comp f
  one_smul f := by ext x; rfl
  mul_smul a b f := by ext x; rfl

/-- A fixed homomorphism is exactly one whose image lies in the fixed subgroup. -/
theorem fixed_card :
    let _ := post A P
    Nat.card (MulAction.fixedPoints A (P →* G)) = Nat.card (P →* fixed A) := by
  let _ := post A P
  apply Nat.card_congr
  refine {
    toFun := fun f => f.val.codRestrict (fixed A) ?_
    invFun := fun f => ⟨(fixed A).subtype.comp f, ?_⟩
    left_inv := ?_
    right_inv := ?_
  }
  · intro x a
    exact DFunLike.congr_fun (MulAction.mem_fixedPoints.mp f.property a) x
  · apply MulAction.mem_fixedPoints.mpr
    intro a
    exact MonoidHom.ext (fun x => (f x).property a)
  · exact fun f => Subtype.ext (MonoidHom.ext (fun _ => rfl))
  · exact fun f => MonoidHom.ext (fun _ => Subtype.ext rfl)

theorem count [Finite G] [Group.FG P] {p : ℕ} [Fact p.Prime] (hp : IsPGroup p A) :
    (Nat.card (P →* G) : ZMod p) = (Nat.card (P →* fixed A) : ZMod p) := by
  let _ := post A P
  let _ : Finite (P →* G) :=
    homFinite
  have he : Nat.card (MulAction.fixedPoints A (P →* G)) = Nat.card (P →* fixed A) :=
    fixed_card A P
  rw [ZMod.natCast_eq_natCast_iff, ← he]
  exact hp.card_modEq_card_fixedPoints (P →* G)

theorem smaller [Finite G] (a : MulAut G) (ha : a ≠ 1) :
    Nat.card (fixed (Subgroup.zpowers a)) < Nat.card G := by
  let _ : Fintype G := Fintype.ofFinite G
  let K := fixed (Subgroup.zpowers a)
  let _ : Fintype K := Fintype.ofFinite K
  have ne : ∃ x, a x ≠ x := by
    by_contra! h
    exact ha (DFunLike.ext _ _ h)
  obtain ⟨x,hx⟩ := ne
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_of_notMem K.subtype K.subtype_injective (b := x)
  rintro ⟨u,rfl⟩
  exact hx (u.property ⟨a,Subgroup.mem_zpowers a⟩)

end Orbit

theorem reduce_once (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (h : p ∣ Nat.card (MulAut G)) :
    ∃ K : Subgroup G, Nat.card K < Nat.card G ∧
      ∀ (P : Type) [Group P] [Group.FG P],
        (Nat.card (P →* G) : ZMod p) = (Nat.card (P →* K) : ZMod p) := by
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p h
  have ne : a ≠ 1 := fun he =>
    (Fact.out : p.Prime).ne_one (ha.symm.trans (orderOf_eq_one_iff.mpr he))
  have card : Nat.card (Subgroup.zpowers a) = p ^ 1 := by
    rw [Nat.card_zpowers, ha, pow_one]
  exact ⟨Orbit.fixed (Subgroup.zpowers a), Orbit.smaller a ne,
    fun P _ _ => Orbit.count _ P (IsPGroup.of_card card)⟩

theorem reduce_rigid (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    ∃ (H : Type) (_ : Group H) (_ : Finite H), Nat.card H ∣ Nat.card G ∧
      ¬ p ∣ Nat.card (MulAut H) ∧ ∀ (P : Type) [Group P] [Group.FG P],
        (Nat.card (P →* G) : ZMod p) = (Nat.card (P →* H) : ZMod p) := by
  induction n : Nat.card G using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases h : p ∣ Nat.card (MulAut G)
    · obtain ⟨K,small,hK⟩ := reduce_once G p h
      obtain ⟨H, gH, fH, dvd, rigid, eq⟩ := ih _ (small.trans_eq n) (↥K) rfl
      exact ⟨H,gH,fH,dvd.trans (n ▸ K.card_subgroup_dvd_card),rigid,
        fun P _ _ => (hK P).trans (eq P)⟩
    · exact ⟨G,inferInstance,inferInstance,dvd_of_eq n,h,fun _ _ _ => rfl⟩


namespace Orbit
variable {G : Type} [Group G] (A : Subgroup (MulAut G)) (P : Type) [Group P]

@[instance_reducible] def postOnto : MulAction A (Maps P G true) where
  smul a f := ⟨a.val.toMonoidHom.comp f.val,fun _ => a.val.surjective.comp (f.property rfl)⟩
  one_smul _ := Subtype.ext (MonoidHom.ext fun _ => rfl)
  mul_smul _ _ _ := Subtype.ext (MonoidHom.ext fun _ => rfl)

theorem epi_vanish [Finite G] [Group.FG P] {p : ℕ} [Fact p.Prime]
    (hp : p ∣ Nat.card (MulAut G)) : (Nat.card (Maps P G true) : ZMod p) = 0 := by
  let _ : Finite (P →* G) := homFinite
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p hp
  let K := Subgroup.zpowers a
  have hk : IsPGroup p K :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers,ha,pow_one])
  let _ := postOnto K P
  have h : IsEmpty (MulAction.fixedPoints K (Maps P G true)) := by
    refine ⟨fun f => ?_⟩
    have he := MulAction.mem_fixedPoints.mp f.property (⟨a,Subgroup.mem_zpowers a⟩ : K)
    have ea : a = 1 := by
      apply DFunLike.ext
      intro x
      obtain ⟨y,rfl⟩ := f.val.property rfl x
      exact DFunLike.congr_fun (congrArg Subtype.val he) y
    exact (Fact.out : p.Prime).ne_one (ha.symm.trans (orderOf_eq_one_iff.mpr ea))
  have hmod := hk.card_modEq_card_fixedPoints (Maps P G true)
  have e := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod
  simpa using e

end Orbit

variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H] {p : ℕ}

/-- Mod-p separation of distinct rigid groups by genuine finite group sources. -/
theorem rigid_embeds (hr : ¬ p ∣ Nat.card (MulAut G))
    (he : ∀ (K : Type) [Group K] [Finite K],
      (Nat.card (K →* G) : ZMod p) = Nat.card (K →* H)) :
    ∃ f : G →* H, Function.Injective f := by
  classical
  let _ := Fintype.ofFinite G
  let R := Finset.univ.erase (1 : G)
  have det : Detects R := detect_all G
  have src : Nat.card (Pinned (MonoidHom.id G)) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun f g => Subtype.ext (MonoidHom.ext fun x => (f.property x).trans (g.property x).symm)⟩,
      ⟨⟨MonoidHom.id G,fun _ => rfl⟩⟩⟩
  let Q (S : Finset G) := G ⧸ killed (MonoidHom.id G) S
  have sub (S : Finset G) :
      (Nat.card (Maps (Q S) G false) : ZMod p) = Nat.card (Maps (Q S) H false) := by
    rw [allMaps, allMaps]
    apply he
  let bad (f : Maps G H false) := ∀ i ∈ R, f.val i ≠ 1
  have h1 := congrArg (fun n : ℤ => (n : ZMod p))
    (table_transfer (MonoidHom.id G) det false)
  have h2 := congrArg (fun n : ℤ => (n : ZMod p))
    (signed_quotient (G:=H) (MonoidHom.id G) R false)
  simp only [src,Int.cast_sum, Int.cast_mul, Int.cast_natCast, Nat.cast_one, mul_one] at h1 h2
  have h3 : (Nat.card (MulAut G) : ZMod p) = Nat.card {f // bad f} :=
    h1.symm.trans ((Finset.sum_congr rfl fun S _ =>
      congrArg (fun z : ZMod p => ((↑((-1 : ℤ)^S.card) : ZMod p) * z)) (sub S)).trans h2)
  have pos : 0 < Nat.card {f // bad f} := by
    by_contra! hc
    rw [Nat.eq_zero_of_le_zero hc, Nat.cast_zero] at h3
    exact hr ((ZMod.natCast_eq_zero_iff _ _).mp h3)
  obtain ⟨⟨f,hf⟩⟩ := (Nat.card_pos_iff.mp pos).1
  exact ⟨f.val,(detect_iff det _).mp hf⟩

theorem rigid_unique (hg : ¬ p ∣ Nat.card (MulAut G)) (hh : ¬ p ∣ Nat.card (MulAut H))
    (he : ∀ (K : Type) [Group K] [Finite K],
      (Nat.card (K →* G) : ZMod p) = Nat.card (K →* H)) :
    Nonempty (G ≃* H) := by
  obtain ⟨f,hf⟩ := rigid_embeds hg he
  obtain ⟨g,hg'⟩ := rigid_embeds hh (fun K _ _ => (he K).symm)
  have hc := le_antisymm (Nat.card_le_card_of_injective f hf) (Nat.card_le_card_of_injective g hg')
  exact ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card _).mpr ⟨hf,hc⟩)⟩

end GroupMaps
end
