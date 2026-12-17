import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Finiteness
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.PGroup

/-! Counting on actual groups. The sign filter works before or after the
surjectivity test. No assumption about the images of the other generators. -/
noncomputable section
open scoped Classical
namespace GroupMaps
open Function

/-- Inclusion-exclusion, with the empty query included. -/
theorem signed_count {I X : Type} [Finite X] (R : Finset I) (bad : I → X → Prop) :
    (∑ S ∈ R.powerset, (-1 : ℤ) ^ S.card *
      (Nat.card {x : X // ∀ i ∈ S, bad i x} : ℤ)) =
      (Nat.card {x : X // ∀ i ∈ R, ¬ bad i x} : ℤ) := by
  let _ : Fintype X := Fintype.ofFinite _
  let A (i : I) := Finset.univ.filter (bad i)
  have aux (S : Finset I) (B : I → Finset X) (P : I → X → Prop)
      (h : ∀ i x, x ∈ B i ↔ P i x) :
      (S.inf B).card = Nat.card {x : X // ∀ i ∈ S, P i x} := by
    rw [← Fintype.card_coe (S.inf B), ← Nat.card_eq_fintype_card, Nat.card_congr
        (Equiv.subtypeEquivRight (p := fun x => x ∈ (S.inf B))
          (q := fun x => ∀ i ∈ S, P i x) (fun x => by simp [Finset.mem_inf,h]))]
  have e := Finset.inclusion_exclusion_card_inf_compl R A
  rw [aux R _ (fun i x => ¬bad i x) (by simp [A])] at e
  rw [e]
  apply Finset.sum_congr rfl
  intro S _
  rw [aux S A bad (by simp [A])]

variable {P G T : Type} [Group P] [Group G] [Group T]

theorem homFinite [Group.FG P] [Finite G] : Finite (P →* G) := by
  obtain ⟨s,hs,fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG P)
  let _ : Finite ↥s := fin
  apply Finite.of_injective (fun f : P →* G => fun x : ↥s => f x.val)
  intro f g he
  exact MonoidHom.eq_of_eqOn_dense hs (fun x hx => congrFun he ⟨x,hx⟩)

def Accept (onto : Bool) (f : P →* G) : Prop := onto = true → Surjective f

abbrev Maps (P G : Type) [Group P] [Group G] (onto : Bool) :=
  {f : P →* G // Accept onto f}

theorem allMaps (P G : Type) [Group P] [Group G] :
    Nat.card (Maps P G false) = Nat.card (P →* G) :=
  Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ h => (Bool.false_ne_true h).elim))

def killed {I : Type} (z : I → P) (S : Finset I) : Subgroup P :=
  Subgroup.normalClosure (z '' (S : Set I))

instance {I : Type} (z : I → P) (S : Finset I) : (killed z S).Normal :=
  Subgroup.normalClosure_normal

theorem killed_iff {I : Type} (z : I → P) (S : Finset I) (f : P →* G) :
    killed z S ≤ f.ker ↔ ∀ i ∈ S, f (z i) = 1 := by
  constructor
  · intro h i hi
    exact h (Subgroup.subset_normalClosure ⟨i,hi,rfl⟩)
  · intro h
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi

def killEquiv {I : Type} (z : I → P) (S : Finset I) (G : Type) [Group G] (b : Bool) :
    Maps (P ⧸ killed z S) G b ≃ {f : Maps P G b // ∀ i ∈ S, f.val (z i) = 1} where
  toFun f := ⟨⟨f.val.comp (QuotientGroup.mk' _),fun h =>
    (f.property h).comp (QuotientGroup.mk'_surjective _)⟩,fun i hi => by
      change f.val (QuotientGroup.mk' (killed z S) (z i)) = 1
      rw [show QuotientGroup.mk' (killed z S) (z i) = 1 from
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨i,hi,rfl⟩), map_one]⟩
  invFun f := ⟨QuotientGroup.lift _ f.val.val ((killed_iff z S _).mpr f.property),by
    intro h y
    obtain ⟨x,rfl⟩ := f.val.property h y
    exact ⟨QuotientGroup.mk' _ x, rfl⟩⟩
  left_inv f := Subtype.ext ((MonoidHom.cancel_right
    (QuotientGroup.mk'_surjective (killed z S))).mp rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- A sign filter on any named list of elements. -/
theorem signed_quotient [Group.FG P] [Finite G] {I : Type} (z : I → P) (R : Finset I)
    (b : Bool) :
    (∑ S ∈ R.powerset, (-1 : ℤ) ^ S.card *
       (Nat.card (Maps (P ⧸ killed z S) G b) : ℤ)) =
      (Nat.card {f : Maps P G b // ∀ i ∈ R, f.val (z i) ≠ 1} : ℤ) := by
  let _ : Finite (P →* G) := homFinite
  rw [← signed_count R (fun i (f : Maps P G b) => f.val (z i) = 1)]
  exact Finset.sum_congr rfl fun S _ => by rw [Nat.card_congr (killEquiv z S G b)]

/-- Any set of nonidentity elements meeting all nontrivial normal subgroups. -/
def Detects (R : Finset T) : Prop :=
  (∀ t ∈ R, t ≠ 1) ∧ ∀ K : Subgroup T, K.Normal → K ≠ ⊥ → ∃ t ∈ R, t ∈ K

theorem detect_iff {R : Finset T} (h : Detects R) (f : T →* G) :
    (∀ t ∈ R, f t ≠ 1) ↔ Injective f := by
  rw [← MonoidHom.ker_eq_bot_iff]
  constructor
  · intro he
    by_contra hb
    obtain ⟨t,ht,hk⟩ := h.2 f.ker inferInstance hb
    exact he t ht hk
  · intro hk t ht he
    exact h.1 t ht (Subgroup.mem_bot.mp (hk ▸ (show t ∈ f.ker from he)))

theorem detect_all (T : Type) [Group T] [Fintype T] :
    Detects (Finset.univ.erase (1 : T)) := by
  refine ⟨fun _ h => (Finset.mem_erase.mp h).1, fun K _ h => ?_⟩
  obtain ⟨x,h1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp h
  exact ⟨x.val,Finset.mem_erase.mpr ⟨fun he => h1 (Subtype.ext he),Finset.mem_univ _⟩,x.property⟩

abbrev MinNormal (T : Type) [Group T] :=
  {K : Subgroup T // Minimal (fun H : Subgroup T => H.Normal ∧ H ≠ ⊥) K}

/-- A single pin in each minimal nontrivial normal subgroup suffices. -/
theorem minimal_pins (T : Type) [Group T] [Finite T] :
    ∃ R : Finset T, Detects R ∧ R.card ≤ Nat.card (MinNormal T) := by
  let _ : Finite (Subgroup T) := Finite.of_injective (fun K : Subgroup T => (K : Set T)) SetLike.coe_injective
  let _ := Fintype.ofFinite (MinNormal T)
  have hex (K : MinNormal T) : ∃ x : T, x ∈ K.val ∧ x ≠ 1 := by
    obtain ⟨x,hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp K.property.1.2
    exact ⟨x.val,x.property,fun he => hx (Subtype.ext he)⟩
  choose pick mem ne using hex
  refine ⟨Finset.univ.image pick, ⟨?_,?_⟩, ?_⟩
  · intro t ht
    obtain ⟨K,_,rfl⟩ := Finset.mem_image.mp ht
    exact ne K
  · intro K hn hk
    let A := {H : Subgroup T | H.Normal ∧ H ≠ ⊥ ∧ H ≤ K}
    obtain ⟨H,hH⟩ := (Set.toFinite A).exists_minimal ⟨K,hn,hk,le_rfl⟩
    let L : MinNormal T := ⟨H,⟨⟨hH.1.1,hH.1.2.1⟩, fun _ he le =>
      hH.2 ⟨he.1,he.2,le.trans hH.1.2.2⟩ le⟩⟩
    exact ⟨pick L,Finset.mem_image.mpr ⟨L,Finset.mem_univ _,rfl⟩,hH.1.2.2 (mem L)⟩
  · simpa [Nat.card_eq_fintype_card] using
      (Finset.card_image_le (s := Finset.univ) (f := pick))

abbrev Pinned (z : T →* P) := {f : P →* T // ∀ t, f (z t) = t}

/-- The normalized map and the automorphism of the table recover one another
without choosing representatives of the quotient by the automorphism action. -/
def normalize [Finite T] (z : T →* P) {R : Finset T} (h : Detects R) (b : Bool) :
    (MulAut T × Pinned z) ≃ {f : Maps P T b // ∀ i ∈ R, f.val (z i) ≠ 1} := by
  let send (u : MulAut T × Pinned z) : Maps P T b :=
    ⟨u.1.toMonoidHom.comp u.2.val, fun _ y =>
      ⟨z (u.1.symm y), by simp [u.2.property]⟩⟩
  have entry (u : MulAut T × Pinned z) (t : T) : (send u).val (z t) = u.1 t := by
    simp [send, u.2.property]
  let F (u : MulAut T × Pinned z) : {f : Maps P T b // ∀ i ∈ R, f.val (z i) ≠ 1} :=
    ⟨send u, fun i hi he => h.1 i hi (u.1.injective
      ((entry u i).symm.trans (he.trans (map_one u.1).symm)))⟩
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro u v huv
    have e : (send u).val = (send v).val := congrArg (fun q => q.val.val) huv
    have he : u.1 = v.1 := DFunLike.ext _ _ (fun t => by rw [← entry, ← entry, e])
    refine Prod.ext he (Subtype.ext (MonoidHom.ext fun x => v.1.injective ?_))
    have hx : u.1 (u.2.val x) = v.1 (v.2.val x) := DFunLike.congr_fun e x
    rwa [he] at hx
  · rintro ⟨f,hf⟩
    have hi := (detect_iff h (f.val.comp z)).mp hf
    let a : MulAut T := MulEquiv.ofBijective (f.val.comp z)
      ⟨hi,Finite.surjective_of_injective hi⟩
    let g : Pinned z := ⟨a.symm.toMonoidHom.comp f.val,
      fun t => a.symm_apply_apply t⟩
    exact ⟨(a,g),Subtype.ext (Subtype.ext (MonoidHom.ext fun x => a.apply_symm_apply (f.val x)))⟩

theorem table_transfer [Group.FG P] [Finite T] (z : T →* P)
    {R : Finset T} (h : Detects R) (b : Bool) :
    (∑ S ∈ R.powerset, (-1 : ℤ) ^ S.card *
      (Nat.card (Maps (P ⧸ killed z S) T b) : ℤ)) =
      (Nat.card (MulAut T) : ℤ) * Nat.card (Pinned z) := by
  rw [signed_quotient, ← Nat.card_congr (normalize z h b), Nat.card_prod, Nat.cast_mul]

end GroupMaps
end
