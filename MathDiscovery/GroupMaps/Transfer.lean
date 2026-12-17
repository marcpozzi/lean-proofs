import Mathlib.Algebra.Field.ZMod
import MathDiscovery.GroupMaps.Presentation
import MathDiscovery.GroupMaps.Core
import MathDiscovery.GroupMaps.Wires

/-! Constant-free finite presentations, their sizes and the two signed counting identities. -/
noncomputable section
open scoped Classical
namespace GroupMaps
open CommutatorNand

variable {X I G T : Type} [Group G] [Group T]

theorem pres_fg [Finite X] (A : Set (FreeGroup X)) : Group.FG (PresentedGroup A) :=
  Group.fg_iff.mpr ⟨_,PresentedGroup.closure_range_of A,Set.finite_range _⟩

def extra (A : Set (FreeGroup X)) (z : I → X) (S : Finset I) :=
  A ∪ (fun i => FreeGroup.of (z i)) '' (S : Set I)

/-- Adding a family of one-letter relators is exactly a quotient on the source.
The equivalence here remembers surjectivity as well as the cardinality. -/
def extraEquiv (A : Set (FreeGroup X)) (z : I → X) (S : Finset I)
    (G : Type) [Group G] (b : Bool) :
    Maps (PresentedGroup (extra A z S)) G b ≃
      {f : Maps (PresentedGroup A) G b // ∀ i ∈ S, f.val (PresentedGroup.of (z i)) = 1} := by
  let B := extra A z S
  let q : PresentedGroup A →* PresentedGroup B :=
    PresentedGroup.map (MonoidHom.id _) (fun _ hr => Or.inl hr)
  have onto : Function.Surjective q := by
    intro y
    obtain ⟨x,rfl⟩ := PresentedGroup.mk_surjective B y
    exact ⟨PresentedGroup.mk A x,rfl⟩
  let F (f : Maps (PresentedGroup B) G b) :
      {g : Maps (PresentedGroup A) G b // ∀ i ∈ S, g.val (PresentedGroup.of (z i)) = 1} :=
    ⟨⟨f.val.comp q, fun h => (f.property h).comp onto⟩, by
      intro i hi
      have hz : PresentedGroup.mk B (FreeGroup.of (z i)) = 1 :=
        PresentedGroup.one_of_mem (Or.inr ⟨i,hi,rfl⟩)
      exact (congrArg f.val hz).trans (map_one _)⟩
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro f g he
    exact Subtype.ext ((MonoidHom.cancel_right onto).mp
      (congrArg (fun x => x.val.val) he))
  · rintro ⟨f,hf⟩
    let a (x : X) := f.val (PresentedGroup.of x)
    have eq : FreeGroup.lift a = f.val.comp (PresentedGroup.mk A) :=
      FreeGroup.ext_hom _ _ fun _ => FreeGroup.lift_apply_of
    have ok : ∀ r ∈ B, FreeGroup.lift a r = 1 := by
      intro r hr
      rw [eq]
      rcases hr with hr | ⟨i,hi,rfl⟩
      · exact (congrArg f.val (PresentedGroup.one_of_mem hr)).trans (map_one _)
      · exact hf i hi
    let g := PresentedGroup.toGroup ok
    have e : g.comp q = f.val := PresentedGroup.ext fun _ => PresentedGroup.toGroup.of ok
    have acc : Accept b g := by
      intro hb y
      obtain ⟨x,hx⟩ := f.property hb y
      exact ⟨q x,(DFunLike.congr_fun e x).trans hx⟩
    exact ⟨⟨g,acc⟩,Subtype.ext (Subtype.ext e)⟩

namespace Network
variable (N : Network I) (a b : T) (m : ℕ)

def queryRels (S : Finset T) :=
  extra (N.rels a b m) Sum.inl S

abbrev Query (S : Finset T) := PresentedGroup (N.queryRels a b m S)

theorem finite_query [Finite I] [Finite T] (S : Finset T) : (N.queryRels a b m S).Finite :=
  (Set.finite_range _).union (S.finite_toSet.image _)

theorem named_equiv (S : Finset T) (G : Type) [Group G] (b' : Bool) :
    Nat.card (Maps (N.Query a b m S) G b') =
      Nat.card (Maps (N.Base a b m ⧸ killed (N.table a b m) S) G b') :=
  Nat.card_congr ((extraEquiv (N.rels a b m) Sum.inl S G b').trans
    (killEquiv (N.table a b m) S G b').symm)

variable [Finite I] [Finite T] {a b m}

/-- Proposition 4.1. The flag chooses Epi or Hom, without changing the query family. -/
theorem signed_presentation {c : ℕ} (ha : Maximal a) (hab : ¬Commute a b)
    (hc : Balanced a b m c) {R : Finset T} (h : Detects R) (flag : Bool) :
    (∑ S ∈ R.powerset, (-1 : ℤ) ^ S.card *
      (Nat.card (Maps (N.Query a b m S) T flag) : ℤ)) =
      (Nat.card (MulAut T) : ℤ) * (c : ℤ) ^ Nat.card I * N.count := by
  let _ := pres_fg (N.rels a b m)
  have h1 := table_transfer (N.table a b m) h flag
  rw [N.pins_count ha hab hc, Nat.cast_mul, Nat.cast_pow, ← mul_assoc] at h1
  exact Eq.trans (Finset.sum_congr rfl fun S _ => by
    rw [N.named_equiv a b m S T flag]) h1

end Network

/-- All parameters fixed independently of the Boolean network. -/
structure Plan (T : Type) [Group T] where
  a : T
  b : T
  m : ℕ
  c : ℕ
  R : Finset T
  maximal : CommutatorNand.Maximal a
  nc : ¬Commute a b
  balanced : Balanced a b m c
  positive : 0 < c
  detects : Detects R
  pins : R.card ≤ Nat.card (MinNormal T)

variable [Finite T] [Finite I] [Finite G]

theorem plan_exact (hna : ∃ a b : T, ¬Commute a b) :
    Nonempty (Plan T) := by
  obtain ⟨a,b,c,ha,hn,hc,hpos⟩ := exists_wires hna
  obtain ⟨R,hR,hsmall⟩ := minimal_pins T
  exact ⟨⟨a,b,Nat.card T,c,R,ha,hn,hc,hpos,hR,hsmall⟩⟩

theorem plan_mod {p : ℕ} (hp : p.Prime) (hrig : ¬p ∣ Nat.card (MulAut T))
    (hna : ∃ a b : T, ¬Commute a b) : ∃ D : Plan T, ¬p ∣ D.c := by
  obtain ⟨a,b,m,c,ha,hn,hc,hpos,hu⟩ := exists_wires_mod p hp hrig hna
  obtain ⟨R,hR,hsmall⟩ := minimal_pins T
  exact ⟨⟨a,b,m,c,R,ha,hn,hc,hpos,hR,hsmall⟩,hu⟩

namespace Plan
variable (D : Plan T) (N : Network I)

abbrev Source (S : Finset T) := N.Query D.a D.b D.m S

def scale (n : ℕ) := Nat.card (MulAut T) * D.c ^ n

def exactDecoder (n : ℕ) (answers : Finset T → ℕ) : ℕ :=
  (∑ S ∈ D.R.powerset, (-1 : ℤ) ^ S.card * answers S).toNat / D.scale n

def decoder (p n : ℕ) [Fact p.Prime] (answers : Finset T → ZMod p) : ZMod p :=
  (∑ S ∈ D.R.powerset, (-1 : ZMod p) ^ S.card * answers S) / (D.scale n : ZMod p)

theorem recover_exact (flag : Bool) :
    D.exactDecoder (Nat.card I) (fun S => Nat.card (Maps (D.Source N S) T flag)) = N.count := by
  have e := N.signed_presentation D.maximal D.nc D.balanced D.detects flag
  have pos : 0 < D.scale (Nat.card I) := Nat.mul_pos Nat.card_pos (pow_pos D.positive _)
  have e' : (∑ S ∈ D.R.powerset, (-1 : ℤ) ^ S.card *
      (Nat.card (Maps (D.Source N S) T flag) : ℤ)) =
      ((D.scale (Nat.card I) * N.count : ℕ) : ℤ) := by
    simpa only [scale,Nat.cast_mul,Nat.cast_pow] using e
  unfold exactDecoder
  rw [e', Int.toNat_natCast, Nat.mul_div_cancel_left _ pos]

variable {p : ℕ} [Fact p.Prime]

omit [Finite T] in
theorem scale_unit (hrig : ¬ p ∣ Nat.card (MulAut T)) (hu : ¬ p ∣ D.c) (n : ℕ) :
    (D.scale n : ZMod p) ≠ 0 := by
  rw [scale,Nat.cast_mul,Nat.cast_pow]
  exact mul_ne_zero (mt (ZMod.natCast_eq_zero_iff _ _).mp hrig)
    (pow_ne_zero _ (mt (ZMod.natCast_eq_zero_iff _ _).mp hu))

theorem recover_mod (hrig : ¬p ∣ Nat.card (MulAut T)) (hu : ¬p ∣ D.c) (flag : Bool) :
    D.decoder p (Nat.card I)
      (fun S => (Nat.card (Maps (D.Source N S) T flag) : ZMod p)) = N.count := by
  have e := congrArg (fun n : ℤ => (n : ZMod p))
    (N.signed_presentation D.maximal D.nc D.balanced D.detects flag)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast] at e
  apply (div_eq_iff (D.scale_unit hrig hu _)).mpr
  rw [mul_comm,scale,Nat.cast_mul,Nat.cast_pow]
  exact e

omit [Finite G] in
/-- Compile using the terminal target T, but actually query the input target G. -/
theorem recover_original (hrig : ¬p ∣ Nat.card (MulAut T)) (hu : ¬p ∣ D.c)
    (he : ∀ (P : Type) [Group P] [Group.FG P],
      (Nat.card (P →* G) : ZMod p) = Nat.card (P →* T)) :
    D.decoder p (Nat.card I)
      (fun S => (Nat.card (D.Source N S →* G) : ZMod p)) = N.count := by
  have eq : (fun S => (Nat.card (D.Source N S →* G) : ZMod p)) =
      (fun S => (Nat.card (Maps (D.Source N S) T false) : ZMod p)) := by
    funext S
    let _ := pres_fg (N.queryRels D.a D.b D.m S)
    rw [allMaps, he]
  rw [eq]
  exact D.recover_mod N hrig hu false

omit [Finite T] in
theorem queries : D.R.powerset.card ≤ 2 ^ Nat.card (MinNormal T) := by
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right (by decide) D.pins

end Plan
end GroupMaps
end
