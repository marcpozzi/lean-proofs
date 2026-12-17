module
public import MathDiscovery.GroupMaps.Decision.Costs
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-! Finite groups of exponent dividing four and nilpotency class at most two
as promised inputs to the decision reduction. -/

@[expose] public section
noncomputable section
namespace GroupMaps.Decision.Promise
open scoped commutatorElement
open Subgroup
variable {X G : Type} [Group G]

/-- Only identities on the given generators are assumed. -/
def Identities (x : X → G) : Prop :=
  (∀ i, x i ^ 4 = 1) ∧ (∀ i j, ⁅x i,x j⁆ ^ 2 = 1) ∧
  ∀ i j k, ⁅⁅x i,x j⁆,x k⁆ = 1

def Restricted (G : Type) [Group G] : Prop :=
  Finite G ∧ IsPGroup 2 G ∧ commutator G ≤ center G ∧ ∀ x : G, x ^ 4 = 1

private theorem elementary_finite [Group.FG G] (hs : ∀ x : G, x ^ 2 = 1) : Finite G := by
  have hi (x : G) : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by simpa [sq] using hs x)
  let _ : CommGroup G := { ‹Group G› with
    mul_comm := fun x y => by rw [← hi (x*y), mul_inv_rev, hi, hi] }
  exact CommGroup.finite_of_fg_isMulTorsion G
    (fun x => isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,hs x⟩)

theorem restricted [Finite X] (x : X → G) (hx : closure (Set.range x) = ⊤)
    (h : Identities x) : Restricted G := by
  let S : Set G := Set.range (fun i => x i ^ 2) ∪
    Set.range (fun p : X × X => ⁅x p.1,x p.2⁆)
  let K := closure S
  have hh (i j : X) : Commute (x i) (⁅x i,x j⁆) :=
    (commutatorElement_eq_one_iff_commute.mp (h.2.2 i j i)).symm
  have central : K ≤ center G := by
    rw [show K = closure S from rfl, closure_le]
    intro z hz
    apply mem_center_iff.mpr
    apply SAT.extend_commute _ hx (MonoidHom.id G) z
    rintro _ ⟨i,rfl⟩
    rcases hz with ⟨j,rfl⟩ | ⟨⟨j,k⟩,rfl⟩
    · apply Commute.symm
      apply commutatorElement_eq_one_iff_commute.mp
      exact ((hh j i).commutatorElement_pow_left 2).symm.trans (h.2.1 j i)
    · exact (commutatorElement_eq_one_iff_commute.mp (h.2.2 j k i)).symm
  have square : ∀ z ∈ K, z ^ 2 = (1 : G) := by
    intro z hz
    induction hz using Subgroup.closure_induction with
    | mem u hu =>
      rcases hu with ⟨i,rfl⟩ | ⟨⟨i,j⟩,rfl⟩
      · rw [← pow_mul]
        exact h.1 i
      · exact h.2.1 i j
    | one => exact one_pow _
    | mul u v _ hv hu' hv' =>
      have hc : Commute u v := mem_center_iff.mp (central hv) u
      rw [hc.mul_pow, hu', hv', one_mul]
    | inv u _ hu => rw [inv_pow, hu, inv_one]
  let _ : Group.FG K := (Group.fg_iff_subgroup_fg K).mpr
    ((Subgroup.fg_iff K).mpr ⟨S,rfl,(Set.finite_range _).union (Set.finite_range _)⟩)
  have hK : Finite K := elementary_finite fun z => Subtype.ext (square z z.property)
  let _ : K.Normal := normal_of_le_center central
  let q := QuotientGroup.mk' K
  have trivial (z : G) : q z = 1 ↔ z ∈ K := QuotientGroup.eq_one_iff z
  have qcomm (i j : X) : Commute (q (x i)) (q (x j)) := by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, trivial]
    exact subset_closure (.inr ⟨(i,j),rfl⟩)
  have allcomm (a b : G) : Commute (q a) (q b) := by
    apply SAT.extend_commute _ hx q
    rintro _ ⟨i,rfl⟩
    apply Commute.symm
    apply SAT.extend_commute _ hx q
    rintro _ ⟨j,rfl⟩
    exact qcomm j i
  have sqQ (a : G) : q a ^ 2 = 1 := by
    have ha : a ∈ closure (Set.range x) := hx.symm ▸ mem_top _
    induction ha using Subgroup.closure_induction with
    | mem u hu =>
      obtain ⟨i,rfl⟩ := hu
      rw [← map_pow, trivial]
      exact subset_closure (.inl ⟨i,rfl⟩)
    | one => rw [map_one, one_pow]
    | mul u v _ _ hu hv => rw [map_mul, (allcomm u v).mul_pow, hu,hv, one_mul]
    | inv u _ hu => rw [map_inv, inv_pow, hu, inv_one]
  have fourth (a : G) : a^4 = 1 := by
    have hm : a^2 ∈ K := (trivial _).mp ((map_pow q a 2).trans (sqQ a))
    exact (pow_mul a 2 2).trans (square _ hm)
  let _ : Group.FG G := Group.fg_iff.mpr ⟨_,hx,Set.finite_range x⟩
  let _ : Group.FG (G ⧸ K) := Group.fg_of_surjective (QuotientGroup.mk'_surjective K)
  have hQ : Finite (G ⧸ K) := elementary_finite (by
    intro z
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective K z
    exact sqQ a)
  refine ⟨(finite_iff_subgroup_quotient K).mpr ⟨hK,hQ⟩,fun a => ⟨2,fourth a⟩,?_,fourth⟩
  apply le_trans _ central
  rw [commutator_eq_closure, closure_le]
  intro z hz
  obtain ⟨a,b,rfl⟩ := mem_commutatorSet_iff.mp hz
  change ⁅a,b⁆ ∈ K
  rw [← trivial, map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact allcomm a b

/-- The three added families contain one relator per generator, ordered
pair and ordered triple, respectively. -/
def extra (X : Type) : Set (FreeGroup X) :=
  Set.range (fun i : X => FreeGroup.of i ^ 4) ∪
    (Set.range (fun p : X × X => ⁅FreeGroup.of p.1,FreeGroup.of p.2⁆ ^ 2) ∪
     Set.range (fun t : X × X × X =>
       ⁅⁅FreeGroup.of t.1,FreeGroup.of t.2.1⁆,FreeGroup.of t.2.2⁆))

theorem extra_iff (f : FreeGroup X →* G) :
    (∀ r ∈ extra X, f r = 1) ↔ Identities (fun i => f (FreeGroup.of i)) := by
  constructor
  · intro h
    refine ⟨fun i => ?_,fun i j => ?_,fun i j k => ?_⟩
    · simpa only [map_pow] using h _ (.inl ⟨i,rfl⟩)
    · simpa only [map_pow,map_commutatorElement] using h _ (.inr (.inl ⟨(i,j),rfl⟩))
    · simpa only [map_commutatorElement] using h _ (.inr (.inr ⟨(i,j,k),rfl⟩))
  · rintro h r (⟨i,rfl⟩ | ⟨⟨i,j⟩,rfl⟩ | ⟨⟨i,j,k⟩,rfl⟩)
    · rw [map_pow, h.1]
    · rw [map_pow, map_commutatorElement, h.2.1]
    · rw [map_commutatorElement,map_commutatorElement,h.2.2]

theorem extra_bound (X : Type) [Finite X] :
    (extra X).Finite ∧
    (extra X).ncard ≤ Nat.card X + (Nat.card X * Nat.card X +
      Nat.card X * (Nat.card X * Nat.card X)) := by
  have bound {Y : Type} [Finite Y] (f : Y → FreeGroup X) :
      (Set.range f).ncard ≤ Nat.card Y := by
    rw [← Set.image_univ, ← Set.ncard_univ]
    exact Set.ncard_image_le Set.finite_univ
  unfold extra
  refine ⟨(Set.finite_range _).union ((Set.finite_range _).union (Set.finite_range _)), ?_⟩
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add (bound _) ?_)
  refine (Set.ncard_union_le _ _).trans ?_
  simpa only [Nat.card_prod] using (Nat.add_le_add
    (bound (fun p : X × X => ⁅FreeGroup.of p.1,FreeGroup.of p.2⁆ ^ 2))
    (bound (fun t : X × X × X =>
       ⁅⁅FreeGroup.of t.1,FreeGroup.of t.2.1⁆,FreeGroup.of t.2.2⁆)))


private theorem norm_comm {Y : Type} [DecidableEq Y] (u v : FreeGroup Y) :
    (⁅u,v⁆).norm ≤ (u.norm + v.norm) + u.norm + v.norm := by
  rw [commutatorElement_def]
  refine (FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add
    ((FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add (FreeGroup.norm_mul_le _ _) ?_)) ?_)
  · exact FreeGroup.norm_inv_eq.le
  · exact FreeGroup.norm_inv_eq.le

theorem extra_length [DecidableEq X] (w : FreeGroup X) (h : w ∈ extra X) :
    w.norm ≤ 10 := by
  rcases h with ⟨i,rfl⟩ | ⟨⟨i,j⟩,rfl⟩ | ⟨⟨i,j,k⟩,rfl⟩
  · simp [FreeGroup.norm_of_pow]
  · dsimp only
    rw [sq]
    exact (FreeGroup.norm_mul_le _ _).trans
      ((Nat.add_le_add (norm_comm _ _) (norm_comm _ _)).trans (by simp))
  · exact (norm_comm _ _).trans ((Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (norm_comm _ _) le_rfl) (norm_comm _ _)) le_rfl).trans
      (by simp))

theorem epi_raw_iff (R : Set (FreeGroup X)) :
    (∃ f : PresentedGroup R →* G, Function.Surjective f) ↔
    ∃ f : FreeGroup X →* G, Function.Surjective f ∧ ∀ r ∈ R, f r = 1 := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨f.comp (PresentedGroup.mk R),hf.comp (PresentedGroup.mk_surjective R),?_⟩
    intro r hr
    rw [MonoidHom.comp_apply,PresentedGroup.one_of_mem hr,map_one]
  · rintro ⟨f,hf,hr⟩
    have eq : FreeGroup.lift (fun i => f (FreeGroup.of i)) = f :=
      FreeGroup.ext_hom _ _ (fun _ => FreeGroup.lift_apply_of)
    have hh : ∀ w ∈ R, FreeGroup.lift (fun i => f (FreeGroup.of i)) w = 1 := eq.symm ▸ hr
    let g := PresentedGroup.toGroup hh
    have he : g.comp (PresentedGroup.mk R) = f :=
      FreeGroup.ext_hom _ _ (fun _ => PresentedGroup.toGroup.of hh)
    refine ⟨g,fun y => ?_⟩
    obtain ⟨w,rfl⟩ := hf y
    exact ⟨PresentedGroup.mk R w, DFunLike.congr_fun he w⟩

theorem add_relations [Finite X] (R : Set (FreeGroup X)) (h : Identities (id : G → G)) :
    Restricted (PresentedGroup (R ∪ extra X)) ∧
    ((∃ f : PresentedGroup R →* G, Function.Surjective f) ↔
      ∃ f : PresentedGroup (R ∪ extra X) →* G, Function.Surjective f) := by
  constructor
  · let f := PresentedGroup.mk (R ∪ extra X)
    apply restricted _ (PresentedGroup.closure_range_of _)
    apply (extra_iff f).mp
    exact fun _ hr => PresentedGroup.one_of_mem (.inr hr)
  rw [epi_raw_iff,epi_raw_iff]
  constructor
  · rintro ⟨f,hf,hr⟩
    refine ⟨f,hf,fun w hw => hw.elim (hr w) ?_⟩
    exact fun hw' => (extra_iff f).mpr ⟨fun i => h.1 _,fun i j => h.2.1 _ _,
      fun i j k => h.2.2 _ _ _⟩ w hw'
  · rintro ⟨f,hf,hr⟩
    exact ⟨f,hf,fun _ hw => hr _ (.inl hw)⟩

theorem promise_reduction (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (h : Identities (id : G → G) ∧ (∃ a b : G, a*b ≠ b*a))
    {I : Type} [DecidableEq I] [Finite I] (Φ : SAT.CNF I) (hw : ∀ c ∈ Φ, c.length ≤ 3) :
    let R := SAT.relators G (SAT.depth G) (SAT.clauses Φ)
    let T := R ∪ extra (SAT.Letter I G (SAT.depth G))
    T.Finite ∧ Restricted (PresentedGroup T) ∧
      (SAT.Holds Φ ↔ ∃ f : PresentedGroup T →* G, Function.Surjective f) := by
  obtain ⟨size,e⟩ := SAT.epi_reduction (SAT.compact_le_depth G) h.2 Φ hw
  obtain ⟨res,e'⟩ := add_relations (SAT.relators G (SAT.depth G) (SAT.clauses Φ)) h.1
  exact ⟨size.2.2.1.union (extra_bound _).1,res,e.trans e'⟩


set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem dihedral : Identities (id : DihedralGroup 4 → DihedralGroup 4) ∧
    (∃ a b : DihedralGroup 4, a*b ≠ b*a) := by
  unfold Identities
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem quaternion : Identities (id : QuaternionGroup 2 → QuaternionGroup 2) ∧
    (∃ a b : QuaternionGroup 2, a*b ≠ b*a) := by
  unfold Identities
  decide +kernel

end GroupMaps.Decision.Promise
end
