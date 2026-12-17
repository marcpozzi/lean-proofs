import MathDiscovery.GroupMaps.Materialize
import MathDiscovery.GroupMaps.SparseSix
import MathDiscovery.GroupMaps.Decision.Solvable
import MathDiscovery.GroupMaps.Classification

/-! Fixed data for unrestricted presentations. All rows are processed as
    signed lists, including empty words and repeated occurrences. -/

namespace GroupMaps.Easy
open Sparse
open Sparse.Compiler (Answers Specification sign_parity)

structure Target where
  T : Type
  group : CommGroup T
  dec : DecidableEq T
  finite : Finite T
  elements : List T
  complete : Row.Enum elements
  table : @Row.Table T group.toGroup

variable {X : Type} [DecidableEq X]

def Target.value (d : Target) (xs : List X) (P : Pres X) : ℕ :=
  let _ := d.group
  let _ := d.dec
  (Row.materialize d.table xs d.elements P).2

theorem numbering (n : ℕ) : Row.Enum (List.finRange n) :=
  ⟨List.mem_finRange,by simp⟩

variable [Finite X] {xs : List X}

theorem state_bounds (d : Target) (hx : Row.Enum xs) (P : Pres X) :
    let _ := d.group
    let _ := d.dec
    d.value xs P = Nat.card (PresentedGroup (rels P) →* d.T) ∧
    (Row.cells d.table xs d.elements P).1.flatten.length ≤
      (Nat.card X * Nat.card d.T + P.length * Nat.card d.T ^ 2) * Nat.card X ∧
    (d.value xs P).size ≤ (Nat.card d.T).size * Nat.card X + 1 := by
  let _ := d.group
  let _ := d.dec
  let _ := d.finite
  obtain ⟨hc,_,hb⟩ := Row.solve d.table hx d.complete P
  rw [allMaps] at hc
  simp only [Target.value,Row.materialize_eq _ hx]
  exact ⟨hc,(Row.space d.table hx d.complete P).1,hb⟩

noncomputable def fixed (G : Type) [CommGroup G] [Finite G] : Target := by
  classical
  exact ⟨G,inferInstance,inferInstance,inferInstance,(Row.enumeration G).choose,
    (Row.enumeration G).choose_spec,Classical.choice (Row.precompute G)⟩

theorem fixed_value (G : Type) [CommGroup G] [Finite G] (hx : Row.Enum xs) (P : Pres X) :
    (fixed G).value xs P = Nat.card (PresentedGroup (rels P) →* G) :=
  (state_bounds (fixed G) hx P).1

structure Data where
  target : Target
  I : Type
  index : Fintype I
  negative : I → Bool
  groupAt : I → Target

def Data.read (d : Data) (xs : List X) (P : Pres X) (k : ℕ) : Answers :=
  let _ := d.index
  let h := d.target.value xs P
  let s : ℤ := ∑ i, (if d.negative i then -1 else 1) * ((d.groupAt i).value xs P : ℤ)
  let e := s.toNat
  ⟨h,e,decide (1 < h),decide (0 < e),h % k,e % k⟩

noncomputable def Data.maxOrder (d : Data) : ℕ :=
  let _ := d.index
  Finset.univ.sup (fun i => Nat.card (d.groupAt i).T)

/-- Every partial sum in the signed computation has linearly many binary digits
for fixed data, including the terms before cancellation. -/
theorem partial_bits (d : Data) (hx : Row.Enum xs) (P : Pres X) (J : Finset d.I) :
    (∑ i ∈ J, (if d.negative i then (-1 : ℤ) else 1) *
      ((d.groupAt i).value xs P : ℤ)).natAbs.size ≤
        (Nat.card d.I).size + d.maxOrder.size * Nat.card X + 1 := by
  let _ := d.index
  have hc : J.card ≤ Nat.card d.I := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ J
  have hpow (i : d.I) : (d.groupAt i).value xs P ≤ d.maxOrder ^ Nat.card X := by
    let t := d.groupAt i
    let _ := t.group
    let _ := t.finite
    let f : (PresentedGroup (rels P) →* t.T) → (X → t.T) :=
      fun h => (asSolution P t.T h).val
    have hi : Function.Injective f := Subtype.val_injective.comp (asSolution P t.T).injective
    have hn := Nat.card_le_card_of_injective f hi
    rw [Nat.card_fun] at hn
    rw [(state_bounds t hx P).1]
    exact hn.trans (Nat.pow_le_pow_left (Finset.le_sup
      (f := fun j => Nat.card (d.groupAt j).T) (Finset.mem_univ i)) _)
  apply le_trans _ Nat.size_pow.le
  apply Nat.size_le_size
  rw [pow_add,pow_mul]
  refine (Int.natAbs_sum_le _ _).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul (hc.trans (Nat.lt_size_self _).le)
    (Nat.pow_le_pow_left (Nat.lt_size_self _).le _))
  rw [← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ (fun i _ => ?_)
  split <;> simpa using hpow i

private theorem nonidentity (B G : Type) [Group B] [Group.FG B] [Group G] [Finite G] :
    1 < Nat.card (B →* G) ↔ ∃ f : B →* G, f ≠ 1 := by
  let _ : Finite (B →* G) := homFinite
  let _ : Fintype (B →* G) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.one_lt_card_iff_nontrivial]
  exact ⟨fun _ => exists_ne _,fun ⟨f,h⟩ => ⟨f,1,h⟩⟩

private theorem onto_maps (B G : Type) [Group B] [Group.FG B] [Group G] [Finite G] :
    0 < Nat.card (Maps B G true) ↔ ∃ f : B →* G, Function.Surjective f := by
  let _ : Finite (B →* G) := homFinite
  rw [Nat.card_pos_iff]
  exact ⟨fun ⟨⟨f,h⟩,_⟩ => ⟨f,h rfl⟩,
    fun ⟨f,h⟩ => ⟨⟨⟨f,fun _ => h⟩⟩,inferInstance⟩⟩

omit [DecidableEq X] in
private theorem fg (P : Pres X) : Group.FG (PresentedGroup (rels P)) :=
  Group.fg_iff.mpr ⟨_,PresentedGroup.closure_range_of (rels P),Set.finite_range _⟩

/-- A single set of finite data per abelian target suffices for all six answers,
including every modulus. No restriction on relator lengths or multiplicities. -/
theorem abelian (G : Type) [CommGroup G] [Finite G] :
    ∃ d : Data, ∀ (Y : Type) [Finite Y] [DecidableEq Y] (ys : List Y), Row.Enum ys →
      ∀ (P : Pres Y) (k : ℕ), Specification (PresentedGroup (rels P)) G k (d.read ys P k) := by
  classical
  let L := (Abelian.proper G).powerset
  let d : Data := ⟨fixed G, ↥L, inferInstance, fun i => decide (Odd i.val.card),
    fun i => fixed ↥(i.val.inf id)⟩
  refine ⟨d,?_⟩
  intro Y fy dy ys hy P k
  let B := PresentedGroup (rels P)
  let _ : Group.FG B := fg P
  have he :
      (∑ i : ↥L, (if decide (Odd i.val.card) then (-1 : ℤ) else 1) *
        ((fixed ↥(i.val.inf id)).value ys P : ℤ)) =
        Nat.card (Maps B G true) := by
    rw [Abelian.epi_intersections B G, ← Finset.sum_coe_sort L]
    apply Finset.sum_congr rfl
    intro i _
    rw [sign_parity,fixed_value _ hy,allMaps]
  simp only [Specification,d,Data.read,he,Int.toNat_natCast]
  simp only [fixed_value _ hy,decide_eq_true_eq]
  exact ⟨trivial,rfl,nonidentity B G,onto_maps B G,trivial,rfl⟩

def detect (tests : List Target) (ys : List X) (P : Pres X) : Bool :=
  tests.any (fun d => decide (1 < d.value ys P))

/-- Exactly one cyclic row computation per distinct prime divisor suffices.
The list may be empty, as happens for the trivial group. -/
theorem solvable (G : Type) [Group G] [Finite G] [Group.IsSolvable G] :
    ∃ tests : List Target, tests.length = (Nat.card G).primeFactors.card ∧
      ∀ (Y : Type) [Finite Y] [DecidableEq Y] (ys : List Y), Row.Enum ys →
        ∀ P : Pres Y, (detect tests ys P = true ↔ ∃ f : PresentedGroup (rels P) →* G, f ≠ 1) := by
  let L := (Nat.card G).primeFactors
  have mem (p : ℕ) : p ∈ L ↔ p.Prime ∧ p ∣ Nat.card G :=
    Nat.mem_primeFactors_of_ne_zero Nat.card_pos.ne'
  let test (i : ↥L) : Target := by
    let _ : Fact i.val.Prime := ⟨((mem _).mp i.property).1⟩
    exact fixed (Multiplicative (ZMod i.val))
  refine ⟨L.attach.toList.map test,by simp [L],?_⟩
  intro Y fy dy ys hy P
  let B := PresentedGroup (rels P)
  let _ : Group.FG B := fg P
  have ht (i : ↥L) : 1 < (test i).value ys P ↔ ∃ f : B →* Multiplicative (ZMod i.val),
      f ≠ 1 := by
    let _ : Fact i.val.Prime := ⟨((mem _).mp i.property).1⟩
    exact (congrArg (1 < ·) (fixed_value (Multiplicative (ZMod i.val)) hy P)).to_iff.trans
      (nonidentity _ _)
  rw [Decision.solvable_prime_test (G := G)]
  simp only [detect,List.any_eq_true,List.mem_map,Finset.mem_toList,Finset.mem_attach,
    true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,hi⟩
    have hp := (mem _).mp i.property
    exact ⟨_,hp.1,hp.2,(ht i).mp hi⟩
  · rintro ⟨p,hp,hd,hf⟩
    let i : ↥L := ⟨p,(mem p).mpr ⟨hp,hd⟩⟩
    exact ⟨test i,⟨i,rfl⟩,(ht i).mpr hf⟩

attribute [local instance] GroupMaps.Target.grp GroupMaps.Target.fin

/-- Any path to an abelian subgroup supplies a single table for the original
Hom residue. In particular this works for every abelian terminal choice. -/
theorem modular_hom {A B : GroupMaps.Target} {n p : ℕ} [Fact p.Prime]
    (q : GroupMaps.Target.Path p A B n) (comm : ∀ a b : B.X, Commute a b) :
    ∃ d : Target, ∀ (Y : Type) [Finite Y] [DecidableEq Y] (ys : List Y), Row.Enum ys →
      ∀ P : Pres Y, d.value ys P % p = Nat.card (PresentedGroup (rels P) →* A.X) % p := by
  let _ : CommGroup B.X := {B.grp with mul_comm := fun a b => (comm a b).eq}
  refine ⟨fixed B.X,?_⟩
  intro Y fy dy ys hy P
  let _ := fg P
  rw [fixed_value _ hy]
  exact ((ZMod.natCast_eq_natCast_iff _ _ p).mp (q.residue (PresentedGroup (rels P)))).symm

omit [DecidableEq X] in
/-- No calls to the row solver in the vanishing branch. -/
theorem modular_epi (G : Type) [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hd : p ∣ Nat.card (MulAut G)) (P : Pres X) :
    Nat.card (Maps (PresentedGroup (rels P)) G true) % p = 0 := by
  let _ := fg P
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp (Orbit.epi_vanish _ hd))

end GroupMaps.Easy
