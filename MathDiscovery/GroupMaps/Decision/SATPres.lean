module
public import MathDiscovery.GroupMaps.Decision.SATDefs
public import Mathlib.GroupTheory.PresentedGroup

@[expose] public section
/-!
# Presenting the bounded-row laws

The generators include every row at depth at most d, including contradictory
rows, paired with an element of A. The five relator constructors correspond
exactly to the five fields of Laws. Rows larger than d have no generators.
-/

noncomputable section
namespace GroupMaps.Decision.SAT
open scoped commutatorElement

/-- A row indexed by its cardinality bound, without a consistency restriction. -/
abbrev BRow (I : Type) (d : ℕ) := { s : Row I // s.card ≤ d }
abbrev Letter (I A : Type) (d : ℕ) := BRow I d × A

variable {I A G : Type} [DecidableEq I] [Group A] [Group G]

theorem extend_bound {d : ℕ} {s : Row I} (hs : s.card < d) (i : I) (b : Bool) :
    (insert (i,b) s).card ≤ d :=
  (Finset.card_insert_le _ _).trans hs

/-- The generator of the free group before taking the quotient. -/
def symbol {d : ℕ} (s : Row I) (hs : s.card ≤ d) (a : A) : FreeGroup (Letter I A d) :=
  FreeGroup.of (⟨s,hs⟩, a)

/-- Each equality is represented by the left side times the inverse right side. -/
inductive Rel (A : Type) [Group A] (d : ℕ) (C : Set (Row I)) :
    FreeGroup (Letter I A d) → Prop
  | mul (s : Row I) (hs : s.card ≤ d) (a b : A) :
    Rel A d C (symbol s hs (a*b) / (symbol s hs a * symbol s hs b))
  | bad (s t : Row I) (hs : s.card ≤ d) (ht : t.card ≤ d)
      (hbad : ¬ok (s ∪ t)) (a b : A) :
    Rel A d C ⁅symbol s hs a, symbol t ht b⁆
  | same (s t u v : Row I) (hs : s.card ≤ d) (ht : t.card ≤ d)
      (hu : u.card ≤ d) (hv : v.card ≤ d) (heq : s ∪ t = u ∪ v) (a b : A) :
    Rel A d C (⁅symbol s hs a, symbol t ht b⁆ / ⁅symbol u hu a, symbol v hv b⁆)
  | kill (s : Row I) (hs : s.card ≤ d) (hkill : ∃ c ∈ C, c ⊆ s) (a b : A) :
    Rel A d C ⁅symbol s hs a, symbol s hs b⁆
  | split (s : Row I) (hs : s.card < d) (i : I)
      (hi : ∀ j : Bool, (i,j) ∉ s) (a b : A) :
    Rel A d C (⁅symbol s hs.le a, symbol s hs.le b⁆ /
      (⁅symbol _ (extend_bound hs i false) a, symbol _ (extend_bound hs i false) b⁆ *
       ⁅symbol _ (extend_bound hs i true) a, symbol _ (extend_bound hs i true) b⁆))

def relators (A : Type) [Group A] (d : ℕ) (C : Set (Row I)) :
    Set (FreeGroup (Letter I A d)) := {r | Rel A d C r}

abbrev P (A : Type) [Group A] (d : ℕ) (C : Set (Row I)) := PresentedGroup (relators A d C)

def gen (A : Type) [Group A] (d : ℕ) (C : Set (Row I)) (s : Row I) (hs : s.card ≤ d)
    (a : A) : P A d C := PresentedGroup.of (⟨s,hs⟩,a)


/-- Encode a row using d slots, allowing any number of empty slots. -/
theorem row_card_le (I : Type) [Finite I] (d : ℕ) :
    Nat.card (BRow I d) ≤ (Nat.card I * 2 + 1) ^ d := by
  classical
  let := Fintype.ofFinite I
  have emb (s : BRow I d) : Nonempty (↥s.val ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact s.property)
  let e (s : BRow I d) := Classical.choice (emb s)
  let code (s : BRow I d) : Fin d → Option (I × Bool) :=
    Function.extend (e s) (fun w => some w.val) (fun _ => none)
  have mem (s : BRow I d) (w : I × Bool) : w ∈ s.val ↔ ∃ i, code s i = some w := by
    constructor
    · intro hw
      exact ⟨e s ⟨w,hw⟩, (e s).injective.extend_apply _ _ _⟩
    · rintro ⟨i,hi⟩
      by_cases h : ∃ u, e s u = i
      · obtain ⟨u, rfl⟩ := h
        unfold code at hi
        rw [(e s).injective.extend_apply] at hi
        exact (Option.some.inj hi) ▸ u.property
      · unfold code at hi
        rw [Function.extend_apply' _ _ _ h] at hi
        contradiction
  have inj : Function.Injective code := by
    intro a b he
    apply Subtype.ext
    ext w
    rw [mem, mem, he]
  have bound := Nat.card_le_card_of_injective code inj
  rwa [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := Option (I × Bool)),
    Fintype.card_option, Fintype.card_prod, Fintype.card_bool, ← Nat.card_eq_fintype_card] at bound

theorem letter_card_le (I A : Type) [Finite I] (d : ℕ) :
    Nat.card (Letter I A d) ≤ (Nat.card I * 2 + 1) ^ d * Nat.card A := by
  rw [Letter, Nat.card_prod]
  exact Nat.mul_le_mul_right _ (row_card_le I d)

/-- The set of relators lies in the union of four finite families. Inconsistent
pairs and forbidden rows use the same commutator shape. -/
theorem relators_bounded (A : Type) [Group A] [Finite I] [Finite A]
    (d : ℕ) (C : Set (Row I)) : (relators A d C).Finite ∧
    (relators A d C).ncard ≤
      let n := Nat.card I
      let w := (n * 2 + 1) ^ d
      let k := Nat.card A
      w*(k*k) + (w*(w*(k*k)) + (w*(w*(w*(w*(k*k)))) + w*(n*(k*k)))) := by
  let m : BRow I d × A × A → FreeGroup (Letter I A d) := fun (s,a,b) =>
    symbol s.val s.property (a*b) / (symbol s.val s.property a * symbol s.val s.property b)
  let b : BRow I d × BRow I d × A × A → FreeGroup (Letter I A d) := fun (s,t,a,b) =>
    ⁅symbol s.val s.property a, symbol t.val t.property b⁆
  let e : BRow I d × BRow I d × BRow I d × BRow I d × A × A → FreeGroup (Letter I A d) :=
    fun (s,t,u,v,a,b') => b (s,t,a,b') / b (u,v,a,b')
  let r : {s : Row I // s.card < d} × I × A × A → FreeGroup (Letter I A d) :=
    fun (s,i,a,b') =>
      let u : BRow I d := ⟨s.val, s.property.le⟩
      let v := fun j => (⟨_, extend_bound s.property i j⟩ : BRow I d)
      b (u,u,a,b') / (b (v false,v false,a,b') * b (v true,v true,a,b'))
  let S := Set.range m ∪ (Set.range b ∪ (Set.range e ∪ Set.range r))
  have fin : S.Finite := (Set.finite_range m).union ((Set.finite_range b).union
      ((Set.finite_range e).union (Set.finite_range r)))
  have sub : relators A d C ⊆ S := by
    intro w hw
    change Rel A d C w at hw
    cases hw with
    | mul s hs a b' => exact .inl ⟨(⟨s,hs⟩,a,b'), rfl⟩
    | bad s t hs ht _ a b' => exact .inr (.inl ⟨(⟨s,hs⟩,⟨t,ht⟩,a,b'), rfl⟩)
    | same s t u v hs ht hu hv _ a b' =>
      exact .inr (.inr (.inl ⟨(⟨s,hs⟩,⟨t,ht⟩,⟨u,hu⟩,⟨v,hv⟩,a,b'), rfl⟩))
    | kill s hs _ a b' => exact .inr (.inl ⟨(⟨s,hs⟩,⟨s,hs⟩,a,b'), rfl⟩)
    | split s hs i _ a b' => exact .inr (.inr (.inr ⟨(⟨s,hs⟩,i,a,b'), rfl⟩))
  have lim {X : Type} [Finite X] (f : X → FreeGroup (Letter I A d)) :
      (Set.range f).ncard ≤ Nat.card X := by
    rw [← Set.image_univ, ← Set.ncard_univ]
    exact Set.ncard_image_le Set.finite_univ
  have subrows : Nat.card {s : Row I // s.card < d} ≤ Nat.card (BRow I d) :=
    Nat.card_le_card_of_injective (fun s => (⟨s.val,s.property.le⟩ : BRow I d))
      (fun _ _ eq => Subtype.ext (congrArg (fun u : BRow I d => u.val) eq))
  refine ⟨fin.subset sub, (Set.ncard_le_ncard sub fin).trans ?_⟩
  have bound := (Set.ncard_union_le (Set.range m) (Set.range b ∪ (Set.range e ∪ Set.range r))).trans
    (Nat.add_le_add (lim m) ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (lim b) ((Set.ncard_union_le _ _).trans (Nat.add_le_add (lim e) (lim r))))))
  apply bound.trans
  simp only [Nat.card_prod]
  have h₁ := row_card_le I d
  have h₂ := subrows.trans h₁
  gcongr

theorem relators_finite (A : Type) [Group A] [Finite I] [Finite A]
    (d : ℕ) (C : Set (Row I)) : (relators A d C).Finite := by
  exact (relators_bounded A d C).1

variable {d : ℕ} {C : Set (Row I)} {f : Row I → A → G}

/-- The relators impose precisely Laws, without constraining any unrepresented
row. This equivalence also checks the order of products in each split. -/
theorem relators_iff (F : FreeGroup (Letter I A d) →* G)
    (hf : ∀ (s : Row I) (hs : s.card ≤ d) (a : A), F (symbol s hs a) = f s a) :
    (∀ w ∈ relators A d C, F w = 1) ↔ Laws d C f := by
  change (∀ w, Rel A d C w → F w = 1) ↔ _
  constructor
  · intro hr
    constructor
    · intro s hs a b
      simpa only [map_div, map_mul, hf, div_eq_one] using hr _ (.mul s hs a b)
    · intro s t hs ht hb a b
      simpa only [map_commutatorElement, hf] using hr _ (.bad s t hs ht hb a b)
    · intro s t u v hs ht hu hv he a b
      simpa only [map_div, map_commutatorElement, hf, div_eq_one] using
        hr _ (.same s t u v hs ht hu hv he a b)
    · intro s hs hc a b
      simpa only [map_commutatorElement, hf] using hr _ (.kill s hs hc a b)
    · intro s hs i hi a b
      simpa only [map_div, map_commutatorElement, map_mul, hf, div_eq_one] using
        hr _ (.split s hs i hi a b)
  · intro hl w hw
    cases hw with
    | mul s hs a b =>
      simpa only [map_div, map_mul, hf, div_eq_one] using hl.mul s hs a b
    | bad s t hs ht hb a b =>
      simpa only [map_commutatorElement, hf] using hl.bad s t hs ht hb a b
    | same s t u v hs ht hu hv he a b =>
      simpa only [map_div, map_commutatorElement, hf, div_eq_one] using
        hl.same s t u v hs ht hu hv he a b
    | kill s hs hc a b =>
      simpa only [map_commutatorElement, hf] using hl.kill s hs hc a b
    | split s hs i hi a b =>
      simpa only [map_div, map_commutatorElement, map_mul, hf, div_eq_one] using
        hl.split s hs i hi a b

/-- Every lawful family induces a homomorphism with its prescribed values. -/
theorem present (hf : Laws d C f) :
    ∃ h : P A d C →* G, ∀ s : Row I, ∀ hs : s.card ≤ d, ∀ a,
      h (gen A d C s hs a) = f s a := by
  let a : Letter I A d → G := fun z => f z.1.val z.2
  have he : ∀ w ∈ relators A d C, FreeGroup.lift a w = 1 :=
    (relators_iff (f := f) (FreeGroup.lift a) (fun _ _ _ => FreeGroup.lift_apply_of)).mpr hf
  exact ⟨PresentedGroup.toGroup he, fun _ _ _ => PresentedGroup.toGroup.of he⟩

/-- Extract the family on all represented rows and extend by the identity on
unrepresented rows. -/
theorem readout (h : P A d C →* G) :
    ∃ f : Row I → A → G, Laws d C f ∧ ∀ s : Row I, ∀ hs : s.card ≤ d, ∀ a,
      h (gen A d C s hs a) = f s a := by
  let f : Row I → A → G := fun s a =>
    if hs : s.card ≤ d then h (gen A d C s hs a) else 1
  have he (s : Row I) (hs : s.card ≤ d) (a : A) : h (gen A d C s hs a) = f s a := by
    simp only [f, dite_eq_left hs]
  refine ⟨f, ?_, he⟩
  let F := h.comp (PresentedGroup.mk (relators A d C))
  apply (relators_iff F he).mp
  intro w hw
  change h (PresentedGroup.mk _ w) = 1
  rw [PresentedGroup.one_of_mem hw, map_one]

/-- The stated elements exhaust the full generating alphabet. -/
theorem generate (A : Type) [Group A] (d : ℕ) (C : Set (Row I)) :
    Subgroup.closure {x | ∃ (s : Row I) (hs : s.card ≤ d) (a : A),
      gen A d C s hs a = x} = ⊤ := by
  have he : {x | ∃ (s : Row I) (hs : s.card ≤ d) (a : A), gen A d C s hs a = x} =
      Set.range (PresentedGroup.of : Letter I A d → P A d C) := by
    ext x
    constructor
    · rintro ⟨s,hs,a,rfl⟩
      exact ⟨(⟨s,hs⟩,a),rfl⟩
    · rintro ⟨⟨⟨s,hs⟩,a⟩,rfl⟩
      exact ⟨s,hs,a,rfl⟩
  rw [he]
  exact PresentedGroup.closure_range_of _


end GroupMaps.Decision.SAT
end
