import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Prod

/-!
## How many answers remain after a history?

A row is a function giving one value per slot. A solution table is a finite set
of rows. Only the support of pairs of readings enters the hypothesis. The
hypothesis is needed on doubles of the table glued along arbitrary slots,
including after individual readings have been pinned to feasible answers.
-/
namespace AnswerCounts
open Finset
open scoped Classical
noncomputable section

variable {I A R J : Type*}

/-- Possible g-values after observing the f-value of x. -/
def partners (W : Finset R) (f g : R → A) (x : R) : Finset A :=
  (W.filter fun y => f y = f x).image g

/-- Every feasible f-answer leaves equally many choices of g. -/
def Regular (W : Finset R) (f g : R → A) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, (partners W f g x).card = (partners W f g y).card

/-- The local rule for every ordered pair of slots after arbitrary pins.
The reference row simply specifies a realizable assignment to the pinned slots. -/
def Local (W : Finset R) (read : R → J → A) : Prop :=
  ∀ r ∈ W, ∀ (P : J → Prop) (i j : J),
    Regular (W.filter fun u => ∀ k, P k → read u k = read r k)
      (fun u => read u i) (fun u => read u j)

/-- Doubles agree on a specified set T of slots. -/
def paired (C : Finset (I → A)) (T : Finset I) :=
  (C ×ˢ C).filter fun p => ∀ i ∈ T, p.1 i = p.2 i

/-- False is the first copy and true is the second. -/
def reading (p : (I → A) × (I → A)) (s : Bool × I) : A :=
  if s.1 then p.2 s.2 else p.1 s.2

def DoubleLaw (C : Finset (I → A)) : Prop :=
  ∀ T : Finset I, Local (paired C T) reading

def cell (C : Finset (I → A)) (T : Finset I) (x : I → A) :=
  C.filter fun y => ∀ i ∈ T, y i = x i

variable {C : Finset (I → A)} {x y : I → A}

private theorem diagonal (T : Finset I) (hx : x ∈ C) : (x,x) ∈ paired C T := by
  simp [paired,hx]

private theorem full (W : Finset R) (f g : R → A) (r : R) (hr : r ∈ W)
    (reg : Regular W f g) (rich : ∀ v ∈ W, g v ∈ partners W f g r)
    (u : R) (hu : u ∈ W) : partners W f g u = W.image g := by
  apply eq_of_subset_of_card_le (image_mono g (filter_subset _ _))
  change (W.image g).card ≤ (partners W f g u).card
  rw [reg u hu r hr]
  apply card_le_card
  intro a ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
  exact rich v hv

private def stage (C : Finset (I → A)) (T : Finset I) (x : I → A) (z : I)
    (S : Finset I) :=
  (paired C T).filter fun p => p.1 z = x z ∧ ∀ i ∈ S, p.1 i = x i

private theorem step (h : DoubleLaw C) (hx : x ∈ C) (T : Finset I) (z i : I)
    (S : Finset I) :
    (stage C T x z (insert i S)).image (fun p => p.2 z) =
    (stage C T x z S).image (fun p => p.2 z) := by
  let W := stage C T x z S
  let f := fun p : (I → A) × (I → A) => p.2 z
  let g := fun p : (I → A) × (I → A) => p.1 i
  have hr : (x,x) ∈ W := by simp [W,stage,diagonal T hx]
  have reg : Regular W f g := by
    have r := h T (x,x) (diagonal T hx)
      (fun s => s.1 = false ∧ (s.2 = z ∨ s.2 ∈ S)) (true,z) (false,i)
    have he : (paired C T).filter (fun u => ∀ k : Bool × I,
        (k.1 = false ∧ (k.2 = z ∨ k.2 ∈ S)) → reading u k = reading (x,x) k) = W := by
      ext u
      rw [mem_filter, show W = stage C T x z S from rfl, stage, mem_filter]
      constructor
      · intro a
        exact ⟨a.1, a.2 (false,z) ⟨rfl,Or.inl rfl⟩,
          fun k hk => a.2 (false,k) ⟨rfl,Or.inr hk⟩⟩
      · rintro ⟨a,b,c⟩
        refine ⟨a,?_⟩
        rintro ⟨t,k⟩ ⟨eq,hh⟩
        change t = false at eq
        subst t
        change k = z ∨ k ∈ S at hh
        exact hh.elim (fun e => by subst k; exact b) (c k)
    rw [he] at r
    exact r
  have rich : ∀ v ∈ W, g v ∈ partners W f g (x,x) := by
    intro v hv
    obtain ⟨hp,hz,hs⟩ := mem_filter.mp hv
    have hv1 := (mem_product.mp (mem_filter.mp hp).1).1
    have hd : (v.1,v.1) ∈ W := mem_filter.mpr ⟨diagonal T hv1,hz,hs⟩
    exact mem_image.mpr ⟨(v.1,v.1),mem_filter.mpr ⟨hd,hz⟩,rfl⟩
  apply Subset.antisymm
  · apply image_mono
    intro u hu
    obtain ⟨hp,hz,hs⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hp,hz,fun k hk => hs k (mem_insert_of_mem hk)⟩
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    have hi : g (x,x) ∈ partners W f g u := by
      rw [full W f g (x,x) hr reg rich u hu]
      exact mem_image_of_mem _ hr
    obtain ⟨v,hv,hi⟩ := mem_image.mp hi
    obtain ⟨hv,hf⟩ := mem_filter.mp hv
    obtain ⟨hp,hz,hs⟩ := mem_filter.mp hv
    refine mem_image.mpr ⟨v,mem_filter.mpr ⟨hp,hz,?_⟩,hf⟩
    intro k hk
    rcases mem_insert.mp hk with rfl|h
    · exact hi
    · exact hs k h

private theorem bridge (h : DoubleLaw C) (hx : x ∈ C) (T : Finset I) (z : I) :
    (cell C T x).image (fun u => u z) =
      partners (paired C T) (fun p => p.1 z) (fun p => p.2 z) (x,x) := by
  have stable (S : Finset I) : (stage C T x z S).image (fun p => p.2 z) =
      (stage C T x z ∅).image (fun p => p.2 z) := by
    induction S using Finset.induction_on with
    | empty => rfl
    | insert i S _ ih => exact (step h hx T z i S).trans ih
  have finalStage : (cell C T x).image (fun u => u z) =
      (stage C T x z T).image (fun p => p.2 z) := by
    ext a
    constructor
    · intro ha
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
      obtain ⟨hv,he⟩ := mem_filter.mp hv
      exact mem_image.mpr ⟨(x,v),mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hv⟩,fun i hi => (he i hi).symm⟩,
          rfl,fun _ _ => rfl⟩,rfl⟩
    · intro ha
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      obtain ⟨hp,_,hs⟩ := mem_filter.mp hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      exact mem_image.mpr ⟨p.2,mem_filter.mpr ⟨(mem_product.mp hp).2,
        fun i hi => (he i hi).symm.trans (hs i hi)⟩,rfl⟩
  rw [finalStage,stable T]
  simp [stage,partners]

/-- Every feasible history on the same slots leaves the same number of possible answers. -/
theorem branches (h : DoubleLaw C) (T : Finset I) (z : I) (hx : x ∈ C) (hy : y ∈ C) :
    ((cell C T x).image (fun u => u z)).card =
    ((cell C T y).image (fun u => u z)).card := by
  rw [bridge h hx,bridge h hy]
  have r := h T (x,x) (diagonal T hx) (fun _ => False) (false,z) (true,z)
  simp only [false_implies, implies_true, filter_true_of_mem] at r
  exact r _ (diagonal T hx) _ (diagonal T hy)

private theorem count_step (T : Finset I) (z : I) (hx : x ∈ C)
    (next : ∀ u ∈ C, ∀ v ∈ C, (cell C (insert z T) u).card =
      (cell C (insert z T) v).card) :
    (cell C T x).card = ((cell C T x).image (fun u => u z)).card *
      (cell C (insert z T) x).card := by
  calc
    _ = ∑ a ∈ (cell C T x).image (fun u => u z),
      ((cell C T x).filter (fun u => u z = a)).card :=
        card_eq_sum_card_image (fun u => u z) (cell C T x)
    _ = ∑ _a ∈ (cell C T x).image (fun u => u z),
      (cell C (insert z T) x).card := by
        apply sum_congr rfl
        intro a ha
        obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
        obtain ⟨hv,he⟩ := mem_filter.mp hv
        rw [← next v hv x hx]
        congr 1
        ext w
        simp only [cell,mem_filter]
        constructor
        · rintro ⟨⟨hw,ht⟩,hz⟩
          refine ⟨hw,?_⟩
          intro i hi
          rcases mem_insert.mp hi with rfl|hi
          · exact hz
          · exact (ht i hi).trans (he i hi).symm
        · rintro ⟨hw,ht⟩
          exact ⟨⟨hw,fun i hi => (ht i (mem_insert_of_mem hi)).trans (he i hi)⟩,
            ht z (mem_insert_self _ _)⟩
    _ = _ := by rw [sum_const]; rfl

private theorem mem_cell (u v : I → A) (W : Finset I) :
    v ∈ cell C W u ↔ v ∈ C ∧ ∀ i ∈ W, v i = u i := mem_filter

/-- Every two feasible tuples observed at the same slots have equally many completions. -/
theorem completions [Fintype I] (h : DoubleLaw C) (T : Finset I) :
    ∀ x ∈ C, ∀ y ∈ C, (cell C T x).card = (cell C T y).card := by
  suffices aux : ∀ S : Finset I, ∀ W : Finset I, (∀ i, i ∈ S ∨ i ∈ W) →
      ∀ x ∈ C, ∀ y ∈ C, (cell C W x).card = (cell C W y).card from
    aux univ T fun i => Or.inl (mem_univ i)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro W hw a ha b hb
    have hcell (u : I → A) (hu : u ∈ C) : cell C W u = {u} := by
      ext v
      rw [mem_cell, mem_singleton]
      constructor
      · intro hv
        exact funext fun i => hv.2 i ((hw i).resolve_left (notMem_empty i))
      · rintro rfl
        exact ⟨hu,fun _ _ => rfl⟩
    rw [hcell a ha,hcell b hb,card_singleton,card_singleton]
  | insert z S _ ih =>
    intro W hw a ha b hb
    have cover : ∀ i, i ∈ S ∨ i ∈ insert z W := by
      intro i
      rcases hw i with h₁|h₂
      · rcases mem_insert.mp h₁ with rfl|h₁
        · exact Or.inr (mem_insert_self _ _)
        · exact Or.inl h₁
      · exact Or.inr (mem_insert_of_mem h₂)
    have hn := ih (insert z W) cover
    rw [count_step W z ha hn,count_step W z hb hn,branches h W z ha hb,hn a ha b hb]

end
end AnswerCounts
