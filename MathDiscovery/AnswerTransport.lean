import MathDiscovery.AnswerCounts
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Prod

/-!
# A left loop from comparison counts on one square

A square filling f is compatible with every column. Prescribe arbitrary
collisions within its rows and compare counts after specifying f(x,e) at
all x. A finite exclusion argument supplies a filling with no row collisions
and f(x,e) = x. The row at e can then normalize the other side of the unit.
The final theorem supplies the count hypothesis from local answer supports.
-/

namespace AnswerTransport
open Finset
open scoped Classical
noncomputable section

variable {X C A : Type*}

def Compatible (read : C → X → A) (f : X → X → X) : Prop :=
  ∀ c x x' y y', read c x = read c x' → read c y = read c y' →
    read c (f x y) = read c (f x' y')

structure Transport (read : C → X → A) (e : X) (f : X → X → X) : Prop where
  compatible : Compatible read f
  right_id : ∀ x, f x e = x
  left_id : ∀ y, f e y = y
  bijective : ∀ x, Function.Bijective (f x)

/-- A permutation of a finite table preserving one column's equivalence
also preserves it in reverse. -/
theorem reflect [Fintype X] (read : C → X → A) (b : X ≃ X) (c : C)
    (pres : ∀ x y, read c x = read c y → read c (b x) = read c (b y))
    (x y : X) (eq : read c x = read c y) : read c (b.symm x) = read c (b.symm y) := by
  let P := univ.filter fun p : X × X => read c p.1 = read c p.2
  let B := b.prodCongr b
  have hsub : P.image B ⊆ P := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _,pres _ _ (mem_filter.mp hv).2⟩
  have he : P.image B = P :=
    eq_of_subset_of_card_le hsub (card_image_of_injective P B.injective).ge
  have h : (x,y) ∈ P.image B := he.symm ▸ (show (x,y) ∈ P from
    mem_filter.mpr ⟨mem_univ _,eq⟩)
  obtain ⟨v,hv,hv'⟩ := mem_image.mp h
  have hsame : (b.symm x, b.symm y) = v := B.symm_apply_eq.mpr hv'.symm
  have hout : (b.symm x, b.symm y) ∈ P := hsame.symm ▸ hv
  exact (mem_filter.mp hout).2

private theorem normalize [Fintype X] {read : C → X → A} {e : X}
    {f : X → X → X} (hf : Compatible read f) (hr : ∀ x, f x e = x)
    (hbij : ∀ x, Function.Bijective (f x)) :
    ∃ g, Transport read e g := by
  let b := Equiv.ofBijective (f e) (hbij e)
  have he : b.symm e = e := b.symm_apply_eq.mpr (hr e).symm
  refine ⟨fun x y => f x (b.symm y), ?_, ?_, ?_, ?_⟩
  · intro c x x' y y' hx hy
    exact hf _ _ _ _ _ hx (reflect read b c (fun u v h => hf c e e u v rfl h) y y' hy)
  · intro x
    exact (congrArg (f x) he).trans (hr x)
  · intro y
    exact b.apply_symm_apply y
  · intro x
    exact (hbij x).comp b.symm.bijective

/-- A collision compares two specified entries in a fixed row. -/
def collision (f : X → X → X) (p : X × X × X) : Prop := f p.1 p.2.1 = f p.1 p.2.2

/-- Read all columns at every square position. -/
def display (read : C → X → A) (f : X → X → X) (s : X × X × C) : A :=
  read s.2.2 (f s.1 s.2.1)

variable [Fintype X]

/-- Only positive constraints are used to form the trial square. -/
def trials (read : C → X → A) (D : Finset (X × X × X)) : Finset (X → X → X) :=
  univ.filter fun f => Compatible read f ∧ ∀ p ∈ D, collision f p

def square (read : C → X → A) (D : Finset (X × X × X)) :=
  (trials read D).image (display read)

def fixed (read : C → X → A) (e : X) (D : Finset (X × X × X)) (a : X → X) :=
  (trials read D).filter fun f => ∀ x, f x e = a x

/-- For each positive collision list, every feasible first axis has
equally many completions. -/
def SquareLaw (read : C → X → A) (e : X) : Prop :=
  ∀ D : Finset (X × X × X), ∀ a b : X → X,
    (fixed read e D a).Nonempty → (fixed read e D b).Nonempty →
    (fixed read e D a).card = (fixed read e D b).card

private def avoid (read : C → X → A) (e : X) (D W : Finset (X × X × X))
    (a : X → X) :=
  (fixed read e D a).filter fun f => ∀ p ∈ W, ¬ collision f p

private theorem split (read : C → X → A) (e : X) (D W : Finset (X × X × X))
    (p : X × X × X) (a : X → X) :
    (avoid read e (insert p D) W a).card + (avoid read e D (insert p W) a).card =
      (avoid read e D W a).card := by
  have pos : avoid read e (insert p D) W a =
      (avoid read e D W a).filter (fun f => collision f p) := by
    ext
    simp [avoid,fixed,trials,and_comm,and_left_comm,and_assoc]
  have neg : avoid read e D (insert p W) a =
      (avoid read e D W a).filter (fun f => ¬ collision f p) := by
    ext
    simp [avoid,fixed,and_comm,and_left_comm,and_assoc]
  rw [pos,neg]
  exact card_filter_add_card_filter_not _

private theorem balance {read : C → X → A} {e : X} (h : SquareLaw read e)
    (D W : Finset (X × X × X)) :
    (avoid read e D W id).card = (avoid read e D W (fun _ => e)).card := by
  induction W using Finset.induction_on generalizing D with
  | empty =>
    have one : (fixed read e D id).Nonempty := by
      refine ⟨fun x _ => x,?_⟩
      simp [fixed,trials,Compatible,collision]
      exact fun _ _ _ _ _ h₁ _ => h₁
    have zero : (fixed read e D (fun _ => e)).Nonempty := by
      refine ⟨fun _ _ => e,?_⟩
      simp [fixed,trials,Compatible,collision]
    simpa [avoid] using h D _ _ one zero
  | insert p W _ ih =>
    apply Nat.add_left_cancel (n := (avoid read e (insert p D) W id).card)
    rw [split,ih D,ih (insert p D),split]

/-- A count comparison only on the first axis suffices. In particular,
it is unnecessary to first prove rectangularity of the two axes. -/
theorem exists_transport (read : C → X → A) (e : X) (h : SquareLaw read e) :
    ∃ f, Transport read e f := by
  let W := univ.filter fun p : X × X × X => p.2.1 ≠ p.2.2
  have second : (avoid read e ∅ W (fun _ => e)).Nonempty := by
    refine ⟨fun _ y => y,?_⟩
    simp [avoid,fixed,trials,Compatible,collision,W]
  have first : (avoid read e ∅ W id).Nonempty := by
    rw [← card_pos,balance h]
    exact card_pos.mpr second
  obtain ⟨f,hf⟩ := first
  obtain ⟨hf,hn⟩ := mem_filter.mp hf
  obtain ⟨hf,hr⟩ := mem_filter.mp hf
  apply normalize (f := f) (mem_filter.mp hf).2.1 hr
  intro x
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro y z hyz
  by_contra hy
  exact hn (x,y,z) (mem_filter.mpr ⟨mem_univ _,hy⟩) hyz

/-- Every pair of distinct records is distinguished by some column. -/
def Separates (read : C → X → A) : Prop :=
  ∀ x y, (∀ c, read c x = read c y) → x = y

omit [Fintype X] in
private theorem display_inj {read : C → X → A} (h : Separates read) :
    Function.Injective (display read) := by
  intro f g eq
  funext x y
  exact h _ _ fun c => congrFun eq (x,y,c)

omit [Fintype X] in
private theorem mem_cell {I : Type*} {S : Finset (I → A)} {B : Finset I} {x y : I → A} :
    y ∈ AnswerCounts.cell S B x ↔ y ∈ S ∧ ∀ i ∈ B, y i = x i :=
  mem_filter

private theorem mem_square {read : C → X → A} {D : Finset (X × X × X)}
    {u : X × X × C → A} :
    u ∈ square read D ↔ ∃ g ∈ trials read D, display read g = u := mem_image

variable [Fintype C]

/-- The slots that display the axis x ↦ f(x,e). -/
def axisSlots (C : Type*) [Fintype C] (e : X) : Finset (X × X × C) :=
  univ.filter fun p => p.2.1 = e

private theorem at_axis {read : C → X → A} (sep : Separates read) (e : X)
    (D : Finset (X × X × X)) (a : X → X) (f : X → X → X) (ha : ∀ x, f x e = a x) :
    (fixed read e D a).card =
      (AnswerCounts.cell (square read D) (axisSlots C e) (display read f)).card := by
  have he : (fixed read e D a).image (display read) =
      AnswerCounts.cell (square read D) (axisSlots C e) (display read f) := by
    ext u
    constructor
    · intro hu
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hu
      obtain ⟨hg,eq⟩ := mem_filter.mp hg
      refine mem_cell.mpr ⟨mem_square.mpr ⟨g,hg,rfl⟩,?_⟩
      rintro ⟨x,y,c⟩ hs
      have hy : y = e := (mem_filter.mp hs).2
      subst y
      exact congrArg (read c) ((eq x).trans (ha x).symm)
    · intro hu
      obtain ⟨hu,he⟩ := mem_cell.mp hu
      obtain ⟨g,hg,rfl⟩ := mem_square.mp hu
      refine mem_image.mpr ⟨g,mem_filter.mpr ⟨hg,?_⟩,rfl⟩
      intro x
      refine Eq.trans ?_ (ha x)
      apply sep
      intro c
      exact he (x,e,c) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  rw [← he,card_image_of_injective _ (display_inj sep)]

/-- Equal widths of pair supports on pinned linked doubles of each
positive square diagram give equal axis counts. -/
theorem axis_counts {read : C → X → A} (sep : Separates read) (e : X)
    (h : ∀ D : Finset (X × X × X), AnswerCounts.DoubleLaw (square read D)) :
    SquareLaw read e := by
  rintro D a b ⟨f,hf⟩ ⟨g,hg⟩
  obtain ⟨hf,ha⟩ := mem_filter.mp hf
  obtain ⟨hg,hb⟩ := mem_filter.mp hg
  rw [at_axis sep e D a f ha,at_axis sep e D b g hb]
  exact AnswerCounts.completions (h D) (axisSlots C e) _
    (mem_square.mpr ⟨f,hf,rfl⟩) _ (mem_square.mpr ⟨g,hg,rfl⟩)

/-- A finite test for left-loop structure from pair supports. It is enough
to test doubles of squares, using at most twice the square of the table size
in record positions. No unary or tuple counts are assumed. -/
theorem from_local {read : C → X → A} (sep : Separates read) (e : X)
    (h : ∀ D : Finset (X × X × X), AnswerCounts.DoubleLaw (square read D)) :
    ∃ f, Transport read e f :=
  exists_transport read e (axis_counts sep e h)

end
end AnswerTransport
