import MathDiscovery.AnswerTransport

/-!
# Moving one solution to any other without changing agreements

A finite record set has a compatible operation with identity and bijective
left translations. Assign records to any number of positions. Constraints
fix individual answers or equate two answers to the same question.
A single permutation carries any feasible assignment to another. It preserves
and reflects every same-slot equality across assignments. Hence on finitely
many positions, fixing an answer leaves the same number of distinct choices
at any other slot, regardless of which feasible answer was fixed.

For finite separating tables on a nonempty domain this property characterizes
the existence of the operation. It suffices to test diagrams with exactly
twice as many positions as there are pairs of records.
-/

namespace AnswerTransport
open Finset
open scoped Classical
noncomputable section

variable {X C A I : Type*}

/-- Pins can be inconsistent. Links are between answers to the same question. -/
def legal (read : C → X → A) (pins : I → C → A → Prop)
    (links : C → I → I → Prop) (x : I → X) : Prop :=
  (∀ i c a, pins i c a → read c (x i) = a) ∧
  (∀ c i j, links c i j → read c (x i) = read c (x j))

def observe (read : C → X → A) (x : I → X) (s : I × C) := read s.2 (x s.1)

def solutions [Fintype X] [Fintype I] (read : C → X → A)
    (pins : I → C → A → Prop) (links : C → I → I → Prop) : Finset (I → X) :=
  univ.filter (legal read pins links)

variable {read : C → X → A} {e : X} {f : X → X → X}

private def leftPerm (h : Transport read e f) (x : X) : X ≃ X :=
  Equiv.ofBijective (f x) (h.bijective x)

/-- On a single position use L_u composed with the inverse of L_t. -/
private def move (h : Transport read e f) (t u x : X) : X :=
  leftPerm h u ((leftPerm h t).symm x)

private theorem undo (h : Transport read e f) (t u x : X) :
    move h u t (move h t u x) = x := by simp [move]

private theorem at_start (h : Transport read e f) (t u : X) :
    move h t u t = u := by
  have h0 : (leftPerm h t).symm t = e :=
    (leftPerm h t).symm_apply_eq.mpr (h.right_id t).symm
  rw [move,h0]
  exact h.right_id u

variable [Fintype X]

/-- The inverses of two left translations give the same reading on equivalent
inputs as long as the translating elements themselves agree there. -/
private theorem inverse_read (h : Transport read e f) (c : C) {t s x y : X}
    (ht : read c t = read c s) (hx : read c x = read c y) :
    read c ((leftPerm h t).symm x) = read c ((leftPerm h s).symm y) := by
  let a := leftPerm h t
  let b := leftPerm h s
  have he : read c (a (b.symm y)) = read c (b (b.symm y)) :=
    h.compatible c _ _ _ _ ht rfl
  rw [b.apply_symm_apply] at he
  have hh := reflect read a c (fun z w k => h.compatible c t t z w rfl k)
    x (a (b.symm y)) (hx.trans he.symm)
  rw [a.symm_apply_apply] at hh
  exact hh

private theorem move_read (h : Transport read e f) (c : C) {t s u v x y : X}
    (ht : read c t = read c s) (hu : read c u = read c v) (hx : read c x = read c y) :
    read c (move h t u x) = read c (move h s v y) :=
  h.compatible c _ _ _ _ hu (inverse_read h c ht hx)

variable {pins : I → C → A → Prop} {links : C → I → I → Prop} {t u : I → X}

private theorem move_legal (h : Transport read e f)
    (ht : legal read pins links t) (hu : legal read pins links u)
    {x : I → X} (hx : legal read pins links x) :
    legal read pins links (fun i => move h (t i) (u i) (x i)) := by
  constructor
  · intro i c a pin
    have he := move_read h c (t := t i) (u := u i) rfl rfl
      ((hx.1 i c a pin).trans (ht.1 i c a pin).symm)
    rw [at_start] at he
    exact he.trans (hu.1 i c a pin)
  · intro c i j link
    exact move_read h c (ht.2 c i j link) (hu.2 c i j link) (hx.2 c i j link)

/-- One simultaneous switch for all slots and every pair of assignments.
The number of positions and the two alphabets may be infinite. -/
theorem diagram_switch (h : Transport read e f)
    (ht : legal read pins links t) (hu : legal read pins links u) :
    ∃ π : (I → X) ≃ (I → X), π t = u ∧
      (∀ x, legal read pins links (π x) ↔ legal read pins links x) ∧
      ∀ s : I × C, ∀ x y, observe read (π x) s = observe read (π y) s ↔
        observe read x s = observe read y s := by
  let π : (I → X) ≃ (I → X) :=
    ⟨fun x i => move h (t i) (u i) (x i), fun x i => move h (u i) (t i) (x i),
      fun _ => funext fun _ => undo h _ _ _, fun _ => funext fun _ => undo h _ _ _⟩
  refine ⟨π, funext (fun i => at_start h (t i) (u i)), ?_, ?_⟩
  · intro x
    refine ⟨fun k => ?_, move_legal h ht hu⟩
    have back : legal read pins links (π.symm (π x)) := move_legal h hu ht k
    rwa [π.symm_apply_apply] at back
  · intro s x y
    constructor
    · intro he
      have back : observe read (π.symm (π x)) s = observe read (π.symm (π y)) s :=
        move_read h s.2 (t := u s.1) (u := t s.1) rfl rfl he
      rwa [π.symm_apply_apply, π.symm_apply_apply] at back
    · intro he
      exact move_read h s.2 (t := t s.1) (u := u s.1) rfl rfl he

end
end AnswerTransport

namespace AnswerTransport
open Finset AnswerCounts
open scoped Classical
noncomputable section
variable {X C A I R J : Type*}

/-- A switch transports the *distinct values* in a fiber. Hidden multiplicities
are not counted, and the readout need not be injective. -/
private theorem regular_le {W : Finset R} {out : R → J → A} {x y : R}
    (π : R ≃ R) (at_x : π x = y) (closed : ∀ z ∈ W, π z ∈ W)
    (eq : ∀ s : J, ∀ z w, out (π z) s = out (π w) s ↔ out z s = out w s) (i j : J) :
    (partners W (fun z => out z i) (fun z => out z j) x).card ≤
    (partners W (fun z => out z i) (fun z => out z j) y).card := by
  let S := partners W (fun z => out z i) (fun z => out z j) x
  let T := partners W (fun z => out z i) (fun z => out z j) y
  have pick (a : S) : ∃ z ∈ W, out z i = out x i ∧ out z j = a.val := by
    obtain ⟨z,hz,k⟩ := mem_image.mp a.property
    exact ⟨z, (mem_filter.mp hz).1, (mem_filter.mp hz).2, k⟩
  let v (a : S) := Classical.choose (pick a)
  have hv (a : S) : v a ∈ W ∧ out (v a) i = out x i ∧ out (v a) j = a.val :=
    Classical.choose_spec (pick a)
  have ok (a : S) : out (π (v a)) j ∈ T := by
    refine mem_image.mpr ⟨π (v a), mem_filter.mpr ⟨closed _ (hv a).1, ?_⟩, rfl⟩
    exact ((eq i _ _).mpr (hv a).2.1).trans (congrArg (fun z => out z i) at_x)
  let F : S → T := fun a => ⟨out (π (v a)) j, ok a⟩
  refine card_le_card_of_injective (f := F) ?_
  intro a b hab
  have he : out (π (v a)) j = out (π (v b)) j := congrArg Subtype.val hab
  exact Subtype.ext ((hv a).2.2.symm.trans (((eq j _ _).mp he).trans (hv b).2.2))

/-- A compatible left loop makes all finite agreement-and-pin diagrams pair
regular, even after additional pins. No separation or surjectivity is required. -/
theorem all_local [Fintype X] [Fintype I] {read : C → X → A} {e : X} {f : X → X → X}
    (h : Transport read e f) (pins : I → C → A → Prop) (links : C → I → I → Prop) :
    Local (solutions read pins links) (observe read) := by
  intro r _ P i j
  let W := (solutions read pins links).filter
    (fun z => ∀ k, P k → observe read z k = observe read r k)
  have le (x : I → X) (hx : x ∈ W) (y : I → X) (hy : y ∈ W) :
      (partners W (fun z => observe read z i) (fun z => observe read z j) x).card ≤
      (partners W (fun z => observe read z i) (fun z => observe read z j) y).card := by
    obtain ⟨xl,xp⟩ := mem_filter.mp hx
    obtain ⟨yl,yp⟩ := mem_filter.mp hy
    obtain ⟨π,hπ,good,eq⟩ := diagram_switch h (mem_filter.mp xl).2 (mem_filter.mp yl).2
    refine regular_le π hπ ?_ eq i j
    intro z hz
    obtain ⟨zl,zp⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (good z).mpr (mem_filter.mp zl).2⟩, ?_⟩
    intro k hk
    have he := (eq k z x).mpr ((zp k hk).trans (xp k hk).symm)
    rw [hπ] at he
    exact he.trans (yp k hk)
  intro x hx y hy
  exact le_antisymm (le x hx y hy) (le y hy x hx)

end
end AnswerTransport

namespace AnswerTransport
open Finset AnswerCounts
open scoped Classical
noncomputable section

universe u
variable {X : Type u} {C A R S J K : Type*}

private theorem image_local [DecidableEq S] {W : Finset R} {out : R → J → A} {out' : S → K → A}
    (F : R → S) (g : K → J) (slot : ∀ x k, out' (F x) k = out x (g k))
    (L : Local W out) : Local (W.image F) out' := by
  intro r hr P i j
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
  let Q := fun k => ∃ t, P t ∧ g t = k
  let V := W.filter fun x => ∀ k, Q k → out x k = out z k
  have filt :
      ((W.image F).filter fun x => ∀ k, P k → out' x k = out' (F z) k) = V.image F := by
    ext y
    constructor
    · intro h
      obtain ⟨hy,hp⟩ := mem_filter.mp h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,?_⟩,rfl⟩
      rintro _ ⟨t,ht,rfl⟩
      rw [← slot,← slot]
      exact hp t ht
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_image.mpr ⟨x,hx,rfl⟩,?_⟩
      intro k hk
      rw [slot,slot]
      exact hp _ ⟨k,hk,rfl⟩
  have vals (x : R) :
      partners (V.image F) (fun u => out' u i) (fun u => out' u j) (F x) =
      partners V (fun u => out u (g i)) (fun u => out u (g j)) x := by
    ext a
    simp only [partners,mem_image,mem_filter]
    constructor
    · rintro ⟨_,⟨⟨w,hw,rfl⟩,hk⟩,he⟩
      rw [slot,slot] at hk
      rw [slot] at he
      exact ⟨w,⟨hw,hk⟩,he⟩
    · rintro ⟨w,⟨hw,hk⟩,he⟩
      exact ⟨F w,⟨⟨w,hw,rfl⟩,by rwa [slot,slot]⟩,by rwa [slot]⟩
  rw [filt]
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  rw [vals,vals]
  exact L z hz Q (g i) (g j) x hx y hy

/-- The only links needed are within-copy compatibility, within-row
collisions (by linking all columns), and the selected inter-copy links. -/
private inductive DoubleLink (read : C → X → A) (D : Finset (X × X × X))
    (T : Finset (X × X × C)) : C → (Bool × X × X) → (Bool × X × X) → Prop
  | compat (c : C) (b : Bool) (x x' y y' : X)
      (hx : read c x = read c x') (hy : read c y = read c y') :
      DoubleLink read D T c (b,x,y) (b,x',y')
  | collide (c : C) (b : Bool) (p : X × X × X) (hp : p ∈ D) :
      DoubleLink read D T c (b,p.1,p.2.1) (b,p.1,p.2.2)
  | glue (p : X × X × C) (hp : p ∈ T) :
      DoubleLink read D T p.2.2 (false,p.1,p.2.1) (true,p.1,p.2.1)

private def asPair (read : C → X → A) (z : Bool × X × X → X) :=
  (display read (fun x y => z (false,x,y)), display read (fun x y => z (true,x,y)))

variable [Fintype X] {read : C → X → A}

private theorem in_sol {I : Type*} [Fintype I] {pins : I → C → A → Prop}
    {links : C → I → I → Prop} {z : I → X} :
    z ∈ solutions read pins links ↔ legal read pins links z := by simp [solutions]

private theorem recover_pair (sep : Separates read)
    (D : Finset (X × X × X)) (T : Finset (X × X × C)) :
    paired (square read D) T =
      (solutions read (fun _ _ _ => False) (DoubleLink read D T)).image (asPair read) := by
  ext p
  constructor
  · intro h
    obtain ⟨hw,ht⟩ := mem_filter.mp h
    obtain ⟨hf,hg⟩ := mem_product.mp hw
    obtain ⟨f,hf,ef⟩ := mem_image.mp hf
    obtain ⟨g,hg,eg⟩ := mem_image.mp hg
    let u : Bool → X → X → X := fun b => if b then g else f
    have hu (b : Bool) : Compatible read (u b) ∧ ∀ p ∈ D, collision (u b) p := by
      cases b
      · exact (mem_filter.mp hf).2
      · exact (mem_filter.mp hg).2
    refine mem_image.mpr ⟨fun i => u i.1 i.2.1 i.2.2, in_sol.mpr
      ⟨fun _ _ _ k => k.elim,?_⟩, Prod.ext ef eg⟩
    intro c i j h
    cases h with
    | compat c b x x' y y' hx hy => exact (hu b).1 c _ _ _ _ hx hy
    | collide c b p hp => exact congrArg (read c) ((hu b).2 p hp)
    | glue s hs =>
      have eq := ht s hs
      rw [← ef,← eg] at eq
      exact eq
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    have links := (in_sol.mp hz).2
    have row (b : Bool) : display read (fun x y => z (b,x,y)) ∈ square read D := by
      refine mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,rfl⟩
      · intro c x x' y y' hx hy
        exact links _ _ _ (.compat c b x x' y y' hx hy)
      · intro p hp
        exact sep _ _ fun c => links _ _ _ (.collide c b p hp)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨row false,row true⟩,?_⟩
    intro s hs
    exact links _ _ _ (.glue s hs)

/-- A test on just twice as many positions as there are ordered pairs of
records. No pins are needed in the initial system since Local includes pins. -/
def Test (read : C → X → A) : Prop :=
  ∀ links : C → (Bool × X × X) → (Bool × X × X) → Prop,
    Local (solutions read (fun _ _ _ => False) links) (observe read)

theorem test_doubles (sep : Separates read) (h : Test read) :
    ∀ D : Finset (X × X × X), DoubleLaw (square read D) := by
  intro D T
  rw [recover_pair sep D T]
  refine image_local (out' := reading) (asPair read)
    (fun s : Bool × X × X × C => ((s.1,s.2.1,s.2.2.1),s.2.2.2)) ?_ (h _)
  rintro x ⟨b,x,y,c⟩
  cases b <;> rfl

/-- For finite separating tables the bounded pair test characterizes
the existence of a compatible left loop with any chosen identity. -/
theorem criterion [Fintype C] (sep : Separates read) (e : X) :
    Test read ↔ ∃ f, Transport read e f := by
  refine ⟨fun h => from_local sep e (test_doubles sep h), ?_⟩
  rintro ⟨f,h⟩ links
  exact all_local h _ links

/-- Equivalently every finite diagram satisfies the pair rule. For the forward
implication it suffices to quantify over position sets in the record universe.
The reverse implication works for positions in any universe by all_local. -/
theorem all_criterion [Fintype C] (sep : Separates read) (e : X) :
    (∀ (I : Type u) [Fintype I] (pins : I → C → A → Prop) (links : C → I → I → Prop),
      Local (solutions read pins links) (observe read)) ↔ ∃ f, Transport read e f := by
  constructor
  · intro h
    exact (criterion sep e).mp (fun links => h _ _ links)
  · rintro ⟨f,h⟩ I _ pins links
    exact all_local h pins links

end
end AnswerTransport
