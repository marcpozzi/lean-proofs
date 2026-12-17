import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group

/-! Literal presentations. Every signed letter contributes one to the incidence count.
    Finiteness is only needed for the size estimates and the enumeration corollary. -/

namespace GroupMaps.Sparse

abbrev Word (X : Type) := List (X × Bool)
abbrev Pres (X : Type) := List (Word X)

variable {X Y Z G : Type} [Group G]

def sign (s : Bool) (x : G) : G := if s then x else x⁻¹

def eval (f : X → G) (w : Word X) : G :=
  (w.map (fun t => sign t.2 (f t.1))).prod

@[simp] theorem eval_append (f : X → G) (u v : Word X) :
    eval f (u ++ v) = eval f u * eval f v := by simp [eval]

@[simp] theorem eval_cons (f : X → G) (t : X × Bool) (w : Word X) :
    eval f (t :: w) = sign t.2 (f t.1) * eval f w := by simp [eval]

@[simp] theorem eval_nil (f : X → G) : eval f [] = 1 := rfl

def Sat (P : Pres X) (f : X → G) : Prop := ∀ w ∈ P, eval f w = 1

abbrev Solutions (G : Type) [Group G] (P : Pres X) := {f : X → G // Sat P f}

def image (f : X → G) := Subgroup.closure (Set.range f)

def rels (P : Pres X) : Set (FreeGroup X) :=
  (eval FreeGroup.of) '' {w | w ∈ P}

theorem rels_finite (P : Pres X) : (rels P).Finite :=
  (List.finite_toSet P).image _

theorem map_eval {H : Type} [Group H] (g : G →* H) (f : X → G) (w : Word X) :
    g (eval f w) = eval (g ∘ f) w := by
  induction w with
  | nil => exact map_one _
  | cons a w ih =>
    rw [eval_cons,eval_cons,map_mul,ih]
    cases a with
    | mk x b => cases b <;> simp [sign]

theorem lift_sat {P : Pres X} {f : X → G} (h : Sat P f) :
    ∀ r ∈ rels P, FreeGroup.lift f r = 1 := by
  rintro _ ⟨w,hw,rfl⟩
  rw [map_eval,show (FreeGroup.lift f) ∘ FreeGroup.of = f from
    funext (fun _ => FreeGroup.lift_apply_of)]
  exact h w hw

def asSolution (P : Pres X) (G : Type) [Group G] :
    (PresentedGroup (rels P) →* G) ≃ Solutions G P where
  toFun f := ⟨f ∘ PresentedGroup.of, by
    intro w hw
    have hh : PresentedGroup.mk (rels P) (eval FreeGroup.of w) = 1 :=
      PresentedGroup.one_of_mem ⟨w, hw, rfl⟩
    rw [map_eval] at hh
    rw [← map_eval]
    exact (congrArg f hh).trans (map_one f)⟩
  invFun f := PresentedGroup.toGroup (lift_sat f.property)
  left_inv f := PresentedGroup.ext (fun _ => PresentedGroup.toGroup.of _)
  right_inv f := Subtype.ext (funext (fun _ => PresentedGroup.toGroup.of _))

def Same (P : Pres X) (Q : Pres Y) : Prop :=
  (∀ (G : Type) [Group G], ∃ e : Solutions G P ≃ Solutions G Q,
    ∀ s, image s.val = image (e s).val) ∧
    Nonempty (PresentedGroup (rels P) ≃* PresentedGroup (rels Q))

theorem Same.refl (P : Pres X) : Same P P :=
  ⟨fun _ _ => ⟨Equiv.refl _, fun _ => rfl⟩, ⟨MulEquiv.refl _⟩⟩

theorem Same.trans {P : Pres X} {Q : Pres Y} {R : Pres Z}
    (h : Same P Q) (k : Same Q R) : Same P R := by
  refine ⟨?_, h.2.elim fun a => k.2.elim fun b => ⟨a.trans b⟩⟩
  intro G g
  obtain ⟨e, he⟩ := h.1 G
  obtain ⟨d, hd⟩ := k.1 G
  exact ⟨e.trans d, fun s => (he s).trans (hd (e s))⟩

theorem Same.count {P : Pres X} {Q : Pres Y} (h : Same P Q) (p : Subgroup G → Prop) :
    Nat.card {s : Solutions G P // p (image s.val)} =
      Nat.card {s : Solutions G Q // p (image s.val)} := by
  obtain ⟨e, he⟩ := h.1 G
  exact Nat.card_congr (e.subtypeEquiv (fun s => by rw [he]))

def rename (r : X → Y) (w : Word X) : Word Y := w.map (fun t => (r t.1, t.2))

@[simp] theorem eval_rename (r : X → Y) (f : Y → G) (w : Word X) :
    eval f (rename r w) = eval (f ∘ r) w := by simp [eval, rename, Function.comp_def]

@[simp] theorem sat_rename (r : X → Y) (P : Pres X) (f : Y → G) :
    Sat (P.map (rename r)) f ↔ Sat P (f ∘ r) := by simp [Sat]

@[simp] theorem sat_cons (w : Word X) (P : Pres X) (f : X → G) :
    Sat (w :: P) f ↔ eval f w = 1 ∧ Sat P f := by simp [Sat]

@[simp] theorem sat_append (P Q : Pres X) (f : X → G) :
    Sat (P ++ Q) f ↔ Sat P f ∧ Sat Q f := by simp [Sat, or_imp, forall_and]

theorem eval_mem (f : X → G) (w : Word X) : eval f w ∈ image f := by
  induction w with
  | nil => exact (image f).one_mem
  | cons t w ih =>
    rw [eval_cons]
    apply (image f).mul_mem _ ih
    have hx : f t.1 ∈ image f := Subgroup.subset_closure (Set.mem_range_self t.1)
    unfold sign
    split
    · exact hx
    · exact (image f).inv_mem hx

def extend (f : X → G) (u : G) : Option X → G
  | none => u
  | some x => f x

private theorem fresh_iso {P : Pres X} {Q : Pres (Option X)} (w : Word X)
    (h : ∀ (G : Type) [Group G] (g : Option X → G),
      Sat Q g ↔ g none = eval (g ∘ some) w ∧ Sat P (g ∘ some)) :
    Nonempty (PresentedGroup (rels P) ≃* PresentedGroup (rels Q)) := by
  let A := PresentedGroup (rels P)
  let B := PresentedGroup (rels Q)
  let a : X → A := PresentedGroup.of
  let b : Option X → B := PresentedGroup.of
  have ha : Sat P a := (asSolution P A (MonoidHom.id _)).property
  have hb : Sat Q b := (asSolution Q B (MonoidHom.id _)).property
  have hs := (h B b).mp hb
  have he : Sat Q (extend a (eval a w)) := (h A _).mpr ⟨rfl, ha⟩
  let F : A →* B := PresentedGroup.toGroup (lift_sat hs.2)
  let D : B →* A := PresentedGroup.toGroup (lift_sat he)
  have hf (x : X) : F (a x) = b (some x) := PresentedGroup.toGroup.of _
  have hd (x : Option X) : D (b x) = extend a (eval a w) x := PresentedGroup.toGroup.of _
  refine ⟨F.toMulEquiv D (PresentedGroup.ext ?_) (PresentedGroup.ext ?_)⟩
  · intro x
    change D (F (a x)) = a x
    rw [hf,hd]; rfl
  · intro x
    change F (D (b x)) = b x
    rw [hd]
    cases x with
    | some x => exact hf x
    | none =>
      change F (eval a w) = b none
      rw [map_eval, show F ∘ a = b ∘ some from funext hf, hs.1]

/-- Fresh letter defined by an old word. The solution bijection preserves the actual
    generated subgroup of the target. -/
theorem fresh {P : Pres X} {Q : Pres (Option X)} (w : Word X)
    (h : ∀ (G : Type) [Group G] (g : Option X → G),
      Sat Q g ↔ g none = eval (g ∘ some) w ∧ Sat P (g ∘ some)) :
    Same P Q := by
  refine ⟨?_, fresh_iso w h⟩
  intro G sg
  let e : Solutions G P ≃ Solutions G Q := {
    toFun f := ⟨extend f.val (eval f.val w), (h G _).mpr ⟨rfl, f.property⟩⟩
    invFun g := ⟨g.val ∘ some, ((h G g.val).mp g.property).2⟩
    left_inv := fun _ => rfl
    right_inv := by
      intro g
      apply Subtype.ext
      funext x
      cases x with
      | some => rfl
      | none => exact ((h G g.val).mp g.property).1.symm
  }
  refine ⟨e, fun f => le_antisymm ?_ ?_⟩
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    exact Subgroup.subset_closure ⟨some x, rfl⟩
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    cases x with
    | none => exact eval_mem f.val w
    | some y => exact Subgroup.subset_closure ⟨y, rfl⟩

def letters (P : Pres X) := P.flatten.length
def size [Fintype X] (P : Pres X) := Fintype.card X + P.length + letters P
def Short (P : Pres X) := ∀ w ∈ P, w.length ≤ 3
def names (w : Word X) : List X := w.map Prod.fst
def occ [BEq X] (P : Pres X) (x : X) := (names P.flatten).count x

def excess (P : Pres X) : ℕ := (P.map fun w => w.length - 3).sum

private theorem excess_bound (P : Pres X) : excess P ≤ letters P := by
  induction P with
  | nil => exact le_rfl
  | cons w p ih =>
    simp [letters, excess] at ih ⊢
    omega

private theorem shorten_step [Fintype X] (P : Pres X) (h : ¬ Short P) :
    ∃ Q : Pres (Option X), Same P Q ∧ excess Q + 1 = excess P ∧ size Q = size P + 4 := by
  unfold Short at h
  push Not at h
  obtain ⟨w, hw, hl⟩ := h
  obtain ⟨U, V, rfl⟩ := List.append_of_mem hw
  match w with
  | [] | [_] => simp at hl
  | a :: b :: l =>
    let Q : Pres (Option X) := ((none, false) :: rename some [a,b]) ::
      ((none, true) :: rename some l) :: (U ++ V).map (rename some)
    refine ⟨Q, fresh [a,b] ?_, ?_, ?_⟩
    · intro G g f
      simp only [Q, sat_cons, sat_rename, sat_append, eval_cons, eval_rename, sign,
        Bool.false_eq_true, ite_false, ite_true, inv_mul_eq_one, eval_nil, mul_one]
      constructor
      · rintro ⟨he, hrel, hu, hv⟩
        rw [he, mul_assoc] at hrel
        exact ⟨he, hu, hrel, hv⟩
      · rintro ⟨he, hu, hrel, hv⟩
        exact ⟨he, by rw [he, mul_assoc]; exact hrel, hu, hv⟩
    · simp [Q, excess, rename, Function.comp_def] at hl ⊢
      omega
    · have he : List.length ∘ rename (@some X) = List.length := by
        funext w; simp [rename]
      simp [Q, size, letters, rename, he]
      omega

private theorem shorten (n : ℕ) (X : Type) [Fintype X] [DecidableEq X] (P : Pres X)
    (hn : excess P ≤ n) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (Q : Pres Y),
      Same P Q ∧ Short Q ∧ size Q ≤ size P + 4 * n := by
  induction n generalizing X with
  | zero =>
    have hs : Short P := by
      by_contra h
      obtain ⟨_, _, he, _⟩ := shorten_step P h
      omega
    exact ⟨X, inferInstance, inferInstance, P, Same.refl P, hs, by omega⟩
  | succ n ih =>
    by_cases hs : Short P
    · exact ⟨X, inferInstance, inferInstance, P, Same.refl P, hs, by omega⟩
    obtain ⟨Q, he, hq, hb⟩ := shorten_step P hs
    obtain ⟨Y, yf, yd, R, hr, hs', hm⟩ := ih _ Q (by omega)
    exact ⟨Y, yf, yd, R, he.trans hr, hs', by omega⟩

variable [DecidableEq X] [BEq X] [LawfulBEq X]

private def erase (x : X) : Option X → X := (Option.getD · x)

private theorem markWord (x : X) (w : Word X) (n : ℕ) (hn : n ≤ (names w).count x) :
    ∃ v : Word (Option X), rename (erase x) v = w ∧ (names v).count none = n := by
  induction w generalizing n with
  | nil =>
    simp [names] at hn
    exact ⟨[], rfl, hn.symm⟩
  | cons a w ih =>
    rcases a with ⟨y,b⟩
    have h : (names w).count x + (if y = x then 1 else 0) ≥ n := by
      simpa [names, List.count_cons] using hn
    by_cases hp : n ≤ (names w).count x
    · obtain ⟨v,hv,hc⟩ := ih n hp
      refine ⟨(some y,b) :: v, ?_, ?_⟩
      · exact congrArg (List.cons (y,b)) hv
      · simpa [names] using hc
    · split at h
      · next hy =>
        subst y
        obtain ⟨v,hv,hc⟩ := ih (n-1) (by omega)
        refine ⟨(none,b) :: v, congrArg (List.cons (x,b)) hv, ?_⟩
        rw [show names ((none,b) :: v) = none :: names v from rfl, List.count_cons_self]
        omega
      · omega

private theorem mark (x : X) (P : Pres X) (n : ℕ) (hn : n ≤ occ P x) :
    ∃ Q : Pres (Option X), Q.map (rename (erase x)) = P ∧ occ Q none = n := by
  induction P generalizing n with
  | nil =>
    simp [occ,names] at hn
    exact ⟨[], rfl, hn.symm⟩
  | cons w P ih =>
    let k := (names w).count x
    have h : n ≤ k + occ P x := by simpa [occ, names, k] using hn
    obtain ⟨v, hv, he⟩ := markWord x w (min n k) (min_le_right _ _)
    obtain ⟨Q, hQ, hm⟩ := ih (n - k) (by omega)
    refine ⟨v :: Q, by simp [hv, hQ], ?_⟩
    have hh : occ (v :: Q) none = (names v).count none + occ Q none := by simp [occ,names]
    omega

private theorem erase_count (x y : X) (L : Word (Option X)) :
    (names (rename (erase x) L)).count y =
      (names L).count (some y) + if y = x then (names L).count none else 0 := by
  induction L with
  | nil => simp [names, rename]
  | cons a L ih =>
    rcases a with ⟨(_|z),b⟩
    · by_cases h : y = x
      · subst y
        simp [names, rename, erase] at ih ⊢
        omega
      · simp [names, rename, erase, h, Ne.symm h] at ih ⊢
        omega
    · by_cases h : y = x <;> by_cases k : z = y <;>
        simp [names, rename, erase, h, k, List.count_cons] at ih ⊢
      all_goals omega

variable [Fintype X]

def overload (P : Pres X) : ℕ := ∑ x, (occ P x - 3)

private theorem overload_bound (P : Pres X) : overload P ≤ letters P := by
  have hc (s : List X) : ∑ x : X, s.count x = s.length := by
    induction s with
    | nil => simp
    | cons y s ih =>
      simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, ih]
      simp
  calc
    _ ≤ ∑ x, occ P x := Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    _ = letters P := by simpa only [occ, names, letters, List.length_map] using hc (names P.flatten)

private theorem split_step (P : Pres X) (hs : Short P) (x : X) (hx : 3 < occ P x) :
    ∃ Q : Pres (Option X), Same P Q ∧ Short Q ∧
      overload Q + 1 = overload P ∧ size Q = size P + 4 := by
  obtain ⟨Q, hQ, h2⟩ := mark x P 2 (by omega)
  let R : Pres (Option X) := [(none,false),(some x,true)] :: Q
  have hocc (y : X) : occ P y = occ Q (some y) + if y = x then 2 else 0 := by
    rw [← hQ]
    have h := erase_count x y Q.flatten
    change (names (rename (erase x) Q.flatten)).count y =
      occ Q (some y) + if y = x then occ Q none else 0 at h
    rw [h2] at h
    unfold rename at h
    rw [List.map_flatten] at h
    exact h
  refine ⟨R, fresh [(x,true)] ?_, ?_, ?_, ?_⟩
  · intro G sg g
    rw [← hQ]
    simp only [R, sat_cons, eval_cons, eval_nil, sign, Bool.false_eq_true,
      ite_false, ite_true, mul_one, inv_mul_eq_one, sat_rename, Function.comp_apply]
    constructor
    · rintro ⟨he, hg⟩
      have ha : (g ∘ some) ∘ erase x = g := by
        funext z; cases z with
        | none => exact he.symm
        | some => rfl
      exact ⟨he, by rw [ha]; exact hg⟩
    · rintro ⟨he, hg⟩
      have ha : (g ∘ some) ∘ erase x = g := by
        funext z; cases z with
        | none => exact he.symm
        | some => rfl
      exact ⟨he, by rw [ha] at hg; exact hg⟩
  · intro w hw
    rcases List.mem_cons.mp hw with h|h
    · rw [h]; simp
    · have hm : rename (erase x) w ∈ P := hQ ▸ List.mem_map_of_mem h
      simpa [rename] using hs _ hm
  · have hr (y : X) : occ R (some y) = occ Q (some y) + if x = y then 1 else 0 := by
      simp [R, occ, names, List.count_cons]
    have hnone : occ R none = 3 := by
      simp [R,occ,names] at h2 ⊢
      omega
    unfold overload
    rw [Fintype.sum_option, hnone]
    simp only [Nat.sub_self, zero_add]
    have he : 1 = ∑ y : X, if x = y then 1 else 0 := by simp
    conv => lhs; rhs; rw [he]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [hr, hocc]
    by_cases h : x = y
    · subst y
      have hh := hocc x
      simp at hh ⊢
      omega
    · simp [h, Ne.symm h]
  · have he : List.length ∘ rename (erase x) = List.length := by
      funext w; simp [rename]
    rw [← hQ]
    simp [size,letters,R,he]
    omega

private theorem split_all (n : ℕ) (A : Type) [Fintype A] [DecidableEq A] [BEq A]
    [LawfulBEq A] (P : Pres A) (hs : Short P) (hn : overload P ≤ n) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : BEq Y) (_ : LawfulBEq Y) (Q : Pres Y),
      Same P Q ∧ Short Q ∧ (∀ y, occ Q y ≤ 3) ∧ size Q ≤ size P + 4 * n := by
  induction n generalizing A with
  | zero =>
    have h : ∀ y, occ P y ≤ 3 := by
      intro y
      by_contra! hc
      obtain ⟨Q, _, _, he, _⟩ := split_step P hs y hc
      omega
    exact ⟨A, inferInstance, inferInstance, inferInstance, P, Same.refl P, hs, h, by omega⟩
  | succ n ih =>
    by_cases h : ∀ y, occ P y ≤ 3
    · exact ⟨A, inferInstance, inferInstance, inferInstance, P, Same.refl P, hs, h, by omega⟩
    push Not at h
    obtain ⟨x,hx⟩ := h
    obtain ⟨Q,he,ht,hq,hb⟩ := split_step P hs x hx
    obtain ⟨Y,yf,yb,yl,R,hr,hs',ho,hm⟩ := ih _ Q ht (by omega)
    exact ⟨Y,yf,yb,yl,R,he.trans hr,hs',ho,by omega⟩

omit [DecidableEq X] [BEq X] [LawfulBEq X] in
/-- Linear-size conversion to simultaneous arity and occurrence three. The witness is
    independent of the target and preserves every image-restricted count. -/
theorem sparse_presentation (P : Pres X) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : BEq Y) (_ : LawfulBEq Y) (Q : Pres Y),
      Same P Q ∧ Short Q ∧ (∀ y, occ Q y ≤ 3) ∧ size Q ≤ 25 * size P := by
  classical
  obtain ⟨Y,yf,yd,Q,he,ht,hb⟩ := shorten (letters P) _ P (excess_bound P)
  obtain ⟨A,af,ab,al,R,hr,hs,ho,hm⟩ := split_all (letters Q) _ Q ht (overload_bound Q)
  exact ⟨A,af,ab,al,R,he.trans hr,hs,ho,by unfold size at *; omega⟩

end GroupMaps.Sparse
