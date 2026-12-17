import MathDiscovery.GroupMaps.Code

/-! Deterministic local changes of presentation. One fresh name represents
either a product of two signed letters or a second copy of an old name. -/
namespace GroupMaps.Machine.Thin
open Sparse Code

variable {X : Type}

structure Cut (X : Type) where
  a : X × Bool
  b : X × Bool
  tail : Sparse.Word X
  rest : Pres X

def seek : Pres X → Option (Cut X)
  | [] => none
  | (a :: b :: c :: d :: w) :: P => some ⟨a,b,c::d::w,P⟩
  | w :: P => (seek P).map fun z => {z with rest := w :: z.rest}

def Found (P : Pres X) : Option (Cut X) → Prop
  | none => Short P
  | some z => ∃ U V : Pres X, P = U ++ (z.a :: z.b :: z.tail) :: V ∧
      z.rest = U ++ V ∧ 2 ≤ z.tail.length

theorem seek_ok (P : Pres X) : Found P (seek P) := by
  induction P with
  | nil => simp [seek,Found,Short]
  | cons w P ih =>
    by_cases h : 3 < w.length
    · match w with
      | a :: b :: c :: d :: w => exact ⟨[],P,rfl,rfl,by simp⟩
      | [] | [_] | [_,_] | [_,_,_] => simp at h
    · have e : seek (w :: P) = (seek P).map (fun z => {z with rest := w :: z.rest}) := by
        match w with
        | a :: b :: c :: d :: w => simp at h
        | [] | [_] | [_,_] | [_,_,_] => rfl
      rw [e]
      cases q : seek P with
      | none =>
        rw [q] at ih
        change Short P at ih
        simpa [Short,Found,ih] using (show w.length ≤ 3 ∧ Short P from ⟨by omega,ih⟩)
      | some z =>
        rw [q] at ih
        obtain ⟨U,V,rfl,hv,hl⟩ := ih
        exact ⟨w::U,V,rfl,congrArg (List.cons w) hv,hl⟩

def Cut.out (z : Cut X) : Pres (Option X) :=
  ((none,false) :: rename some [z.a,z.b]) ::
    ((none,true) :: rename some z.tail) :: z.rest.map (rename some)

theorem excess_bound (P : Pres X) : excess P ≤ letters P := by
  induction P with
  | nil => exact le_rfl
  | cons w p ih =>
    simp [letters, excess] at ih ⊢
    omega

theorem cut_ok [Fintype X] {P : Pres X} {z : Cut X} (h : Found P (some z)) :
    Same P z.out ∧ excess z.out + 1 = excess P ∧ size z.out = size P + 4 := by
  rcases z with ⟨a,b,l,R⟩
  obtain ⟨U,V,rfl,rfl,hl⟩ := h
  let Q : Pres (Option X) := ((none, false) :: rename some [a,b]) ::
    ((none, true) :: rename some l) :: (U ++ V).map (rename some)
  change Same _ Q ∧ excess Q + 1 = _ ∧ size Q = _
  refine ⟨fresh [a,b] ?_, ?_, ?_⟩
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

variable [DecidableEq X] [BEq X] [LawfulBEq X]

private def erase (x : X) : Option X → X := (Option.getD · x)

def paintWord (x : X) : ℕ → Sparse.Word X → Sparse.Word (Option X)
  | _, [] => []
  | k, (y,b)::w =>
    if y = x ∧ 0 < k then (none,b) :: paintWord x (k-1) w
    else (some y,b) :: paintWord x k w

def paint (x : X) : ℕ → Pres X → Pres (Option X)
  | _, [] => []
  | k, w :: P => paintWord x k w :: paint x (k - (names w).count x) P

private theorem word_ok (x : X) (w : Sparse.Word X) (k : ℕ) :
    rename (erase x) (paintWord x k w) = w ∧
    (names (paintWord x k w)).count none = min k ((names w).count x) := by
  induction w generalizing k with
  | nil => simp [paintWord,names,rename]
  | cons a w ih =>
    rcases a with ⟨y,b⟩
    rw [paintWord]
    by_cases h : y = x
    · subst y
      cases k with
      | zero =>
        obtain ⟨ha,hb⟩ := ih 0
        simpa [names,rename,erase] using And.intro ha hb
      | succ k =>
        obtain ⟨ha,hb⟩ := ih k
        simp [names,rename,erase] at ha hb ⊢
        exact ⟨ha,by omega⟩
    · obtain ⟨ha,hb⟩ := ih k
      simpa [names,rename,erase,List.count_cons,h] using And.intro ha hb

private theorem paint_ok (x : X) (P : Pres X) (k : ℕ) :
    (paint x k P).map (rename (erase x)) = P ∧
    occ (paint x k P) none = min k (occ P x) := by
  induction P generalizing k with
  | nil => simp [paint,occ,names]
  | cons w P ih =>
    obtain ⟨ha,hb⟩ := word_ok x w k
    obtain ⟨hc,hd⟩ := ih (k - (names w).count x)
    refine ⟨by simp [paint,ha,hc],?_⟩
    simp [paint,occ,names] at hb hd ⊢
    omega

private theorem erase_count (x y : X) (L : Sparse.Word (Option X)) :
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

theorem overload_bound (P : Pres X) : overload P ≤ letters P := by
  have hc (s : List X) : ∑ x : X, s.count x = s.length := by
    induction s with
    | nil => simp
    | cons y s ih =>
      simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, ih]
      simp
  calc
    _ ≤ ∑ x, occ P x := Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    _ = letters P := by simpa only [occ, names, letters, List.length_map] using hc (names P.flatten)

def duplicate (x : X) (P : Pres X) : Pres (Option X) :=
  [(none,false),(some x,true)] :: paint x 2 P

theorem duplicate_ok (P : Pres X) (hs : Short P) (x : X) (hx : 3 < occ P x) :
    Same P (duplicate x P) ∧ Short (duplicate x P) ∧
    overload (duplicate x P) + 1 = overload P ∧ size (duplicate x P) = size P + 4 := by
  let Q := paint x 2 P
  obtain ⟨hQ,h2⟩ := paint_ok x P 2
  change Q.map (rename (erase x)) = P at hQ
  change occ Q none = min 2 (occ P x) at h2
  rw [min_eq_left (by omega)] at h2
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
  change Same P R ∧ Short R ∧ overload R + 1 = _ ∧ size R = _
  refine ⟨fresh [(x,true)] ?_, ?_, ?_, ?_⟩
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


omit [DecidableEq X] [Fintype X] in
theorem occ_map {Y : Type} [BEq Y] [LawfulBEq Y] (e : X → Y)
    (he : Function.Injective e) (P : Pres X) (x : X) :
    occ (P.map (rename e)) (e x) = occ P x := by
  have h : (P.map (rename e)).flatten = rename e P.flatten := by
    unfold rename
    rw [List.map_flatten]
  rw [occ,h,occ,show names (rename e P.flatten) = (names P.flatten).map e by
    simp [names,rename,Function.comp_def], List.count_map_of_injective _ e he]

omit [DecidableEq X] [Fintype X] in
theorem occ_none (P : Pres X) : occ (P.map (rename some)) none = 0 := by
  have h : (P.map (rename some)).flatten = rename some P.flatten := by
    unfold rename
    rw [List.map_flatten]
  rw [occ,h]
  apply List.count_eq_zero_of_not_mem
  simp [names,rename]

theorem cut_load {P : Pres X} {z : Cut X} (h : Found P (some z)) :
    overload z.out = overload P := by
  rcases z with ⟨a,b,l,R⟩
  obtain ⟨U,V,rfl,rfl,hl⟩ := h
  let Q := (Cut.mk a b l (U++V)).out
  have hn : occ Q none = 2 := by
    have he := occ_none ((a::b::l)::(U++V))
    simp [occ,names,Q,Cut.out,rename] at he ⊢
    omega
  have hs (x : X) : occ Q (some x) = occ (U ++ (a::b::l)::V) x := by
    rw [← occ_map some (Option.some_injective _) (U ++ (a::b::l)::V) x]
    simp [occ,names,Q,Cut.out,rename,List.count_cons]
    omega
  change overload Q = _
  unfold overload
  rw [Fintype.sum_option,hn]
  simp [hs]

omit [DecidableEq X] [BEq X] [LawfulBEq X] [Fintype X] in
theorem short_zero (P : Pres X) (h : Short P) : excess P = 0 := by
  induction P with
  | nil => rfl
  | cons w P ih =>
    have hw := h w (by simp)
    have he := ih (fun u hu => h _ (List.mem_cons_of_mem _ hu))
    simp [excess] at he ⊢
    omega

variable {n : ℕ}

def index (P : Pres (Option (Fin n))) : Packet :=
  ⟨n+1,P.map (rename (finSuccEquiv n).symm)⟩

def load (D : Packet) := excess D.2 + overload D.2

theorem index_ok (P : Pres (Option (Fin n))) :
    Same P (index P).2 ∧ size (index P).2 = size P ∧
      load (index P) = excess P + overload P := by
  let e := (finSuccEquiv n).symm
  refine ⟨reindex e P,reindex_size e P,congrArg₂ (· + ·) ?_ ?_⟩
  · simp [excess,index,rename,Function.comp_def]
  · change overload (P.map (rename e)) = overload P
    unfold overload
    rw [← Equiv.sum_comp e (fun y => occ (P.map (rename e)) y - 3)]
    simp [occ_map _ e.injective]

end GroupMaps.Machine.Thin
