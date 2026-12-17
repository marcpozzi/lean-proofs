import MathDiscovery.GroupMaps.SparseWords

/-! Programs for coefficient-free presentations in the two low-incidence regimes. -/

namespace GroupMaps.Sparse

open Function

variable {X : Type} [DecidableEq X] {G : Type} [Group G]

def replace (x : X) (r w : Word X) : Word X :=
  w.flatMap fun t => if t.1 = x then (if t.2 then r else invWord r) else [t]

def solve (s : Bool) (A B : Word X) : Word X :=
  if s then invWord (B ++ A) else B ++ A

@[simp] theorem eval_replace (f : X → G) (x : X) (r w : Word X) :
    eval f (replace x r w) = eval (update f x (eval f r)) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨y,b⟩
    by_cases h : y = x
    · subst y
      cases b <;> simp [replace,sign] at ih ⊢ <;> rw [ih]
    · simp [replace,h] at ih ⊢
      rw [ih]

@[simp] theorem sat_replace (f : X → G) (x : X) (r : Word X) (P : Pres X) :
    Sat (P.map (replace x r)) f ↔ Sat P (update f x (eval f r)) := by simp [Sat]

theorem cnt_replace (x y : X) (r w : Word X) :
    cnt y (replace x r w) + (if x = y then cnt x w else 0) =
    cnt y w + cnt x w * cnt y r := by
  induction w with
  | nil => simp [replace]
  | cons a w ih =>
    have hh : replace x r (a :: w) =
        (if a.1 = x then (if a.2 then r else invWord r) else [a]) ++ replace x r w := rfl
    rw [hh]
    rcases a with ⟨z,b⟩
    by_cases hx : z = x
    · subst z
      cases b <;> by_cases hy : x = y <;>
        simp [hy, Nat.add_mul] at ih ⊢ <;> omega
    · simp [hx]
      split_ifs at ih ⊢ <;> omega

theorem occ_replace (x y : X) (r : Word X) (P : Pres X) :
    occ (P.map (replace x r)) y + (if x = y then occ P x else 0) =
    occ P y + occ P x * cnt y r := by
  induction P with
  | nil => simp [occ,names]
  | cons w P ih =>
    have hw := cnt_replace x y r w
    by_cases he : x = y <;> simp only [List.map_cons,occ_cons,Nat.add_mul,he,ite_true,
      ite_false] at ih hw ⊢ <;> omega

theorem short_replace (x : X) (r w : Word X) (h : r.length ≤ 1) :
    (replace x r w).length ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    have hh : replace x r (a :: w) =
        (if a.1 = x then (if a.2 then r else invWord r) else [a]) ++ replace x r w := rfl
    rw [hh, List.length_append, List.length_cons]
    split
    · split
      · omega
      · rw [invWord_length]; omega
    · simp; omega

theorem eval_solve (f : X → G) (x : X) (s : Bool) (A B : Word X)
    (ha : cnt x A = 0) (hb : cnt x B = 0) (u : G) :
    eval (update f x u) (A ++ (x,s) :: B) = 1 ↔ u = eval f (solve s A B) := by
  rw [eval_append, eval_cons, eval_update ha, eval_update hb, update_self]
  rw [← mul_assoc, mul_eq_one_iff_eq_inv, ← eq_inv_mul_iff_mul_eq]
  cases s <;> simp [solve, sign]
  rw [← mul_inv_rev, inv_inj]

variable [Fintype X] [Fintype G] [DecidableEq G]

theorem remove_single (P : Pres X) (x : X) (s : Bool) (A B : Word X)
    (ha : cnt x A = 0) (hb : cnt x B = 0) :
    hist ((A ++ (x,s) :: B) :: P) [] =
      Op.drop.run (hist (P.map (replace x (solve s A B))) [] : G → ℕ) := by
  classical
  funext t
  suffices Fintype.card G * hist ((A ++ (x,s) :: B) :: P) [] t =
      hist (P.map (replace x (solve s A B))) [] t by
    rw [Op.run, ← this, Nat.mul_div_cancel_left _ Fintype.card_pos]
  unfold hist
  rw [resample x]
  apply Fintype.sum_congr
  intro f
  rw [Finset.sum_eq_single (eval f (solve s A B))]
  · simp only [hit,sat_cons,eval_solve f x s A B ha hb, sat_replace, true_and, eval_nil]
  · intro u _ ne
    simp only [hit,sat_cons,eval_solve f x s A B ha hb,ne,false_and,ite_false]
  · simp

theorem test_head (P : Pres X) (w : Word X) :
    (hist (w :: P) [] : G → ℕ) = Op.test.run (hist P w) := by
  classical
  funext t
  by_cases ht : t = 1
  · subst t
    simp only [Op.run, ite_true]
    apply Fintype.sum_congr
    intro f
    simp [hit,and_comm]
  · simp [Op.run, hist, hit, ht, Ne.symm ht]

def seed (G : Type) [Group G] [Fintype G] [DecidableEq G] (n : ℕ) (t : G) : ℕ :=
  if t = 1 then Fintype.card G ^ n else 0

theorem seed_empty : (hist ([] : Pres X) [] : G → ℕ) = seed G (Fintype.card X) := by
  classical
  funext t
  by_cases ht : t = 1
  · simp [hist,hit,Sat,seed,ht]
  · simp [hist,hit,Sat,seed,ht,Ne.symm ht]

def Program (P : Pres X) (cost : ℕ) : Prop :=
  ∃ ops : List Op, ops.length ≤ cost ∧
    ∀ (T : Type) [Group T] [Fintype T] [DecidableEq T],
      (hist P [] : T → ℕ) = run ops (seed T (Fintype.card X))

def Quadratic (P : Pres X) := ∀ x, occ P x ≤ 2

omit [Fintype X] in
private theorem sub_quad {P : Pres X} {x : X} {s : Bool} {A B : Word X}
    (h : Quadratic ((A ++ (x,s) :: B) :: P)) :
    Quadratic (P.map (replace x (solve s A B))) := by
  intro y
  have hx := h x
  have hy := h y
  have hh := occ_replace x y (solve s A B) P
  have he : cnt y (solve s A B) = cnt y B + cnt y A := by cases s <;> simp [solve]
  simp only [occ_cons, cnt_append,cnt_cons,ite_true] at hx hy
  rw [he] at hh
  have hq : occ P x ≤ 1 := by omega
  have hm := Nat.mul_le_mul_right (cnt y B + cnt y A) hq
  rw [one_mul] at hm
  omega

private theorem letters_sum (P : Pres X) : ∑ x, occ P x = letters P := by
  have hc (s : List X) : ∑ x : X, s.count x = s.length := by
    induction s with
    | nil => simp
    | cons y s ih =>
      simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, ih]
      simp
  simpa only [occ,names,letters,List.length_map] using hc (names P.flatten)

private theorem sub_size {P : Pres X} {x : X} {s : Bool} {A B : Word X}
    (h : Quadratic ((A ++ (x,s) :: B) :: P)) :
    letters (P.map (replace x (solve s A B))) ≤ letters ((A ++ (x,s) :: B) :: P) := by
  rw [← letters_sum, ← letters_sum]
  apply Finset.sum_le_sum
  intro y _
  have hx := h x
  have hh := occ_replace x y (solve s A B) P
  have he : cnt y (solve s A B) = cnt y B + cnt y A := by cases s <;> simp [solve]
  simp only [occ_cons,cnt_append,cnt_cons,ite_true] at hx ⊢
  rw [he] at hh
  have hq : occ P x ≤ 1 := by omega
  have hm := Nat.mul_le_mul_right (cnt y B + cnt y A) hq
  rw [one_mul] at hm
  omega

theorem quadratic_program (P : Pres X) (h : Quadratic P) :
    Program P (letters P + P.length) := by
  have ih (Q : Pres X) (_ : Q.length < P.length) (hq : Quadratic Q) := quadratic_program Q hq
  cases P with
    | nil =>
      exact ⟨[], by simp, fun _ _ _ _ => seed_empty⟩
    | cons w P =>
      by_cases hc : ∃ x, cnt x w = 1
      · obtain ⟨x,hx⟩ := hc
        obtain ⟨A,B,s,rfl⟩ := split_letter (by omega : 0 < cnt x w)
        simp only [cnt_append,cnt_cons,ite_true] at hx
        obtain ⟨ops,ho,hh⟩ := ih (P.map (replace x (solve s A B))) (by simp) (sub_quad h)
        refine ⟨.drop :: ops, ?_, ?_⟩
        · have hsize := sub_size h
          rw [List.length_map] at ho
          simp only [List.length_cons]; omega
        · intro T g f d
          rw [remove_single P x s A B (by omega) (by omega), hh T]
          rfl
      · push Not at hc
        have hp : Paired P w := fun x => ⟨hc x, by simpa only [occ_cons] using h x⟩
        have hq : Quadratic P := fun x => by have := hp x; omega
        obtain ⟨ops,ho,hh⟩ := paired_program w hp
        obtain ⟨tail,ht,hh'⟩ := ih P (by simp) hq
        refine ⟨.test :: (ops ++ tail), ?_, ?_⟩
        · simp [letters] at ht ⊢; omega
        · intro T g f d
          rw [test_head,hh T,hh' T, ← run_append]
          rfl
termination_by P.length

private def sq (x : X) : Word X := [(x,true),(x,true)]

private theorem squarify (P : Pres X) (hs : ∀ w ∈ P, w.length ≤ 2)
    (h : ∀ w ∈ P, ∀ x, cnt x w ≠ 1) :
    ∃ Q : Pres X, Quadratic Q ∧ letters Q + Q.length ≤ 3 * Fintype.card X ∧
      ∀ (T : Type) [Group T] (f : X → T), Sat P f ↔ Sat Q f := by
  classical
  let S := Finset.univ.filter (fun x : X => ∃ s : Bool, [(x,s),(x,s)] ∈ P)
  have hc (l : List X) (x : X) : occ (l.map sq) x = 2 * l.count x := by
    induction l with
    | nil => simp [occ,names]
    | cons a l ih =>
      simp only [List.map_cons,occ_cons,ih,List.count_cons,beq_iff_eq]
      by_cases he : a = x <;> simp [sq,he]; omega
  have hl (l : List X) : letters (l.map sq) = 2 * l.length := by
    induction l with
    | nil => simp [letters]
    | cons a l ih =>
      simp [letters,sq] at ih ⊢
      omega
  refine ⟨S.toList.map sq, ?_, ?_, ?_⟩
  · intro x
    rw [hc]
    have := List.nodup_iff_count_le_one.mp S.nodup_toList x
    omega
  · rw [hl, List.length_map, Finset.length_toList]
    have := S.card_le_univ
    omega
  intro T st f
  have e (x : X) (s : Bool) :
      eval f [(x,s),(x,s)] = 1 ↔ eval f (sq x) = 1 := by
    cases s <;> simp [sq,sign,mul_eq_one_iff_eq_inv,eq_comm]
  constructor
  · intro hp w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    obtain ⟨s,hm⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
    exact (e _ s).mp (hp _ hm)
  · intro hq w hw
    have hh := hs w hw
    match w with
    | [] => rfl
    | [(x,s)] => exact False.elim (h _ hw x (by simp))
    | (x,s) :: (y,t) :: l =>
      have hl' : l = [] := by simp at hh; exact hh
      subst l
      have he : y = x := by
        by_contra hn
        exact h _ hw x (by simp [hn])
      subst y
      by_cases he : s = t
      · subst t
        have hm : x ∈ S.toList := Finset.mem_toList.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hw⟩)
        exact (e _ s).mpr (hq _ (List.mem_map_of_mem hm))
      · cases s <;> cases t <;> simp_all [sign]

omit [DecidableEq G] in
private theorem same_hist {P Q : Pres X} (he : ∀ f : X → G, Sat P f ↔ Sat Q f) :
    (hist P [] : G → ℕ) = hist Q [] := by
  classical
  funext t
  apply Fintype.sum_congr
  intro f
  simp only [hit,he]

theorem short_program (P : Pres X) (hs : ∀ w ∈ P, w.length ≤ 2) :
    Program P (P.length + 3 * Fintype.card X) := by
  by_cases h : ∀ w ∈ P, ∀ x, cnt x w ≠ 1
  · obtain ⟨Q,hq,hl,he⟩ := squarify P hs h
    obtain ⟨ops,ho,hh⟩ := quadratic_program Q hq
    refine ⟨ops,by omega,?_⟩
    intro T g f d
    rw [same_hist (he T), hh T]
  push Not at h
  obtain ⟨w,hw,x,hx⟩ := h
  have hl := hs w hw
  obtain ⟨U,V,rfl⟩ := List.append_of_mem hw
  obtain ⟨A,B,s,rfl⟩ := split_letter (by omega : 0 < cnt x w)
  simp only [cnt_append,cnt_cons,ite_true] at hx
  have hr : (solve s A B).length ≤ 1 := by
    simp only [List.length_append,List.length_cons] at hl
    cases s <;> simp [solve] <;> omega
  have hq : ∀ w ∈ (U ++ V).map (replace x (solve s A B)), w.length ≤ 2 := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact (short_replace _ _ _ hr).trans (hs _ (by simp at hu ⊢; tauto))
  obtain ⟨ops,ho,hh⟩ := short_program _ hq
  refine ⟨.drop :: ops, by simp at ho ⊢; omega, ?_⟩
  intro T g f d
  have he (f : X → T) : Sat (U ++ (A ++ (x,s) :: B) :: V) f ↔
      Sat ((A ++ (x,s) :: B) :: (U ++ V)) f := by
    simp only [sat_append,sat_cons]
    tauto
  rw [same_hist he, remove_single (U ++ V) x s A B (by omega) (by omega), hh T]
  rfl
termination_by P.length
decreasing_by subst P; simp

/-- One of the two syntactic bounds suffices. Each instruction computes at most
    a table on G by sums over G or G × G and exact division by fixed constants. -/
theorem sparse_count (P : Pres X)
    (h : Quadratic P ∨ ∀ w ∈ P, w.length ≤ 2) :
    ∃ ops : List Op, ops.length ≤ 3 * size P ∧
      ∀ (T : Type) [Group T] [Fintype T] [DecidableEq T],
        Nat.card (Solutions T P) = run ops (seed T (Fintype.card X)) 1 := by
  have hp : ∃ k, k ≤ 3 * size P ∧ Program P k := by
    rcases h with h|h
    · exact ⟨_,by unfold size; omega,quadratic_program P h⟩
    · exact ⟨_,by unfold size; omega,short_program P h⟩
  obtain ⟨k,hk,ops,ho,hh⟩ := hp
  refine ⟨ops,by omega,?_⟩
  intro T g f d
  classical
  rw [← hh T]
  simp [Solutions,Nat.card_eq_fintype_card,Fintype.card_subtype,hist,hit]

end GroupMaps.Sparse
