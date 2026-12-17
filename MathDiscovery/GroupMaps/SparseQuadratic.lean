import MathDiscovery.GroupMaps.Sparse
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact integer histograms in a fixed assignment space. Removed names remain
    present as dummy coordinates, so the updates divide out their free factors. -/

namespace GroupMaps.Sparse

open scoped commutatorElement
open Function
variable {X G : Type} [Group G]

def invWord (w : Word X) : Word X := w.reverse.map fun t => (t.1, !t.2)

@[simp] theorem invWord_eval (w : Word X) (f : X → G) :
    eval f (invWord w) = (eval f w)⁻¹ := by
  induction w with
  | nil => simp [invWord]
  | cons a w ih =>
    have h : invWord (a :: w) = invWord w ++ [(a.1, !a.2)] := by simp [invWord]
    rw [h, eval_append, ih]
    cases a with
    | mk x b => cases b <;> simp [sign]

@[simp] theorem invWord_length (w : Word X) : (invWord w).length = w.length := by
  simp [invWord]

variable [DecidableEq X]

def cnt (x : X) (w : Word X) := (names w).count x

@[simp] theorem cnt_nil (x : X) : cnt x [] = 0 := rfl

@[simp] theorem cnt_cons (x : X) (a : X × Bool) (w : Word X) :
    cnt x (a :: w) = cnt x w + if a.1 = x then 1 else 0 := by
  simp [cnt,names,List.count_cons]

@[simp] theorem cnt_append (x : X) (u v : Word X) :
    cnt x (u ++ v) = cnt x u + cnt x v := by simp [cnt,names]

@[simp] theorem cnt_inv (x : X) (w : Word X) : cnt x (invWord w) = cnt x w := by
  simp [invWord,cnt,names,Function.comp_def]

@[simp] theorem occ_cons (w : Word X) (P : Pres X) (x : X) :
    occ (w :: P) x = cnt x w + occ P x := by simp [occ,cnt,names]

theorem eval_update {w : Word X} {x : X} (h : cnt x w = 0) (f : X → G) (u : G) :
    eval (update f x u) w = eval f w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [cnt_cons] at h
    have ha : a.1 ≠ x := by intro he; simp [he] at h
    rw [eval_cons, update_of_ne ha, ih (by omega), eval_cons]

theorem sat_update {P : Pres X} {x : X} (h : occ P x = 0) (f : X → G) (u : G) :
    Sat P (update f x u) ↔ Sat P f := by
  induction P with
  | nil => simp [Sat]
  | cons w P ih =>
    rw [occ_cons] at h
    rw [sat_cons, sat_cons, eval_update (w:=w) (by omega), ih (by omega)]

def signPerm (s : Bool) : Equiv.Perm G where
  toFun := sign s
  invFun := sign s
  left_inv x := by cases s <;> simp [sign]
  right_inv x := by cases s <;> simp [sign]

def resamplePerm (x : X) : Equiv.Perm ((X → G) × G) where
  toFun p := (update p.1 x p.2, p.1 x)
  invFun p := (update p.1 x p.2, p.1 x)
  left_inv p := by simp
  right_inv p := by simp

variable [Fintype X] [Fintype G]

omit [Group G] in
theorem resample (x : X) (F : (X → G) → ℕ) :
    Fintype.card G * ∑ f, F f = ∑ f : X → G, ∑ z : G, F (update f x z) := by
  have h := (Equiv.sum_comp (resamplePerm x) (fun p : (X → G) × G => F p.1)).symm
  simpa [Fintype.sum_prod_type, resamplePerm, Finset.mul_sum] using h

open scoped Classical in
noncomputable def hit (P : Pres X) (w : Word X) (t : G) (f : X → G) : ℕ :=
  if Sat P f ∧ eval f w = t then 1 else 0

noncomputable def hist (P : Pres X) (w : Word X) (t : G) := ∑ f : X → G, hit P w t f

inductive Op
  | square | crossing | drop | test

def Op.run [DecidableEq G] (op : Op) (v : G → ℕ) (t : G) : ℕ :=
  match op with
  | .square => (∑ z : G, v ((z*z)⁻¹ * t)) / Fintype.card G
  | .crossing => (∑ x : G, ∑ y : G, v (⁅x,y⁆⁻¹ * t)) / (Fintype.card G * Fintype.card G)
  | .drop => v t / Fintype.card G
  | .test => if t = 1 then v 1 else 0

variable [DecidableEq G]

theorem square_update (P : Pres X) (x : X) (s : Bool) (A B : Word X)
    (hx : occ P x = 0) (ha : cnt x A = 0) (hb : cnt x B = 0) :
    hist P ((x,s) :: A ++ (x,s) :: B) =
      Op.square.run (hist P (invWord A ++ B) : G → ℕ) := by
  classical
  funext t
  suffices Fintype.card G * hist P ((x,s) :: A ++ (x,s) :: B) t =
      ∑ z : G, hist P (invWord A ++ B) ((z*z)⁻¹ * t) by
    rw [Op.run, ← this, Nat.mul_div_cancel_left _ Fintype.card_pos]
  unfold hist
  rw [resample x, Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun (z : G) f =>
    hit P (invWord A ++ B) ((z*z)⁻¹ * t) f)]
  apply Fintype.sum_congr
  intro f
  let e : Equiv.Perm G := (signPerm s).trans (Equiv.mulRight (eval f A))
  apply Fintype.sum_equiv e
  intro z
  have eq : sign s z * (eval f A * (sign s z * eval f B)) =
      (e z * e z) * ((eval f A)⁻¹ * eval f B) := by
    change _ = (sign s z * eval f A * (sign s z * eval f A)) * _
    group
  simp only [hit, sat_update hx, List.cons_append, eval_cons, eval_append, update_self,
    eval_update ha, eval_update hb, invWord_eval, eq, eq_inv_mul_iff_mul_eq]

/-- Conjugating every letter by the value of an initial block is reversible. -/
def conjAssign (u : G) (f : X → G) : X → G := fun x => u * f x * u⁻¹

omit [Fintype X] [DecidableEq X] [Fintype G] [DecidableEq G] in
theorem eval_conj (w : Word X) (u : G) (f : X → G) :
    eval (conjAssign u f) w = u * eval f w * u⁻¹ := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [eval_cons, ih, eval_cons]
    cases a with
    | mk x b => cases b <;> simp [sign, conjAssign]; group

def rotatePerm (A : Word X) : Equiv.Perm (X → G) where
  toFun f := conjAssign (eval f A) f
  invFun f := conjAssign (eval f A)⁻¹ f
  left_inv f := by
    funext x
    dsimp only
    rw [eval_conj]
    unfold conjAssign
    group
  right_inv f := by
    funext x
    dsimp only
    rw [eval_conj]
    unfold conjAssign
    group

omit [DecidableEq G] in
theorem hist_rotate (P : Pres X) (A B : Word X) :
    (hist P (A ++ B) : G → ℕ) = hist P (B ++ A) := by
  classical
  funext t
  apply Fintype.sum_equiv (rotatePerm A)
  intro f
  have h : Sat P (rotatePerm A f) ↔ Sat P f := by
    simp [Sat, rotatePerm, eval_conj, mul_eq_one_iff_eq_inv]
  have he : eval (rotatePerm A f) (B ++ A) = eval f (A ++ B) := by
    change eval (conjAssign (eval f A) f) _ = _
    rw [eval_conj, eval_append, eval_append]
    group
  simp only [hit, h, he]

omit [DecidableEq G] in
theorem cancel_update (P : Pres X) (x : X) (s : Bool) (B : Word X) :
    (hist P ((x,s) :: (x,!s) :: B) : G → ℕ) = hist P B := by
  classical
  funext t
  apply Fintype.sum_congr
  intro f
  have h : eval f ((x,s) :: (x,!s) :: B) = eval f B := by
    cases s <;> simp [sign]
  simp only [hit,h]

omit [Group G] [DecidableEq G] in
theorem resample₂ (x y : X) (F : (X → G) → ℕ) :
    (Fintype.card G * Fintype.card G) * ∑ f, F f =
      ∑ f : X → G, ∑ u : G, ∑ v : G, F (update (update f x u) y v) := by
  rw [mul_assoc, resample y, resample x]

theorem crossing_update (P : Pres X) (x y : X) (s b : Bool) (A B C D : Word X)
    (hne : x ≠ y) (hx : occ P x = 0) (hy : occ P y = 0)
    (ha : cnt x (A ++ B ++ C ++ D) = 0) (hb : cnt y (A ++ B ++ C ++ D) = 0) :
    hist P ((x,s) :: (A ++ (y,b) :: (B ++ (x,!s) :: (C ++ (y,!b) :: D)))) =
      Op.crossing.run (hist P (D ++ (C ++ B ++ A)) : G → ℕ) := by
  classical
  simp only [cnt_append, Nat.add_eq_zero_iff] at ha hb
  obtain ⟨⟨⟨hxa,hxb⟩,hxc⟩,hxd⟩ := ha
  obtain ⟨⟨⟨hya,hyb⟩,hyc⟩,hyd⟩ := hb
  rw [hist_rotate P D]
  funext t
  suffices (Fintype.card G * Fintype.card G) *
      hist P ((x,s) :: (A ++ (y,b) :: (B ++ (x,!s) :: (C ++ (y,!b) :: D)))) t =
      ∑ u : G, ∑ v : G, hist P ((C ++ B ++ A) ++ D) (⁅u,v⁆⁻¹ * t) by
    rw [Op.run, ← this, Nat.mul_div_cancel_left _ (Nat.mul_pos Fintype.card_pos Fintype.card_pos)]
  unfold hist
  rw [resample₂ x y]
  conv =>
    rhs
    arg 2
    ext
    rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro f
  let L := eval f C * eval f B * eval f A
  let e : Equiv.Perm G := (signPerm s).trans (Equiv.mulRight (eval f A * L⁻¹))
  let d : Equiv.Perm G := (signPerm b).trans ((Equiv.mulLeft L).trans
    (Equiv.mulRight (eval f B * eval f A * L⁻¹)))
  apply Fintype.sum_equiv e
  intro z
  apply Fintype.sum_equiv d
  intro q
  have neg (i : Bool) (a : G) : sign (!i) a = (sign i a)⁻¹ := by cases i <;> simp [sign]
  have eq : sign s z * (eval f A * (sign b q * (eval f B * ((sign s z)⁻¹ *
      (eval f C * ((sign b q)⁻¹ * eval f D)))))) =
      ⁅e z,d q⁆ * (L * eval f D) := by
    change _ = ⁅sign s z * (eval f A * L⁻¹), L * sign b q * (eval f B * eval f A * L⁻¹)⁆ * _
    rw [commutatorElement_def]
    unfold L
    group
  simp only [hit, sat_update hy, sat_update hx, eval_cons, eval_append,
    update_of_ne hne, update_self, eval_update hya, eval_update hyb, eval_update hyc,
    eval_update hyd, eval_update hxa, eval_update hxb, eval_update hxc, eval_update hxd,
    neg, eq, eq_inv_mul_iff_mul_eq, L]

end GroupMaps.Sparse
