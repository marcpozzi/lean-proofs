import MathDiscovery.GroupMaps.Paths

/-! A uniform assembler from named stack instructions to the paper's ordered
NAND traces. Each instruction emits exactly two gates, so a temporary at
depth i has physical address 2i. A missing name reads false. -/
namespace GroupMaps.Machine
open Paths

variable {R : Type} {m : ℕ}

inductive Op (m : ℕ) (R : Type)
  | val (b : Bool)
  | witness (i : Fin m)
  | read (r : R)
  | combine (d : ℕ)

abbrev Cmd (m : ℕ) (R : Type) := Option R × Op m R

structure Stack (m : ℕ) (R : Type) where
  n : ℕ
  tr : Trace m (2*n)
  keys : List (Option R)
  length : keys.length = n

namespace Stack

def empty (m : ℕ) (R : Type) : Stack m R := ⟨0,.input,[],rfl⟩

variable (s : Stack m R) (w : Bit m)

def slot (i : ℕ) : Bool :=
  if h : i < s.n then s.tr.run w ⟨2*i, by omega⟩ else false

def pair (tag : Option R) (g : Gate (m+2*s.n)) (h : Gate (m+2*s.n+1)) : Stack m R where
  n := s.n+1
  tr := (s.tr.step g).step h
  keys := tag :: s.keys
  length := by simp [s.length]

theorem top (tag : Option R) (g : Gate (m+2*s.n)) (h : Gate (m+2*s.n+1)) :
    (s.pair tag g h).slot w 0 = h.value ((s.tr.step g).run w) := by
  simp [slot,pair,Trace.run,Fin.cons]

theorem older (tag : Option R) (g : Gate (m+2*s.n)) (h : Gate (m+2*s.n+1)) (i : ℕ) :
    (s.pair tag g h).slot w (i+1) = s.slot w i := by
  unfold slot
  by_cases hi : i < s.n
  · have hh : i+1 < (s.pair tag g h).n := Nat.succ_lt_succ hi
    rw [dite_eq_left hh, dite_eq_left hi]
    let j : Fin (m+2*s.n) := ⟨2*i,by omega⟩
    change ((s.tr.step g).step h).run w j.succ.succ = s.tr.run w j
    simp [Trace.run]
  · have hh : ¬ i+1 < (s.pair tag g h).n := Nat.not_lt.mpr (Nat.succ_le_succ (by omega))
    rw [dite_eq_right hh,dite_eq_right hi]

def copy (tag : Option R) (i : Fin (m+2*s.n)) :=
  s.pair tag (.nand i i) (.nand 0 0)

theorem copy_top (tag : Option R) (i : Fin (m+2*s.n)) :
    (s.copy tag i).slot w 0 = s.tr.run w i := by
  rw [copy,top]
  simp [Gate.value,Trace.run]

theorem base {k : ℕ} (t : Trace m k) (i : Fin m) :
    t.run w ⟨k+i.val,by omega⟩ = w i := by
  induction t with
  | input => simp [Trace.run]
  | @step k t g ih =>
    let j : Fin (m+k) := ⟨k+i.val,by omega⟩
    have eq : (⟨(k+1)+i.val,by omega⟩ : Fin (m+(k+1))) = j.succ := by
      apply Fin.ext
      simp [j]; omega
    rw [eq,Trace.run,Fin.cons_succ]
    exact ih

variable [DecidableEq R]

def bank (r : R) := s.slot w (s.keys.idxOf (some r))

def push (tag : Option R) : Op m R → Stack m R
  | .val b => s.pair tag (.constant false) (.constant b)
  | .witness i => s.copy tag ⟨2*s.n+i.val,by omega⟩
  | .read r =>
    let i := s.keys.idxOf (some r)
    if hi : i < s.n then s.copy tag ⟨2*i,by omega⟩
    else s.pair tag (.constant false) (.constant false)
  | .combine d =>
    if hd : d < s.n then
      s.pair tag (.constant false) (.nand ⟨1,by omega⟩ ⟨2*d+1,by omega⟩)
    else s.pair tag (.constant false) (.constant true)

def result : Op m R → Bool
  | .val b => b
  | .witness i => w i
  | .read r => s.bank w r
  | .combine d => !(s.slot w 0 && s.slot w d)

theorem push_top (tag : Option R) (op : Op m R) :
    (s.push tag op).slot w 0 = s.result w op := by
  cases op with
  | val => rw [push,top]; rfl
  | witness => rw [push,copy_top,base]; rfl
  | read r =>
    simp only [push,result,bank]
    conv => rhs; rw [slot]
    by_cases hi : s.keys.idxOf (some r) < s.n
    · rw [dite_eq_left hi,dite_eq_left hi]
      exact s.copy_top w tag _
    · rw [dite_eq_right hi,dite_eq_right hi]
      exact s.top w tag _ _
  | combine d =>
    rw [push,result]
    split
    · rename_i hd
      rw [top,slot,slot,dite_eq_left (show 0 < s.n by omega),dite_eq_left hd]
      simp only [Gate.value,Trace.run]
      rfl
    · rename_i hd
      rw [top,slot,slot,dite_eq_right hd]
      simp [Gate.value]

theorem effects (tag : Option R) (op : Op m R) :
    (s.push tag op).n = s.n+1 ∧ (s.push tag op).keys = tag :: s.keys ∧
      ∀ i, (s.push tag op).slot w (i+1) = s.slot w i := by
  cases op <;> simp only [push]
  all_goals try split
  all_goals exact ⟨rfl,rfl,s.older w _ _ _⟩

theorem untouched (tag : Option R) (op : Op m R) (r : R) (h : tag ≠ some r) :
    (s.push tag op).bank w r = s.bank w r := by
  rw [bank,(s.effects w tag op).2.1,List.idxOf_cons_ne _ h]
  exact (s.effects w tag op).2.2 _

theorem assigned (r : R) (op : Op m R) :
    (s.push (some r) op).bank w r = s.result w op := by
  rw [bank,(s.effects w _ op).2.1,List.idxOf_cons_self,s.push_top]

end Stack
end GroupMaps.Machine
