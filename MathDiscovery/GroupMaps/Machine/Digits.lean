import MathDiscovery.GroupMaps.Machine.Decode
import MathDiscovery.GroupMaps.Machine.Pipeline

/-! The count in a materialized row solver is a bit string.
Multiplication by a fixed group order keeps one bounded carry and appends
a fixed tail. Division uses the finite remainder machine. -/
namespace GroupMaps.Machine.Digits
open Code Decode
variable {g : ℕ}

def extend (g : ℕ) (r : Fin (g+1)) (b : Bool) := r.val + g*b.toNat

def carry (g : ℕ) (r : Fin (g+1)) (b : Bool) : Fin (g+1) :=
  ⟨extend g r b / 2,by cases b <;> simp [extend] <;> omega⟩

def low (g : ℕ) (r : Fin (g+1)) (b : Bool) := decide (extend g r b % 2 = 1)

def scale (g : ℕ) : Fin (g+1) → Bits → Bits
  | r, [] => Decode.digits g.size r.val
  | r, b::s => low g r b :: scale g (carry g r b) s

theorem invariant (r : Fin (g+1)) (s : Bits) :
    (scale g r s).length = s.length + g.size ∧ val (scale g r s) = r.val + g * val s := by
  induction s generalizing r with
  | nil =>
    have h : r.val < 2^g.size := lt_of_le_of_lt (Nat.le_of_lt_succ r.isLt) (Nat.lt_size_self _)
    have len (k a : ℕ) : (Decode.digits k a).length = k := by
      induction k generalizing a <;> simp [Decode.digits, *]
    simp [scale,len,val,digit_value _ _ h]
  | cons b s ih =>
    have hx : (low g r b).toNat + 2*(carry g r b).val = extend g r b := by
      by_cases h : extend g r b % 2 = 1 <;> simp [low,h,carry] <;> omega
    simp only [scale,val,List.length_cons,(ih _).1,(ih _).2]
    refine ⟨by omega,?_⟩
    unfold extend at hx
    rw [Nat.mul_add,Nat.mul_add g b.toNat,show g*(2*val s) = 2*(g*val s) by ring]
    omega

def start (g : ℕ) : ℕ → Meter Bits
  | 0 => ⟨[true],1⟩
  | n+1 =>
    let p := start g n
    ⟨scale g 0 p.val,p.steps + 4*(p.val.length+g.size+1)⟩

theorem start_spec (g n : ℕ) :
    val (start g n).val = g^n ∧ (start g n).val.length = 1+n*g.size ∧
    (start g n).steps ≤ 1+n*(4*(2+n*g.size)) := by
  induction n with
  | zero => simp [start,val]
  | succ n ih =>
    simp only [start,(invariant _ _).2,(invariant _ _).1,ih.1,ih.2,Fin.val_zero,
      Nat.zero_add,pow_succ']
    have h := ih.2.2.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4
        (Nat.add_le_add_left (Nat.mul_le_mul_right g.size (Nat.le_succ n)) _))) _)
    rw [Nat.succ_mul n g.size,Nat.succ_mul n (4*_)] at *
    exact ⟨trivial,by omega,by omega⟩

def divide (s : Bits) (d : ℕ) : Bits :=
  if h : 0 < d then (divPass h s).2 else []

theorem divide_spec (s : Bits) (d : ℕ) :
    val (divide s d) = val s / d ∧ (divide s d).length ≤ s.length := by
  unfold divide
  split
  · rename_i h
    exact ⟨div_spec h _,(div_invariant h _).1.le⟩
  · have : d = 0 := by omega
    simp [this,val]

end GroupMaps.Machine.Digits
