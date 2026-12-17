import MathDiscovery.GroupMaps.Bits
import MathDiscovery.GroupMaps.Code
import MathDiscovery.GroupMaps.Machine.Poly

/-! Little-endian binary magnitudes. Answers occupy one synchronous track
    per fixed query, zero-extended to a common width. The scale is removed
    by repeated division by fixed constants. No large product is formed. -/
namespace GroupMaps.Machine.Decode
open Code

def val : Bits → ℕ
  | [] => 0
  | b::s => b.toNat + 2 * val s

theorem val_lt (s : Bits) : val s < 2^s.length := by
  induction s with
  | nil => decide
  | cons b s h =>
    rw [val,List.length_cons,pow_succ]
    cases b <;> simp <;> omega

theorem val_add (u v : Bits) : val (u ++ v) = val u + 2^u.length * val v := by
  induction u with
  | nil => simp [val]
  | cons b u ih =>
    rw [List.cons_append,val,val,ih,List.length_cons,pow_succ]
    ring

def digits : ℕ → ℕ → Bits
  | 0,_ => []
  | n+1,x => x.testBit 0 :: digits n (x/2)

theorem digit_value (n x : ℕ) (h : x < 2^n) : val (digits n x) = x := by
  induction n generalizing x with
  | zero => simp [digits,val]; omega
  | succ n ih =>
    rw [pow_succ] at h
    rw [digits,val,ih _ (by omega),Nat.testBit_zero]
    by_cases he : x % 2 = 1 <;> simp [he] <;> omega

/- High-to-low transducer for division by a fixed positive integer.
    Each state is the remainder. Each step emits one bit. -/
variable {d : ℕ}

def quotientBit (r : Fin d) (b : Bool) : Bool :=
  decide (d ≤ 2*r.val + b.toNat)

def update (r : Fin d) (b : Bool) : Fin d :=
  ⟨(2*r.val+b.toNat) % d,Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩

theorem local_div (r : Fin d) (b : Bool) :
    d * (quotientBit r b).toNat + (update r b).val = 2*r.val+b.toNat := by
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  by_cases h : d ≤ 2*r.val+b.toNat
  · have hh := Nat.mod_eq_sub_mod h
    rw [Nat.mod_eq_of_lt (show 2*r.val+b.toNat-d < d by omega)] at hh
    simp [quotientBit,h,update,hh]
  · simp [quotientBit,h,update,Nat.mod_eq_of_lt (lt_of_not_ge h)]

/-- Input is a little-endian bit list, representing the contents of the
    stack in bottom-to-top order. The most significant digit is read first. -/
def divPass (h : 0 < d) : Bits → Fin d × Bits
  | [] => (⟨0,h⟩,[])
  | b::s =>
    let t := divPass h s
    (update t.1 b,quotientBit t.1 b::t.2)

theorem div_invariant (h : 0 < d) (s : Bits) :
    (divPass h s).2.length = s.length ∧
    d * val (divPass h s).2 + (divPass h s).1.val = val s := by
  induction s with
  | nil => simp [divPass,val]
  | cons b s ih =>
    refine ⟨by simp [divPass,ih.1],?_⟩
    simp only [divPass,val]
    rw [← ih.2]
    have q := local_div (divPass h s).1 b
    calc
      _ = 2 * (d * val (divPass h s).2) + (d * (quotientBit (divPass h s).1 b).toNat + (update (divPass h s).1 b).val) := by ring
      _ = _ := by rw [q]; ring

theorem div_spec (h : 0 < d) (s : Bits) :
    val (divPass h s).2 = val s / d := by
  rw [← (div_invariant h s).2,Nat.mul_add_div h,Nat.div_eq_of_lt (divPass h s).1.isLt,
    Nat.add_zero]

end GroupMaps.Machine.Decode
