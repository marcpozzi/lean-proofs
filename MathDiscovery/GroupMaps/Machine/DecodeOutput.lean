import MathDiscovery.GroupMaps.Machine.DecodeTapes

/-! Canonical binary output for exact counting. Zero uses the empty word.
After a full reversal, suppress high zeroes until the first one. -/
namespace GroupMaps.Machine.Decode
open Code Function
noncomputable section

def pushDigit (b : Bool) (s : Bits) : Bits :=
  if b || !s.isEmpty then b::s else []

theorem canonical_cons (b : Bool) (x : ℕ) :
    pushDigit b (canonical x) = canonical (b.toNat + 2*x) := by
  have hv : b.toNat + 2*x = Nat.bit b x := by
    cases b <;> simp [Nat.bit_true_apply,Nat.bit_false_apply,add_comm]
  rw [hv]
  by_cases h : Nat.bit b x = 0
  · cases b
    · rw [Nat.bit_false_apply] at h
      rw [show x = 0 by omega]
      rfl
    · rw [Nat.bit_true_apply] at h; omega
  · have hh : (Nat.bit b x).testBit 0 = b ∧ Nat.bit b x / 2 = x := by
      cases b <;> simp [Nat.bit_false_apply,Nat.bit_true_apply,Nat.testBit_zero]
      omega
    conv_rhs => unfold canonical
    rw [Nat.size_bit h,digits,hh.1,hh.2]
    have hc : b || !(canonical x).isEmpty := by
      cases b
      · rw [Nat.bit_false_apply] at h
        have hl : 0 < (canonical x).length := by
          rw [canonical_length,Nat.size_pos]; omega
        cases e : canonical x with
        | nil => rw [e] at hl; contradiction
        | cons => rfl
      · rfl
    rw [pushDigit,hc]
    rfl

inductive Output where
  | scan (ls ms : Bits)
  | send (ms ls : Bits)
  | done (out : Bits)

def finish : Output → Output
  | .scan (b::ls) ms => .scan ls (b::ms)
  | .scan [] ms => .send ms []
  | .send (b::ms) ls => .send ms (pushDigit b ls)
  | .send [] ls => .done ls
  | .done s => .done s

theorem output_scan (ls ms : Bits) :
    finish^[ls.length+1] (.scan ls ms) = .send (ls.reverse ++ ms) [] := by
  induction ls generalizing ms with
  | nil => simp [finish]
  | cons x s ih =>
    rw [List.length_cons,iterate_succ_apply,finish,ih]
    simp

theorem output_send (s tail : Bits) :
    finish^[s.length] (.send (s.reverse ++ tail) []) = .send tail (canonical (val s)) := by
  induction s generalizing tail with
  | nil => rfl
  | cons b s ih =>
    rw [List.length_cons,iterate_succ_apply',List.reverse_cons,List.append_assoc,
      List.singleton_append,ih,finish,canonical_cons,val]

theorem output_steps (s : Bits) :
    finish^[2*s.length+2] (.scan s []) = .done (canonical (val s)) := by
  rw [show 2*s.length+2 = (s.length+1)+(s.length+1) by omega,iterate_add_apply,
    output_scan,iterate_succ_apply',output_send,finish]


variable {T : Type} [Group T] (D : Plan T) [Finite T]

theorem passes_length (f : Bool) (n : ℕ) (s : Bits) : (passes D f n s).length = s.length := by
  induction n generalizing f s with
  | zero => exact (div_invariant _ _).1
  | succ n ih => rw [passes,ih,(div_invariant _ _).1]

theorem exact_length (n : ℕ) (xs : Tracks T) (out : Bits)
    (h : (step D)^[exactCost D n xs.length] (.sum true n (zero D) xs []) = .done out) :
    out.length ≤ xs.length + q D := by
  rw [exactCost,iterate_add_apply,iterate_succ_apply',addition,step] at h
  split at h
  · rw [halt] at h
    cases h
    exact Nat.zero_le _
  · rw [← pad_length D xs,division] at h
    cases h
    rw [passes_length,pad_length]

def clock (n m : ℕ) := (2*m+2) + exactCost D n m + (2*(m+q D)+2)

omit [Finite T] in
theorem clock_poly {u w} (hu : Poly u) (hw : Poly w) :
    Poly (fun i => clock D (u i) (w i)) :=
  ((((Poly.c 2).mul hw).add (.c 2)).add (exact_poly D hu hw)).add
    (((Poly.c 2).mul (hw.add (.c _))).add (.c 2))

theorem exact_binary (n m : ℕ) (a : Finset T → ℕ) (h : ∀ S ∈ D.R.powerset, a S < 2^m) :
    ∃ (xs : Tracks T) (out : Bits),
      2*xs.length+2 + exactCost D n xs.length + (2*out.length+2) ≤ clock D n m ∧
      (feed D)^[2*xs.length+2] (.gather (fun S => canonical (a S)) []) = .done xs ∧
      (step D)^[exactCost D n xs.length] (.sum true n (zero D) xs []) = .done out ∧
      finish^[2*out.length+2] (.scan out []) = .done (canonical (D.exactDecoder n a)) := by
  obtain ⟨xs,out,hc,hf,hs,hv⟩ := canonical_exact D n m a h
  refine ⟨xs,out,?_,hf,hs,?_⟩
  · have hw : xs.length ≤ m := by
      by_contra! hh
      have := exact_mono D (le_refl n) hh.le
      omega
    have := exact_length D n xs out hs
    unfold clock
    omega
  · rw [output_steps,hv]

end
end GroupMaps.Machine.Decode
