import MathDiscovery.GroupMaps.Machine.DecodeCarry

/-! A deterministic stack machine for the exact signed decoder.
The sole natural-number argument of a configuration is the depth of a unary
stack, matched only at zero or successor. For a fixed target all the other
control fields are finite. Each step either reads one column, handles one
bit on each of two stacks, or changes phase. The empty-input transition
switches to a fixed ROM of q blank columns for the carry flush. -/
namespace GroupMaps.Machine.Decode
open Code Function
noncomputable section
variable {T : Type} [Group T] (D : Plan T)

def divisor (first : Bool) := if first then Nat.card (MulAut T) else D.c

theorem divisor_pos [Finite T] (first : Bool) : 0 < divisor D first := by
  cases first
  · exact D.positive
  · exact Nat.card_pos

inductive State where
  | sum (input : Bool) (unary : ℕ) (z : Carry D) (xs : Tracks T) (rev : Bits)
  | div (first : Bool) (unary : ℕ) (r : Fin (divisor D first)) (ms out : Bits)
  | flip (unary : ℕ) (ls ms : Bits)
  | done (out : Bits)

variable [Finite T]
def step : State D → State D
  | .sum b n z (x::xs) s => .sum b n (advance D z x) xs (emit D z x::s)
  | .sum true n z [] s => .sum false n z (blank T (q D)) s
  | .sum false n z [] s =>
    if z.val < 0 then .done [] else .div true n ⟨0,divisor_pos D true⟩ s []
  | .div f n r (b::s) out => .div f n (update r b) s (quotientBit r b::out)
  | .div _ 0 _ [] out => .done out
  | .div _ (n+1) _ [] out => .flip n out []
  | .flip n (b::s) ms => .flip n s (b::ms)
  | .flip n [] ms => .div false n ⟨0,divisor_pos D false⟩ ms []
  | .done out => .done out

theorem sum_steps (b : Bool) (n : ℕ) (z : Carry D) (xs : Tracks T) (s : Bits) :
    (step D)^[xs.length] (.sum b n z xs s) =
    .sum b n (add D z xs).1 [] ((add D z xs).2.reverse ++ s) := by
  induction xs generalizing z s with
  | nil => simp [add]
  | cons x xs ih =>
    rw [List.length_cons,iterate_succ_apply,step,ih]
    simp [add]

theorem div_steps (f : Bool) (n : ℕ) (s tail : Bits) :
    (step D)^[s.length] (.div f n ⟨0,divisor_pos D f⟩ (s.reverse ++ tail) []) =
    .div f n (divPass (divisor_pos D f) s).1 tail (divPass (divisor_pos D f) s).2 := by
  induction s generalizing tail with
  | nil => simp [divPass]
  | cons x s ih =>
    rw [List.length_cons,iterate_succ_apply',List.reverse_cons,List.append_assoc,
      List.singleton_append,ih,step,divPass]

theorem flip_steps (n : ℕ) (s ms : Bits) :
    (step D)^[s.length] (.flip n s ms) = .flip n [] (s.reverse ++ ms) := by
  induction s generalizing ms with
  | nil => simp
  | cons x s ih =>
    rw [List.length_cons,iterate_succ_apply,step,ih]
    simp

def passes (f : Bool) : ℕ → Bits → Bits
  | 0,s => (divPass (divisor_pos D f) s).2
  | n+1,s => passes false n (divPass (divisor_pos D f) s).2

theorem passes_spec (f : Bool) (n : ℕ) (s : Bits) :
    val (passes D f n s) = val s / (divisor D f * D.c^n) := by
  induction n generalizing f s with
  | zero => simp [passes,div_spec]
  | succ n ih =>
    rw [passes,ih,div_spec,Nat.div_div_eq_div_mul,pow_succ']
    rfl

def divCost (n m : ℕ) := (2*n+1)*(m+1)

theorem division (f : Bool) (n : ℕ) (s : Bits) :
    (step D)^[divCost n s.length] (.div f n ⟨0,divisor_pos D f⟩ s.reverse []) =
      .done (passes D f n s) := by
  induction n generalizing f s with
  | zero =>
    rw [show divCost 0 s.length = s.length+1 by simp [divCost],iterate_succ_apply',
      ← List.append_nil s.reverse,div_steps,step,passes]
  | succ n ih =>
    let t := (divPass (divisor_pos D f) s).2
    have ht : t.length = s.length := (div_invariant _ _).1
    rw [show divCost (n+1) s.length = divCost n t.length + ((t.length+1)+(s.length+1))
      by rw [ht]; unfold divCost; ring]
    rw [iterate_add_apply,iterate_add_apply,iterate_succ_apply',iterate_succ_apply',← List.append_nil s.reverse,
      div_steps,step,flip_steps,List.append_nil,step,ih,passes]


omit [Finite T] in
theorem pad_length (xs : Tracks T) :
    ((add D (zero D) (xs ++ blank T (q D))).2).length = xs.length + q D := by
  rw [(add_inv _ _ _).1,List.length_append,blank,List.length_replicate]

theorem addition (n : ℕ) (xs : Tracks T) :
    (step D)^[q D + (xs.length+1)] (.sum true n (zero D) xs []) =
    .sum false n (add D (zero D) (xs ++ blank T (q D))).1 []
      (add D (zero D) (xs ++ blank T (q D))).2.reverse := by
  have hblank := sum_steps D false n (add D (zero D) xs).1 (blank T (q D))
    (add D (zero D) xs).2.reverse
  rw [show (blank T (q D)).length = q D by rw [blank,List.length_replicate]] at hblank
  rw [iterate_add_apply,iterate_succ_apply',sum_steps,step,List.append_nil,hblank,
    add_append,List.reverse_append]

def exactCost (n m : ℕ) := divCost n (m+q D) + (q D + (m+1)+1)

theorem halt (t : ℕ) (out : Bits) : (step D)^[t] (.done out) = .done out := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply',ih,step]

theorem exact_steps (n : ℕ) (xs : Tracks T) :
    ∃ out, (step D)^[exactCost D n xs.length] (.sum true n (zero D) xs []) = .done out ∧
      val out = (total D xs).toNat / D.scale n := by
  rw [exactCost,iterate_add_apply,iterate_succ_apply',addition,step,← signed_spec]
  unfold signed
  split
  next hn =>
    refine ⟨[],halt D _ _,?_⟩
    simp only [hn,ite_true,val,Nat.zero_div]
  next hn =>
    rw [← pad_length D xs,division]
    refine ⟨_,rfl,?_⟩
    simp only [hn,ite_false,passes_spec]
    rfl

theorem decode_exact (n m : ℕ) (answers : Finset T → ℕ)
    (ha : ∀ S ∈ D.R.powerset, answers S < 2^m) :
    ∃ out, (step D)^[exactCost D n m]
        (.sum true n (zero D) (encode D m answers) []) = .done out ∧
      val out = D.exactDecoder n answers := by
  have h := exact_steps D n (encode D m answers)
  rw [encode_length,total_encode D m answers ha] at h
  exact h

omit [Finite T] in
theorem exact_poly {u w} (hu : Poly u) (hw : Poly w) :
    Poly (fun i => exactCost D (u i) (w i)) :=
  (((Poly.c 2).mul hu).add (Poly.c 1) |>.mul ((hw.add (.c _)).add (.c 1))).add
    (((Poly.c _).add (hw.add (.c 1))).add (.c 1))

end
end GroupMaps.Machine.Decode
