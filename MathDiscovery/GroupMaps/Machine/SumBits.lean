import MathDiscovery.GroupMaps.Machine.Digits

/-! Signed accumulation directly on little-endian bit lists. The two
nonnegative subtotals are kept separately. A single final borrow test
implements saturation at zero after all cancellations have occurred. -/
namespace GroupMaps.Machine.SumBits
open Code Decode

def low (a : Bits) := a.headD false

theorem split_low (a : Bits) : val a = (low a).toNat + 2 * val a.tail := by
  cases a <;> rfl

def digit (x y c : Bool) := (x ^^ y) ^^ c

def nextBit (negative x y c : Bool) :=
  if negative then decide (x.toNat < y.toNat + c.toNat)
  else decide (2 ≤ x.toNat + y.toNat + c.toNat)

theorem local_rule (x y c : Bool) :
    x.toNat + y.toNat + c.toNat = (digit x y c).toNat + 2*(nextBit false x y c).toNat ∧
    x.toNat + 2*(nextBit true x y c).toNat = y.toNat + c.toNat + (digit x y c).toNat := by
  cases x <;> cases y <;> cases c <;> decide

/-- One local transition consumes up to two bits, updates the single
carry or borrow bit, and emits one bit. Missing high positions read zero. -/
def pass (negative : Bool) : ℕ → Bool → Bits → Bits → Meter (Bool × Bits)
  | 0,c,_,_ => ⟨(c,[]),1⟩
  | k+1,c,a,b =>
    let x := low a
    let y := low b
    let r := pass negative k (nextBit negative x y c) a.tail b.tail
    ⟨(r.val.1,digit x y c :: r.val.2),r.steps+1⟩

theorem pass_spec (negative : Bool) (k : ℕ) (c : Bool) (a b : Bits)
    (ha : a.length ≤ k) (hb : b.length ≤ k) :
    let r := pass negative k c a b
    r.steps = k+1 ∧ r.val.2.length = k ∧
    if negative then val a + 2^k*r.val.1.toNat = val b + c.toNat + val r.val.2
    else val a + val b + c.toNat = val r.val.2 + 2^k*r.val.1.toNat := by
  induction k generalizing c a b with
  | zero =>
    simp at ha hb
    subst a b
    cases negative <;> simp [pass,val]
  | succ k ih =>
    obtain ⟨ht,hl,he⟩ := ih (nextBit negative (low a) (low b) c) a.tail b.tail
      (by rw [List.length_tail]; omega) (by rw [List.length_tail]; omega)
    have h := local_rule (low a) (low b) c
    simp only [pass,ht,hl,List.length_cons,val,pow_succ',Nat.mul_assoc]
    refine ⟨trivial,trivial,?_⟩
    rw [split_low a,split_low b]
    cases negative <;> simp only [Bool.false_eq_true,ite_false,ite_true] at he ⊢ <;> omega

/-- The widths are measured by two length scans and a unary maximum.
For addition, copy the output spine to append the final carry. For
subtraction discard all emitted bits exactly on an outgoing borrow. -/
def pair (negative : Bool) (a b : Bits) : Meter Bits :=
  let k := max a.length b.length
  let r := pass negative k false a b
  let out :=
    if negative then (if r.val.1 then [] else r.val.2)
    else r.val.2 ++ [r.val.1]
  ⟨out, r.steps + 4*(k+1) + 2⟩

theorem add_spec (a b : Bits) :
    val (pair false a b).val = val a + val b ∧
    (pair false a b).val.length = max a.length b.length + 1 ∧
    (pair false a b).steps = 5*(max a.length b.length + 1) + 2 := by
  obtain ⟨ht,hl,he⟩ := pass_spec false _ false a b (le_max_left _ _) (le_max_right _ _)
  simp only [Bool.false_eq_true,ite_false,Bool.toNat_false,Nat.add_zero] at he
  simp only [pair,ht,hl,Bool.false_eq_true,ite_false,List.length_append,List.length_cons,
    List.length_nil,val_add,val,Nat.mul_zero,Nat.add_zero]
  exact ⟨he.symm,trivial,by omega⟩

theorem sub_spec (a b : Bits) :
    val (pair true a b).val = val a - val b ∧
    (pair true a b).val.length ≤ max a.length b.length ∧
    (pair true a b).steps = 5*(max a.length b.length + 1) + 2 := by
  let k := max a.length b.length
  let r := pass true k false a b
  obtain ⟨ht,hl,he⟩ := pass_spec true k false a b (le_max_left _ _) (le_max_right _ _)
  have hz := val_lt r.val.2
  change r.val.2.length = k at hl
  rw [hl] at hz
  change r.steps = k+1 at ht
  change val a + 2^k*r.val.1.toNat = val b + 0 + val r.val.2 at he
  change val (if r.val.1 then [] else r.val.2) = val a - val b ∧
    (if r.val.1 then [] else r.val.2).length ≤ k ∧ r.steps + 4*(k+1) + 2 = 5*(k+1) + 2
  cases e : r.val.1 <;> simp [e,hl,val] at he ⊢ <;> omega

def signed (x : Bool × Bits) : ℤ :=
  (if x.1 then (-1 : ℤ) else 1) * (Decode.val x.2 : ℤ)

/-- A list cell dispatches its bits to one of two unsigned accumulators.
The signs route operands even when their magnitude is zero. -/
def totals : List (Bool × Bits) → Meter (Bits × Bits)
  | [] => ⟨([],[]),1⟩
  | (neg,b)::xs =>
    let r := totals xs
    if neg then
      let t := pair false b r.val.2
      ⟨(r.val.1,t.val),r.steps+t.steps+1⟩
    else
      let t := pair false b r.val.1
      ⟨(t.val,r.val.2),r.steps+t.steps+1⟩

def price (w : ℕ) := 5*(w+1)+3
def cost (k w : ℕ) := 1+(k+1)*price (w+k)

theorem totals_spec (xs : List (Bool × Bits)) {w : ℕ} (h : ∀ x ∈ xs, x.2.length ≤ w) :
    let r := totals xs
    (val r.val.1 : ℤ) - val r.val.2 = (xs.map signed).sum ∧
    r.val.1.length ≤ w+xs.length ∧ r.val.2.length ≤ w+xs.length ∧
    r.steps ≤ 1 + xs.length*price (w+xs.length) := by
  induction xs with
  | nil => simp [totals,val]
  | cons x xs ih =>
    rcases x with ⟨neg,b⟩
    have hh : b.length ≤ w := h _ (by exact List.mem_cons_self)
    obtain ⟨he,hp,hn,ht⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hm := Nat.mul_le_mul_left xs.length
      (show price (w+xs.length) ≤ price (w+(xs.length+1)) by unfold price; omega)
    obtain ⟨ep,lp,tp⟩ := add_spec b (totals xs).val.1
    obtain ⟨en,ln,tn⟩ := add_spec b (totals xs).val.2
    cases neg <;>
      simp only [totals,signed,List.length_cons,List.map_cons,List.sum_cons,Bool.false_eq_true,
        ite_false,ite_true,ep,lp,tp,en,ln,tn,Int.natCast_add,neg_one_mul,one_mul,
        Nat.succ_mul xs.length] <;>
      unfold price at * <;> omega

def sum (xs : List (Bool × Bits)) : Meter Bits :=
  let r := totals xs
  let d := pair true r.val.1 r.val.2
  ⟨d.val,r.steps+d.steps+1⟩

theorem sum_spec (xs : List (Bool × Bits)) {w : ℕ} (h : ∀ x ∈ xs, x.2.length ≤ w) :
    val (sum xs).val = (xs.map signed).sum.toNat ∧
    (sum xs).val.length ≤ w+xs.length ∧
    (sum xs).steps ≤ cost xs.length w := by
  obtain ⟨he,hp,hn,ht⟩ := totals_spec xs h
  obtain ⟨ed,ld,td⟩ := sub_spec (totals xs).val.1 (totals xs).val.2
  simp only [sum,ed,td,← he,cost,Nat.succ_mul xs.length]
  unfold price at *
  omega

theorem polynomial₂ {k f} (hk : Poly k) (h : Poly f) : Poly fun n => cost (k n) (f n) :=
  (Poly.c 1).add ((hk.add (.c 1)).mul (((Poly.c 5).mul ((h.add hk).add (.c 1))).add (.c 3)))

theorem polynomial (k : ℕ) {f} (h : Poly f) : Poly fun n => cost k (f n) :=
  polynomial₂ (.c k) h

end GroupMaps.Machine.SumBits
