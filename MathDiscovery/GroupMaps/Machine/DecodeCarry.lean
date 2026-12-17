import MathDiscovery.GroupMaps.Machine.Decode

/-! Signed addition of one synchronous digit from each queried subset.
Only the tracks in the fixed powerset are read. Other coordinates are blank. -/
namespace GroupMaps.Machine.Decode
open Code
noncomputable section
variable {T : Type} [Group T] (D : Plan T)

abbrev Column (T : Type) := Finset T → Bool
abbrev Tracks (T : Type) := List (Column T)

def encode : ℕ → (Finset T → ℕ) → Tracks T
  | 0,_ => []
  | n+1,a => (fun S => by
      classical
      exact if S ∈ D.R.powerset then (a S).testBit 0 else false) ::
    encode n (fun S => a S / 2)

theorem encode_length (n : ℕ) (a : Finset T → ℕ) : (encode D n a).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [encode,ih]

theorem encode_value (n : ℕ) (a : Finset T → ℕ) (S : Finset T) (hs : S ∈ D.R.powerset)
    (ha : a S < 2^n) : val ((encode D n a).map (· S)) = a S := by
  suffices hh : ∀ k (f : Finset T → ℕ), (encode D k f).map (· S) = digits k (f S) by
    rw [hh]; exact digit_value n _ ha
  intro k
  induction k with
  | zero => intro f; rfl
  | succ k ih =>
    intro f
    simp [encode,digits,hs,ih]

def weight (x : Finset T → ℕ) : ℤ :=
  ∑ S ∈ D.R.powerset, (-1 : ℤ)^S.card * x S

def total (xs : Tracks T) := weight D (fun S => val (xs.map (· S)))
def amount (x : Column T) := weight D (fun S => (x S).toNat)
abbrev q := D.R.powerset.card

theorem total_encode (n : ℕ) (a : Finset T → ℕ)
    (ha : ∀ S ∈ D.R.powerset, a S < 2^n) :
    total D (encode D n a) = weight D a := by
  apply Finset.sum_congr rfl
  intro S hS
  simp only [encode_value D n a S hS (ha S hS)]

@[simp] theorem total_nil : total D [] = 0 := by simp [total,weight,val]
@[simp] theorem amount_blank : amount D (fun _ => false) = 0 := by simp [amount,weight]

theorem total_cons (x : Column T) (xs : Tracks T) :
    total D (x::xs) = amount D x + 2 * total D xs := by
  simp only [total,amount,weight,List.map_cons,val,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

theorem amount_bound (x : Column T) : (amount D x).natAbs ≤ q D := by
  refine (Int.natAbs_sum_le _ _).trans ?_
  have hh : q D = q D • (1:ℕ) := by simp
  rw [hh]
  refine Finset.sum_le_card_nsmul _ _ _ (fun S _ => ?_)
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow,
    one_mul, Int.natAbs_natCast]
  cases x S <;> decide

abbrev Carry := {z : ℤ // z.natAbs ≤ q D}
instance : Finite (Carry D) :=
  Finite.of_injective (fun z : Carry D =>
    ((⟨z.val.natAbs,by have := z.property; omega⟩ : Fin (q D+1)),decide (z.val<0))) (by
      rintro ⟨a,h⟩ ⟨b,k⟩ ha
      simp [Fin.ext_iff] at ha
      apply Subtype.ext
      simp
      omega)

def advance (z : Carry D) (x : Column T) : Carry D :=
  ⟨(z.val + amount D x)/2,by have := amount_bound D x; have := z.property; omega⟩

def emit (z : Carry D) (x : Column T) := decide ((z.val + amount D x)%2=1)

theorem carry_step (z : Carry D) (x : Column T) :
    z.val + amount D x = ((emit D z x).toNat : ℤ) + 2*(advance D z x).val := by
  by_cases h : (z.val + amount D x)%2=1 <;> simp [advance,emit,h] <;> omega

def add (z : Carry D) : Tracks T → Carry D × Bits
  | [] => (z,[])
  | x::xs =>
    let t := add (advance D z x) xs
    (t.1,emit D z x :: t.2)

theorem add_inv (z : Carry D) (xs : Tracks T) :
    (add D z xs).2.length = xs.length ∧
    z.val + total D xs = (val (add D z xs).2 : ℤ) + 2^xs.length*(add D z xs).1.val := by
  induction xs generalizing z with
  | nil => simp [add,val]
  | cons x xs ih =>
    obtain ⟨hl,he⟩ := ih (advance D z x)
    refine ⟨by simp [add,hl],?_⟩
    simp only [add,total_cons,List.length_cons,pow_succ,val,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    rw [← add_assoc,carry_step,add_assoc,← mul_add,he]
    ring


theorem add_append (z : Carry D) (xs ys : Tracks T) :
    add D z (xs ++ ys) =
      ((add D (add D z xs).1 ys).1,(add D z xs).2 ++ (add D (add D z xs).1 ys).2) := by
  induction xs generalizing z with
  | nil => simp [add]
  | cons x xs ih => simp [add,ih]

def blank (T : Type) (n : ℕ) : Tracks T := List.replicate n (fun _ => false)

theorem total_pad (xs : Tracks T) : total D (xs ++ blank T (q D)) = total D xs := by
  induction xs with
  | nil =>
    simp only [List.nil_append,total_nil]
    generalize q D = n
    induction n with
    | zero => exact total_nil D
    | succ n ih =>
      rw [blank,List.replicate_succ,total_cons,amount_blank]
      rw [blank] at ih
      rw [ih]; ring
  | cons x xs ih => simp only [List.cons_append,total_cons,ih]

def zero : Carry D := ⟨0,by simp⟩

theorem flush (z : Carry D) (n : ℕ) (h : z.val ≤ n) :
    (add D z (blank T n)).1.val ≤ 0 := by
  induction n generalizing z with
  | zero => exact h.trans (by simp)
  | succ n ih =>
    rw [blank,List.replicate_succ,add]
    apply ih
    simp [advance]
    omega

def signed (xs : Tracks T) : Bits :=
  let s := add D (zero D) (xs ++ blank T (q D))
  if s.1.val < 0 then [] else s.2

theorem signed_spec (xs : Tracks T) : val (signed D xs) = (total D xs).toNat := by
  let ys := xs ++ blank T (q D)
  let t := add D (zero D) ys
  have h : t.1.val ≤ 0 := by
    unfold t ys
    rw [add_append]
    apply flush
    have := (add D (zero D) xs).1.property
    omega
  have e : total D xs = (val t.2 : ℤ) + 2^ys.length*t.1.val := by
    have he := (add_inv D (zero D) ys).2
    rw [show total D ys = total D xs from total_pad D xs] at he
    simpa only [t,zero,zero_add] using he
  change val (if t.1.val < 0 then [] else t.2) = _
  split
  next hn =>
    have hlt : (val t.2 : ℤ) < 2^ys.length := by
      have hi : val t.2 < 2^ys.length := (add_inv D (zero D) ys).1 ▸ val_lt t.2
      exact_mod_cast hi
    have hmul := mul_le_mul_of_nonneg_left (show t.1.val ≤ -1 by omega)
      (show (0:ℤ) ≤ 2^ys.length by positivity)
    rw [mul_neg_one] at hmul
    rw [val]
    omega
  next hn =>
    rw [show t.1.val = 0 by omega,mul_zero,add_zero] at e
    rw [e,Int.toNat_natCast]

end
end GroupMaps.Machine.Decode
