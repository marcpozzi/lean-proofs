import MathDiscovery.GroupMaps.Machine.DecodeLayout

/-! A finite-control adapter for independent reply tapes. It needs no width
parameter. At each step it consumes one available bit from each requested
tape, supplies zeroes on exhausted tapes, then reverses the column stack. -/
namespace GroupMaps.Machine.Decode
open Code Function
noncomputable section
variable {T : Type} [Group T] (D : Plan T)

abbrev Tapes (T : Type) := Finset T → Bits

inductive Feed (T : Type) where
  | gather (ts : Tapes T) (rev : Tracks T)
  | put (rev out : Tracks T)
  | done (out : Tracks T)

def column (ts : Tapes T) : Column T := by
  classical
  exact fun S => if S ∈ D.R.powerset then (ts S).headD false else false

def tails (ts : Tapes T) : Tapes T := by
  classical
  exact fun S => if S ∈ D.R.powerset then (ts S).tail else ts S

def feed : Feed T → Feed T := by
  classical
  exact fun
    | .gather ts rev =>
      if ∀ S ∈ D.R.powerset, ts S = [] then .put rev []
      else .gather (tails D ts) (column D ts::rev)
    | .put (x::rev) out => .put rev (x::out)
    | .put [] out => .done out
    | .done out => .done out

theorem gather (m : ℕ) (ts : Tapes T)
    (h : ∀ S ∈ D.R.powerset, (ts S).length ≤ m) :
    ∃ xs : Tracks T, xs.length ≤ m ∧
      (∀ acc, (feed D)^[xs.length+1] (.gather ts acc) = .put (xs.reverse ++ acc) []) ∧
      ∀ S ∈ D.R.powerset, val (xs.map (· S)) = val (ts S) := by
  induction m generalizing ts with
  | zero =>
    have he : ∀ S ∈ D.R.powerset, ts S = [] := fun S hs =>
      List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (h S hs))
    exact ⟨[],le_rfl,fun acc => by
        change feed D (.gather ts acc) = .put acc []
        rw [feed,ite_eq_left he],fun S hs => by rw [he S hs]; rfl⟩
  | succ m ih =>
    by_cases he : ∀ S ∈ D.R.powerset, ts S = []
    · exact ⟨[],Nat.zero_le _,fun acc => by
        change feed D (.gather ts acc) = .put acc []
        rw [feed,ite_eq_left he],fun S hs => by rw [he S hs]; rfl⟩
    obtain ⟨xs,hx,ha,hv⟩ := ih (tails D ts) (fun S hs => by
      have := h S hs
      simp only [tails,hs,ite_true,List.length_tail]
      omega)
    refine ⟨column D ts::xs,Nat.succ_le_succ hx,fun acc => ?_,fun S hs => ?_⟩
    · rw [List.length_cons,iterate_succ_apply]
      simp only [feed,he,ite_false,List.reverse_cons,List.append_assoc,List.singleton_append]
      apply ha
    · rw [List.map_cons,val,hv S hs]
      simp only [column,tails,hs,ite_true]
      cases ts S <;> rfl

theorem put (xs ys : Tracks T) :
    (feed D)^[xs.length+1] (.put xs ys) = .done (xs.reverse ++ ys) := by
  induction xs generalizing ys with
  | nil => simp [feed]
  | cons x xs ih =>
    rw [List.length_cons,iterate_succ_apply]
    change (feed D)^[xs.length+1] (.put xs (x::ys)) = _
    rw [ih]
    simp

theorem align (m : ℕ) (ts : Tapes T)
    (h : ∀ S ∈ D.R.powerset, (ts S).length ≤ m) :
    ∃ xs : Tracks T, xs.length ≤ m ∧
      (feed D)^[2*xs.length+2] (.gather ts []) = .done xs ∧
      total D xs = weight D (fun S => val (ts S)) := by
  obtain ⟨xs,hx,ha,hv⟩ := gather D m ts h
  refine ⟨xs,hx,?_,?_⟩
  · rw [show 2*xs.length+2 = (xs.reverse.length+1) + (xs.length+1) by
      rw [List.length_reverse]; omega,iterate_add_apply,ha,List.append_nil,
      put,List.reverse_reverse,List.append_nil]
  · apply Finset.sum_congr rfl
    intro S hS
    simp only [hv S hS]


theorem exact_tapes [Finite T] (n m : ℕ) (ts : Tapes T)
    (h : ∀ S ∈ D.R.powerset, (ts S).length ≤ m) :
    ∃ (xs : Tracks T) (out : Bits),
      2*xs.length+2 + exactCost D n xs.length ≤ 2*m+2 + exactCost D n m ∧
      (feed D)^[2*xs.length+2] (.gather ts []) = .done xs ∧
      (step D)^[exactCost D n xs.length] (.sum true n (zero D) xs []) = .done out ∧
      val out = D.exactDecoder n (fun S => val (ts S)) := by
  obtain ⟨xs,hx,ha,hv⟩ := align D m ts h
  obtain ⟨out,hout,he⟩ := exact_steps D n xs
  rw [hv] at he
  exact ⟨xs,out,Nat.add_le_add (by omega) (exact_mono D le_rfl hx),ha,hout,he⟩

theorem mod_tapes {p : ℕ} [Fact p.Prime] (n m : ℕ) (ts : Tapes T)
    (h : ∀ S ∈ D.R.powerset, (ts S).length ≤ m) :
    ∃ xs : Tracks T, 2*xs.length+2 + modCost n xs.length ≤ 2*m+2 + modCost n m ∧
      (feed D)^[2*xs.length+2] (.gather ts []) = .done xs ∧
      (modStep D)^[modCost n xs.length] (.read n xs (0 : ZMod p) 1) =
        .done (D.decoder p n (fun S => (val (ts S) : ZMod p))) := by
  obtain ⟨xs,hx,ha,hv⟩ := align D m ts h
  refine ⟨xs,by unfold modCost; omega,ha,?_⟩
  rw [modular_steps,hv]
  simp only [weight,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_natCast]
  rfl

def canonical (x : ℕ) := digits x.size x

theorem canonical_value (x : ℕ) : val (canonical x) = x :=
  digit_value _ _ (Nat.lt_size_self _)

theorem canonical_length (x : ℕ) : (canonical x).length = x.size := by
  suffices hh : ∀ n a, (digits n a).length = n from hh _ _
  intro n
  induction n with
  | zero => intro a; rfl
  | succ n ih => intro a; simp [digits,ih]

theorem canonical_exact [Finite T] (n m : ℕ) (a : Finset T → ℕ)
    (h : ∀ S ∈ D.R.powerset, a S < 2^m) :
    ∃ (xs : Tracks T) (out : Bits),
      2*xs.length+2 + exactCost D n xs.length ≤ 2*m+2 + exactCost D n m ∧
      (feed D)^[2*xs.length+2] (.gather (fun S => canonical (a S)) []) = .done xs ∧
      (step D)^[exactCost D n xs.length] (.sum true n (zero D) xs []) = .done out ∧
      val out = D.exactDecoder n a := by
  have e := exact_tapes D n m (fun S => canonical (a S)) (fun S hs => by
    rw [canonical_length,Nat.size_le]; exact h S hs)
  simp only [canonical_value] at e
  exact e

theorem canonical_mod {p : ℕ} [Fact p.Prime] (n : ℕ) (a : Finset T → ZMod p) :
    ∃ xs : Tracks T, 2*xs.length+2 + modCost n xs.length ≤ 2*p.size+2 + modCost n p.size ∧
      (feed D)^[2*xs.length+2] (.gather (fun S => canonical (a S).val) []) = .done xs ∧
      (modStep D)^[modCost n xs.length] (.read n xs (0 : ZMod p) 1) =
        .done (D.decoder p n a) := by
  have e := mod_tapes (p := p) D n p.size (fun S => canonical (a S).val) (fun S _ => by
    rw [canonical_length]; exact Nat.size_le_size (ZMod.val_lt _).le)
  simp only [canonical_value,ZMod.natCast_zmod_val] at e
  exact e

end
end GroupMaps.Machine.Decode
