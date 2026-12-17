import MathDiscovery.GroupMaps.Machine.DecodeCarry

/-! Finite-control modular postprocessing with an input stream of columns
and a unary stack for the exponent. Even on zero divisors, this computes
the specified total decoder. Recovery invokes the nonzero hypotheses. -/
namespace GroupMaps.Machine.Decode
open Function
noncomputable section
variable {T : Type} [Group T] (D : Plan T) {p : ℕ} [Fact p.Prime]

inductive ModState (T : Type) (p : ℕ) where
  | read (n : ℕ) (xs : Tracks T) (a u : ZMod p)
  | scale (n : ℕ) (a : ZMod p)
  | done (out : ZMod p)

def modStep : ModState T p → ModState T p
  | .read n (x::xs) a u => .read n xs (a + u * (amount D x : ZMod p)) (u*2)
  | .read n [] a _ => .scale n (a / Nat.card (MulAut T))
  | .scale (n+1) a => .scale n (a / D.c)
  | .scale 0 a => .done a
  | .done out => .done out

theorem read_steps (n : ℕ) (xs : Tracks T) (a u : ZMod p) :
    (modStep D)^[xs.length+1] (.read n xs a u) =
      .scale n ((a + u * (total D xs : ZMod p)) / Nat.card (MulAut T)) := by
  induction xs generalizing a u with
  | nil => simp [modStep]
  | cons x xs ih =>
    rw [List.length_cons,iterate_succ_apply,modStep,ih,total_cons,Int.cast_add,
      Int.cast_mul,Int.cast_ofNat]
    congr 2
    ring

theorem scale_steps (n : ℕ) (a : ZMod p) :
    (modStep D)^[n+1] (.scale n a) = .done (a / (D.c : ZMod p)^n) := by
  induction n generalizing a with
  | zero => simp [modStep]
  | succ n ih =>
    rw [iterate_succ_apply,modStep,ih,div_div, pow_succ']

def modCost (n m : ℕ) := (n+1)+(m+1)

theorem modular_steps (n : ℕ) (xs : Tracks T) :
    (modStep D)^[modCost n xs.length] (.read n xs (0 : ZMod p) 1) =
      .done ((total D xs : ZMod p) / D.scale n) := by
  rw [modCost,iterate_add_apply,read_steps,scale_steps,one_mul,zero_add,
    Plan.scale,Nat.cast_mul,Nat.cast_pow,div_div]

def residues (a : Finset T → ZMod p) := encode D p.size (fun S => (a S).val)

theorem decode_mod (n : ℕ) (a : Finset T → ZMod p) :
    (modStep D)^[modCost n p.size] (.read n (residues D a) 0 1) =
      .done (D.decoder p n a) := by
  have h := modular_steps (p := p) D n (residues D a)
  unfold residues at *
  rw [encode_length,total_encode D p.size _ (fun S _ =>
    (ZMod.val_lt (a S)).trans (Nat.lt_size_self p))] at h
  simp only [weight,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_natCast,ZMod.natCast_zmod_val] at h
  exact h

theorem mod_poly {u w} (hu : Poly u) (hw : Poly w) :
    Poly (fun i => modCost (u i) (w i)) :=
  (hu.add (.c 1)).add (hw.add (.c 1))

end
end GroupMaps.Machine.Decode
