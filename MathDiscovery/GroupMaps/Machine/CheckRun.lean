import MathDiscovery.GroupMaps.Machine.Check

/-! A fixed table, independent of the input length. The first n columns
    contain the images of generators, in order. Every later certificate
    column must be zero, even at the header terminator. -/
noncomputable section
open scoped Classical
namespace GroupMaps.Machine.Check
open Code Verifier Sparse
variable {G : Type} [Group G] {k : ℕ} (C : G ↪ Block k) (m : Mode)

def blank : Block k := fun _ => false

def pad (k n : ℕ) : Cert k := List.replicate n blank

@[simp] theorem pad_zero : pad k 0 = [] := rfl
theorem pad_succ (n : ℕ) : pad k (n+1) = blank :: pad k n := List.replicate_succ
theorem pad_add (a b : ℕ) : pad k (a+b) = pad k a ++ pad k b := List.replicate_add ..

/-- A fixed transition depends only on the input column and finite data. -/
def advance (p : Phase) (g : G) (b : Bool) (c : Block k) (top : Option G) : Act G :=
  match p, b with
  | .header, true =>
    let x := Function.invFun C c
    if C x = c then .save x else .reject
  | _, _ =>
    if c = blank then
      match p with
      | .header => .reset true 1
      | .tag _ => if b then .next .polarity else if g = 1 then .next (.tag true) else .reject
      | .polarity => .next (.index b)
      | .index d =>
        if b then .shift else
          match top with
          | none => .reject
          | some x => .reset false (g * sign d x)
    else .reject

def machine : Table G k where
  start := 1
  act := advance C
  final p U := match p with
    | .tag true => decide (test m (Subgroup.closure U))
    | _ => false

def ok (p : Phase) (g : G) (U : Set G) (l r : List G) (s : Bits) (w : Cert k) : Prop :=
  (machine C m).run (.work p g U l r s w) = true

namespace ok
variable (p : Phase) (g : G) (U : Set G) (l r : List G) (s : Bits)
    (w : Cert k) (b d f : Bool) (c : Block k)

@[simp] theorem short : ¬ ok C m p g U l r (b::s) [] := by
  rw [ok,Table.run,Table.tick]; simp

@[simp] theorem long : ¬ ok C m p g U l r [] (c::w) := by
  rw [ok,Table.run,Table.tick]; simp

theorem eof : ok C m p g U l r [] [] ↔
    p = .tag true ∧ test m (Subgroup.closure U) := by
  rw [ok,Table.run,Table.tick]
  rcases p with _ | (_|_) | _ | _ <;> simp [machine]

theorem col :
    ok C m p g U l r (b::s) (c::w) ↔
    match advance C p g b c r.head? with
    | .reject => False
    | .next q => ok C m q g U l r s w
    | .save x => ok C m p g (insert x U) (x::l) r s w
    | .shift => match r with
      | [] => False
      | x::t => ok C m p g U (x::l) t s w
    | .reset u h => ok C m (.tag u) h U [] (l.reverse ++ r) s w := by
  conv => lhs; rw [ok,Table.run,Table.tick.eq_def]
  have he : (machine C m).act = advance C := rfl
  simp only
  rw [he]
  cases advance C p g b c r.head? <;> simp [Table.rewind,ok]
  cases r <;> simp

theorem header :
    ok C m .header 1 U l [] (true::s) (c::w) ↔
      ∃ x : G, c = C x ∧ ok C m .header 1 (insert x U) (x::l) [] s w := by
  rw [col]
  have eq := Function.leftInverse_invFun C.injective
  by_cases h : C (Function.invFun C c) = c
  · let y := Function.invFun C c
    have e : c = C y := h.symm
    generalize y = z at e
    subst c
    simp [advance,eq _, C.injective.eq_iff]
  · have ne : ∀ x, c ≠ C x := fun x he => h (by rw [he,eq x])
    simp [advance,h,ne]

theorem delimiter :
    ok C m .header 1 U l [] (false::s) (c::w) ↔
      c = blank ∧ ok C m (.tag true) 1 U [] l.reverse s w := by
  rw [col]
  by_cases hc : c = blank <;> simp [advance,hc]

theorem close :
    ok C m (.tag f) g U [] r (false::s) (c::w) ↔
      c = blank ∧ g = 1 ∧ ok C m (.tag true) 1 U [] r s w := by
  rw [col]
  by_cases hc : c = blank <;> by_cases he : g = 1 <;> simp [advance,hc,he]

theorem more :
    ok C m (.tag f) g U [] r (true::s) (c::w) ↔
      c = blank ∧ ok C m .polarity g U [] r s w := by
  rw [col]
  by_cases hc : c = blank <;> simp [advance,hc]

theorem polarity :
    ok C m .polarity g U [] r (b::s) (c::w) ↔
      c = blank ∧ ok C m (.index b) g U [] r s w := by
  rw [col]
  by_cases hc : c = blank <;> simp [advance,hc]

theorem overrun :
    ¬ ok C m (.index d) g U l [] (b::s) (c::w) := by
  rw [col]
  cases b <;> by_cases hc : c = blank <;> simp [advance,hc]

theorem shift (x : G) :
    ok C m (.index d) g U l (x::r) (true::s) (c::w) ↔
      c = blank ∧ ok C m (.index d) g U (x::l) r s w := by
  rw [col]
  by_cases hc : c = blank <;> simp [advance,hc]

theorem hit (x : G) :
    ok C m (.index d) g U l (x::r) (false::s) (c::w) ↔
      c = blank ∧ ok C m (.tag false) (g * sign d x) U [] (l.reverse ++ x::r) s w := by
  rw [col]
  by_cases hc : c = blank <;> simp [advance,hc]

end ok
end GroupMaps.Machine.Check
end
