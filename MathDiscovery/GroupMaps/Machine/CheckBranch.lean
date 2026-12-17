import MathDiscovery.GroupMaps.Machine.CheckMachine

/-! Binary-branching stack machine with only a raw input packet at boot.
    First guess a fixed-size column per input bit, one binary edge at a time.
    A deterministic sweep restores both streams, followed by verification. -/
namespace GroupMaps.Machine.Check
open Code Verifier

inductive Edge (X : Type)
  | halt (b : Bool)
  | go (x : X)
  | choose (x y : X)

namespace Edge
variable {X : Type} (δ : X → Edge X)

/-- Every path must have halted within the clock. The halt instruction
    itself costs one transition. -/
def done : ℕ → X → Prop
  | 0, _ => False
  | n+1,x => match δ x with
    | .halt _ => True
    | .go y => done n y
    | .choose y z => done n y ∧ done n z

/-- Each labelled edge contributes separately, including a pair with
    identical destination. No free choices after a halt. -/
def paths : ℕ → X → ℕ
  | 0, _ => 0
  | n+1,x => match δ x with
    | .halt b => if b then 1 else 0
    | .go y => paths n y
    | .choose y z => paths n y + paths n z

end Edge

abbrev Buffer (k : ℕ) := Σ i : Fin (k+1), Block i.val
abbrev Pairs (k : ℕ) := List (Bool × Block k)

variable {k : ℕ} {G : Type}

instance : Finite (Buffer k) := by unfold Buffer; infer_instance

def zero (k : ℕ) : Buffer k := ⟨0,Fin.elim0⟩

def push (v : Buffer k) (h : v.1.val < k) (b : Bool) : Buffer k :=
  ⟨⟨v.1.val+1,Nat.succ_lt_succ h⟩,Fin.cons b v.2⟩

def full (v : Buffer k) : Block k :=
  fun i => if h : i.val < v.1.val then v.2 ⟨i.val,h⟩ else false

inductive Stage (G : Type) (k : ℕ)
  | guess (s : Bits) (l : Pairs k) (v : Buffer k)
  | flip (l : Pairs k) (s : Bits) (w : Cert k)
  | check (c : Config G k)

namespace Table
variable (T : Table G k)

def boot (G : Type) (k : ℕ) (s : Bits) : Stage G k := .guess s [] (zero k)

/-- Every inspected field is in a fixed finite set. Each constructor
    handling a stack consumes or prepends at most one symbol on that stack. -/
def edge : Stage G k → Edge (Stage G k)
  | .guess [] l _ => .go (.flip l [] [])
  | .guess (x::s) l v =>
    if h : v.1.val < k then
      .choose (.guess (x::s) l (push v h false)) (.guess (x::s) l (push v h true))
    else .go (.guess s ((x,full v)::l) (zero k))
  | .flip [] s w => .go (.check (T.init s w))
  | .flip ((x,c)::l) s w => .go (.flip l (x::s) (c::w))
  | .check c => match T.tick c with
    | .inl b => .halt b
    | .inr d => .go (.check d)

def gas : Stage G k → ℕ
  | .guess [] l _ => 4*l.length + 3
  | .guess (x::s) l v => (k+5)*(x::s).length + 4*l.length + 3 - v.1.val
  | .flip l s _ => 4*l.length + 3*s.length + 2
  | .check c => potential c

theorem halts (n : ℕ) (c : Stage G k) (h : gas c ≤ n) : Edge.done T.edge n c := by
  induction n generalizing c with
  | zero =>
    cases c with
    | guess s l v =>
      cases s with
      | nil => simp [gas] at h
      | cons =>
        have := v.1.isLt
        simp only [gas,List.length_cons,Nat.mul_succ] at h
        omega
    | flip => simp [gas] at h
    | check c => cases c <;> simp [gas,potential] at h
  | succ n ih =>
    rw [Edge.done]
    cases c with
    | guess s l v =>
      cases s with
      | nil =>
        rw [edge]
        apply ih
        simp only [gas,List.length_nil] at h ⊢
        omega
      | cons x s =>
        simp only [gas,List.length_cons,Nat.mul_succ] at h
        rw [edge]
        by_cases he : v.1.val < k
        · rw [dite_eq_left he]
          constructor <;> apply ih <;> simp only [gas,push,List.length_cons,Nat.mul_succ] <;> omega
        · rw [dite_eq_right he]
          apply ih
          have := v.1.isLt
          cases s <;> simp [gas,zero,Nat.mul_succ] at h ⊢ <;> omega
    | flip l s w =>
      rcases l with _|⟨⟨b,y⟩,l⟩ <;> rw [edge] <;> apply ih <;>
        simp [gas,init,potential] at h ⊢ <;> omega
    | check c =>
      rw [edge]
      cases e : T.tick c with
      | inl => trivial
      | inr d => exact ih (.check d) (Nat.le_of_lt_succ ((T.lower e).trans_le h))

def clock (k : ℕ) (s : Bits) := (k+5)*s.length + 3

theorem all_halt (s : Bits) : Edge.done T.edge (clock k s) (boot G k s) := by
  apply T.halts
  cases s <;> simp [clock,gas,boot,zero]

theorem finish (n : ℕ) (c : Config G k) (h : potential c ≤ n) :
    Edge.paths T.edge n (.check c) = if T.run c then 1 else 0 := by
  induction n generalizing c with
  | zero => cases c <;> simp [potential] at h
  | succ n ih =>
    rw [Edge.paths,edge,Table.run]
    cases e : T.tick c with
    | inl b => rfl
    | inr d => exact ih d (Nat.le_of_lt_succ ((T.lower e).trans_le h))

theorem unwind (n : ℕ) (l : Pairs k) (s : Bits) (w : Cert k)
    (h : 4*l.length + 3*s.length + 2 ≤ n) :
    Edge.paths T.edge n (.flip l s w) =
      if T.run (T.init ((l.map Prod.fst).reverse ++ s) ((l.map Prod.snd).reverse ++ w))
        then 1 else 0 := by
  induction l generalizing n s w with
  | nil =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Edge.paths,edge]
      exact T.finish n (T.init s w) (by simp [potential,init]; omega)
  | cons z l ih =>
    obtain ⟨x,y⟩ := z
    cases n with
    | zero => omega
    | succ n =>
      rw [Edge.paths,edge]
      simpa using ih n (x::s) (y::w) (by simp; simp only [List.length_cons] at h; omega)

end Table
end GroupMaps.Machine.Check
