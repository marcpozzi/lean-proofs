import MathDiscovery.GroupMaps.Machine.Local
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Option

/-!
A one-tape, two-way infinite nondeterministic machine. Tape positions in the
machine semantics are absolute integers. A transition reads one symbol, writes
one symbol and shifts by at most one square. A branch consists of two labelled
edges, which remain distinct even if their actions agree.
-/

namespace GroupMaps.Machine.Tape

def clock (C d : ℕ) (x : List Bool) : ℕ := C * (x.length + 1)^d

inductive Direction
  | left | stay | right

structure Move (Q Γ : Type) where
  next : Q
  write : Γ
  dir : Direction

inductive Instruction (Q Γ : Type)
  | stop (accept : Bool)
  | single (a : Move Q Γ)
  | branch (a b : Move Q Γ)

structure TM (Q Γ : Type) [Fintype Q] [Fintype Γ] where
  initial : Q
  symbol : Option Bool ↪ Γ
  program : Q → Γ → Instruction Q Γ

structure Config (Q Γ : Type) where
  state : Q
  head : ℤ
  tape : ℤ → Γ

variable {Q Γ : Type}

def Config.move (c : Config Q Γ) (a : Move Q Γ) : Config Q Γ where
  state := a.next
  head := match a.dir with
    | .left => c.head - 1
    | .stay => c.head
    | .right => c.head + 1
  tape z := if z = c.head then a.write else c.tape z

/-- Positive and negative offsets of the same magnitude. Only cell zero
    carries the control state. The all-unmarked row signals an illegal bit. -/
abbrev Cell (Q Γ : Type) := Option Q × Γ × Γ

namespace TM

variable [Fintype Q] [Fintype Γ] (M : TM Q Γ)

/-- Negative positions and positions past the input are blank. -/
def boot (x : List Bool) : Config Q Γ :=
  ⟨M.initial,0,fun z => M.symbol (if z < 0 then none else x[z.toNat]?)⟩

def fetch (c : Config Q Γ) := M.program c.state (c.tape c.head)

def final : Option (Config Q Γ) → Bool
  | none => false
  | some c => match M.fetch c with
    | .stop b => b
    | _ => false

/-- Direct count on the actual machine tree, independent of bit histories.
A halting leaf contributes immediately, even with no remaining steps.
A nonhalting leaf at the deadline contributes zero. -/
def count : ℕ → Config Q Γ → ℕ
  | 0,c => if M.final (some c) then 1 else 0
  | t+1,c => match M.fetch c with
    | .stop b => if b then 1 else 0
    | .single a => count t (c.move a)
    | .branch a b => count t (c.move a) + count t (c.move b)

def paths (x : List Bool) (t : ℕ) := M.count t (M.boot x)

/-- Every branch has stopped by the deadline, accepting or rejecting. -/
def haltedBy : ℕ → Config Q Γ → Prop
  | 0,c => match M.fetch c with
    | .stop _ => True
    | _ => False
  | t+1,c => match M.fetch c with
    | .stop _ => True
    | .single a => haltedBy t (c.move a)
    | .branch a b => haltedBy t (c.move a) ∧ haltedBy t (c.move b)

def timeBound (C d : ℕ) := ∀ x : List Bool, M.haltedBy (clock C d x) (M.boot x)

theorem stable {t : ℕ} {c : Config Q Γ} (h : M.haltedBy t c) (k : ℕ) :
    M.count (t+k) c = M.count t c := by
  induction t generalizing c with
  | zero =>
    cases e : M.fetch c with
    | stop b => cases k <;> simp [count,final,e]
    | _ => simp [haltedBy,e] at h
  | succ t ih =>
    rw [Nat.succ_add,count,count]
    rw [haltedBy] at h
    cases e : M.fetch c with
    | stop b => rfl
    | single a =>
      rw [e] at h
      exact ih h
    | branch a b =>
      rw [e] at h
      exact congrArg₂ Nat.add (ih h.1) (ih h.2)

/-- A single edge and the padding after a leaf have only the zero code.
At a branching node both bits are legal. Invalid codes enter an absorbing sink. -/
def tick (bit : Bool) : Option (Config Q Γ) → Option (Config Q Γ)
  | none => none
  | some c => match M.fetch c with
    | .stop _ => if bit then none else some c
    | .single a => if bit then none else some (c.move a)
    | .branch a b => some (c.move (if bit then b else a))

/-- Bits are listed most recent first, as in Local.row. -/
def run (c : Option (Config Q Γ)) : List Bool → Option (Config Q Γ)
  | [] => c
  | b :: bs => M.tick b (run c bs)

def remaining (t : ℕ) : Option (Config Q Γ) → ℕ
  | none => 0
  | some c => M.count t c

theorem next_count (t : ℕ) (c : Option (Config Q Γ)) :
    M.remaining (t+1) c =
      M.remaining t (M.tick false c) + M.remaining t (M.tick true c) := by
  cases c with
  | none => rfl
  | some c =>
    cases e : M.fetch c with
    | stop b => cases t <;> simp [remaining,count,tick,final,e]
    | single a => simp [remaining,count,tick,e]
    | branch a b => simp [remaining,count,tick,e]

theorem snoc (c : Option (Config Q Γ)) (bs : List Bool) (b : Bool) :
    M.run c (bs.concat b) = M.run (M.tick b c) bs := by
  induction bs with
  | nil => rfl
  | cons a bs ih => rw [List.concat_cons,run,run,ih]

private theorem bits_snoc {t : ℕ} (b : Bool) (w : Fin t → Bool) :
    List.ofFn (Fin.snocEquiv (fun _ : Fin (t+1) => Bool) (b,w)) =
      (List.ofFn w).concat b := by
  rw [List.ofFn_succ']
  simp [Fin.snocEquiv]

theorem count_histories (t : ℕ) (c : Option (Config Q Γ)) :
    M.remaining t c = ∑ w : Fin t → Bool,
      if M.final (M.run c (List.ofFn w)) then 1 else 0 := by
  induction t generalizing c with
  | zero =>
    rw [Fintype.sum_unique]
    cases c <;> simp only [List.ofFn_zero,run,remaining,count]; rfl
  | succ t ih =>
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (t+1) => Bool)),
      Fintype.sum_prod_type,Fintype.sum_bool,next_count,Nat.add_comm]
    simp only [bits_snoc,snoc,← ih]

/-- Cell j sees the symbols at head+j and head-j. It is marked exactly at
    distance zero in a legal configuration. -/
def view : Option (Config Q Γ) → ℕ → Cell Q Γ
  | none,_ => (none,M.symbol none,M.symbol none)
  | some c,j =>
    (if j = 0 then some c.state else none, c.tape (c.head + j), c.tape (c.head - j))

/-- At distance one, the inner neighbor is the marked head and its old
    value must be replaced by the symbol just written. -/
def shift (z : Bool) (a : Move Q Γ) (l c r : Cell Q Γ) : Cell Q Γ :=
  let mark := if z then some a.next else none
  match a.dir with
  | .stay => if z then (mark,a.write,a.write) else (mark,c.2)
  | .right =>
    (mark,r.2.1,if z then r.2.1 else if l.1.isSome then a.write else l.2.2)
  | .left =>
    (mark,if z then r.2.2 else if l.1.isSome then a.write else l.2.1,r.2.2)

def startCell (z : Bool) (s : Option Bool) : Cell Q Γ :=
  (if z then some M.initial else none, M.symbol s, if z then M.symbol s else M.symbol none)

def advance (z bit : Bool) (head l c r : Cell Q Γ) : Cell Q Γ :=
  let sink : Cell Q Γ := (none,M.symbol none,M.symbol none)
  match head.1 with
  | none => sink
  | some q => match M.program q head.2.1 with
    | .stop _ => if bit then sink else c
    | .single a => if bit then sink else shift z a l c r
    | .branch a b => shift z (if bit then b else a) l c r

def accept (c : Cell Q Γ) : Bool :=
  match c.1 with
  | none => false
  | some q => match M.program q c.2.1 with
    | .stop b => b
    | _ => false

def rule : Local (Cell Q Γ) where
  start x j := M.startCell (decide (j=0)) x[j]?
  advance := M.advance
  accept := M.accept

theorem start_read :
    ∃ g : Bool → Option Bool → Cell Q Γ, ∀ (x : List Bool) (j : ℕ),
      M.rule.start x j = g (decide (j=0)) x[j]? :=
  ⟨M.startCell, fun _ _ => rfl⟩

theorem start_correct (x : List Bool) (j : ℕ) :
    M.rule.start x j = M.view (some (M.boot x)) j := by
  cases j <;> simp [rule,startCell,view,boot]
  constructor <;> intro h <;> omega

theorem shift_correct (a : Move Q Γ) (c : Config Q Γ) (j : ℕ) :
    shift (decide (j=0)) a (M.view (some c) (j-1))
      (M.view (some c) j) (M.view (some c) (j+1)) =
    M.view (some (c.move a)) j := by
  rcases j with _|(_|j) <;> cases h : a.dir <;>
    simp [shift,view,Config.move,h]
  all_goals
    (try constructor) <;> first
      | (intro hbad; omega)
      | (rw [ite_eq_right (by omega)]; apply congrArg c.tape; omega)

theorem advance_correct (bit : Bool) (c : Option (Config Q Γ)) (j : ℕ) :
    M.rule.advance (decide (j=0)) bit
      (M.view c 0) (M.view c (j-1)) (M.view c j) (M.view c (j+1)) =
    M.view (M.tick bit c) j := by
  cases c with
  | none => rfl
  | some c =>
    have origin : M.view (some c) 0 = (some c.state,c.tape c.head,c.tape c.head) := by
      simp [view]
    rw [origin, tick, fetch]
    simp only [rule,advance]
    cases e : M.program c.state (c.tape c.head) with
    | stop b => cases bit <;> rfl
    | single a =>
      cases bit with
      | false => exact M.shift_correct a c j
      | true => rfl
    | branch a b => exact M.shift_correct _ c j

theorem row_correct (x : List Bool) (bs : List Bool) (j : ℕ) :
    M.rule.row x bs j = M.view (M.run (some (M.boot x)) bs) j := by
  induction bs generalizing j with
  | nil => exact M.start_correct x j
  | cons b bs ih =>
    rw [Local.row,ih,ih,ih,ih,advance_correct,run]

theorem test_correct (x : List Bool) (bs : List Bool) :
    M.rule.test x bs = M.final (M.run (some (M.boot x)) bs) := by
  rw [Local.test,row_correct]
  cases M.run (some (M.boot x)) bs <;> simp [rule,accept,final,view,fetch]

theorem paths_eq (x : List Bool) (t : ℕ) :
    M.paths x t = Nat.card {w : Fin t → Bool // M.rule.test x (List.ofFn w) = true} := by
  change M.remaining t (some (M.boot x)) = _
  rw [M.count_histories, Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [← Finset.sum_filter]
  simp [test_correct]

theorem paths_positive (x : List Bool) (t : ℕ) :
    0 < M.paths x t ↔ ∃ w : Fin t → Bool, M.rule.test x (List.ofFn w) = true := by
  rw [paths_eq,Nat.card_pos_iff]
  exact ⟨fun ⟨⟨w,h⟩,_⟩ => ⟨w,h⟩,fun ⟨w,h⟩ => ⟨⟨⟨w,h⟩⟩,inferInstance⟩⟩

theorem paths_bound (x : List Bool) (t : ℕ) : M.paths x t ≤ 2^t := by
  rw [paths_eq]
  apply le_trans (Nat.card_le_card_of_injective _ Subtype.val_injective)
  simp

theorem clocked {C d : ℕ} (h : M.timeBound C d) (x : List Bool) (k : ℕ) :
    M.paths x (clock C d x + k) =
      Nat.card {w : Fin (clock C d x) → Bool // M.rule.test x (List.ofFn w) = true} :=
  (M.stable (h x) k).trans (M.paths_eq x _)

end TM
end GroupMaps.Machine.Tape
