import MathDiscovery.GroupMaps.Binary
import Mathlib.Tactic.DeriveFintype

/-! A deterministic finite control with two group-symbol work stacks and
    read-only input and certificate streams. A certificate column consists
    of k binary tracks, with k fixed by the target. Both streams advance
    together. A rewind transfers one work symbol per transition. -/
namespace GroupMaps.Machine.Check
open Code Verifier
variable {G : Type} {k : ℕ}

inductive Phase
  | header
  | tag (fresh : Bool)
  | polarity
  | index (b : Bool)
  deriving Fintype

inductive Act (G : Type)
  | reject
  | next (q : Phase)
  | save (x : G)
  | shift
  | reset (fresh : Bool) (acc : G)
  deriving Fintype

/-- The transition table sees at most one symbol of each stream and
    the top of the right stack. The left stack is used only for rewind. -/
structure Table (G : Type) (k : ℕ) where
  start : G
  act : Phase → G → Bool → Block k → Option G → Act G
  final : Phase → Set G → Bool

set_option synthInstance.maxSize 2048 in
instance [Finite G] : Finite (Table G k) := by
  classical
  let _ := Fintype.ofFinite G
  exact Finite.of_injective (fun t : Table G k => (t.start,t.act,t.final)) (by
    rintro ⟨x,f,g⟩ ⟨y,h,i⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    rfl)

abbrev Cert (k : ℕ) := List (Block k)

inductive Config (G : Type) (k : ℕ)
  | work (p : Phase) (g : G) (U : Set G) (l r : List G) (s : Bits) (w : Cert k)
  | back (first : Bool) (g : G) (U : Set G) (l r : List G) (s : Bits) (w : Cert k)

namespace Table
open Config

def init (T : Table G k) (s : Bits) (w : Cert k) : Config G k :=
  .work .header T.start ∅ [] [] s w

def tick (T : Table G k) : Config G k → Bool ⊕ Config G k
  | .back f g U [] r s w => .inr (.work (.tag f) g U [] r s w)
  | .back f g U (x::l) r s w => .inr (.back f g U l (x::r) s w)
  | .work p _ U _ _ [] [] => .inl (T.final p U)
  | .work _ _ _ _ _ [] (_::_) => .inl false
  | .work _ _ _ _ _ (_::_) [] => .inl false
  | .work p g U l r (b::s) (c::w) =>
    match T.act p g b c r.head? with
    | .reject => .inl false
    | .next q => .inr (.work q g U l r s w)
    | .save x => .inr (.work p g (insert x U) (x::l) r s w)
    | .shift =>
      match r with
      | [] => .inl false
      | x::t => .inr (.work p g U (x::l) t s w)
    | .reset f h => .inr (.back f h U l r s w)

/-- Each recursive call is a single transition, including the final
    end-of-stream or failure test. -/
def steps (T : Table G k) : ℕ → Config G k → Option Bool
  | 0, _ => none
  | n+1, c => match T.tick c with
    | .inl b => some b
    | .inr d => T.steps n d

def potential : Config G k → ℕ
  | .work _ _ _ l _ s _ => 3*s.length + l.length + 1
  | .back _ _ _ l _ s _ => 3*s.length + l.length + 2

theorem lower (T : Table G k) {c d : Config G k} (h : T.tick c = .inr d) :
    potential d < potential c := by
  cases c with
  | back f g U l r s w =>
    cases l <;> simp [tick] at h <;> subst d <;> simp [potential]
  | work p g U l r s w =>
    cases s <;> cases w <;> simp only [tick] at h <;> try contradiction
    split at h <;> try contradiction
    all_goals try split at h
    all_goals simp only [Sum.inr.injEq,reduceCtorEq] at h
    all_goals subst d; simp only [potential,List.length_cons]; omega

def run (T : Table G k) (c : Config G k) : Bool :=
  match _h : T.tick c with
  | .inl b => b
  | .inr d => T.run d
termination_by potential c
decreasing_by exact T.lower _h

theorem bounded (T : Table G k) (n : ℕ) (c : Config G k)
    (h : potential c ≤ n) : T.steps n c = some (T.run c) := by
  induction n generalizing c with
  | zero => cases c <;> simp [potential] at h
  | succ n ih =>
    rw [steps,run]
    cases e : T.tick c with
    | inl b => rfl
    | inr d => exact ih d (Nat.le_of_lt_succ ((T.lower e).trans_le h))

theorem runtime (T : Table G k) (s : Bits) (w : Cert k) :
    T.steps (3*s.length + 1) (T.init s w) = some (T.run (T.init s w)) :=
  T.bounded _ _ le_rfl

theorem rewind (T : Table G k) (f : Bool) (g : G) (U : Set G)
    (l r : List G) (s : Bits) (w : Cert k) :
    T.run (.back f g U l r s w) =
    T.run (.work (.tag f) g U [] (l.reverse ++ r) s w) := by
  induction l generalizing r with
  | nil => rw [run]; rfl
  | cons x l ih =>
    rw [run, tick]
    simpa using ih (x::r)

end Table
end GroupMaps.Machine.Check
