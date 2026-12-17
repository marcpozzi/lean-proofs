import MathDiscovery.GroupMaps.Machine.Schedule
import MathDiscovery.GroupMaps.Machine.Poly

/-! Timed assembly on immutable lists and unary numbers. A name comparison
scans both numeric fields of the query and one finite letter. The needle
bounds the scan even against a longer entry. Each pair of gates reserves
scratch and output space in unary at the current wire width. -/
namespace GroupMaps.Machine

structure Meter (X : Type) where
  val : X
  steps : ℕ

namespace Asm
variable {A : Type} {m : ℕ}

/-- Valid ranges of the two potentially long operands. Witness positions
are already bounded by their type. -/
def Fits (r : ℕ) (c : Cmd m (Addr A)) : Prop :=
  match c.2 with
  | .read (k,j,_) => k ≤ r ∧ j ≤ r
  | .combine d => d ≤ r
  | _ => True

variable [DecidableEq A]

def probe (a : Addr A) : List (Option (Addr A)) → Meter ℕ
  | [] => ⟨0,1⟩
  | h::t =>
    let charge := a.1 + a.2.1 + 5
    if h = some a then ⟨0,charge⟩
    else
      let p := probe a t
      ⟨p.val+1,charge+p.steps⟩

theorem lookup (a : Addr A) (l : List (Option (Addr A))) :
    (probe a l).val = l.idxOf (some a) ∧
    (probe a l).steps ≤ l.length * (a.1 + a.2.1 + 5) + 1 := by
  induction l with
  | nil => simp [probe]
  | cons h t ih =>
    rw [probe,List.length_cons,Nat.succ_mul]
    by_cases e : h = some a
    · subst h; rw [ite_eq_left rfl,List.idxOf_cons_self]; exact ⟨rfl,by simp; omega⟩
    · rw [ite_eq_right e,List.idxOf_cons_ne _ e]
      exact ⟨congrArg Nat.succ ih.1,by simp; omega⟩

def reserve (m n : ℕ) := 16 * (m + 2*n + 3)

def fetch (s : Stack m (Addr A)) (tag : Option (Addr A)) (a : Addr A) :=
  let p := probe a s.keys
  let u :=
    if h : p.val < s.n then s.copy tag ⟨2*p.val,by omega⟩
    else s.pair tag (.constant false) (.constant false)
  Meter.mk u (p.steps + reserve m s.n)

/-- No unmetered lookup on the three direct instructions. -/
def issue (s : Stack m (Addr A)) (tag : Option (Addr A)) :
    Op m (Addr A) → Meter (Stack m (Addr A))
  | .read a => fetch s tag a
  | .witness i => ⟨s.push tag (.witness i),reserve m s.n⟩
  | .val b => ⟨s.push tag (.val b),reserve m s.n⟩
  | .combine d => ⟨s.push tag (.combine d),reserve m s.n⟩

theorem issue_correct (s : Stack m (Addr A)) (tag : Option (Addr A)) (o : Op m (Addr A)) :
    (issue s tag o).val = s.push tag o := by
  cases o with
  | read a => simp only [issue,fetch,Stack.push,(lookup a s.keys).1]
  | _ => rfl

def tick (m n r : ℕ) := n * (r + r + 5) + 1 + reserve m n

theorem issue_bound (s : Stack m (Addr A)) (c : Cmd m (Addr A)) {r n : ℕ}
    (h : Fits r c) (e : s.n ≤ n) :
    (issue s c.1 c.2).steps ≤ tick m n r := by
  have hr : reserve m s.n ≤ reserve m n := by unfold reserve; omega
  rcases c with ⟨tag,o⟩
  cases o with
  | read a =>
    have hh := (lookup a s.keys).2
    rw [s.length] at hh
    change a.1 ≤ r ∧ a.2.1 ≤ r at h
    exact Nat.add_le_add (hh.trans (Nat.add_le_add_right
      (Nat.mul_le_mul e (by omega)) _)) hr
  | _ => simp only [issue,tick]; omega

def run (s : Stack m (Addr A)) : List (Cmd m (Addr A)) → Meter (Stack m (Addr A))
  | [] => ⟨s,1⟩
  | c::cs =>
    let p := issue s c.1 c.2
    let q := run p.val cs
    ⟨q.val,p.steps + q.steps⟩

theorem correct (s : Stack m (Addr A)) (l : List (Cmd m (Addr A))) :
    (run s l).val = s.assemble l := by
  induction l generalizing s with
  | nil => rfl
  | cons c cs ih => rw [run]; simp only [issue_correct,ih]; rfl

theorem time (s : Stack m (Addr A)) (l : List (Cmd m (Addr A))) {n r : ℕ}
    (hl : ∀ c ∈ l, Fits r c) (hn : s.n+l.length ≤ n) :
    (run s l).steps ≤ l.length * tick m n r + 1 := by
  induction l generalizing s with
  | nil => simp [run]
  | cons c cs ih =>
    rw [List.length_cons] at hn
    let p := issue s c.1 c.2
    have hp : p.val.n = s.n+1 := by
      rw [show p = issue s c.1 c.2 from rfl,issue_correct]
      exact (s.effects (fun _ => false) c.1 c.2).1
    have ht := ih p.val (fun j hj => hl j (by simp [hj])) (by omega)
    have hs : p.steps ≤ tick m n r := issue_bound s c (hl c (by simp)) (by omega)
    rw [List.length_cons,Nat.succ_mul]
    change p.steps + (run p.val cs).steps ≤ _
    omega

end Asm
end GroupMaps.Machine
