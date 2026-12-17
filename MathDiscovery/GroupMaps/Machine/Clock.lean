import MathDiscovery.GroupMaps.Machine.Assembly
import MathDiscovery.GroupMaps.Machine.Tape

/-! Unary clock construction by nested loops including the input scan. -/
namespace GroupMaps.Machine.Clock
open Tape

def times (b : ℕ) : ℕ → Meter ℕ
  | 0 => ⟨0,1⟩
  | a+1 =>
    let p := times b a
    ⟨p.val+b,p.steps+b+2⟩

theorem times_spec (b a : ℕ) :
    (times b a).val = a*b ∧ (times b a).steps = a*(b+2)+1 := by
  induction a with
  | zero => simp [times]
  | succ a ih =>
    simp only [times,ih.1,ih.2,Nat.succ_mul]; exact ⟨trivial,by omega⟩

def power (n : ℕ) : ℕ → Meter ℕ
  | 0 => ⟨1,1⟩
  | d+1 =>
    let p := power n d
    let t := times (n+1) p.val
    ⟨t.val,p.steps+t.steps+1⟩

def work : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d+1, n => work d n + ((n+1)^d)*((n+1)+2)+2

theorem power_spec (n d : ℕ) :
    (power n d).val = (n+1)^d ∧ (power n d).steps = work d n := by
  induction d with
  | zero => simp [power,work]
  | succ d ih =>
    simp only [power,work,(times_spec _ _).1,(times_spec _ _).2,ih.1,ih.2,pow_succ]
    exact ⟨trivial,by omega⟩

def read (C d : ℕ) (x : List Bool) :=
  let p := power x.length d
  let t := times p.val C
  Meter.mk t.val (x.length+1+p.steps+t.steps+1)

def time (C d n : ℕ) := n+1+work d n+C*((n+1)^d+2)+2

theorem read_spec (C d : ℕ) (x : List Bool) :
    (read C d x).val = clock C d x ∧ (read C d x).steps = time C d x.length := by
  simp only [read,time,clock,(times_spec _ _).1,(times_spec _ _).2,(power_spec _ _).1,
    (power_spec _ _).2]
  exact ⟨trivial,by omega⟩

theorem polynomial (C d : ℕ) : Poly (time C d) := by
  have hw : Poly (work d) := by
    induction d with
    | zero => exact .c 1
    | succ d ih =>
      exact .add (.add ih (.mul (.pow (.add .n (.c 1)) d)
        (.add (.add .n (.c 1)) (.c 2)))) (.c 2)
  exact .add (.add (.add (.add .n (.c 1)) hw)
    (.mul (.c C) (.add (.pow (.add .n (.c 1)) d) (.c 2)))) (.c 2)

end GroupMaps.Machine.Clock
