import MathDiscovery.GroupMaps.Machine.Parser

/-! A single parser traversal returning both the result and charges.
Unary comparisons stop at the first terminator. No parsing oracle is
called by these functions. Internal clocks are proof instruments. -/
namespace GroupMaps.Machine.Reader
open Code Sparse

def unary : Bits → Meter (Option (ℕ × Bits))
  | [] => ⟨none,1⟩
  | false::s => ⟨some (0,s),1⟩
  | true::s =>
    let z := unary s
    ⟨z.val.map (fun p => (p.1+1,p.2)),z.steps+2⟩

theorem unary_spec (s : Bits) :
    (unary s).val = readNum s ∧ (unary s).steps ≤ 2*s.length+1 := by
  induction s with
  | nil => simp [unary,readNum]
  | cons b s h =>
    cases b <;> simp [unary,readNum,h.1]
    omega

def letters (n : ℕ) : ℕ → Bits → Meter (Option (Sparse.Word (Fin n) × Bits))
  | 0,_ => ⟨none,1⟩
  | _+1,false::s => ⟨some ([],s),1⟩
  | k+1,true::b::s =>
    let a := unary s
    match a.val with
    | none => ⟨none,a.steps+2⟩
    | some (i,t) =>
      if h : i < n then
        let u := letters n k t
        ⟨u.val.map (fun p => ((⟨i,h⟩,b)::p.1,p.2)),a.steps+i+5+u.steps⟩
      else ⟨none,a.steps+i+5⟩
  | _+1,_ => ⟨none,1⟩

theorem letters_spec (n k : ℕ) (x : Bits) :
    (letters n k x).val = readWord n k x ∧
    (letters n k x).steps ≤ Parser.wordSteps n k x := by
  induction k generalizing x with
  | zero => cases x <;> exact ⟨rfl,le_rfl⟩
  | succ k ih =>
    match x with
    | [] | [true] | false::_ => exact ⟨rfl,le_rfl⟩
    | true::b::s =>
      obtain ⟨hv,ht⟩ := unary_spec s
      simp only [letters,readWord,Parser.wordSteps,hv]
      cases e : readNum s with
      | none => exact ⟨rfl, show (unary s).steps + 2 ≤ 6*(s.length+1) by omega⟩
      | some z =>
        obtain ⟨i,t⟩ := z
        have hi := congrArg List.length (Binary.number e)
        rw [List.length_append,len] at hi
        obtain ⟨a,c⟩ := ih t
        by_cases h : i < n
        · simp only [h,dite_true,ite_true,a,Option.bind_eq_bind,Option.bind_some]
          refine ⟨?_,by omega⟩
          cases readWord n k t <;> rfl
        · simp [h]
          omega

def rows (n : ℕ) : ℕ → Bits → Meter (Option (Pres (Fin n)))
  | _, [] => ⟨some [],1⟩
  | 0,_::_ => ⟨none,1⟩
  | k+1,b::s =>
    let z := letters n (k+1) (b::s)
    match z.val with
    | none => ⟨none,z.steps+1⟩
    | some (w,t) =>
      let u := rows n k t
      ⟨u.val.map (w::·),z.steps+1+u.steps⟩

theorem rows_spec (n k : ℕ) (x : Bits) :
    (rows n k x).val = readPres n k x ∧
    (rows n k x).steps ≤ Parser.presSteps n k x := by
  induction k generalizing x with
  | zero => cases x <;> exact ⟨rfl,le_rfl⟩
  | succ k ih =>
    cases x with
    | nil => exact ⟨rfl,le_rfl⟩
    | cons b s =>
      obtain ⟨hv,ht⟩ := letters_spec n (k+1) (b::s)
      simp only [rows,readPres,Parser.presSteps,hv]
      cases e : readWord n (k+1) (b::s) with
      | none => exact ⟨rfl,Nat.succ_le_succ ht⟩
      | some z =>
        obtain ⟨w,t⟩ := z
        obtain ⟨a,c⟩ := ih t
        simp only [a,Option.bind_eq_bind,Option.bind_some]
        exact ⟨by cases readPres n k t <;> rfl,Nat.add_le_add (Nat.succ_le_succ ht) c⟩

def run (x : Bits) : Meter (Option Packet) :=
  let h := unary x
  match h.val with
  | none => ⟨none,h.steps+1⟩
  | some (n,t) =>
    let u := rows n t.length t
    ⟨u.val.map (fun P => ⟨n,P⟩),h.steps+t.length+3+u.steps⟩

theorem result (x : Bits) :
    (run x).val = parse x ∧ (run x).steps ≤ Parser.steps x := by
  obtain ⟨hv,ht⟩ := unary_spec x
  simp only [run,hv,parse,Parser.steps]
  cases e : readNum x with
  | none =>
    refine ⟨rfl,?_⟩
    simp only
    omega
  | some z =>
    obtain ⟨n,t⟩ := z
    have he := congrArg List.length (Binary.number e)
    rw [List.length_append] at he
    obtain ⟨a,c⟩ := rows_spec n t.length t
    simp only [a,Option.bind_eq_bind,Option.bind_some]
    exact ⟨by cases readPres n t.length t <;> rfl,by omega⟩

theorem polynomial : Fast (fun s => (run s).steps) :=
  Parser.fast.down (fun x => (result x).2)

end GroupMaps.Machine.Reader
