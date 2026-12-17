import MathDiscovery.GroupMaps.Machine.Solver

/-! Profiling the packet parser on every bit string. Each readNum traverses
an initial unary block and unwinds once. Each comparison costs at most the
length of the field just read. A failed parse charges the failed attempt. -/
namespace GroupMaps.Machine.Parser
open Code Sparse

def wordSteps (n : ℕ) : ℕ → Bits → ℕ
  | k+1,true::_::s =>
    let localTime := 6*(s.length+1)
    match readNum s with
    | none => localTime
    | some (i,t) => if i < n then localTime + wordSteps n k t else localTime
  | _, _ => 1

def presSteps (n : ℕ) : ℕ → Bits → ℕ
  | k+1,b::s =>
    let a := wordSteps n (k+1) (b::s)
    match readWord n (k+1) (b::s) with
    | none => a+1
    | some (_,t) => a+1+presSteps n k t
  | _, _ => 1

def steps (x : Bits) :=
  6*(x.length+1) + match readNum x with
    | some (n,t) => presSteps n t.length t
    | none => 1

theorem word (n k : ℕ) (x : Bits) {u : ℕ} (h : x.length ≤ u) :
    wordSteps n k x ≤ k*(6*(u+1))+1 := by
  induction k generalizing x with
  | zero => simp [wordSteps]
  | succ k ih =>
    rw [Nat.succ_mul]
    match x with
    | [] | [_] | false::_::_ => simp [wordSteps]
    | true::b::s =>
      simp only [List.length_cons] at h
      rw [wordSteps]
      cases e : readNum s with
      | none => simp; omega
      | some p =>
        obtain ⟨i,t⟩ := p
        have hu := congrArg List.length (Binary.number e)
        rw [List.length_append] at hu
        have := ih t (by omega)
        dsimp only
        split <;> omega

def per (u : ℕ) := u*(6*(u+1))+2

theorem pres (n k : ℕ) (x : Bits) {u : ℕ} (h : x.length ≤ u) (hk : k ≤ u) :
    presSteps n k x ≤ k*per u + 1 := by
  induction k generalizing x with
  | zero => simp [presSteps]
  | succ k ih =>
    cases x with
    | nil => simp [presSteps]
    | cons b s =>
      have a : wordSteps n (k+1) (b::s)+1 ≤ per u :=
        Nat.add_le_add_right ((word n _ _ h).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) 1)) 1
      rw [presSteps,Nat.succ_mul]
      cases e : readWord n (k+1) (b::s) with
      | none => simp; omega
      | some p =>
        obtain ⟨w,t⟩ := p
        rw [Binary.letters e,List.length_append] at h
        have := ih t (by omega) (by omega)
        dsimp only
        omega

theorem fast : Fast steps := by
  have hu := (Poly.c 6).mul (Poly.n.add (.c 1))
  refine Fast.lift (hu.add ((Poly.n.mul ((Poly.n.mul hu).add (.c 2))).add (.c 1)))
    (fun x => Nat.add_le_add le_rfl ?_)
  cases e : readNum x with
  | none => simp
  | some p =>
    obtain ⟨n,t⟩ := p
    have h : t.length ≤ x.length := by rw [Binary.number e,List.length_append]; omega
    exact (pres n _ t h h).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) 1)

theorem size_ok {x : Bits} {D : Packet} (h : parse x = some D) :
    size D.2 ≤ x.length := by
  rw [(Binary.complete h).1]
  exact (bounds D.2).1

end GroupMaps.Machine.Parser
