import MathDiscovery.GroupMaps.Machine.SparseEvalRow

/-! Costs for reading fixed-numbered bins and summing and dividing in binary. -/
namespace GroupMaps.Machine.SparseEval
open Code Decode
attribute [local instance] Sparse.Compiler.Target.grp Sparse.Compiler.Target.enum
  Sparse.Compiler.Target.eqDec
variable (t : Sparse.Compiler.Target)

def Correct (r : Row) (f : t.T → ℕ) (w : ℕ) : Prop :=
  ∀ x, val (read t r x) = f x ∧ (read t r x).length ≤ w

def fee (w : ℕ) := g t+5+5*(w+1)

def accumulate (r : Row) : List t.T → Meter Bits
  | [] => ⟨[],1⟩
  | x::xs =>
    let a := accumulate r xs
    let b := SumBits.pair false (read t r x) a.val
    ⟨b.val,a.steps + b.steps + g t + 3⟩

theorem accumulated {r : Row} {f : t.T → ℕ} {w : ℕ} (h : Correct t r f w)
    (xs : List t.T) {u : ℕ} (hu : w + xs.length ≤ u) :
    val (accumulate t r xs).val = (xs.map f).sum ∧
    (accumulate t r xs).val.length ≤ w + xs.length ∧
    (accumulate t r xs).steps ≤ 1 + xs.length * fee t u := by
  induction xs with
  | nil => simp [accumulate,val]
  | cons x xs ih =>
    rw [List.length_cons] at hu
    obtain ⟨e,l,c⟩ := ih (by omega)
    obtain ⟨ea,la,ca⟩ := SumBits.add_spec (read t r x) (accumulate t r xs).val
    obtain ⟨ex,lx⟩ := h x
    simp only [accumulate,ea,la,ca,e,ex,List.map_cons,List.sum_cons,List.length_cons,
      Nat.succ_mul xs.length]
    unfold fee at *
    exact ⟨trivial,by omega,by omega⟩

def cell (op : Sparse.Op) (r : Row) (x : t.T) : Meter Bits :=
  let s := accumulate t r (keys t op x)
  ⟨Digits.divide s.val (denom t op),s.steps+4*(s.val.length+1)+2⟩

def price (u : ℕ) := 1 + slots t * fee t u + 4*(u+1)+2

theorem cell_spec {r : Row} {f : t.T → ℕ} {w u : ℕ} (h : Correct t r f w)
    (hu : w + slots t ≤ u) (op : Sparse.Op) (x : t.T) :
    val (cell t op r x).val = op.run f x ∧
    (cell t op r x).val.length ≤ w + slots t ∧
    (cell t op r x).steps ≤ price t u := by
  have hk := keys_length t op x
  obtain ⟨e,l,c⟩ := accumulated t h (keys t op x) (u:=u) (by omega)
  obtain ⟨ed,ld⟩ := Digits.divide_spec (accumulate t r (keys t op x)).val (denom t op)
  have hm := Nat.mul_le_mul_right (fee t u) hk
  simp only [cell,ed,e,keys_value,price]
  exact ⟨trivial,by omega,by omega⟩

def rowPrice (u : ℕ) := g t * price t u + 4*(g t+1)+1

theorem row_spec {r : Row} {f : t.T → ℕ} {w u : ℕ} (h : Correct t r f w)
    (hu : w + slots t ≤ u) (op : Sparse.Op) :
    Correct t (build t (cell t op r)).val (op.run f) (w + slots t) ∧
    (build t (cell t op r)).steps+1 ≤ rowPrice t u := by
  refine ⟨fun x => ?_,Nat.succ_le_succ (build_steps t _ (fun x =>
    (cell_spec t h hu op x).2.2))⟩
  rw [read_build]
  exact ⟨(cell_spec t h hu op x).1,(cell_spec t h hu op x).2.1⟩

end GroupMaps.Machine.SparseEval
