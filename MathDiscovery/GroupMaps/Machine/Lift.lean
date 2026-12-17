import MathDiscovery.GroupMaps.Machine.Digits
import MathDiscovery.GroupMaps.Binary

/-! Explicit representative searches in the abelian case. At each lookup
the input is a list of stored vectors. Each evaluation of a signed letter
reads at most one such vector. The lookup table is fixed across all rows. -/
namespace GroupMaps.Machine.Linear
open Row Sparse
variable {G : Type} [CommGroup G] [DecidableEq G] {n : ℕ}
abbrev Vec (G : Type) (n : ℕ) := List (Fin n × G)
abbrev Matrix (G : Type) (n : ℕ) := List (Vec G n)

def readCost (n : ℕ) := (n+1)*(n+4)
def testCost (n l : ℕ) := (l+1)*(readCost n+5)
def seekCost (n l r : ℕ) := (r+1)*(testCost n l+readCost n+3)

variable (w : Sparse.Word (Fin n)) (b : G) (j : Fin n)

/-- The worst-case cost of matching two unary coordinates includes both
terminators. Limit the vector scan by the actual length of the stored row. -/
def access (j : Fin n) (v : Vec G n) : Meter G := ⟨load v j,(v.length+1)*(n+4)⟩

def dot (v : Vec G n) : Sparse.Word (Fin n) → Meter G
  | [] => ⟨1,1⟩
  | a::t =>
    let x := access a.1 v
    let y := dot v t
    ⟨sign a.2 x.val * y.val,x.steps+y.steps+5⟩

omit [DecidableEq G] in
theorem dot_spec (v : Vec G n) (h : v.length ≤ n) :
    (dot v w).val = row w (load v) ∧ (dot v w).steps ≤ testCost n w.length := by
  have hc : (v.length+1)*(n+4) ≤ readCost n := Nat.mul_le_mul_right _ (by omega)
  change (dot v w).val = Sparse.eval (load v) w ∧ _
  induction w with
  | nil => simp [dot,testCost]
  | cons a t ih =>
    rw [dot,eval_cons,List.length_cons]
    refine ⟨congrArg (sign a.2 (load v a.1) * ·) ih.1,?_⟩
    simp only [access,testCost] at *
    rw [Nat.succ_mul (t.length+1)]
    omega

def seek : Matrix G n → Meter G
  | [] => ⟨1,1⟩
  | v::L =>
    let x := dot v w
    let y := if x.val = b then access j v else seek L
    ⟨y.val,x.steps+y.steps+3⟩

def Fits (L : Matrix G n) := ∀ v ∈ L, v.length ≤ n

theorem seek_spec (L : Matrix G n) (h : Fits L) :
    (seek w b j L).val = pick (row w) b (L.map load) j ∧
    (seek w b j L).steps ≤ seekCost n w.length L.length := by
  induction L with
  | nil => simp [seek,seekCost,pick]
  | cons v L ih =>
    have hv := h v (by simp)
    obtain ⟨e,t⟩ := dot_spec w v hv
    obtain ⟨a,c⟩ := ih (fun u hu => h u (by simp [hu]))
    simp only [seek,e,List.map_cons,pick,List.length_cons,seekCost] at *
    rw [Nat.succ_mul (L.length+1)]
    by_cases eq : row w (load v) = b
    · have hc : (v.length+1)*(n+4) ≤ readCost n := Nat.mul_le_mul_right _ (by omega)
      simp only [ite_eq_left eq,access]
      exact ⟨trivial,by omega⟩
    · simp only [ite_eq_right eq]
      exact ⟨a,by omega⟩

def nodes : Expr G → ℕ
  | .unit | .letter _ => 1
  | .mul a c => nodes a + nodes c + 1
  | .inv a => nodes a + 1

variable (L : Matrix G n)

def express : Expr G → Meter G
  | .unit => ⟨1,1⟩
  | .letter a => seek w a j L
  | .mul a c =>
    let p := express a
    let q := express c
    ⟨p.val*q.val,p.steps+q.steps+1⟩
  | .inv a =>
    let p := express a
    ⟨p.val⁻¹,p.steps+1⟩

theorem express_spec (hl : Fits L) (e : Expr G) :
    (express w j L e).val = e.run (fun y => pick (row w) y (L.map load)) j ∧
    (express w j L e).steps ≤ nodes e * (seekCost n w.length L.length + 1) := by
  induction e with
  | unit => simp [express,nodes,Expr.run]
  | letter a =>
    obtain ⟨ha,hb⟩ := seek_spec w a j L hl
    exact ⟨ha,by simp only [nodes,one_mul,express]; omega⟩
  | inv a ih =>
    simp only [express,nodes,Expr.run,Pi.inv_apply,ih.1,Nat.succ_mul]
    exact ⟨trivial,by omega⟩
  | mul a c i k =>
    simp only [express,nodes,Expr.run,Pi.mul_apply,i.1,k.1,Nat.succ_mul,Nat.add_mul] at *
    exact ⟨trivial,by omega⟩

def Cap (T : Table G) (k : ℕ) := ∀ C b, nodes (T.expr C b) ≤ k

omit [DecidableEq G] in
theorem cap_exists [Finite G] (T : Table G) : ∃ k, Cap T k := by
  let _ := Fintype.ofFinite G
  obtain ⟨k,hk⟩ := Finite.bddAbove_range (fun u : Finset G × G => nodes (T.expr u.1 u.2))
  exact ⟨k,fun C b => hk ⟨(C,b),rfl⟩⟩

def mask : Matrix G n → Meter (Finset G)
  | [] => ⟨∅,1⟩
  | v::t =>
    let p := dot v w
    let q := mask t
    ⟨insert p.val q.val,p.steps+q.steps+2⟩

theorem mask_spec (hl : Fits L) :
    (mask w L).val = codes (row w) (L.map load) ∧
    (mask w L).steps ≤ L.length*(testCost n w.length+2)+1 := by
  induction L with
  | nil => simp [mask,codes]
  | cons v t ih =>
    obtain ⟨a,c⟩ := ih (fun u hu => hl u (by simp [hu]))
    obtain ⟨e,r⟩ := dot_spec w v (hl v (by simp))
    simp only [mask,codes,List.map_cons,List.toFinset_cons,e,List.length_cons,Nat.succ_mul] at *
    exact ⟨congrArg _ a,by omega⟩

end GroupMaps.Machine.Linear
