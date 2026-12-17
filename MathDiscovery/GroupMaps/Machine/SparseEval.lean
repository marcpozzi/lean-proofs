import MathDiscovery.GroupMaps.Machine.SparseEvalCell

/-! A metered binary interpreter for any operation list, including those
outside the compiler image. No exact divisibility assumption is used. -/
namespace GroupMaps.Machine.SparseEval
open Code Decode
attribute [local instance] Sparse.Compiler.Target.grp Sparse.Compiler.Target.enum
  Sparse.Compiler.Target.eqDec
variable (t : Sparse.Compiler.Target)

def width (m : ℕ) := 1 + m*(g t).size + m*slots t
def startup (m : ℕ) := 1 + m*(4*(2+m*(g t).size)) + (g t*1 + 4*(g t+1)) + 1
def cost (m : ℕ) := startup t m + m*rowPrice t (width t m) + (g t+1)

theorem poly_width {f} (h : Poly f) : Poly fun i => width t (f i) :=
  ((Poly.c 1).add (h.mul (.c _))).add (h.mul (.c _))

theorem poly_start {f} (h : Poly f) : Poly fun i => startup t (f i) :=
  (((Poly.c 1).add (h.mul ((Poly.c 4).mul ((Poly.c 2).add
    (h.mul (.c _)))))).add (.c _)).add (.c 1)

theorem polynomial {f} (h : Poly f) : Poly fun i => cost t (f i) := by
  have w := (poly_width t h).add (.c 1)
  have a : Poly (fun i => fee t (width t (f i))) :=
    (Poly.c _).add ((Poly.c 5).mul w)
  have b : Poly (fun i => price t (width t (f i))) :=
    (((Poly.c 1).add ((Poly.c _).mul a)).add ((Poly.c 4).mul w)).add (.c 2)
  have c : Poly (fun i => rowPrice t (width t (f i))) :=
    (((Poly.c _).mul b).add (.c _)).add (.c 1)
  exact ((poly_start t h).add (h.mul c)).add (.c _)

def init (n : ℕ) : Meter Row :=
  let s := Digits.start (g t) n
  let r := build t (fun x => ⟨if x = 1 then s.val else [],1⟩)
  ⟨r.val,s.steps+r.steps+1⟩

theorem init_spec (n : ℕ) :
    Correct t (init t n).val (Sparse.seed t.T n) (1+n*(g t).size) ∧
    (init t n).steps ≤ startup t n := by
  obtain ⟨he,hl,hc⟩ := Digits.start_spec (g t) n
  refine ⟨fun x => ?_,Nat.succ_le_succ (Nat.add_le_add hc
    (build_steps t _ (fun _ => le_rfl)))⟩
  simp only [init,read_build,Sparse.seed]
  split
  · exact ⟨he,hl.le⟩
  · exact ⟨rfl,Nat.zero_le _⟩

/-- The tail is interpreted once and stored before any of its bins is read. -/
def execute (n : ℕ) : List Sparse.Op → Meter Row
  | [] => init t n
  | op::ops =>
    let prev := execute n ops
    let r := build t (cell t op prev.val)
    ⟨r.val,prev.steps+(r.steps+1)⟩

theorem execute_spec (n : ℕ) (ops : List Sparse.Op) {m : ℕ} (hm : n+ops.length ≤ m) :
    Correct t (execute t n ops).val (Sparse.run ops (Sparse.seed t.T n))
      (1+n*(g t).size+ops.length*slots t) ∧
    (execute t n ops).steps ≤ startup t m + ops.length*rowPrice t (width t m) := by
  induction ops with
  | nil =>
    obtain ⟨h,c⟩ := init_spec t n
    simp only [execute,Sparse.run,List.foldr_nil,List.length_nil,Nat.zero_mul,Nat.add_zero]
    exact ⟨h,c.trans ((poly_start t .n).mono hm)⟩
  | cons op ops ih =>
    rw [List.length_cons] at hm ⊢
    obtain ⟨h,c⟩ := ih (by omega)
    have hw : 1+n*(g t).size + ops.length*slots t + slots t ≤ width t m := by
      rw [add_assoc (1+n*(g t).size),← Nat.succ_mul]
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
        (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨e,l⟩ := row_spec t h hw op
    rw [Nat.succ_mul,Nat.succ_mul ops.length]
    rw [← add_assoc,← add_assoc]
    exact ⟨e,Nat.add_le_add c l⟩


theorem bins (n : ℕ) (ops : List Sparse.Op) (x : t.T) :
    let r := read t (execute t n ops).val x
    val r = Sparse.tableRun t.rank n ops x ∧
    val r ≤ g t ^ n ∧ r.length ≤ width t (n+ops.length) := by
  obtain ⟨e,l⟩ := (execute_spec t n ops le_rfl).1 x
  simp only [Sparse.tableRun_eq]
  exact ⟨e,e.trans_le (Sparse.bin_bound _ _ _),l.trans (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _)
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))⟩

def count (n : ℕ) (p : Sparse.Compiler.Plan) : Meter Bits :=
  let r := execute t n p.ops
  ⟨read t r.val 1,r.steps+(g t+1)⟩

theorem spec (n : ℕ) (p : Sparse.Compiler.Plan) :
    val (count t n p).val = t.value n p ∧
    (count t n p).val.length ≤ width t (n+p.ops.length) ∧
    (count t n p).steps ≤ cost t (n+p.ops.length) := by
  obtain ⟨he,_,hl⟩ := bins t n p.ops 1
  have h := (execute_spec t n p.ops le_rfl).2
  exact ⟨he,hl,Nat.add_le_add_right (h.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) _)) _⟩

end GroupMaps.Machine.SparseEval
