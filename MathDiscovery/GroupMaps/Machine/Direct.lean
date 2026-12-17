import MathDiscovery.GroupMaps.Machine.ThinNetwork
import MathDiscovery.GroupMaps.Machine.Compile

/-! Direct route for counting. No choice of names, CNF expansion,
auxiliary variables or equation deduplication occurs in this compiler. -/
namespace GroupMaps.Machine.Direct
open Paths Thin
variable {k m n : ℕ}

def shift (L : Layout k) : Layout (k+1) :=
  ⟨L.gates.map (fun p => (p.1.succ,p.2.1.succ,p.2.2.succ)),
    L.pins.map (fun p => (p.1.succ,p.2))⟩

def push (L : Layout (k+1)) : Gate k → Layout (k+1)
  | .constant b => ⟨L.gates, (0,b)::L.pins⟩
  | .nand i j => ⟨(i.succ,j.succ,0)::L.gates,L.pins⟩

/-- Trace visits charge two constructor tests and the output copy.
The shift maps copy at most three unary indices for each record.
Previous list lengths can be maintained as unary counters. -/
def walk : {n : ℕ} → Trace m n → Meter (Layout (m+n))
  | _, .input => ⟨⟨[],[]⟩,m+1⟩
  | _, .step t g =>
    let r := walk t
    let q := r.val.gates.length+r.val.pins.length
    ⟨push (shift r.val) g,r.steps + (q+1)*(8*(m+q+2))⟩

def layout (C : Circuit m n) : Meter (Layout (m+n)) :=
  let r := walk C.trace
  ⟨⟨r.val.gates, (C.output,true)::r.val.pins⟩,r.steps + m+n+2⟩

theorem shift_ok (L : Layout k) (x : Bit (k+1)) :
    (shift L).network.Sat x ↔ L.network.Sat (tail x) := by
  simp only [Network.Sat,Layout.network,shift,tail,List.mem_toFinset,List.forall_mem_map]

theorem push_ok (L : Layout (k+1)) (g : Gate k) (x : Bit (k+1)) :
    (push L g).network.Sat x ↔ L.network.Sat x ∧ x 0 = g.value (tail x) := by
  cases g <;> simp [Network.Sat,Layout.network,push,Gate.value,tail] <;> tauto

theorem run_ok (t : Trace m n) (x : Bit (m+n)) :
    (walk t).val.network.Sat x ↔ Valid t.body x := by
  induction t with
  | input => exact iff_of_true (by simp [walk,Network.Sat,Layout.network]) (valid_initial _)
  | step t g ih =>
    simp only [walk,push_ok,shift_ok,ih,Trace.body,valid_append,valid_raise,Gate.forced]

theorem exact (C : Circuit m n) : (layout C).val.network.count = C.paths := by
  have h (x : Bit (m+n)) : (layout C).val.network.Sat x ↔ Valid C.encode x := by
    rw [Circuit.valid_encode,← run_ok]
    simp [layout,Network.Sat,Layout.network]
    tauto
  exact (Nat.card_congr (Equiv.subtypeEquivRight h)).trans (Nat.card_congr C.models.symm)

theorem records (t : Trace m n) :
    (walk t).val.gates.length + (walk t).val.pins.length = n := by
  induction t with
  | input => rfl
  | step t g ih =>
    cases g <;> simp only [walk,push,shift,List.length_map,List.length_cons] <;> omega

def row (u : ℕ) := (u+1)*(8*(u+2))
def cost (u : ℕ) := u+1 + u*row u + u+2

theorem work (t : Trace m n) {u : ℕ} (h : m+n ≤ u) :
    (walk t).steps ≤ m+1+n*row u := by
  induction t with
  | input => simp [walk]
  | @step n t g ih =>
    simp only [walk,records]
    rw [Nat.succ_mul n (row u),← Nat.add_assoc]
    exact Nat.add_le_add (ih (by omega)) (Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul_left _ (by omega)))

theorem output (C : Circuit m n) :
    (layout C).val.mass = m+n+n+1 ∧ (layout C).steps ≤ cost (m+n) := by
  have h := records C.trace
  have hw := work C.trace le_rfl
  have hu := Nat.mul_le_mul_right (row (m+n)) (show n ≤ m+n by omega)
  simp only [Layout.mass,layout,List.length_cons,cost]
  omega

theorem polynomial {f} (p : Poly f) : Poly fun x => cost (f x) :=
  ((((p.add (.c 1)).add (p.mul ((p.add (.c 1)).mul
    ((Poly.c 8).mul (p.add (.c 2)))))).add p).add (.c 2))

end GroupMaps.Machine.Direct
