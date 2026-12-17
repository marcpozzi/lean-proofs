import MathDiscovery.GroupMaps.Paths
import MathDiscovery.GroupMaps.Machine.Poly

/-! Compiling a topologically ordered circuit into literal signed triples.
The read-only trace is visited once, newest gate first. The final offset is
copied into each wire index one unary digit per transition. No step reads an
old output clause except to prepend one literal to its first list. -/

namespace GroupMaps.Machine.Encode
open Paths
variable {m n k N : ℕ}

/-- The cursor points into the input trace, then runs down the declared
input count. The offset is the number of gates already visited. -/
inductive Cursor (N : ℕ)
  | gates {m n : ℕ} (t : Trace m n) (d : ℕ) (h : m+n+d ≤ N)
  | seed (m d : ℕ) (h : m+d ≤ N)
  | done

/-- Counters in a write command represent source digits, shift digits
and emitted digits. Its bound proof is erased. -/
inductive Cmd (N : ℕ)
  | mark
  | put (b : Bool) (i d a : ℕ) (h : i+d+a < N)

structure State (N : ℕ) where
  cursor : Cursor N
  queue : List (Cmd N)
  output : CNF N

def wire (d : ℕ) (h : k+d ≤ N) (u : Lit k) : Cmd N :=
  .put u.2 u.1.val d 0 (by omega)

/-- These templates are only instantiated on triples and groups of at
most three triples. A pending gate never schedules a recursive trace call. -/
def clause (d : ℕ) (h : k+d ≤ N) : List (Lit k) → List (Cmd N) → List (Cmd N)
  | [],q => q
  | u::us,q => clause d h us (wire d h u :: q)

def template (d : ℕ) (h : k+d ≤ N) : CNF k → List (Cmd N) → List (Cmd N)
  | [],q => q
  | w::P,q => template d h P (.mark :: clause d h w q)

def taut (j : ℕ) : CNF (j+1) :=
  [[(Fin.last j,true),(Fin.last j,false),(Fin.last j,false)]]

def pin (o : Fin k) : CNF k := [[(o,true),(o,true),(o,true)]]

def prepend (u : Lit N) : CNF N → CNF N
  | [] => [[u]]
  | c::P => (u::c)::P

/-- A bounded constructor rewrite. Counters use unary successor and
predecessor. Input fields and output tails can be referenced by pointers. -/
def step : State N → State N
  | ⟨t,.mark::q,P⟩ => ⟨t,q,[]::P⟩
  | ⟨t,.put b (i+1) d a h :: q,P⟩ => ⟨t,.put b i d (a+1) (by omega) :: q,P⟩
  | ⟨t,.put b 0 (d+1) a h :: q,P⟩ => ⟨t,.put b 0 d (a+1) (by omega) :: q,P⟩
  | ⟨t,.put b 0 0 a h :: q,P⟩ => ⟨t,q,prepend (⟨a,by omega⟩,b) P⟩
  | ⟨.gates (.step t g) d h,[],P⟩ =>
    ⟨.gates t (d+1) (by omega),template d h g.equations [],P⟩
  | ⟨.gates .input d h,[],P⟩ => ⟨.seed _ d h,[],P⟩
  | ⟨.seed (j+1) d h,[],P⟩ =>
    ⟨.seed j d (by omega),template d h (taut j) [],P⟩
  | ⟨.seed 0 _ _,[],P⟩ => ⟨.done,[],P⟩
  | ⟨.done,[],P⟩ => ⟨.done,[],P⟩

def boot (C : Circuit m n) : State (m+n) :=
  ⟨.gates C.trace 0 le_rfl,template 0 le_rfl (pin C.output) [],[]⟩

def Runs (s t : State N) (b : ℕ) := ∃ i ≤ b, step^[i] s = t

theorem Runs.refl (s : State N) : Runs s s 0 := ⟨0,le_rfl,rfl⟩
theorem Runs.one (s t : State N) (h : step s = t) : Runs s t 1 := ⟨1,le_rfl,h⟩

theorem Runs.trans {s t u : State N} {a b : ℕ} (h : Runs s t a) (g : Runs t u b) :
    Runs s u (a+b) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨j,hj,hf⟩ := g
  exact ⟨j+i,by omega, by rw [Function.iterate_add_apply,he,hf]⟩

theorem Runs.mono {s t : State N} {a b : ℕ} (h : Runs s t a) (g : a ≤ b) : Runs s t b :=
  h.elim fun i e => ⟨i,e.1.trans g,e.2⟩

theorem Runs.finish {s : State N} {P : CNF N} {a : ℕ}
    (h : Runs s ⟨.done,[],P⟩ a) : step^[a] s = ⟨.done,[],P⟩ := by
  obtain ⟨i,hi,e⟩ := h
  rw [← Nat.sub_add_cancel hi,Function.iterate_add_apply,e]
  exact Function.iterate_fixed rfl _

/-- Exactly one step per unary digit plus one literal placement.
    This is a theorem about iterates of the transition, with no charge field. -/
theorem copy (t : Cursor N) (b : Bool) (i d a : ℕ) (h : i+d+a < N)
    (q : List (Cmd N)) (P : CNF N) :
    step^[i+d+1] ⟨t,.put b i d a h :: q,P⟩ =
      ⟨t,q,prepend (⟨i+d+a,h⟩,b) P⟩ := by
  induction i generalizing a with
  | zero =>
    induction d generalizing a with
    | zero => simp [step]
    | succ d ih =>
      rw [Function.iterate_succ_apply,step]
      have e := ih (a+1) (by omega)
      simpa only [Nat.zero_add, Nat.succ_add, Nat.add_succ] using e
  | succ i ih =>
    rw [Function.iterate_succ_apply,step]
    simpa only [Nat.succ_add,Nat.add_succ] using ih (a+1) (by omega)

def addr (d : ℕ) (h : k+d ≤ N) (u : Lit k) : Lit N :=
  (⟨u.1.val+d,by omega⟩,u.2)

def placed (d : ℕ) (h : k+d ≤ N) (P : CNF k) : CNF N :=
  P.map (List.map (addr d h))

theorem place_zero (P : CNF k) : placed 0 le_rfl P = P := by
  have he : addr (N:=k) 0 le_rfl = (id : Lit k → Lit k) := by funext u; rfl
  simp [placed,he]

theorem place_raise (P : CNF k) (d : ℕ) (h : k+1+d ≤ N) :
    placed d h (raise P) = placed (d+1) (by omega) P := by
  have he : addr d h ∘ shift = addr (d+1) (N:=N) (k:=k) (by omega) := by
    funext u
    exact Prod.ext (Fin.ext (by simp [addr,shift]; omega)) rfl
  simp only [placed,raise,List.map_map]
  congr 1
  funext w
  rw [Function.comp_apply,List.map_map,he]

theorem clause_count (w : List (Lit k)) (d : ℕ) (h : k+d ≤ N) (q : List (Cmd N)) :
    (clause d h w q).length = w.length + q.length := by
  induction w generalizing q with
  | nil => simp [clause]
  | cons u w ih => rw [clause,ih,List.length_cons,List.length_cons]; omega

theorem template_count (P : CNF k) (hw : Width P) (d : ℕ) (h : k+d ≤ N) (q : List (Cmd N)) :
    (template d h P q).length = 4*P.length + q.length := by
  induction P generalizing q with
  | nil => simp [template]
  | cons w P ih =>
    rw [template,ih (fun v hv => hw v (List.mem_cons_of_mem _ hv)),
      List.length_cons,List.length_cons,clause_count,hw w (List.mem_cons_self ..)]
    omega

theorem clause_ok (t : Cursor N) (w : List (Lit k)) (d : ℕ) (h : k+d ≤ N)
    (q : List (Cmd N)) (v : List (Lit N)) (P : CNF N) :
    Runs ⟨t,clause d h w q,v::P⟩ ⟨t,q,(w.map (addr d h) ++ v)::P⟩ (w.length*N) := by
  induction w generalizing q with
  | nil => simpa [clause] using Runs.refl (N:=N) ⟨t,q,v::P⟩
  | cons u w ih =>
    have put : Runs ⟨t,wire d h u :: q,(w.map (addr d h) ++ v)::P⟩
        ⟨t,q,(addr d h u :: (w.map (addr d h) ++ v))::P⟩ N := by
      exact ⟨u.1.val+d+1, by omega,copy _ _ _ _ 0 _ _ _⟩
    rw [clause,List.length_cons,Nat.succ_mul,List.map_cons,List.cons_append]
    exact (ih _).trans put

theorem template_ok (t : Cursor N) (A : CNF k) (hw : Width A) (d : ℕ)
    (h : k+d ≤ N) (q : List (Cmd N)) (P : CNF N) :
    Runs ⟨t,template d h A q,P⟩ ⟨t,q,placed d h A ++ P⟩ (A.length*(3*N+1)) := by
  induction A generalizing q with
  | nil => simpa [placed,template] using Runs.refl (N:=N) ⟨t,q,P⟩
  | cons w A ih =>
    have first := ih (fun v hv => hw v (List.mem_cons_of_mem _ hv)) (.mark :: clause d h w q)
    have mark : Runs ⟨t,.mark :: clause d h w q,placed d h A ++ P⟩
        ⟨t,clause d h w q,[]::(placed d h A ++ P)⟩ 1 := Runs.one _ _ (by rw [step])
    have last := clause_ok t w d h q [] (placed d h A ++ P)
    rw [hw w (List.mem_cons_self ..),List.append_nil] at last
    rw [List.length_cons,Nat.succ_mul]
    exact (first.trans (mark.trans last)).mono (by omega)

theorem initial_succ (j : ℕ) (d : ℕ) (h : j+1+d ≤ N) :
    placed d h (initial (j+1)) =
    placed d (k:=j) (N:=N) (by omega) (initial j) ++ placed d h (taut j) := by
  rw [placed,initial,List.ofFn_succ',List.concat_eq_append,List.map_append]
  simp only [placed,initial,List.map_ofFn]
  rfl

theorem seed_ok (m d : ℕ) (h : m+d ≤ N) (P : CNF N) :
    Runs ⟨.seed m d h,[],P⟩ ⟨.done,[],placed d h (initial m) ++ P⟩
      (m*(3*N+2)+1) := by
  induction m generalizing P with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add]
    exact Runs.one _ _ (by simp [step,placed,initial])
  | succ j ih =>
    let t : Cursor N := .seed j d (by omega)
    have visit : Runs ⟨.seed (j+1) d h,[],P⟩
        ⟨t,template d h (taut j) [],P⟩ 1 := Runs.one _ _ (by rw [step])
    have block := template_ok t (taut j) (by simp [taut,Width]) d h [] P
    have tail := ih (by omega) (placed d h (taut j) ++ P)
    rw [initial_succ,List.append_assoc,Nat.succ_mul]
    exact ((visit.trans block).trans tail).mono (by simp [taut]; omega)

theorem gates_ok (tr : Trace m n) (d : ℕ) (h : m+n+d ≤ N) (P : CNF N) :
    Runs ⟨.gates tr d h,[],P⟩ ⟨.done,[],placed d h tr.body ++ P⟩
      (n*(9*N+4)+m*(3*N+2)+2) := by
  induction tr generalizing d P with
  | input =>
    have visit : Runs ⟨.gates (.input (m:=m)) d h,[],P⟩
        ⟨.seed m d h,[],P⟩ 1 := Runs.one _ _ (by rw [step]; rfl)
    exact (visit.trans (seed_ok _ _ _ _)).mono (by omega)
  | @step n tr g ih =>
    let t : Cursor N := .gates tr (d+1) (by omega)
    have visit : Runs ⟨.gates (tr.step g) d h,[],P⟩
        ⟨t,template d h g.equations [],P⟩ 1 := Runs.one _ _ (by rw [step])
    have block := template_ok t g.equations g.shape.2.1 d h [] P
    have tail := ih (d+1) (by omega) (placed d h g.equations ++ P)
    have hs : placed d h (tr.step g).body = placed (d+1) (by omega) tr.body ++
        placed d h g.equations := by
      rw [Trace.body,placed,List.map_append]
      exact congrArg (· ++ placed d h g.equations) (place_raise tr.body d h)
    rw [hs,List.append_assoc,Nat.succ_mul]
    exact ((visit.trans block).trans tail).mono (by rw [g.shape.1]; omega)

/-- Uniform quadratic bound in the number of input bits plus gates. -/
def time (N : ℕ) := 3*N+3 + N*(9*N+4)

theorem polynomial {f : ℕ → ℕ} (hf : Poly f) : Poly fun x => time (f x) :=
  .add (.add (.mul (.c 3) hf) (.c 3)) (.mul hf (.add (.mul (.c 9) hf) (.c 4)))

theorem runtime (C : Circuit m n) :
    step^[time (m+n)] (boot C) = ⟨.done,[],C.encode⟩ := by
  have output := template_ok (.gates C.trace 0 le_rfl) (pin C.output)
    (by simp [pin,Width]) 0 le_rfl [] []
  rw [place_zero,List.append_nil] at output
  have rest := gates_ok (N:=m+n) C.trace 0 le_rfl (pin C.output)
  rw [place_zero] at rest
  apply Runs.finish
  apply (output.trans rest).mono
  have hi := Nat.mul_le_mul_left m (show 3*(m+n)+2 ≤ 9*(m+n)+4 by omega)
  rw [time,Nat.add_mul m n]
  simp only [pin,List.length_cons,List.length_nil]
  omega

def compile (C : Circuit m n) : CNF (m+n) := (step^[time (m+n)] (boot C)).output

theorem compile_eq (C : Circuit m n) : compile C = C.encode := by
  rw [compile,runtime]

theorem compile_spec (C : Circuit m n) :
    Width (compile C) ∧ Coverage (compile C) ∧
    (compile C).length = m+3*n+1 ∧
    (Decision.SAT.Holds (compile C) ↔ ∃ w, C.accepts w = true) ∧
    sharpSAT (compile C) = C.paths := by
  rw [compile_eq]
  exact ⟨C.shape.2.1,C.shape.2.2,C.shape.1,C.sat,C.count⟩

theorem step_queue (s : State N) (h : s.queue.length ≤ 12) : (step s).queue.length ≤ 12 := by
  obtain ⟨c,q,P⟩ := s
  cases q with
  | cons a q =>
    cases a with
    | mark => simp only [step,List.length_cons] at h ⊢; omega
    | put b i d a hi => cases i <;> cases d <;> simp only [step,List.length_cons] at h ⊢ <;> omega
  | nil =>
    cases c with
    | done => simp [step]
    | seed m d h => cases m <;> simp [step,taut,template,clause]
    | gates tr d h =>
      cases tr with
      | input => simp [step]
      | step t g => cases g <;> simp [step,Gate.equations,template,clause]

theorem queue_bound (C : Circuit m n) (i : ℕ) :
    (step^[i] (boot C)).queue.length ≤ 12 := by
  induction i with
  | zero => simp [boot,pin,template,clause]
  | succ i ih => rw [Function.iterate_succ_apply']; exact step_queue _ ih

/-- Unary digit, terminator and sign for each occurrence, plus a clause marker. -/
def storage (P : CNF N) := P.length + (P.flatten.map (fun u => u.1.val + 2)).sum

theorem storage_bound (C : Circuit m n) :
    storage (compile C) ≤ (m+3*n+1)*(1+3*(m+n+1)) := by
  have hw (w : List (Lit (m+n))) :
      (w.map (fun u => u.1.val + 2)).sum ≤ w.length*(m+n+1) := by
    induction w with
    | nil => simp
    | cons u w ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have := u.1.isLt
      omega
  rw [compile_eq,storage]
  apply (Nat.add_le_add_left (hw _) _).trans
  rw [C.shape.2.1.flat,C.shape.1,Nat.mul_add (m+3*n+1) 1,Nat.mul_one,
    Nat.mul_comm 3 (m+3*n+1),Nat.mul_assoc]

end GroupMaps.Machine.Encode
