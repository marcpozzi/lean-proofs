import MathDiscovery.GroupMaps.Classification
import MathDiscovery.GroupMaps.Decision.SparseDecision
import Mathlib.Data.Nat.Size

/-!
A direct parsimonious translation of topologically ordered Boolean circuits.
The inputs are the witness bits. A wire can be read any number of times.
Each step prepends a new wire and shifts the old indices by one. A constant,
a repeated input, an unused gate and an unused witness bit are all permitted.
-/

namespace GroupMaps.Paths

abbrev Bit (k : ℕ) := Fin k → Bool
abbrev Lit (k : ℕ) := Fin k × Bool
abbrev CNF (k : ℕ) := Clauses (Fin k)

variable {k m n : ℕ}

def Valid (P : CNF k) (x : Bit k) := ∀ c ∈ P, ∃ l ∈ c, x l.1 = l.2

def Width (P : CNF k) := ∀ c ∈ P, c.length = 3

def shift (l : Lit k) : Lit (k+1) := (l.1.succ,l.2)
def raise (P : CNF k) : CNF (k+1) := P.map (List.map shift)
def tail (x : Bit (k+1)) : Bit k := fun i => x i.succ

@[simp] theorem valid_append (P Q : CNF k) (x : Bit k) :
    Valid (P ++ Q) x ↔ Valid P x ∧ Valid Q x := by simp [Valid, or_imp, forall_and]

@[simp] theorem valid_raise (P : CNF k) (x : Bit (k+1)) :
    Valid (raise P) x ↔ Valid P (tail x) := by simp [Valid,raise,shift,tail]

inductive Gate (k : ℕ)
| constant (b : Bool)
| nand (a b : Fin k)

namespace Gate

def value (x : Bit k) : Gate k → Bool
  | .constant b => b
  | .nand i j => !(x i && x j)

def equations : Gate k → CNF (k+1)
  | .constant b => [[(0,b),(0,b),(0,b)],[(0,b),(0,b),(0,b)],[(0,b),(0,b),(0,b)]]
  | .nand i j => [[(i.succ,false),(j.succ,false),(0,false)],
                    [(i.succ,true),(0,true),(0,true)],[(j.succ,true),(0,true),(0,true)]]

theorem forced (g : Gate k) (x : Bit (k+1)) :
    Valid g.equations x ↔ x 0 = g.value (tail x) := by
  cases g with
  | constant b => simp [Valid,equations,value]
  | nand i j =>
    simp only [Valid,equations,List.forall_mem_cons]
    cases a : x i.succ <;> cases b : x j.succ <;> cases z : x 0 <;>
      simp [value,tail,a,b,z]

theorem shape (g : Gate k) :
    g.equations.length = 3 ∧ Width g.equations ∧ ∃ b, (0,b) ∈ g.equations.flatten := by
  cases g <;> simp [equations,Width]

end Gate

/-- A witness bit that no gate reads still has both truth values available. -/
def initial (m : ℕ) : CNF m := List.ofFn fun i => [(i,true),(i,false),(i,false)]

theorem valid_initial (x : Bit m) : Valid (initial m) x := by
  intro c hc
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
  cases e : x i <;> simp [e]

inductive Trace (m : ℕ) : ℕ → Type
| input : Trace m 0
| step {n : ℕ} (prev : Trace m n) (gate : Gate (m+n)) : Trace m (n+1)

namespace Trace

def run (w : Bit m) : {n : ℕ} → Trace m n → Bit (m+n)
  | _, .input => w
  | _, .step h g => let old := h.run w; Fin.cons (g.value old) old

def read : {n : ℕ} → Trace m n → Bit (m+n) → Bit m
  | _, .input, x => x
  | _, .step h _, x => h.read (tail x)

def body : {n : ℕ} → Trace m n → CNF (m+n)
  | _, .input => initial m
  | _, .step h g => raise h.body ++ g.equations

@[simp] theorem tail_run (h : Trace m n) (g : Gate (m+n)) (w : Bit m) :
    tail ((h.step g).run w) = h.run w := by funext i; simp [tail,run]

@[simp] theorem read_run (h : Trace m n) (w : Bit m) : h.read (h.run w) = w := by
  induction h with
  | input => rfl
  | step h g ih => rw [read,tail_run,ih]

@[simp] theorem valid_run (h : Trace m n) (w : Bit m) : Valid h.body (h.run w) := by
  induction h with
  | input => exact valid_initial w
  | step h g ih =>
    rw [body,valid_append,valid_raise,Gate.forced,tail_run]
    exact ⟨ih,by simp [run]⟩

theorem run_read (h : Trace m n) (x : Bit (m+n)) (hx : Valid h.body x) :
    h.run (h.read x) = x := by
  induction h with
  | input => rfl
  | step h g ih =>
    rw [body,valid_append,valid_raise,Gate.forced] at hx
    rw [read,run,ih _ hx.1]
    funext i
    cases i using Fin.cases with
    | zero => simpa using hx.2.symm
    | succ i => simp [tail]

theorem unique (h : Trace m n) (w : Bit m) :
    ∃! x, Valid h.body x ∧ h.read x = w := by
  refine ⟨h.run w, ⟨h.valid_run w,h.read_run w⟩, ?_⟩
  rintro x ⟨hx,rfl⟩
  exact (h.run_read _ hx).symm

end Trace

structure Circuit (m n : ℕ) where
  trace : Trace m n
  output : Fin (m+n)

namespace Circuit

def accepts (C : Circuit m n) (w : Bit m) := C.trace.run w C.output

def encode (C : Circuit m n) : CNF (m+n) :=
  C.trace.body ++ [[(C.output,true),(C.output,true),(C.output,true)]]

theorem valid_encode (C : Circuit m n) (x : Bit (m+n)) :
    Valid C.encode x ↔ Valid C.trace.body x ∧ x C.output = true := by
  rw [encode,valid_append]
  simp [Valid]

def models (C : Circuit m n) :
    {w : Bit m // C.accepts w = true} ≃ {x : Bit (m+n) // Valid C.encode x} where
  toFun w := ⟨C.trace.run w.val, (C.valid_encode _).mpr ⟨C.trace.valid_run _,w.property⟩⟩
  invFun x := ⟨C.trace.read x.val, by
    obtain ⟨h,b⟩ := (C.valid_encode _).mp x.property
    rw [accepts,C.trace.run_read _ h,b]⟩
  left_inv w := Subtype.ext (C.trace.read_run w.val)
  right_inv x := Subtype.ext (C.trace.run_read _ ((C.valid_encode _).mp x.property).1)

noncomputable def paths (C : Circuit m n) := Nat.card {w : Bit m // C.accepts w = true}

theorem count (C : Circuit m n) : sharpSAT C.encode = C.paths :=
  Nat.card_congr C.models.symm

theorem sat (C : Circuit m n) :
    Decision.SAT.Holds C.encode ↔ ∃ w : Bit m, C.accepts w = true := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨w,hw⟩ := C.models.symm ⟨x,h⟩
    exact ⟨w,hw⟩
  · rintro ⟨w,h⟩
    obtain ⟨x,hx⟩ := C.models ⟨w,h⟩
    exact ⟨x,hx⟩

end Circuit

def Coverage (P : CNF k) := ∀ i : Fin k, ∃ b, (i,b) ∈ P.flatten

theorem Trace.shape (h : Trace m n) :
    h.body.length = m + 3*n ∧ Width h.body ∧ Coverage h.body := by
  induction h with
  | input =>
    refine ⟨by simp [body,initial],?_,?_⟩
    · intro c hc
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (show c ∈ initial m from hc)
      rfl
    · intro i
      exact ⟨true, List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,by simp⟩⟩
  | step h g ih =>
    obtain ⟨hl,hw,hc⟩ := ih
    obtain ⟨gl,gw,gc⟩ := g.shape
    rw [Trace.body]
    refine ⟨by rw [List.length_append,raise,List.length_map,hl,gl]; omega,?_,?_⟩
    · intro c hmem
      rcases List.mem_append.mp hmem with hm|hm
      · obtain ⟨c',ha,rfl⟩ := List.mem_map.mp hm
        exact (List.length_map shift).trans (hw c' ha)
      · exact gw c hm
    · intro i
      rw [List.flatten_append]
      cases i using Fin.cases with
      | zero =>
        obtain ⟨b,hb⟩ := gc
        exact ⟨b,List.mem_append_right _ hb⟩
      | succ i =>
        obtain ⟨b,hb⟩ := hc i
        refine ⟨b,List.mem_append_left _ ?_⟩
        rw [raise, ← List.map_flatten]
        exact List.mem_map.mpr ⟨(i,b),hb,rfl⟩

theorem Width.flat {P : CNF k} (hw : Width P) :
    P.flatten.length = 3 * P.length := by
  induction P with
  | nil => rfl
  | cons c P ih =>
    have hh := hw c (List.mem_cons_self ..)
    rw [List.flatten_cons, List.length_append, hh,
      ih (fun x h => hw x (List.mem_cons_of_mem _ h)),List.length_cons]
    omega

namespace Circuit

theorem shape (C : Circuit m n) :
    C.encode.length = m + 3*n + 1 ∧ Width C.encode ∧ Coverage C.encode := by
  obtain ⟨hl,hw,hc⟩ := C.trace.shape
  rw [encode]
  refine ⟨by simp [hl],?_,?_⟩
  · intro c hm
    rcases List.mem_append.mp hm with hm|hm
    · exact hw _ hm
    · rw [List.mem_singleton.mp hm]; rfl
  · intro i
    obtain ⟨b,hb⟩ := hc i
    exact ⟨b,by rw [List.flatten_append]; exact List.mem_append_left _ hb⟩

theorem short (C : Circuit m n) : ∀ c ∈ C.encode, c.length ≤ 3 :=
  fun c hc => (C.shape.2.1 c hc).le

theorem network_budget (C : Circuit m n) :
    budget C.encode = (m+n) + 36 * (m + 3*n + 1) + 3 := by
  rw [budget,Nat.card_fin,C.shape.2.1.flat,C.shape.1]
  omega

theorem path_bits (C : Circuit m n) : C.paths ≤ 2^m ∧ C.paths.size ≤ m + 1 := by
  have h : C.paths ≤ 2^m := by
    unfold paths
    apply le_trans (Nat.card_le_card_of_injective _ Subtype.val_injective)
    simp [Bit]
  exact ⟨h,(Nat.size_le_size h).trans Nat.size_pow.le⟩

end Circuit

/-- The first bit is the satisfying value. The next k.size bits are the
    index in little endian order, including zero padding. -/
def signed (l : Lit k) : List Bool :=
  l.2 :: List.ofFn (fun i : Fin k.size => l.1.val.testBit i.val)

theorem signed_injective (k : ℕ) : Function.Injective (@signed k) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  simp only [signed,List.cons.injEq,List.ofFn_inj] at h
  refine Prod.ext (Fin.ext (Nat.eq_of_testBit_eq ?_)) h.1
  intro i
  by_cases hi : i < k.size
  · exact congrFun h.2 ⟨i,hi⟩
  · have hh : k < 2^i := Nat.size_le.mp (le_of_not_gt hi)
    exact (Nat.testBit_lt_two_pow (x.isLt.trans hh)).trans
      (Nat.testBit_lt_two_pow (y.isLt.trans hh)).symm

theorem signed_length (w : List (Lit k)) :
    (w.flatMap signed).length = w.length * (k.size+1) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
    simp [signed,Nat.add_comm]

theorem payload_unique (s t : List (Lit k))
    (h : s.flatMap signed = t.flatMap signed) : s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons a l => simp [signed] at h
  | cons a s ih =>
    cases t with
    | nil => simp [signed] at h
    | cons b t =>
      rw [List.flatMap_cons,List.flatMap_cons] at h
      obtain ⟨he,ht⟩ := List.append_inj h (by simp [signed])
      rw [signed_injective k he,ih _ ht]

theorem Width.unique {P Q : CNF k} (hp : Width P) (hq : Width Q)
    (h : P.flatten = Q.flatten) : P = Q := by
  induction P generalizing Q with
  | nil =>
    have hl := hq.flat
    rw [← h] at hl
    have hz : Q.length = 0 := by simp only [List.flatten_nil,List.length_nil] at hl; omega
    exact (List.length_eq_zero_iff.mp hz).symm
  | cons c P ih =>
    cases Q with
    | nil =>
      have hl := hp.flat
      rw [h] at hl
      simp at hl
    | cons d Q =>
      rw [List.flatten_cons,List.flatten_cons] at h
      obtain ⟨he,ht⟩ := List.append_inj h
        ((hp _ (List.mem_cons_self ..)).trans (hq _ (List.mem_cons_self ..)).symm)
      rw [he,ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
        (fun x hx => hq x (List.mem_cons_of_mem _ hx)) ht]

/-- Unary alphabet header, delimiter, then the fixed-width signed triples.
    The end of the list delimits the last clause. -/
structure Message where
  alphabet : ℕ
  clauses : CNF alphabet
  width : Width clauses

def Message.bits (M : Message) : List Bool :=
  List.replicate M.alphabet true ++ false :: M.clauses.flatten.flatMap signed

private theorem header_eq {s t : List Bool}
    (h : List.replicate m true ++ false :: s = List.replicate n true ++ false :: t) :
    m = n ∧ s = t := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simpa using h
    | succ n => simp [List.replicate_succ] at h
  | succ m ih =>
    cases n with
    | zero => simp [List.replicate_succ] at h
    | succ n =>
      simp only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and] at h
      exact ⟨congrArg Nat.succ (ih h).1,(ih h).2⟩

theorem Message.injective : Function.Injective Message.bits := by
  rintro ⟨a,P,hp⟩ ⟨b,Q,hq⟩ he
  have hb : a = b := (header_eq he).1
  subst b
  have eq := payload_unique _ _ (header_eq he).2
  obtain rfl := hp.unique hq eq
  rfl

def Circuit.message (C : Circuit m n) : Message :=
  ⟨m+n,C.encode,C.shape.2.1⟩

theorem Circuit.bit_length (C : Circuit m n) :
    C.message.bits.length = m+n+1 + 3 * (m+3*n+1) * ((m+n).size+1) := by
  simp only [message,Message.bits,List.length_append,List.length_replicate,List.length_cons,
    signed_length,C.shape.2.1.flat,C.shape.1]
  omega

/-- Accepted assignments of this exact signed 3-CNF count witnesses,
    including all assignments of unreferenced input bits. -/
theorem Circuit.parsimonious (C : Circuit m n) :
    (∀ w : Bit m, ∃! x : Bit (m+n), Valid C.trace.body x ∧ C.trace.read x = w) ∧
    (∀ w : Bit m, Valid C.encode (C.trace.run w) ↔ C.accepts w = true) ∧
    (Decision.SAT.Holds C.encode ↔ ∃ w : Bit m, C.accepts w = true) ∧
    sharpSAT C.encode = C.paths ∧
    C.encode.length = m + 3*n + 1 ∧ C.encode.flatten.length = 3*(m + 3*n + 1) ∧
    Width C.encode ∧ Coverage C.encode ∧ C.paths.size ≤ m + 1 := by
  refine ⟨C.trace.unique,?_,C.sat,C.count,C.shape.1,?_,C.shape.2.1,C.shape.2.2,C.path_bits.2⟩
  · intro w
    rw [C.valid_encode, and_iff_right (C.trace.valid_run _)]
    rfl
  · rw [C.shape.2.1.flat,C.shape.1]

/-- A polynomial resource bound on the number of gates plus declared
    witness bits gives polynomial bounds on each of these three quantities. -/
theorem Circuit.cost (C : Circuit m n) (b : ℕ) (h : m+n ≤ b) :
    C.encode.length ≤ 3*b+1 ∧
    C.message.bits.length ≤ b+1 + 3*(3*b+1)*(b+1) ∧
    budget C.encode ≤ b + 36*(3*b+1) + 3 := by
  rw [C.shape.1,C.bit_length,C.network_budget]
  have hl : m+3*n+1 ≤ 3*b+1 := by omega
  have hs : (m+n).size ≤ b := (Nat.size_le.mpr Nat.lt_two_pow_self).trans h
  exact ⟨hl,Nat.add_le_add (by omega)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hl) (by omega)),by omega⟩

section Counting

variable {G : Type} [Group G] [Finite G]

def Queries (D : Plan G) (C : Circuit m n) : Prop :=
  ∀ S, (D.query C.encode S).three ∧
    (D.query C.encode S).size ≤
      25 * Network.bound (Nat.card G) D.m (m+n + 36*(m+3*n+1) + 3)

theorem queries (D : Plan G) (C : Circuit m n) : Queries D C := by
  intro S
  rw [← C.network_budget]
  exact D.query_bound _ _

/-- One fixed plan handles all input circuits, for either exact oracle. -/
theorem exact_paths (hn : ∃ a b : G, ¬Commute a b) :
    ∃ D : Plan G, D.R.powerset.card ≤ 2 ^ Nat.card (MinNormal G) ∧
      ∀ (m n : ℕ) (C : Circuit m n), Queries D C ∧
        ∀ onto : Bool, D.exactDecoder (wireCount C.encode)
          (fun S => (D.query C.encode S).value G onto) = C.paths := by
  obtain ⟨D,hd,h⟩ := exact_reduction hn
  exact ⟨D,hd,fun _ _ C => ⟨queries D C,fun flag => ((h _ C.encode).2 flag).trans C.count⟩⟩

variable {p : ℕ} [Fact p.Prime]

theorem modular_onto_paths (hr : ¬p ∣ Nat.card (MulAut G)) (hn : ∃ a b : G, ¬Commute a b) :
    ∃ D : Plan G, D.R.powerset.card ≤ 2 ^ Nat.card (MinNormal G) ∧
      ∀ (m n : ℕ) (C : Circuit m n), Queries D C ∧
        (D.scale (wireCount C.encode) : ZMod p) ≠ 0 ∧
        D.decoder p (wireCount C.encode)
          (fun S => ((D.query C.encode S).value G true : ZMod p)) = C.paths := by
  obtain ⟨D,hd,h⟩ := modular_epi hr hn
  refine ⟨D,hd,?_⟩
  intro m n C
  obtain ⟨_,hu,he⟩ := h _ C.encode
  exact ⟨queries D C,hu,he.trans (congrArg (fun a : ℕ => (a : ZMod p)) C.count)⟩

attribute [local instance] Target.grp Target.fin

/-- The oracle target is A itself. Its terminal group B determines the plan. -/
theorem modular_all_paths {A B : Target} {d : ℕ} (q : Target.Path p A B d)
    (hr : Target.rigid p B) (hn : ∃ a b : B.X, ¬Commute a b) :
    ∃ D : Plan B.X, D.R.powerset.card ≤ 2 ^ Nat.card (MinNormal B.X) ∧
      ∀ (m n : ℕ) (C : Circuit m n), Queries D C ∧
        (D.scale (wireCount C.encode) : ZMod p) ≠ 0 ∧
        D.decoder p (wireCount C.encode)
          (fun S => ((D.query C.encode S).value A.X false : ZMod p)) = C.paths := by
  obtain ⟨D,hd,h⟩ := q.hard hr hn
  refine ⟨D,hd,?_⟩
  intro m n C
  obtain ⟨_,hu,he⟩ := h _ C.encode
  exact ⟨queries D C,hu,he.trans (congrArg (fun a : ℕ => (a : ZMod p)) C.count)⟩

end Counting

section Decisions

open Decision Decision.SAT Decision.SparseDecision Sparse

variable (G : Type) [Group G] [Fintype G] [DecidableEq G]

theorem onto_paths (hn : ∃ a b : G, a*b ≠ b*a) (C : Circuit m n) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : BEq Y) (_ : LawfulBEq Y) (Q : Pres Y),
      Tight Q (cost (m+n) (Nat.card G) (compact G)) ∧
      Transfer (relators G (compact G) (clauses C.encode)) Q ∧
      ((∃ w, C.accepts w = true) ↔
        ∃ f : PresentedGroup (rels Q) →* G, Function.Surjective f) := by
  obtain ⟨Y,fy,by',ly,Q,ht,ht',he⟩ :=
    epi G hn (le_refl (compact G)) C.encode C.short
  rw [Nat.card_fin] at ht
  exact ⟨Y,fy,by',ly,Q,ht,ht',C.sat.symm.trans he⟩

theorem nontrivial_paths (hn : ¬Group.IsSolvable G) :
    ∃ K : Subgroup G, K ≠ ⊥ ∧ Group.IsPerfect ↥K ∧
    ∀ (m n : ℕ) (C : Circuit m n),
    ∃ (Y : Type) (_ : Fintype Y) (_ : BEq Y) (_ : LawfulBEq Y) (Q : Pres Y),
      Tight Q (cost (m+n) (Nat.card K) (compact G)) ∧
      Transfer (relators ↥K (compact G) (clauses C.encode)) Q ∧
      Group.IsPerfect (PresentedGroup (rels Q)) ∧
      ((∃ w, C.accepts w = true) ↔ ∃ f : PresentedGroup (rels Q) →* G, f ≠ 1) := by
  obtain ⟨K,hk,hp,h⟩ := SparseDecision.nontrivial G hn
  refine ⟨K,hk,hp,?_⟩
  intro m n C
  obtain ⟨Y,fy,by',ly,Q,ht,ht',hh,he⟩ :=
    h (compact G) le_rfl _ C.encode C.short
  rw [Nat.card_fin] at ht
  exact ⟨Y,fy,by',ly,Q,ht,ht',hh,C.sat.symm.trans he⟩

theorem restricted_paths
    (h : Promise.Identities (id : G → G) ∧ (∃ a b : G, a*b ≠ b*a)) (C : Circuit m n) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : BEq Y) (_ : LawfulBEq Y) (Q : Pres Y),
      Tight Q (restrictedCost (m+n) (Nat.card G) (compact G)) ∧
      Transfer (relators G (compact G) (clauses C.encode) ∪
        Promise.extra (Letter (Fin (m+n)) G (compact G))) Q ∧
      Promise.Restricted (PresentedGroup (rels Q)) ∧
      ((∃ w, C.accepts w = true) ↔
        ∃ f : PresentedGroup (rels Q) →* G, Function.Surjective f) := by
  obtain ⟨Y,fy,by',ly,Q,ht,ht',hh,he⟩ :=
    restricted_epi G h (le_refl (compact G)) C.encode C.short
  rw [Nat.card_fin] at ht
  exact ⟨Y,fy,by',ly,Q,ht,ht',hh,C.sat.symm.trans he⟩

end Decisions

end GroupMaps.Paths
