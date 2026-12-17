import MathDiscovery.GroupMaps.SparseMaps
import Mathlib.Data.Nat.Size
import Mathlib.Data.Fintype.CardEmbedding

/-!
Fixed-target map verification by a deterministic, layered branching program.
The program is compiled from the literal list of signed relators. A witness
assigns one binary block to each generator, with unused codes rejected.
The same witness cells can be read repeatedly.
-/
noncomputable section
open scoped Classical
namespace GroupMaps.Verifier
open Sparse

abbrev Block (k : ℕ) := Fin k → Bool
abbrev Input (X : Type) (k : ℕ) := X → Block k
abbrev State (G : Type) := Option (G × Set G)

variable {X G : Type} [Group G] {k : ℕ}

/-- One fixed codebook for a target, independent of the presentation. -/
def codebook (G : Type) [Fintype G] : G ↪ Block (Nat.size (Fintype.card G)) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Block, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact (Nat.lt_size_self _).le))

inductive Mode
  | all
  | nontrivial
  | onto

def test (m : Mode) (H : Subgroup G) : Prop :=
  match m with
  | .all => True
  | .nontrivial => H ≠ ⊥
  | .onto => H = ⊤

/-- The accepting set is a fixed table of states for each finite target and mode. -/
def terminal (m : Mode) : State G → Bool
  | none => false
  | some (_,U) => decide (test m (Subgroup.closure U))

inductive Step (X : Type)
  | scan (x : X)
  | factor (t : X × Bool)
  | check

def address : Step X → Option X
  | .scan x => some x
  | .factor t => some t.1
  | .check => none

def readBlock (w : Input X k) : Option X → Block k
  | some x => w x
  | none => fun _ => false

variable (C : G ↪ Block k)

def decode (w : Input X k) : X → G := fun x => Function.invFun C (w x)
def encode (f : X → G) : Input X k := fun x => C (f x)

@[simp] theorem decode_encode (f : X → G) : decode C (encode C f) = f :=
  funext fun x => Function.leftInverse_invFun C.injective (f x)

/-- The sink is absorbing. The initial scan validates the code of each listed
    generator and collects the set of its values, including unused generators. -/
def transition (op : Step X) (b : Block k) : State G → State G
  | none => none
  | some (g,U) =>
    match op with
    | .scan _ => if C (Function.invFun C b) = b then
        some (g, insert (Function.invFun C b) U) else none
    | .factor t => some (g * sign t.2 (Function.invFun C b), U)
    | .check => if g = 1 then some (1,U) else none

def execute (w : Input X k) : List (Step X) → State G → State G
  | [], s => s
  | op :: ops, s => execute w ops (transition C op (readBlock w (address op)) s)

private theorem run_append (w : Input X k) (a b : List (Step X)) (s : State G) :
    execute C w (a ++ b) s = execute C w b (execute C w a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op a ih => exact ih _

@[simp] private theorem sink (w : Input X k) (ops : List (Step X)) :
    execute C w ops none = none := by
  induction ops with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem scan_effect (w : Input X k) (l : List X) (U : Set G) :
    execute C w (l.map Step.scan) (some (1,U)) =
      if ∀ x ∈ l, C (decode C w x) = w x then
        some (1, (decode C w '' {x | x ∈ l}) ∪ U) else none := by
  induction l generalizing U with
  | nil => simp [execute]
  | cons x l ih =>
    have hs : {y | y ∈ x :: l} = insert x {y | y ∈ l} := by ext; simp
    rw [List.map_cons, execute, hs, Set.image_insert_eq, Set.insert_union]
    by_cases hx : C (decode C w x) = w x
    · have ht : transition C (.scan x) (readBlock w (address (.scan x))) (some (1,U)) =
          some (1,insert (decode C w x) U) := ite_eq_left hx
      rw [ht, ih, Set.union_insert]
      simp only [List.forall_mem_cons, hx, true_and]
    · have ht : transition C (.scan x) (readBlock w (address (.scan x))) (some (1,U)) =
          none := ite_eq_right hx
      rw [ht, sink]
      simp only [List.forall_mem_cons, hx, false_and, ite_false]

private theorem word_effect (w : Input X k) (r : Sparse.Word X) (g : G) (U : Set G) :
    execute C w (r.map Step.factor) (some (g,U)) = some (g * eval (decode C w) r,U) := by
  induction r generalizing g with
  | nil => simp [execute]
  | cons t r ih =>
    rw [List.map_cons, execute, eval_cons, ← mul_assoc]
    exact ih (g * sign t.2 (decode C w t.1))

/-- One multiplication per signed letter and one equality test per relator. -/
def checkWords : Pres X → List (Step X)
  | [] => []
  | r :: p => r.map Step.factor ++ .check :: checkWords p

private theorem words_effect (w : Input X k) (P : Pres X) (U : Set G) :
    execute C w (checkWords P) (some (1,U)) =
      if Sat P (decode C w) then some (1,U) else none := by
  induction P with
  | nil => simp [checkWords, execute, Sat]
  | cons r P ih =>
    rw [checkWords, run_append, word_effect, one_mul, execute, sat_cons]
    by_cases h : eval (decode C w) r = 1
    · simp only [transition, h, ite_true, true_and, ih]
    · simp only [transition, h, ite_false, sink, false_and]

variable [Fintype X]

def program (P : Pres X) : List (Step X) :=
  Finset.univ.toList.map Step.scan ++ checkWords P

theorem program_length (P : Pres X) : (program P).length = Sparse.size P := by
  have h : (checkWords P).length = P.length + letters P := by
    induction P with
    | nil => rfl
    | cons r P ih =>
      simp only [checkWords, List.length_append, List.length_map, List.length_cons,
        ih, letters, List.flatten_cons]
      omega
  simp [program, h, Sparse.size, Nat.add_assoc]

theorem program_effect (w : Input X k) (P : Pres X) :
    execute C w (program P) (some (1,∅)) =
      if encode C (decode C w) = w ∧ Sat P (decode C w) then
        some (1, Set.range (decode C w)) else none := by
  rw [program, run_append, scan_effect]
  have he : (∀ x ∈ (Finset.univ : Finset X).toList, C (decode C w x) = w x) ↔
      encode C (decode C w) = w := by simp [encode, funext_iff]
  by_cases hx : encode C (decode C w) = w
  · rw [ite_eq_left (he.mpr hx), words_effect]
    simp [hx]
  · rw [ite_eq_right (mt he.mp hx), sink, ite_eq_right (fun h => hx h.1)]

/-! Compile each block operation into k single-bit reads and one fixed action. -/

inductive Layer (X : Type) (k : ℕ)
  | load (x : Option X) (j : Fin k)
  | act (op : Step X)

abbrev Node (G : Type) (k : ℕ) := State G × Block k

/-- Each layer reads at most one witness bit. -/
def readBit (w : Input X k) : Layer X k → Bool
  | .load (some x) i => w x i
  | .load none _ => false
  | .act _ => false

/-- Transition has no access to the witness apart from the single bit. -/
def next (layer : Layer X k) (b : Bool) (u : Node G k) : Node G k :=
  match layer with
  | .load _ i => (u.1, Function.update u.2 i b)
  | .act op => (transition C op u.2 u.1, u.2)

def run (w : Input X k) : List (Layer X k) → Node G k → Node G k
  | [], s => s
  | a :: l, s => run w l (next C a (readBit w a) s)

def expand (k : ℕ) : List (Step X) → List (Layer X k)
  | [] => []
  | op :: ops =>
    (List.finRange k).map (Layer.load (address op)) ++ .act op :: expand k ops

omit [Fintype X] in
private theorem run_split (w : Input X k) (l r : List (Layer X k)) (s : Node G k) :
    run C w (l ++ r) s = run C w r (run C w l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

omit [Fintype X] in
private theorem load_effect (w : Input X k) (x : Option X) (js : List (Fin k))
    (s : State G) (b : Block k) :
    run C w (js.map (Layer.load x)) (s,b) =
      (s, fun j => if j ∈ js then readBlock w x j else b j) := by
  induction js generalizing b with
  | nil => simp [run]
  | cons i js ih =>
    rw [List.map_cons, run]
    change run C w _ (s, Function.update b i (readBit w (.load x i))) = _
    rw [ih]
    refine Prod.ext rfl (funext fun j => ?_)
    have he : readBit w (.load x i) = readBlock w x i := by cases x <;> rfl
    by_cases hj : j = i
    · subst j
      simp [he]
    · simp [hj]

omit [Fintype X] in
theorem bit_simulation (w : Input X k) (ops : List (Step X)) (s : State G) (b : Block k) :
    (run C w (expand k ops) (s,b)).1 = execute C w ops s := by
  induction ops generalizing s b with
  | nil => rfl
  | cons op ops ih =>
    rw [expand, run_split, load_effect]
    simp only [List.mem_finRange, ite_true]
    rw [run, execute]
    exact ih _ _

def layers (k : ℕ) (P : Pres X) := expand k (program P)

theorem layer_count (P : Pres X) (k : ℕ) :
    (layers k P).length = (k + 1) * Sparse.size P := by
  have aux (l : List (Step X)) : (expand k l).length = (k+1) * l.length := by
    induction l with
    | nil => simp [expand]
    | cons op ops ih =>
      simp only [expand, List.length_append, List.length_map, List.length_finRange,
        List.length_cons, ih, Nat.mul_succ]
      omega
  rw [layers, aux, program_length]

theorem width (G : Type) [Fintype G] (k : ℕ) :
    Nat.card (Node G k) = (Fintype.card G * 2 ^ Fintype.card G + 1) * 2 ^ k := by
  simp [Node, State, Block, Nat.card_eq_fintype_card, Fintype.card_set]

def accepts (P : Pres X) (m : Mode) (w : Input X k) : Bool :=
  terminal m (run C w (layers k P) (some (1,∅), fun _ => false)).1

theorem accepts_iff (P : Pres X) (m : Mode) (w : Input X k) :
    accepts C P m w = true ↔ encode C (decode C w) = w ∧ Sat P (decode C w) ∧
      test m (image (decode C w)) := by
  rw [accepts, layers, bit_simulation, program_effect]
  split
  · rename_i h
    simp [terminal, h.1, h.2, image]
  · rename_i h
    exact iff_of_false Bool.false_ne_true (fun e => h ⟨e.1,e.2.1⟩)

/-- Valid binary strings and actual solutions with the requested image property. -/
def solutionCodes (P : Pres X) (m : Mode) :
    {s : Solutions G P // test m (image s.val)} ≃
      {w : Input X k // accepts C P m w = true} where
  toFun s := ⟨encode C s.val.val, by
    rw [accepts_iff, decode_encode]
    exact ⟨rfl, s.val.property, s.property⟩⟩
  invFun w := by
    have hw := (accepts_iff C P m w.val).mp w.property
    exact ⟨⟨decode C w.val,hw.2.1⟩,hw.2.2⟩
  left_inv s := Subtype.ext (Subtype.ext (decode_encode C s.val.val))
  right_inv w := Subtype.ext ((accepts_iff C P m w.val).mp w.property).1

/-- The verifier has exactly one accepting witness per accepted homomorphism. -/
def mapCodes (P : Pres X) (m : Mode) :
    {f : PresentedGroup (rels P) →* G // test m f.range} ≃
      {w : Input X k // accepts C P m w = true} :=
  ((asSolution P G).subtypeEquiv (fun f => by rw [image_range])).trans
    (solutionCodes C P m)

def mode (onto : Bool) : Mode := if onto then .onto else .all

def accepted (P : Pres X) (m : Mode) : ℕ :=
  Nat.card {w : Input X k // accepts C P m w = true}

theorem exact_counts (P : Pres X) (onto : Bool) :
    accepted C P (mode onto) = Nat.card (Maps (PresentedGroup (rels P)) G onto) := by
  rw [accepted, Nat.card_congr (mapCodes C P (mode onto)).symm]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro f
  cases onto <;> simp [mode, test, Accept, MonoidHom.range_eq_top]

theorem nontrivial_count (P : Pres X) :
    accepted C P .nontrivial = Nat.card {f : PresentedGroup (rels P) →* G // f ≠ 1} := by
  rw [accepted, Nat.card_congr (mapCodes C P .nontrivial).symm]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun f => by
    simp [test, MonoidHom.range_eq_bot_iff]))

theorem decision (P : Pres X) (m : Mode) :
    (∃ w : Input X k, accepts C P m w = true) ↔
      ∃ f : PresentedGroup (rels P) →* G, test m f.range := by
  constructor
  · rintro ⟨w,hw⟩
    let f := (mapCodes C P m).symm ⟨w,hw⟩
    exact ⟨f.val,f.property⟩
  · rintro ⟨f,hf⟩
    let w := mapCodes C P m ⟨f,hf⟩
    exact ⟨w.val,w.property⟩

theorem nontrivial_iff (P : Pres X) :
    (∃ w : Input X k, accepts C P .nontrivial w = true) ↔
      ∃ f : PresentedGroup (rels P) →* G, f ≠ 1 := by
  rw [decision]
  simp [test, MonoidHom.range_eq_bot_iff]

theorem onto_iff (P : Pres X) :
    (∃ w : Input X k, accepts C P .onto w = true) ↔
      ∃ f : PresentedGroup (rels P) →* G, Function.Surjective f := by
  rw [decision]
  simp [test, MonoidHom.range_eq_top]

theorem witness_length (P : Pres X) (k : ℕ) :
    Nat.card (X × Fin k) = Fintype.card X * k ∧
      Fintype.card X * k ≤ Sparse.size P * k := by
  refine ⟨by simp [Nat.card_eq_fintype_card], Nat.mul_le_mul_right _ ?_⟩
  unfold Sparse.size
  omega

theorem witness_count (X : Type) [Fintype X] (k : ℕ) :
    Nat.card (Input X k) = 2 ^ (Fintype.card X * k) := by
  simp [Input, Block, Nat.card_eq_fintype_card, Nat.mul_comm, pow_mul]

theorem answer_bits (P : Pres X) (m : Mode) :
    (accepted C P m).size ≤ Fintype.card X * k + 1 := by
  have h : accepted C P m ≤ Nat.card (Input X k) :=
    Nat.card_le_card_of_injective (fun w : {w // accepts C P m w = true} => w.val)
      Subtype.val_injective
  rw [witness_count] at h
  apply Nat.size_le.mpr
  rw [pow_succ]
  have : 0 < 2 ^ (Fintype.card X * k) := Nat.pow_pos (by decide)
  omega

theorem map_bits (G : Type) [Group G] [Fintype G] (P : Pres X) (onto : Bool) :
    (Nat.card (Maps (PresentedGroup (rels P)) G onto)).size ≤
      Fintype.card X * (Fintype.card G).size + 1 := by
  rw [← exact_counts (codebook G)]
  exact answer_bits _ _ _

theorem residues (P : Pres X) (onto : Bool) (p : ℕ) :
    (accepted C P (mode onto) : ZMod p) =
      Nat.card (Maps (PresentedGroup (rels P)) G onto) := by
  rw [exact_counts]

/-! A generic binary branching program. The input address at each layer is
    fixed in advance. A layer without an address is an unconditional update. -/

structure Row (I Q : Type) where
  index : Option I
  table : Bool → Q → Q

structure BranchingProgram (I Q : Type) where
  rows : List (Row I Q)
  start : Q
  final : Q → Bool

namespace BranchingProgram
variable {I Q : Type}

def walk (w : I → Bool) : List (Row I Q) → Q → Q
  | [], q => q
  | r :: rs, q => walk w rs (r.table (r.index.elim false w) q)

def evaluate (B : BranchingProgram I Q) (w : I → Bool) : Bool :=
  B.final (walk w B.rows B.start)

def count (B : BranchingProgram I Q) : ℕ :=
  Nat.card {w : I → Bool // B.evaluate w = true}

end BranchingProgram

def toRow (l : Layer X k) : Row (X × Fin k) (Node G k) where
  index := match l with
    | .load (some x) i => some (x,i)
    | _ => none
  table := next C l

def compile (P : Pres X) (m : Mode) : BranchingProgram (X × Fin k) (Node G k) where
  rows := (layers k P).map (toRow C)
  start := (some (1,∅), fun _ => false)
  final q := terminal m q.1

omit [Fintype X] in
private theorem walk_eq (w : X × Fin k → Bool) (l : List (Layer X k)) (s : Node G k) :
    BranchingProgram.walk w (l.map (toRow C)) s = run C (Function.curry w) l s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, BranchingProgram.walk, run, ih]
    rcases a with ⟨_|_,i⟩ | op <;> rfl

theorem compile_correct (P : Pres X) (m : Mode) (w : X × Fin k → Bool) :
    (compile C P m).evaluate w = accepts C P m (Function.curry w) := by
  simp only [BranchingProgram.evaluate, compile, walk_eq, accepts]

theorem compile_count (P : Pres X) (m : Mode) :
    (compile C P m).count = accepted C P m :=
  Nat.card_congr ((Equiv.curry X (Fin k) Bool).subtypeEquiv
    (fun w => by rw [compile_correct]; rfl))

theorem compile_decision (P : Pres X) (m : Mode) :
    (∃ w, (compile C P m).evaluate w = true) ↔
      ∃ f : PresentedGroup (rels P) →* G, test m f.range := by
  rw [← decision C P m]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨_, (compile_correct C P m w).symm.trans hw⟩
  · rintro ⟨w,hw⟩
    exact ⟨Function.uncurry w, (compile_correct C P m _).trans hw⟩

/-- One common schedule for all modes, with at most one bit inspected per row. -/
theorem compile_length (P : Pres X) (m : Mode) :
    (compile C P m).rows.length = (k+1) * Sparse.size P := by
  rw [compile, List.length_map, layer_count]

/-- Fixed target, arbitrary literal presentation. The target order determines
    the number of bits per generator and the state space. -/
theorem verifier_spec (G : Type) [Group G] [Fintype G] (P : Pres X) :
    let k := Nat.size (Fintype.card G)
    let B := compile (codebook G) P
    Nat.card (X × Fin k) ≤ Sparse.size P * k ∧
    Nat.card (Node G k) = (Fintype.card G * 2 ^ Fintype.card G + 1) * 2 ^ k ∧
    (∀ m, (B m).rows.length = (k+1) * Sparse.size P) ∧
    (∀ m, (B m).count.size ≤ Fintype.card X * k + 1) ∧
    (∀ onto, (B (mode onto)).count = Nat.card (Maps (PresentedGroup (rels P)) G onto)) ∧
    (B .nontrivial).count = Nat.card {f : PresentedGroup (rels P) →* G // f ≠ 1} ∧
    ((∃ w, (B .nontrivial).evaluate w = true) ↔ ∃ f : PresentedGroup (rels P) →* G, f ≠ 1) ∧
    ((∃ w, (B .onto).evaluate w = true) ↔
      ∃ f : PresentedGroup (rels P) →* G, Function.Surjective f) := by
  intro k B
  have h := witness_length P k
  refine ⟨h.1.trans_le h.2, width G k, compile_length _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    rw [show B m = compile (codebook G) P m from rfl, compile_count]
    exact answer_bits _ _ _
  · intro b
    exact (compile_count _ _ _).trans (exact_counts _ _ _)
  · exact (compile_count _ _ _).trans (nontrivial_count _ _)
  · simpa only [test, ne_eq, MonoidHom.range_eq_bot_iff] using
      compile_decision (codebook G) P .nontrivial
  · simpa only [test, MonoidHom.range_eq_top] using
      compile_decision (codebook G) P .onto

/-! Binary description size with full transition tables. One row contains
    one optional address and one successor per input-bit/state pair. -/

namespace BranchingProgram
variable {I Q : Type} [Fintype I] [Fintype Q]

def rowBits (i q : ℕ) : ℕ := (i+1).size + q.size * q * 2

def rowCode (I Q : Type) [Fintype I] [Fintype Q] :
    Row I Q ↪ Block (rowBits (Fintype.card I) (Fintype.card Q)) := by
  let E : Row I Q ↪
      Block (Fintype.card (Option I)).size × (Bool → Q → Block (Fintype.card Q).size) :=
    ⟨fun r => (codebook (Option I) r.index, fun b s => codebook Q (r.table b s)), by
      rintro ⟨x,f⟩ ⟨y,g⟩ he
      have h1 : x = y := (codebook (Option I)).injective (congrArg Prod.fst he)
      have h2 : f = g := funext fun b => funext fun s =>
        (codebook Q).injective (congrFun (congrFun (congrArg Prod.snd he) b) s)
      rw [h1,h2]⟩
  refine E.trans (Classical.choice (Function.Embedding.nonempty_of_card_le ?_))
  simp only [Block, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_option]
  simp only [rowBits, pow_add, pow_mul, le_refl]

/-- A start-state code, accepting-state bitmap, and list of fixed-length rows. -/
def description (I Q : Type) [Fintype I] [Fintype Q] :
    BranchingProgram I Q ↪
    Block (Fintype.card Q).size × (Q → Bool) ×
      List (Block (rowBits (Fintype.card I) (Fintype.card Q))) where
  toFun B := (codebook Q B.start, B.final, B.rows.map (rowCode I Q))
  inj' := by
    rintro ⟨r,s,f⟩ ⟨t,u,g⟩ he
    have hs : s = u := (codebook Q).injective (congrArg Prod.fst he)
    have hf : f = g := congrArg (fun x => x.2.1) he
    have hr : r = t := (List.map_injective_iff.mpr (rowCode I Q).injective)
      (congrArg (fun x => x.2.2) he)
    rw [hs,hf,hr]

def descriptionBits (B : BranchingProgram I Q) :=
  (Fintype.card Q).size + Fintype.card Q +
    ((description I Q B).2.2).length * rowBits (Fintype.card I) (Fintype.card Q)

end BranchingProgram

open BranchingProgram

theorem description_cost [Fintype G] (P : Pres X) (m : Mode) :
    let q := Fintype.card (Node G k)
    (compile C P m).descriptionBits = q.size + q +
      ((k+1) * Sparse.size P) * rowBits (Fintype.card X * k) q := by
  intro q
  change q.size + q + ((compile C P m).rows.map (rowCode _ _)).length *
    rowBits (Fintype.card (X × Fin k)) q = _
  rw [List.length_map, compile_length, Fintype.card_prod, Fintype.card_fin]

/-- A coarse polynomial bound on the encoded table, with fixed k and width. -/
theorem description_bound [Fintype G] (P : Pres X) (m : Mode) :
    let q := Fintype.card (Node G k)
    let n := Sparse.size P
    (compile C P m).descriptionBits ≤ q.size + q +
      ((k+1) * n) * (n*k + 1 + q.size*q*2) := by
  intro q n
  rw [description_cost]
  refine Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _)) _
  exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans
    (Nat.add_le_add_right (witness_length P k).2 1)

end GroupMaps.Verifier
