import MathDiscovery.GroupMaps.Machine.Pipeline
import MathDiscovery.GroupMaps.Machine.CheckPaths

/-! One finite local machine model for the source and for membership.
A single branch bit is broadcast in each round. Each column reads itself,
its two neighbors and the origin. The initial column depends only on the
corresponding input symbol and whether the column is the origin. -/
namespace GroupMaps.Machine
open Code Check

def LocalCount (f : Bits → ℕ) :=
  ∃ (A : Type) (_ : Finite A) (L : Local A) (C d : ℕ),
    (∃ g : Bool → Option Bool → A, ∀ x j, L.start x j = g (decide (j=0)) x[j]?) ∧
    ∀ x, f x = Nat.card {w : Fin (Tape.clock C d x) → Bool // L.test x (List.ofFn w) = true}

theorem tape_inclusion {f : Bits → ℕ} (h : PathFunction f) : LocalCount f := by
  obtain ⟨Q,Γ,u,v,M,C,d,_,e⟩ := h
  exact ⟨Tape.Cell Q Γ,inferInstance,M.rule,C,d,M.start_read,
    fun x => (e x).trans (M.paths_eq x _)⟩

theorem local_front {f : Bits → ℕ} (h : LocalCount f) :
    ∃ b : Builder, ∀ x, (b.net x).val.network.count = f x ∧
      (Decision.SAT.Holds (b.formula x) ↔ 0 < f x) := by
  classical
  obtain ⟨A,fa,L,C,d,g,h⟩ := h
  let _ : Nonempty A := ⟨L.start [] 0⟩
  obtain ⟨B,hB⟩ := Blocks.build L g
  let b : Builder := ⟨A,inferInstance,B,C,d⟩
  refine ⟨b,fun x => ?_⟩
  have e : (b.out x).circuit.paths = f x := by
    unfold Builder.out Builder.make
    dsimp only [b]
    rw [Blocks.run_eq,h]
    simp only [Paths.Circuit.paths,Blocks.simulate hB]
  rw [Builder.net,Direct.exact,Builder.formula,Encode.compile_eq,Paths.Circuit.sat,← e]
  rw [Paths.Circuit.paths,Nat.card_pos_iff]
  exact ⟨rfl,fun ⟨w,hw⟩ => ⟨⟨⟨w,hw⟩⟩,inferInstance⟩,fun ⟨⟨w⟩,_⟩ => ⟨_,w.property⟩⟩

namespace Branch
variable {X A : Type} (δ : X → Edge X)

def move (b : Bool) : Bool ⊕ X → Bool ⊕ X
  | .inl a => .inl (a && !b)
  | .inr x => match δ x with
    | .halt a => .inl (a && !b)
    | .go y => if b then .inl false else .inr y
    | .choose y z => .inr (if b then z else y)

def path (c : Bool ⊕ X) : Bits → Bool ⊕ X
  | [] => c
  | b::u => move δ b (path c u)

def leaves (t : ℕ) : Bool ⊕ X → ℕ
  | .inl a => if a then 1 else 0
  | .inr x => Edge.paths δ t x

def accept : Bool ⊕ X → Bool
  | .inl a => a
  | .inr _ => false

theorem fork (t : ℕ) (c : Bool ⊕ X) :
    leaves δ (t+1) c = leaves δ t (move δ false c) + leaves δ t (move δ true c) := by
  cases c with
  | inl a => simp [leaves,move]
  | inr x => cases h : δ x <;> simp [leaves,Edge.paths,move,h]

theorem append (c : Bool ⊕ X) (l : Bits) (b : Bool) :
    path δ c (l.concat b) = path δ (move δ b c) l := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.concat_cons,path,path,ih]

theorem choices (t : ℕ) (c : Bool ⊕ X) :
    leaves δ t c = ∑ w : Fin t → Bool,
      if accept (path δ c (List.ofFn w)) then 1 else 0 := by
  induction t generalizing c with
  | zero => rw [Fintype.sum_unique]; cases c <;> rfl
  | succ t ih =>
    have eq (b : Bool) (w : Fin t → Bool) :
        List.ofFn (Fin.snocEquiv (fun _ : Fin (t+1) => Bool) (b,w)) =
          (List.ofFn w).concat b := by rw [List.ofFn_succ']; simp [Fin.snocEquiv]
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (t+1) => Bool)),
      Fintype.sum_prod_type,Fintype.sum_bool,fork,Nat.add_comm]
    simp only [eq,append,← ih]

theorem observed (L : Local A) (column : Bool ⊕ X → ℕ → A)
    (ok : ∀ b c j,
      L.advance (decide (j=0)) b (column c 0) (column c (j-1)) (column c j) (column c (j+1)) =
      column (move δ b c) j)
    (end_ok : ∀ c, L.accept (column c 0) = accept c)
    (x : Bits) (a : X) (boot : ∀ j, L.start x j = column (.inr a) j) (t : ℕ) :
    Edge.paths δ t a = Nat.card {w : Fin t → Bool // L.test x (List.ofFn w) = true} := by
  have read (u : Bits) (j : ℕ) : L.row x u j = column (path δ (.inr a) u) j := by
    induction u generalizing j with
    | nil => exact boot j
    | cons b u ih => rw [Local.row,ih,ih,ih,ih,ok,path]
  change leaves δ t (.inr a) = _
  rw [choices,Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.sum_filter]
  simp [Local.test,read,end_ok]

end Branch
end GroupMaps.Machine
