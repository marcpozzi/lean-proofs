import MathDiscovery.GroupMaps.Machine.Bounds

/-! Generating the triangular instruction list with immutable list spines.
An append copies its left spine. Templates are fixed trees labelled with
their subtree sizes. A row enumerates a range and the fixed alphabet. -/
namespace GroupMaps.Machine

variable {I A X : Type} {m : ℕ}

namespace Meter
def join (p q : Meter (List X)) : Meter (List X) :=
  ⟨p.val ++ q.val, p.steps + q.steps + p.val.length + 1⟩

def concat (f : X → Meter (List I)) : List X → Meter (List I)
  | [] => ⟨[],1⟩
  | a::l => join (f a) (concat f l)

theorem concat_spec {f : X → Meter (List I)} {g : X → List I} (l : List X)
    {n k : ℕ} (h : ∀ a ∈ l, (f a).val = g a ∧ (f a).steps ≤ n ∧ (g a).length ≤ k) :
    (concat f l).val = l.flatMap g ∧ (concat f l).steps ≤ l.length * (n+k+1)+1 := by
  induction l with
  | nil => simp [concat]
  | cons a l ih =>
    obtain ⟨he,ht,hk⟩ := h a (by simp)
    obtain ⟨hh,hc⟩ := ih (fun b hb => h b (by simp [hb]))
    simp only [concat,join,List.flatMap_cons,he,hh,List.length_cons,Nat.succ_mul]
    exact ⟨trivial,by omega⟩
end Meter

namespace Tree

/-- w is the cost of instantiating one node, including its unary operands. -/
def printTree (σ : I → Fin m ⊕ Addr A) (w : ℕ) (k : Option (Addr A)) :
    Tree I → Meter (List (Cmd m (Addr A)))
  | .lit b => ⟨[(k,.val b)],w⟩
  | .var i => ⟨[(k,Sum.elim Op.witness Op.read (σ i))],w⟩
  | .nand p q =>
    ((p.printTree σ w none).join (q.printTree σ w none)).join ⟨[(k,.combine q.size)],w⟩

theorem print_spec (e : Tree I) (σ : I → Fin m ⊕ Addr A) (w N : ℕ)
    (k : Option (Addr A)) (he : e.size ≤ N) :
    (e.printTree σ w k).val = e.emit σ k ∧
    (e.printTree σ w k).steps ≤ e.size * (w+2*N+2) := by
  induction e generalizing k with
  | lit | var => simp [printTree,emit,size]; omega
  | nand p q ip iq =>
    rw [size] at he
    obtain ⟨hp,hc⟩ := ip none (by omega)
    obtain ⟨hq,hd⟩ := iq none (by omega)
    simp only [printTree,Meter.join,emit,hp,hq,List.length_append,length,size,
      Nat.succ_mul,Nat.add_mul, Nat.zero_mul,Nat.zero_add] at *
    exact ⟨trivial,by omega⟩
end Tree

namespace Blocks

variable (B : Blocks A) (x : List Bool)

/-- Charge for reading the input up to j, copying coordinates, determining
the source port, unary subtraction and emitting a template instruction. -/
def width (u m : ℕ) := 32*(u+m+B.nodes+1)
def blockTime (u m : ℕ) := B.nodes * (B.width u m + 2*B.nodes + 2)

/-- Range creation including each unary index and copying the product spines. -/
def rangeTime (a l : ℕ) := 8*(l+1)*(l+a+1)

def makeRow (l : ℕ) (f : ℕ × A → Meter (List (Cmd m (Addr A)))) :=
  let t := Meter.concat f (B.indices l)
  Meter.mk t.val (t.steps + rangeTime B.alphabet.length l)

def rowTime (u m : ℕ) :=
  B.slots m * (B.blockTime u m + B.nodes + 1) + 1 + rangeTime B.alphabet.length (m+1)

theorem make_spec {u l : ℕ} (hl : l ≤ m+1) {f : ℕ × A → Meter (List (Cmd m (Addr A)))}
    {g : ℕ × A → List (Cmd m (Addr A))}
    (h : ∀ j, j < l → ∀ a ∈ B.alphabet, (f (j,a)).val = g (j,a) ∧
      (f (j,a)).steps ≤ B.blockTime u m ∧ (g (j,a)).length ≤ B.nodes) :
    (B.makeRow l f).val = (B.indices l).flatMap g ∧
    (B.makeRow l f).steps ≤ B.rowTime u m := by
  have ⟨he,ht⟩ := Meter.concat_spec (f := f) (g := g) (n := B.blockTime u m)
    (k := B.nodes) (B.indices l) (by
      rintro ⟨j,a⟩ hj
      obtain ⟨ha,hb⟩ := List.mem_product.mp hj
      exact h j (List.mem_range.mp ha) a hb)
  refine ⟨he,Nat.add_le_add (ht.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (B.sites hl)) _)) ?_⟩
  unfold rangeTime
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)

variable [DecidableEq A]

def generate (m : ℕ) : (d : ℕ) → d ≤ m → Meter (List (Cmd m (Addr A)))
  | 0, _ => B.makeRow (m+1) (fun p => ⟨B.start m x p,B.width x.length m⟩)
  | k+1, hk =>
    (generate m k (by omega)).join (B.makeRow (m-k) (fun p =>
      (B.step (decide (p.1=0)) p.2).printTree
        (connect k p.1 ⟨m-(k+1),by omega⟩) (B.width x.length m) (some (k+1,p))))

def generateTime (u m : ℕ) := B.rowTime u m + B.limit m + 1

theorem generate_spec (d : ℕ) (hd : d ≤ m) :
    (B.generate x m d hd).val = B.body m x d hd ∧
    (B.generate x m d hd).steps ≤ (d+1) * B.generateTime x.length m := by
  induction d with
  | zero =>
    rw [generate,body,Nat.zero_add,one_mul]
    have h := B.make_spec (m := m) (u := x.length) le_rfl
      (f := fun p => ⟨B.start m x p,B.width x.length m⟩) (g := B.start m x) (by
        intro j _ a _
        have hn : 1 ≤ B.nodes := by unfold nodes; omega
        refine ⟨rfl,?_,by simpa only [start,List.length_singleton]⟩
        exact le_trans (show B.width x.length m ≤ 1 * (B.width x.length m + 2*B.nodes+2) by
          rw [one_mul]; omega) (Nat.mul_le_mul_right _ hn))
    exact ⟨h.1,h.2.trans (by unfold generateTime; omega)⟩
  | succ k ih =>
    obtain ⟨he,ht⟩ := ih (by omega)
    rw [body,generate,Nat.succ_mul]
    have h := B.make_spec (u := x.length) (m := m) (l := m-k) (by omega)
      (f := fun p => (B.step (decide (p.1=0)) p.2).printTree
        (connect k p.1 ⟨m-(k+1),by omega⟩) (B.width x.length m) (some (k+1,p)))
      (g := B.update k ⟨m-(k+1),by omega⟩) (by
        intro j _ a ha
        have hj := B.node_bound (decide (j=0)) ha
        obtain ⟨eqb,hb⟩ := Tree.print_spec _ (connect k j (m := m) ⟨m-(k+1),by omega⟩)
          (B.width x.length m) _ (some (k+1,j,a)) hj
        exact ⟨eqb,hb.trans (Nat.mul_le_mul_right _ hj),by simp [update,hj]⟩)
    have hl := (B.body_bound x k (show k ≤ m by omega)).1.trans
      (Nat.mul_le_mul_right _ (show k+1 ≤ m+1 by omega))
    refine ⟨congrArg₂ List.append he h.1,?_⟩
    simp only [Meter.join,he]
    have hh := h.2
    unfold generateTime limit at *
    omega

def source (m : ℕ) :=
  (B.generate x m m le_rfl).join
    (B.finish.printTree (fun a => Sum.inr (m,0,a)) (B.width x.length m) none)
def sourceTime (u m : ℕ) := (m+1)*B.generateTime u m + B.blockTime u m + B.limit m + 1

theorem source_spec (m : ℕ) :
    (B.source x m).val = B.program m x ∧ (B.source x m).steps ≤ B.sourceTime x.length m := by
  have he : B.finish.size ≤ B.nodes := by unfold nodes; omega
  obtain ⟨h,t⟩ := B.generate_spec x m (le_refl m)
  obtain ⟨e,s⟩ := Tree.print_spec B.finish (m := m) (fun a => Sum.inr (m,0,a))
    (B.width x.length m) _ none he
  refine ⟨congrArg₂ List.append h e,?_⟩
  simp only [source,Meter.join,h,sourceTime]
  have hs : _ ≤ B.blockTime x.length m := s.trans (Nat.mul_le_mul_right _ he)
  have hl := (B.body_bound x m (le_refl m)).1
  unfold limit
  omega

end Blocks
end GroupMaps.Machine
