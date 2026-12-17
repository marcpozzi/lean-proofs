import MathDiscovery.GroupMaps.Machine.Assembly

/-! Explicit bounds for each instantiated instruction, each row and the
entire schedule. The finite table is independent of the input and clock. -/
namespace GroupMaps.Machine

variable {I A : Type} {m r : ℕ}

theorem Tree.fits (e : Tree I) (σ : I → Fin m ⊕ Addr A)
    (hs : ∀ i k j a, σ i = Sum.inr (k,j,a) → k ≤ r ∧ j ≤ r)
    (he : e.size ≤ r) (tag : Option (Addr A)) :
    ∀ c ∈ e.emit σ tag, Asm.Fits r c := by
  induction e generalizing tag with
  | lit b => simp [emit,Asm.Fits]
  | var i =>
    intro c hc
    simp only [emit,List.mem_singleton] at hc
    subst c
    cases hv : σ i with
    | inl b => trivial
    | inr p => exact hs i p.1 p.2.1 p.2.2 hv
  | nand p q ip iq =>
    simp only [size] at he
    intro c hc
    simp only [emit,List.mem_append,List.mem_singleton] at hc
    rcases hc with (h|h)|rfl
    · exact ip (by omega) none c h
    · exact iq (by omega) none c h
    · exact show q.size ≤ r by omega

namespace Blocks

def nodes (B : Blocks A) : ℕ := B.finish.size +
  (B.alphabet.map fun a => (B.step true a).size + (B.step false a).size).sum + 1

theorem node_bound (B : Blocks A) (z : Bool) {a : A} (ha : a ∈ B.alphabet) :
    (B.step z a).size ≤ B.nodes := by
  have h := List.le_sum_of_mem (List.mem_map_of_mem
    (f := fun a => (B.step true a).size + (B.step false a).size) ha)
  unfold nodes
  cases z <;> omega

variable (B : Blocks A) (x : List Bool)

def slots (m : ℕ) := (m+1)*B.alphabet.length
def rowSize (m : ℕ) := B.slots m * B.nodes
def limit (m : ℕ) := (m+1) * B.rowSize m + B.nodes

theorem sites {l : ℕ} (h : l ≤ m+1) : (B.indices l).length ≤ B.slots m := by
  rw [indices,List.length_product,List.length_range]
  exact Nat.mul_le_mul_right _ h

def Short (r n : ℕ) (l : List (Cmd m (Addr A))) :=
  l.length ≤ n ∧ ∀ c ∈ l, Asm.Fits r c

theorem combine {n k : ℕ} {l t : List (Cmd m (Addr A))}
    (hl : Short r n l) (ht : Short r k t) : Short r (n+k) (l++t) := by
  refine ⟨by rw [List.length_append]; exact Nat.add_le_add hl.1 ht.1,?_⟩
  simpa only [List.forall_mem_append] using And.intro hl.2 ht.2

theorem row {l : ℕ} (h : l ≤ m+1) (f : ℕ × A → List (Cmd m (Addr A)))
    (hf : ∀ j, j < l → ∀ a ∈ B.alphabet, Short r B.nodes (f (j,a))) :
    Short r (B.rowSize m) ((B.indices l).flatMap f) := by
  have aux (t : List (ℕ × A)) (ht : ∀ p ∈ t, p ∈ B.indices l) :
      Short r (t.length * B.nodes) (t.flatMap f) := by
    induction t with
    | nil => simp [Short]
    | cons p t ih =>
      rcases p with ⟨j,a⟩
      obtain ⟨hj,ha⟩ := List.mem_product.mp (ht (j,a) (by simp))
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm,List.flatMap_cons]
      exact combine (hf j (List.mem_range.mp hj) a ha)
        (ih fun q hq => ht q (by simp [hq]))
  have hh := aux _ (fun _ h => h)
  exact ⟨hh.1.trans (Nat.mul_le_mul_right _ (B.sites h)),hh.2⟩

variable [DecidableEq A]

theorem body_bound (d : ℕ) (hd : d ≤ m) :
    Short (m+B.nodes) ((d+1) * B.rowSize m) (B.body m x d hd) := by
  induction d with
  | zero =>
    rw [body,Nat.zero_add,one_mul]
    apply row B le_rfl
    intro j _ a _
    simp [Short,start,Asm.Fits,nodes]
  | succ k ih =>
    rw [body,Nat.succ_mul]
    refine combine (ih (by omega)) (row B (by omega) _ ?_)
    intro j hj a ha
    have hs := B.node_bound (decide (j = 0)) ha
    simp only [update]
    refine ⟨by rw [Tree.length]; exact hs,Tree.fits _ _ ?_ (by omega) _⟩
    rintro (_|⟨i,c⟩) u v b he
    · contradiction
    · simp [connect] at he
      have := atPort_le j i
      omega

theorem program_bound (m : ℕ) :
    Short (m+B.nodes) (B.limit m) (B.program m x) := by
  refine combine (B.body_bound x m le_rfl) ?_
  refine ⟨by rw [Tree.length]; unfold nodes; omega, Tree.fits _ _ ?_ (by unfold nodes; omega) _⟩
  intro a k j b h
  simp at h
  omega

end Blocks
end GroupMaps.Machine
