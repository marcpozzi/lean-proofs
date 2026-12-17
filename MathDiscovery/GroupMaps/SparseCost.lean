import MathDiscovery.GroupMaps.SparseMaps

/-! Tabulated evaluation and uniform bounds on stored integers. -/

namespace GroupMaps.Sparse

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

omit [Group G] [DecidableEq G] in
private theorem sum_bound (f : G → ℕ) {k : ℕ} (h : ∀ x, f x ≤ k) :
    ∑ x, f x ≤ Fintype.card G * k := by
  simpa using Finset.sum_le_card_nsmul Finset.univ f k (fun x _ => h x)

theorem op_bound (op : Op) (f : G → ℕ) {k : ℕ} (h : ∀ x, f x ≤ k) (t : G) :
    op.run f t ≤ k := by
  cases op with
  | square => exact Nat.div_le_of_le_mul (sum_bound _ (fun _ => h _))
  | crossing =>
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_assoc]
    exact sum_bound _ (fun _ => sum_bound _ (fun _ => h _))
  | drop => exact (Nat.div_le_self _ _).trans (h _)
  | test =>
    rw [Op.run]
    split
    · exact h _
    · exact Nat.zero_le _

theorem bin_bound (n : ℕ) (ops : List Op) (t : G) :
    run ops (seed G n) t ≤ Fintype.card G ^ n := by
  induction ops generalizing t with
  | nil =>
    change seed G n t ≤ _
    unfold seed
    split <;> omega
  | cons op l ih => exact op_bound op _ ih t

/-- A list in a chosen numbering of the target, with one bin per element. -/
def tabulate (e : G ≃ Fin (Fintype.card G)) (f : G → ℕ) : G → ℕ :=
  let row := List.ofFn (f ∘ e.symm)
  fun t => row.get ⟨(e t).val, by simp [row]⟩

/-- Store the preceding row before the next update. -/
def tableRun (e : G ≃ Fin (Fintype.card G)) (n : ℕ) : List Op → G → ℕ
  | [] => tabulate e (seed G n)
  | op :: ops => tabulate e (op.run (tableRun e n ops))

omit [Group G] [DecidableEq G] in
theorem tabulate_eq (e : G ≃ Fin (Fintype.card G)) (f : G → ℕ) : tabulate e f = f := by
  funext t
  simp [tabulate]

theorem tableRun_eq (e : G ≃ Fin (Fintype.card G)) (n : ℕ) (ops : List Op) :
    tableRun e n ops = run ops (seed G n) := by
  induction ops with
  | nil => exact tabulate_eq e _
  | cons op l ih => rw [tableRun, tabulate_eq, ih]; rfl

/-- One common program works for all finite targets and numberings. Every
    intermediate row, including the initial row, has entries at most |T|^|X|. -/
theorem tabulated_count {X : Type} [Fintype X] [DecidableEq X] (P : Pres X)
    (h : Quadratic P ∨ ∀ w ∈ P, w.length ≤ 2) :
    ∃ ops : List Op, ops.length ≤ 3 * size P ∧
      ∀ (T : Type) [Group T] [Fintype T] [DecidableEq T] (e : T ≃ Fin (Fintype.card T)),
        Nat.card (PresentedGroup (rels P) →* T) = tableRun e (Fintype.card X) ops 1 ∧
        ∀ i (t : T), tableRun e (Fintype.card X) (ops.drop i) t ≤
          Fintype.card T ^ Fintype.card X := by
  obtain ⟨ops,ho,hh⟩ := sparse_hom P h
  refine ⟨ops,ho,?_⟩
  intro T g f d e
  simp only [tableRun_eq,hh T]
  exact ⟨trivial,fun _ _ => bin_bound _ _ _⟩

end GroupMaps.Sparse
