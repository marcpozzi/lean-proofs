import MathDiscovery.GroupMaps.Machine.ThinDecision
import MathDiscovery.GroupMaps.Machine.Poly

/-! Composition of the literal-list stage with polynomial upstream bounds.
All cost claims refer to the clocks of the deterministic list procedures. -/
namespace GroupMaps.Machine.Thin
open Sparse Code Paths

variable {f g : ℕ → ℕ}

theorem poly_allowance (h : Poly f) : Poly fun s => allowance (f s) := by
  have a := h.mul (h.add (.c 1))
  exact ((Poly.c 32).mul (h.add (.c 1)) |>.add ((Poly.c 2).mul a)).add (h.mul (a.add (.c 2)))

theorem poly_budget (h : Poly f) : Poly fun s => budget (f s) :=
  (((Poly.c 4).mul h).add (.c 3)).add
    ((((Poly.c 2).mul h).add (.c 1)).mul (poly_allowance ((Poly.c 9).mul h)))

theorem poly_cost (h : Poly f) : Poly fun s => cost (f s) := by
  have a := (Poly.c 9).mul h
  exact (((poly_budget h).add ((a.add (.c 1)).mul (a.add (.c 3)))).add a).add (.c 3)

theorem poly_listCost (h : Poly f) : Poly fun s => listCost (f s) :=
  (((h.mul (((Poly.c 2).mul h).add (.c 2))).add ((Poly.c 2).mul h)).add (.c 2)).add
    (poly_cost h)

theorem poly_arity (h : Poly f) (k d : ℕ) :
    (Poly fun s => listCost (arity (f s) k d)) ∧
    (Poly fun s => listCost (limited (f s) k d)) := by
  have w := ((h.mul (.c 2)).add (.c 1)).pow d
  have m := w.mul (.c k)
  have r := (w.mul (.c (k*k))).add ((w.mul (w.mul (.c (k*k)))).add
    ((w.mul (w.mul (w.mul (w.mul (.c (k*k)))))).add (w.mul (h.mul (.c (k*k))))))
  have q := r.add (m.add ((m.mul m).add (m.mul (m.mul m))))
  exact ⟨poly_listCost ((m.add r).add (r.mul (.c 12))),
    poly_listCost ((m.add q).add (q.mul (.c 12)))⟩

variable {T : Type} [Group T] [Finite T] (D : Plan T)

noncomputable def family (m n : ℕ) :=
  2 ^ Nat.card (MinNormal T) * listCost (bound D m n)

omit [Finite T] in
theorem poly_family (h : Poly f) (j : Poly g) :
    Poly fun s => family D (f s) (g s) := by
  have q := ((h.add j).add ((Poly.c 36).mul ((h.add ((Poly.c 3).mul j)).add (.c 1)))).add (.c 3)
  let t := Nat.card T
  have b := ((Poly.c t).add (q.mul (.c 2))).add ((((Poly.c (t*t)).add
    ((q.mul (.c (t*2))).add ((q.mul (.c 4)).add q))).add (.c t)).mul (.c (max 12 D.m + 1)))
  exact (Poly.c (2 ^ Nat.card (MinNormal T))).mul (poly_listCost b)

theorem family_cost {m n : ℕ} (C : Paths.Circuit m n)
    (L : Labels (Network.Name (Formula.cnf C.encode).start.W T)) :
    (∑ S ∈ D.R.powerset, (ask D C L S).steps) ≤ family D m n := by
  refine le_trans ?_ (Nat.mul_le_mul_right (listCost (bound D m n)) D.queries)
  rw [← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ (fun S _ => (ask_cost D C L S).1)

theorem binary_budget (D : Packet) :
    (send D).steps ≤ cost (pack D).length :=
  (send_spec D).1.trans (cost_mono (bounds D.2).1)

/-- A single pair of constants works on all numbered presentations,
including the empty alphabet. The clock starts with the signed lists. -/
theorem uniform : ∃ c d : ℕ, ∀ D : Packet,
    (send D).steps ≤ c * ((pack D).length + 1)^d ∧
    Endpoints.proper (send D).val (9 * size D.2) ∧ Agreement (rels D.2) (send D).val := by
  obtain ⟨c,d,h⟩ := (poly_cost Poly.n).bound
  exact ⟨c,d,fun D => ⟨(binary_budget D).trans (h _),(send_spec D).2.2.1,agree D⟩⟩

end GroupMaps.Machine.Thin
