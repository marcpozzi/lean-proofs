import MathDiscovery.GroupMaps.Machine.LawsScan

namespace GroupMaps.Machine.Laws
open Sparse Code Decision Decision.SAT
open scoped commutatorElement
variable {n d k : ℕ} {A : Type}

open Decision.SparseDecision

def generate [Group A] (e : Thin.Alphabet A k) (d : ℕ) (Φ : Paths.CNF n) :=
  let s := sweep e (rowTable n d)
  let t := write Φ s.val
  (⟨t.val,s.steps+t.steps+1⟩ : Thin.Work (Pres (X n A d)))

def generation (n k d L : ℕ) :=
  sweepCost n k d + (visits n k d * (probeCost n (5*L+1) + 7)+1) + 1

def budget (n k d : ℕ) := width n d * k + visits n k d * 5 + visits n k d * 60

theorem generate_ok [Group A] [Finite A] (e : Thin.Alphabet A k) (d : ℕ) (Φ : Paths.CNF n)
    (hw : ∀ c ∈ Φ, c.length ≤ 3) [Fintype (X n A d)] :
    (generate e d Φ).steps ≤ generation n k d Φ.length ∧
    size (generate e d Φ).val ≤ budget n k d ∧
    rels (generate e d Φ).val = relators A d (clauses Φ) := by
  obtain ⟨he,ht,_⟩ := sweep_ok e n d
  have hh : (sweep e (rowTable n d)).val.length = visits n k d :=
    (congrArg List.length he).trans (probes_length ..)
  obtain ⟨o,t,l,c⟩ := write_ok Φ (sweep e (rowTable n d)).val
  rw [hh] at t l c
  have h := dataCost_le Φ hw
  have hc : Fintype.card (X n A d) ≤ width n d*k := by
    obtain ⟨u,_⟩ := e.order
    have ha := letter_card_le (Fin n) A d
    rw [Nat.card_fin,Nat.card_eq_fintype_card (α:=Letter ..),Nat.card_congr u,Nat.card_fin] at ha
    exact ha
  simp only [generate,generation,budget,size]
  refine ⟨Nat.succ_le_succ (Nat.add_le_add ht (t.trans ?_)),
    Nat.add_le_add (Nat.add_le_add hc l) c,?_⟩
  · unfold probeCost
    gcongr
  · rw [o,he]
    exact words_ok e d Φ

/-- A local operation on a bounded row or a fixed table key has at
most n+1 digit positions per variable. The factor also covers Thin's
comparison ticks when its source labels are row/group pairs. -/
def compile [Group A] [DecidableEq A] (e : Thin.Alphabet A k) (d : ℕ) (Φ : Paths.CNF n) :
    Thin.Work Bits :=
  let g := generate e d Φ
  let r := Thin.fromList (lettersOrder e n d) g.val
  ⟨r.val,(n+1)*((dictionary e n d).steps + g.steps + r.steps + 1)⟩

def cost (n k d L : ℕ) :=
  (n+1)*(dictCost n k d + generation n k d L + Thin.listCost (budget n k d) + 1)

def Result (n k d L : ℕ) {Y : Type} (R : Set (FreeGroup Y)) (t : Thin.Work Bits) : Prop :=
  t.steps ≤ cost n k d L ∧ Endpoints.proper t.val (9*budget n k d) ∧
    Thin.Agreement R t.val ∧ ∃ D, parse t.val = some D ∧ Transfer R D.2

theorem compile_ok [Group A] [Finite A] [DecidableEq A] (e : Thin.Alphabet A k)
    (d : ℕ) (Φ : Paths.CNF n) (hw : ∀ c ∈ Φ, c.length ≤ 3) :
    Result n k d Φ.length (relators A d (clauses Φ)) (compile e d Φ) := by
  let _ := Fintype.ofFinite (X n A d)
  obtain ⟨hg,hs,he⟩ := generate_ok e d Φ hw
  obtain ⟨ht,hp,ha,hi⟩ := Thin.rows (lettersOrder e n d) _ he hs
  exact ⟨Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add
    (dictionary_ok e n d).2 hg) ht)),hp,ha,hi⟩

theorem epi (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (hn : ∃ a b : G, a*b ≠ b*a) {d : ℕ} (hd : compact G ≤ d)
    (Φ : Paths.CNF n) (hw : ∀ c ∈ Φ, c.length ≤ 3) (e : Thin.Alphabet G k) :
    Result n k d Φ.length (relators G d (clauses Φ)) (compile e d Φ) ∧
    (Holds Φ ↔ Endpoints.yes G .onto (compile e d Φ).val) := by
  have h := compile_ok e d Φ hw
  exact ⟨h,(epi_reduction hd hn Φ hw).2.trans (h.2.2.1 G).2.1.symm⟩

theorem nontrivial (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (hn : ¬Group.IsSolvable G) :
    ∃ K : Subgroup G, K ≠ ⊥ ∧ Group.IsPerfect ↥K ∧
    ∀ d : ℕ, compact G ≤ d →
    ∀ n k : ℕ, ∀ (Φ : Paths.CNF n), (∀ c ∈ Φ, c.length ≤ 3) →
    ∀ e : Thin.Alphabet K k,
      Result n k d Φ.length (relators ↥K d (clauses Φ)) (compile e d Φ) ∧
      (Holds Φ ↔ Endpoints.yes G .nontrivial (compile e d Φ).val) ∧
      ∃ D, parse (compile e d Φ).val = some D ∧ Group.IsPerfect (PresentedGroup (rels D.2)) := by
  obtain ⟨j,hk,_,hp,hh⟩ := stable_term G hn
  refine ⟨Subgroup.derivedSeries G j,hk,hp,?_⟩
  intro d hd n k Φ hw e
  obtain ⟨_,hp',he⟩ := hh d hd (Fin n) Φ hw
  have h := compile_ok e d Φ hw
  obtain ⟨D,hp,ht⟩ := h.2.2.2
  exact ⟨h,he.trans (h.2.2.1 G).2.2.symm,D,hp,ht.perfect hp'⟩

variable {f g : ℕ → ℕ}

theorem poly_pair (h : Poly f) (j : Poly g) :
    Poly fun s => pairCost (f s) (g s) :=
  ((((h.mul (((Poly.c 2).mul j).add (.c 3))).add (.c 1)).add h).add j).add (.c 1)

theorem poly_row (h : Poly f) (d : ℕ) : Poly fun s => rowCost (f s) d := by
  induction d with
  | zero => simpa only [rowCost] using Poly.c 1
  | succ d ih =>
    simp only [rowCost]
    exact ((Poly.c 2).mul (poly_pair ih (((Poly.c 12).mul h).add (.c 4)))).add (.c 1)

theorem poly_cost (h : Poly f) (j : Poly g) (k d : ℕ) :
    Poly fun s => cost (f s) k d (g s) := by
  have r := poly_row h d
  have b := poly_pair r (.c (k+1))
  have dict := (b.add ((b.mul (b.add (.c 2))).add (.c 1))).add (.c 1)
  have sw := poly_pair r (poly_pair r (poly_pair r (poly_pair r (poly_pair (.c (k+1))
    (poly_pair (.c (k+1)) (((Poly.c 3).mul h).add (.c 3)))))))
  have w := ((h.mul (.c 2)).add (.c 1)).pow d
  have v := w.mul (w.mul (w.mul (w.mul ((Poly.c k).mul ((Poly.c k).mul (h.add (.c 1)))))))
  have m := (((Poly.c 100).add ((Poly.c 5).mul h)).add
    (((Poly.c 5).mul j).add (.c 1))).add (.c 7)
  have gen := (sw.add ((v.mul m).add (.c 1))).add (.c 1)
  have size := ((w.mul (.c k)).add (v.mul (.c 5))).add (v.mul (.c 60))
  exact (h.add (.c 1)).mul (((dict.add gen).add (Thin.poly_listCost size)).add (.c 1))

theorem poly_output (h : Poly f) (k d : ℕ) : Poly fun s => 9 * budget (f s) k d := by
  have w := ((h.mul (.c 2)).add (.c 1)).pow d
  have v := w.mul (w.mul (w.mul (w.mul ((Poly.c k).mul ((Poly.c k).mul (h.add (.c 1)))))))
  exact (Poly.c 9).mul (((w.mul (.c k)).add (v.mul (.c 5))).add (v.mul (.c 60)))

end GroupMaps.Machine.Laws
