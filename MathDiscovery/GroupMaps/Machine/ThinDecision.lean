import MathDiscovery.GroupMaps.Machine.ThinCount

/-! Decision endpoints with a fixed thinning algorithm, explicit input order
and measured emission. As in Thin.relations, the clock begins at the
literal list. Construction of the input set of distinct relators is separate. -/
namespace GroupMaps.Machine.Thin
open Sparse Code Decision Decision.SparseDecision Decision.SAT

variable {X I : Type}

noncomputable def reduced (A : Labels X) (R : Set (FreeGroup X)) (h : R.Finite) : Work Bits :=
  let _ := A.eq
  A.send (literal R h)

def Realizes (R : Set (FreeGroup X)) (s : Work Bits) (b : ℕ) : Prop :=
  s.steps ≤ listCost b ∧ Endpoints.proper s.val (9*b) ∧ Agreement R s.val ∧
    ∃ D, parse s.val = some D ∧ Transfer R D.2

theorem reduced_ok [Finite X] [DecidableEq X] (A : Labels X) (R : Set (FreeGroup X)) (h : R.Finite)
    (hw : ∀ r ∈ R, r.norm ≤ 12) {b : ℕ}
    (hb : Nat.card X + R.ncard + R.ncard*12 ≤ b) :
    Realizes R (reduced A R h) b := by
  let _ := Fintype.ofFinite X
  have heq : A.eq = (inferInstance : DecidableEq X) := Subsingleton.elim _ _
  unfold reduced Labels.send
  rw [heq]
  exact rows A.alphabet _ (rels_literal R h) ((literal_size R h 12 hw).trans hb)

variable [DecidableEq I] [Finite I]

def arity (n k d : ℕ) :=
  let m := alphabet n k d
  let r := constraints n k d
  m+r+r*12

noncomputable def laws (G : Type) [Group G] [Finite G] [DecidableEq G] (d : ℕ)
    (Φ : CNF I) (A : Labels (Letter I G d)) : Work Bits :=
  reduced A _ (size_bound G d (clauses Φ)).2.2.1

theorem laws_ok (G : Type) [Group G] [Finite G] [DecidableEq G] (d : ℕ)
    (Φ : CNF I) (A : Labels (Letter I G d)) :
    Realizes (relators G d (clauses Φ)) (laws G d Φ A) (arity (Nat.card I) (Nat.card G) d) := by
  obtain ⟨_,alpha,fin,bound,lh⟩ := size_bound G d (clauses Φ)
  exact reduced_ok A _ fin lh (Nat.add_le_add (Nat.add_le_add alpha bound)
    (Nat.mul_le_mul_right _ bound))

theorem epi (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (hn : ∃ a b : G, a*b ≠ b*a) {d : ℕ} (hd : compact G ≤ d)
    (Φ : CNF I) (hw : ∀ c ∈ Φ, c.length ≤ 3) (A : Labels (Letter I G d)) :
    Realizes (relators G d (clauses Φ)) (laws G d Φ A) (arity (Nat.card I) (Nat.card G) d) ∧
    (Holds Φ ↔ Endpoints.yes G .onto (laws G d Φ A).val) := by
  have h := laws_ok G d Φ A
  exact ⟨h,(epi_reduction hd hn Φ hw).2.trans (h.2.2.1 G).2.1.symm⟩

theorem nontrivial (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (hn : ¬Group.IsSolvable G) :
    ∃ K : Subgroup G, K ≠ ⊥ ∧ Group.IsPerfect ↥K ∧
    ∀ d : ℕ, compact G ≤ d →
    ∀ (J : Type) [DecidableEq J] [Finite J] (Φ : CNF J), (∀ c ∈ Φ, c.length ≤ 3) →
    ∀ A : Labels (Letter J K d),
      Realizes (relators ↥K d (clauses Φ)) (laws ↥K d Φ A) (arity (Nat.card J) (Nat.card K) d) ∧
      (Holds Φ ↔ Endpoints.yes G .nontrivial (laws ↥K d Φ A).val) ∧
      ∃ D, parse (laws ↥K d Φ A).val = some D ∧ Group.IsPerfect (PresentedGroup (rels D.2)) := by
  obtain ⟨n,hk,_,hp,hh⟩ := stable_term G hn
  refine ⟨Subgroup.derivedSeries G n,hk,hp,?_⟩
  intro d hd J _ _ Φ hw A
  obtain ⟨_,hp',e⟩ := hh d hd J Φ hw
  have h := laws_ok ↥(Subgroup.derivedSeries G n) d Φ A
  obtain ⟨D,hp,ht⟩ := h.2.2.2
  exact ⟨h,e.trans (h.2.2.1 G).2.2.symm,D,hp,ht.perfect hp'⟩

def limited (n k d : ℕ) :=
  let m := alphabet n k d
  let r := constraints n k d + (m + (m*m + m*(m*m)))
  m+r+r*12

noncomputable def extraLaws (G : Type) [Group G] [Finite G] [DecidableEq G] (d : ℕ)
    (Φ : CNF I) (A : Labels (Letter I G d)) : Work Bits :=
  reduced A _ ((size_bound G d (clauses Φ)).2.2.1.union (Promise.extra_bound (Letter I G d)).1)

theorem restricted_epi (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (h : Promise.Identities (id : G → G) ∧ (∃ a b : G, a*b ≠ b*a))
    {d : ℕ} (hd : compact G ≤ d) (Φ : CNF I) (hw : ∀ c ∈ Φ, c.length ≤ 3)
    (A : Labels (Letter I G d)) :
    Realizes (relators G d (clauses Φ) ∪ Promise.extra (Letter I G d)) (extraLaws G d Φ A)
      (limited (Nat.card I) (Nat.card G) d) ∧
    (Holds Φ ↔ Endpoints.yes G .onto (extraLaws G d Φ A).val) ∧
    ∃ D, parse (extraLaws G d Φ A).val = some D ∧ Promise.Restricted (PresentedGroup (rels D.2)) := by
  let L := Letter I G d
  let R := relators G d (clauses Φ)
  let T := R ∪ Promise.extra L
  obtain ⟨⟨_,alpha,fin,bound,lh⟩,sat⟩ := epi_reduction hd h.2 Φ hw
  obtain ⟨exfin,xb⟩ := Promise.extra_bound L
  obtain ⟨res,he⟩ := Promise.add_relations R h.1
  have length : ∀ t ∈ T, t.norm ≤ 12 := fun t ht =>
    ht.elim (lh t) (fun u => (Promise.extra_length t u).trans (by decide))
  have m : Nat.card L ≤ alphabet (Nat.card I) (Nat.card G) d := alpha
  have c : R.ncard ≤ constraints (Nat.card I) (Nat.card G) d := bound
  have hbound : T.ncard ≤
      let z := alphabet (Nat.card I) (Nat.card G) d
      constraints (Nat.card I) (Nat.card G) d + (z + (z*z + z*(z*z))) :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add c (xb.trans (Nat.add_le_add m
      (Nat.add_le_add (Nat.mul_le_mul m m) (Nat.mul_le_mul m (Nat.mul_le_mul m m))))))
  have ok : Realizes T (extraLaws G d Φ A) (limited (Nat.card I) (Nat.card G) d) :=
    reduced_ok A T (fin.union exfin) length
      (Nat.add_le_add (Nat.add_le_add m hbound) (Nat.mul_le_mul_right _ hbound))
  obtain ⟨D,hp,ht⟩ := ok.2.2.2
  exact ⟨ok,sat.trans (he.trans (ok.2.2.1 G).2.1.symm),D,hp,ht.restricted res⟩

end GroupMaps.Machine.Thin
