import MathDiscovery.GroupMaps.Machine.ThinNames

/-! Counting endpoints starting at unthinned literal lists. Enumeration of
slots in Plan.terms and the upstream networks remain semantic inputs. The
deterministic conversion itself never calls Input.thin. -/
namespace GroupMaps.Machine.Thin
open Sparse Code Paths

structure Labels (X : Type) where
  n : ℕ
  alphabet : Alphabet X n
  eq : DecidableEq X

def Labels.send {X : Type} (A : Labels X) (P : Pres X) : Work Bits :=
  let _ := A.eq
  fromList A.alphabet P

variable {I T : Type} [Group T] [Finite T] [Finite I]
    (D : Plan T) (N : Network I) (A : Labels (Network.Name I T))

/-- The list passed to the adapter is the literal field of Plan.terms.
One symbol ordering applies to every set in the family. -/
noncomputable def query (S : Finset T) : Work Bits :=
  A.send (D.terms N S).words

theorem query_ok (S : Finset T) {k : ℕ} (hk : N.complexity ≤ k) :
    let b := Network.bound (Nat.card T) D.m k
    (query D N A S).steps ≤ listCost b ∧
    Endpoints.proper (query D N A S).val (9*b) ∧
    Agreement (N.queryRels D.a D.b D.m S) (query D N A S).val := by
  let _ := Fintype.ofFinite (Network.Name I T)
  let _ := A.eq
  obtain ⟨hc,hp,ha,_⟩ := rows A.alphabet _ (N.realize D.a D.b D.m S)
    (N.literal_size D.a D.b D.m S hk)
  exact ⟨hc,hp,ha⟩

theorem query_value (S : Finset T) (G : Type) [Group G] [Fintype G] (b : Bool) :
    Endpoints.oracle G b (query D N A S).val = Nat.card (Maps (D.Source N S) G b) :=
  ((query_ok D N A S le_rfl).2.2 G).1 b

section Circuit
variable {m n : ℕ} (C : Paths.Circuit m n)
    (L : Labels (Network.Name (Formula.cnf C.encode).start.W T))

noncomputable def ask (S : Finset T) : Work Bits :=
  let _ := (Formula.cnf C.encode).start.fin
  query D (Formula.cnf C.encode).output L S

noncomputable def bound (m n : ℕ) :=
  Network.bound (Nat.card T) D.m (m+n+36*(m+3*n+1)+3)

theorem ask_cost (S : Finset T) :
    (ask D C L S).steps ≤ listCost (bound D m n) ∧
    Endpoints.proper (ask D C L S).val (9*bound D m n) := by
  let _ := (Formula.cnf C.encode).start.fin
  have h : (Formula.cnf C.encode).output.complexity ≤ GroupMaps.budget C.encode :=
    ((Formula.cnf C.encode).output_cost).trans (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Formula.work_cnf C.encode)) _) _)
  rw [C.network_budget] at h
  obtain ⟨hc,hp,_⟩ := query_ok D _ L S h
  exact ⟨hc,hp⟩

theorem exact_paths [Fintype T] (flag : Bool) :
    D.exactDecoder (wireCount C.encode)
      (fun S => Endpoints.oracle T flag (ask D C L S).val) = C.paths := by
  let _ := (Formula.cnf C.encode).start.fin
  simp only [ask,query_value,wireCount]
  exact (D.recover_exact (Formula.cnf C.encode).output flag).trans
    ((Formula.cnf C.encode).output_count.trans ((cnf_count C.encode).trans C.count))

variable {p : ℕ} [Fact p.Prime]

theorem mod_paths [Fintype T] (hr : ¬p ∣ Nat.card (MulAut T)) (hu : ¬p ∣ D.c)
    (flag : Bool) :
    (D.scale (wireCount C.encode) : ZMod p) ≠ 0 ∧
    D.decoder p (wireCount C.encode)
      (fun S => (Endpoints.oracle T flag (ask D C L S).val : ZMod p)) = C.paths := by
  let _ := (Formula.cnf C.encode).start.fin
  refine ⟨D.scale_unit hr hu _,?_⟩
  simp only [ask,query_value,wireCount]
  exact (D.recover_mod (Formula.cnf C.encode).output hr hu flag).trans
    (congrArg (fun a : ℕ => (a : ZMod p))
      ((Formula.cnf C.encode).output_count.trans ((cnf_count C.encode).trans C.count)))

theorem original_paths (G : Type) [Group G] [Fintype G] (hr : ¬p ∣ Nat.card (MulAut T))
    (hu : ¬p ∣ D.c) (he : ∀ (B : Type) [Group B] [Group.FG B],
      (Nat.card (B →* G) : ZMod p) = Nat.card (B →* T)) :
    (D.scale (wireCount C.encode) : ZMod p) ≠ 0 ∧
    D.decoder p (wireCount C.encode)
      (fun S => (Endpoints.oracle G false (ask D C L S).val : ZMod p)) = C.paths := by
  let _ := (Formula.cnf C.encode).start.fin
  refine ⟨D.scale_unit hr hu _,?_⟩
  simp only [ask,query_value,wireCount,allMaps]
  exact (D.recover_original (Formula.cnf C.encode).output hr hu he).trans
    (congrArg (fun a : ℕ => (a : ZMod p))
      ((Formula.cnf C.encode).output_count.trans ((cnf_count C.encode).trans C.count)))

end Circuit

end GroupMaps.Machine.Thin
