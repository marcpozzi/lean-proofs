import MathDiscovery.GroupMaps.Literal

/-! Counting reductions on actual signed presentations. Fixed-target parameters are
chosen before the size, alphabet and clauses of the input. The same family of queries
works for either oracle. Bounds here are on combinatorial size, not running time. -/
noncomputable section
open scoped Classical
namespace GroupMaps

abbrev Clauses (I : Type) := List (List (I × Bool))
variable {I T G : Type} [Group T] [Group G] [Finite I] [Finite T] [Finite G]

def sharpSAT (φ : Clauses I) :=
  Nat.card {x : I → Bool // ∀ c ∈ φ, ∃ l ∈ c, x l.1 = l.2}

omit [Finite I] in
theorem cnf_count (φ : Clauses I) : (Formula.cnf φ).count = sharpSAT φ :=
  Nat.card_congr (Equiv.subtypeEquivRight fun x => Formula.cnf_ok x φ)

def wireCount (φ : Clauses I) := Nat.card (Formula.cnf φ).start.W

def budget (φ : Clauses I) := Nat.card I + 2 * (1 + 3*φ.length + 5*φ.flatten.length) + 1

namespace Plan
variable (D : Plan T) (φ : Clauses I)

def query (S : Finset T) : Input :=
  let _ := (Formula.cnf φ).start.fin
  (D.terms (Formula.cnf φ).output S).thin

theorem query_bound (S : Finset T) :
    (D.query φ S).three ∧ (D.query φ S).size ≤ 25 * Network.bound (Nat.card T) D.m (budget φ) := by
  let _ := (Formula.cnf φ).start.fin
  apply D.terms_size
  exact ((Formula.cnf φ).output_cost).trans
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Formula.work_cnf φ)) _) _)

theorem query_value (S : Finset T) (G : Type) [Group G] (flag : Bool) :
    (D.query φ S).value G flag =
      Nat.card (Maps (D.Source (Formula.cnf φ).output S) G flag) := by
  let _ := (Formula.cnf φ).start.fin
  exact D.terms_ok _ _ _ _

theorem signed_cnf (flag : Bool) :
    (∑ S ∈ D.R.powerset, (-1 : ℤ) ^ S.card * (D.query φ S).value T flag) =
      (D.scale (wireCount φ) : ℤ) * sharpSAT φ := by
  let _ := (Formula.cnf φ).start.fin
  have h := ((Formula.cnf φ).output).signed_presentation
     D.maximal D.nc D.balanced D.detects flag
  rw [Formula.output_count,cnf_count] at h
  simp only [query_value,scale,Nat.cast_mul,Nat.cast_pow]
  exact h

theorem exact_cnf (flag : Bool) :
    D.exactDecoder (wireCount φ) (fun S => (D.query φ S).value T flag) = sharpSAT φ := by
  let _ := (Formula.cnf φ).start.fin
  simp only [query_value,wireCount]
  exact (D.recover_exact (Formula.cnf φ).output flag).trans
    ((Formula.cnf φ).output_count.trans (cnf_count φ))

variable {p : ℕ} [Fact p.Prime]

theorem modular_cnf (hrig : ¬p ∣ Nat.card (MulAut T)) (hu : ¬p ∣ D.c) (flag : Bool) :
    D.decoder p (wireCount φ) (fun S => ((D.query φ S).value T flag : ZMod p)) = sharpSAT φ := by
  let _ := (Formula.cnf φ).start.fin
  simp only [query_value,wireCount]
  exact (D.recover_mod (Formula.cnf φ).output hrig hu flag).trans
    (congrArg (fun n : ℕ => (n : ZMod p)) ((Formula.cnf φ).output_count.trans (cnf_count φ)))

omit [Finite G] in
theorem original_cnf (hrig : ¬p ∣ Nat.card (MulAut T)) (hu : ¬p ∣ D.c)
    (he : ∀ (P : Type) [Group P] [Group.FG P],
      (Nat.card (P →* G) : ZMod p) = Nat.card (P →* T)) :
    D.decoder p (wireCount φ) (fun S => ((D.query φ S).value G false : ZMod p)) =
      sharpSAT φ := by
  let _ := (Formula.cnf φ).start.fin
  simp only [query_value,wireCount,allMaps]
  exact (D.recover_original (Formula.cnf φ).output hrig hu he).trans
    (congrArg (fun n : ℕ => (n : ZMod p)) ((Formula.cnf φ).output_count.trans (cnf_count φ)))

end Plan

theorem exact_reduction (hn : ∃ a b : T, ¬Commute a b) :
    ∃ D : Plan T, D.R.powerset.card ≤ 2 ^ Nat.card (MinNormal T) ∧
      ∀ (I : Type) [Finite I] (φ : Clauses I),
        (∀ S, (D.query φ S).three ∧ (D.query φ S).size ≤
          25 * Network.bound (Nat.card T) D.m (budget φ)) ∧
        ∀ flag : Bool, D.exactDecoder (wireCount φ)
          (fun S => (D.query φ S).value T flag) = sharpSAT φ := by
  obtain ⟨D⟩ := plan_exact hn
  exact ⟨D,D.queries,fun _ _ φ => ⟨D.query_bound φ,D.exact_cnf φ⟩⟩

variable {p : ℕ} [Fact p.Prime]

theorem modular_epi (hrig : ¬p ∣ Nat.card (MulAut T)) (hn : ∃ a b : T, ¬Commute a b) :
    ∃ D : Plan T, D.R.powerset.card ≤ 2 ^ Nat.card (MinNormal T) ∧
      ∀ (I : Type) [Finite I] (φ : Clauses I),
        (∀ S, (D.query φ S).three ∧ (D.query φ S).size ≤
          25 * Network.bound (Nat.card T) D.m (budget φ)) ∧
        (D.scale (wireCount φ) : ZMod p) ≠ 0 ∧
        D.decoder p (wireCount φ)
          (fun S => ((D.query φ S).value T true : ZMod p)) = sharpSAT φ := by
  obtain ⟨D,hu⟩ := plan_mod Fact.out hrig hn
  exact ⟨D,D.queries,fun _ _ φ => ⟨D.query_bound φ,D.scale_unit hrig hu _,
    D.modular_cnf φ hrig hu true⟩⟩

omit [Finite G] in
theorem modular_hom (hrig : ¬p ∣ Nat.card (MulAut T)) (hn : ∃ a b : T, ¬Commute a b)
    (he : ∀ (P : Type) [Group P] [Group.FG P],
      (Nat.card (P →* G) : ZMod p) = Nat.card (P →* T)) :
    ∃ D : Plan T, D.R.powerset.card ≤ 2 ^ Nat.card (MinNormal T) ∧
      ∀ (I : Type) [Finite I] (φ : Clauses I),
        (∀ S, (D.query φ S).three ∧ (D.query φ S).size ≤
          25 * Network.bound (Nat.card T) D.m (budget φ)) ∧
        (D.scale (wireCount φ) : ZMod p) ≠ 0 ∧
        D.decoder p (wireCount φ)
          (fun S => ((D.query φ S).value G false : ZMod p)) = sharpSAT φ := by
  obtain ⟨D,hu⟩ := plan_mod Fact.out hrig hn
  exact ⟨D,D.queries,fun _ _ φ => ⟨D.query_bound φ,D.scale_unit hrig hu _,
    D.original_cnf φ hrig hu he⟩⟩

theorem epi_zero (hd : p ∣ Nat.card (MulAut G)) (P : Input) :
    (P.value G true : ZMod p) = 0 := by
  let _ := P.fin
  let _ := pres_fg (Sparse.rels P.words)
  exact Orbit.epi_vanish _ hd

end GroupMaps
end
