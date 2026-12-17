import MathDiscovery.StorageCodeRigidity
import MathDiscovery.TransportSwitch
import MathDiscovery.GroupMaps.Endpoints
import MathDiscovery.GroupMaps.Easy

/-!
# Cross-Paper Unification Theorems Across Programs 1, 2, 3, and 4

Pure-axiom Lean 4 formalization establishing three concrete, transferable cross-program
unification theorems (zero `sorry`, zero `admit`, zero `native_decide`, zero `Exploration/`
imports, and ZERO modifications to any frozen module):

## Headline Theorems

### Section 1 & 2 — Theorem 1 (Program 1 × Program 3: Noisy Graph Storage Capacity & Coercive Graph Recovery Energy)
- `noisy_minimizing_pair_entropy_bound`: On **any** finite simple triangle-free graph `(V, adj)`
  with a nonedge, minimum degree `δ`, and every nonedge `{u, v}` satisfying
  `|N(u) \ N(v)| ≥ 2` or `|N(v) \ N(u)| ≥ 2` (NO vertex-transitivity required!), for **every**
  probability distribution `P : FinDist (V → Q)` (no zero-error assumption!), there exists a
  nonedge `(u, v)` such that
  $$H(X_V) \le (|V| - \delta - 1)\log |Q| + H(X_v \mid X_{N(v)}) + \sum_{x \in N(u)} H(X_x \mid X_{N(x)}) \le (|V| - \delta - 1)\log |Q| + D_G(P).$$
- `noisy_vertex_transitive_sharp_bound` & `noisy_vertex_transitive_sharp_at_uniform`: If in
  addition `Aut(G)` acts transitively on `V` (`k`-regular), averaging over `Aut(G)` proves
  $$H(X_V) \le (|V| - k - 1)\log |Q| + \frac{k + 1}{|V|} D_G(P),$$
  which is **exact** at both the deterministic optimum (`D_G = 0`, achieved on optimal codes such
  as Clebsch, Higman–Sims, `Γ_m`) and the fully noisy uniform i.i.d. endpoint (`D_G = |V| log |Q|`).
- `graph_recovery_energy_coercive`: For the Unweighted Graph Recovery Energy
  $$J_G(P) := ((|V| - k - 1)\log |Q| - H(X_V)) + D_G(P),$$
  proves strict coercivity
  $$J_G(P) \ge \left(1 - \frac{k + 1}{|V|}\right) D_G(P) \ge 0$$
  (with `1 - (k + 1) / |V| > 0` automatic from having a nonedge!) and the **exact zero-set
  characterization**: `J_G(P) = 0` iff `supp(P)` is an exact locally recoverable storage code
  of optimal cardinality `|Q| ^ (|V| - k - 1)` AND `P` is uniform on `supp(P)`.
- `noisy_lp_certificate_lifting`: Any `Aut(G)`-invariant gain + submodularity + upper LP
  certificate proving `c₀ f(V) ≥ B` on a vertex-transitive graph with total gain weight
  `L_gain = (∑ w_i |J_i|) / c₀` automatically lifts to the noisy converse
  $$H(X_V) \le (|V| - B / c_0)\log |Q| + \frac{L_{\text{gain}}}{|V|} D_G(P)$$
  and coercivity $J_{G, B/c_0}(P) \ge (1 - L_{\text{gain}} / |V|) D_G(P)$ (yielding exact noisy
  converses for Gewirtz `L_gain = 18`, HoSi `L_gain = 50/3`, and `M₂₂` `L_gain = 716/27`).

### Section 3 — Theorem 2 (Program 1 × Program 3 × Program 4: Clebsch Recovery Energy Zero-Set & Switch-Law Rigidity)
- `clebsch_recovery_energy_coercive`: `J_Clebsch(P) ≥ (5/8) D_Clebsch(P) ≥ 0` for all `P`.
- `clebsch_zero_energy_iff_abelian_group`: `J_Clebsch(P) = 0` iff `P` is uniform on a code
  coordinatewise equivalent to `clebschGroupCode G` for some finite abelian group `G` on `Q`.
- `clebsch_zero_energy_support_satisfies_switchLaw` & `clebsch_zero_energy_satisfies_switchLaw`:
  Every zero-energy Clebsch distribution's support (and in particular every optimal Clebsch storage
  code) automatically satisfies Program 4's global Switch Law (`AnswerCounts.Local` across all
  finite linked/pinned diagrams).

### Section 4 — Theorem 3 (Program 2 × Program 4: Uniform Switch-Law Characterization of the Group Homomorphism Complexity Boundary)
- `group_table_switchLaw_iff_comm`: For **every** finite group `G`, its multiplication-table
  observation system `R_G = {(a, b, a * b)}` satisfies Program 4's Switch Law iff `R_G` admits a
  compatible left loop (`AnswerTransport.Transport`) iff `G` is abelian (`∀ a b, a * b = b * a`).
- `nonabelian_group_table_uniform_4copy_obstruction`: For **every** non-abelian finite group `G`,
  an explicit **zero-pin 4-copy** (`I = Fin 4`, 4 same-column links) conjugation diagram on `R_G`
  explicitly violates `AnswerCounts.Local` with exact partner sets equal to conjugacy classes
  `conjClassFinset G b` (cardinality `1` at `b = 1` vs. `|b^G| ≥ 2` at any non-central `b`).
- `group_table_switchLaw_complexity_dichotomy`: Direct formal bridge composing Theorem 3 with
  frozen `GroupMaps.Easy.abelian`, `GroupMaps.Endpoints.onto_reduction`, and
  `GroupMaps.Endpoints.exact`: Switch Law holds on `R_G` ⇒ polynomial-size finite row solver for
  all six homomorphism/epimorphism problems; Switch Law fails on `R_G` (even on our 4-copy
  diagram) ⇒ NP-hardness reduction for `Epi` AND `#P`-hardness reduction for `#Hom` and `#Epi`.
-/

namespace MathDiscovery.FlagshipEnhancements.CrossPaperBridge

open Finset BigOperators
open MathDiscovery.InformationGeometryCore
open MathDiscovery.CausalPolymatroidZigZag
open MathDiscovery.StorageCodeRigidity

/-! ## Section 1: Finite Probability Entropy & Noisy Dual Polymatroid Toolkit -/

section EntropyToolkit

variable {V Q Ω : Type*}

/-- Coordinate evaluation variable `X_v(c) = c v` on `V → Q`. -/
def coordVar (v : V) (c : V → Q) : Q := c v

/-- Support finset of a finite probability distribution `P : FinDist Ω`. -/
noncomputable def distSupport [Fintype Ω] [DecidableEq Ω] (P : FinDist Ω) : Finset Ω :=
  Finset.univ.filter (fun ω : Ω => P.p ω ≠ 0)

lemma mem_distSupport [Fintype Ω] [DecidableEq Ω] (P : FinDist Ω) (ω : Ω) :
    ω ∈ distSupport P ↔ P.p ω ≠ 0 := by
  simp [distSupport]

lemma distSupport_nonempty [Fintype Ω] [DecidableEq Ω] (P : FinDist Ω) :
    (distSupport P).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hzero : ∀ ω : Ω, P.p ω = 0 := by
    intro ω
    by_contra hne
    have hmem : ω ∈ distSupport P := (mem_distSupport P ω).mpr hne
    rw [h] at hmem
    exact Finset.notMem_empty ω hmem
  have hsum : ∑ ω : Ω, P.p ω = 0 := Finset.sum_eq_zero (fun ω _ => hzero ω)
  linarith [P.sum_one]

/-- Uniformity of `P` on its support finset `distSupport P`. -/
def IsUniformOnSupport [Fintype Ω] [DecidableEq Ω] (P : FinDist Ω) : Prop :=
  ∀ ω ∈ distSupport P, P.p ω = (1 : ℝ) / ((distSupport P).card : ℝ)

/-- Subset Shannon entropy `H(X_S)` (in nats) for a distribution `P : FinDist (V → Q)`. -/
noncomputable def subsetEnt [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    (P : FinDist (V → Q)) (S : Finset V) : ℝ :=
  P.H (restrictX (coordVar (V := V) (Q := Q)) S)

/-- Open in-neighborhood `N(x) = {y | adj y x}` (equals open neighborhood for symmetric `adj`). -/
def nbrs [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (x : V) : Finset V :=
  Finset.univ.filter (fun y : V => adj y x)

lemma mem_nbrs [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (x y : V) :
    y ∈ nbrs adj x ↔ adj y x := by
  simp [nbrs]

/-- Local conditional recovery entropy `ε_x(P) := H(X_x | X_{N(x)})` (in nats). -/
noncomputable def localRecoveryEnt [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    (adj : V → V → Prop) [DecidableRel adj] (P : FinDist (V → Q)) (x : V) : ℝ :=
  P.H_cond (coordVar x) (restrictX (coordVar (V := V) (Q := Q)) (nbrs adj x))

/-- Total local recovery entropy `D_G(P) := ∑_{x ∈ V} H(X_x | X_{N(x)})`. -/
noncomputable def totalRecoveryEnt [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    (adj : V → V → Prop) [DecidableRel adj] (P : FinDist (V → Q)) : ℝ :=
  ∑ x : V, localRecoveryEnt adj P x

/-- Dual submodular redundancy function `F(S) = |S| log |Q| + H(X_{V \ S}) - H(X_V)`. -/
noncomputable def dualDistPolymatroid [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    (P : FinDist (V → Q)) (S : Finset V) : ℝ :=
  (S.card : ℝ) * Real.log (Fintype.card Q : ℝ) +
    subsetEnt P (Finset.univ \ S) - subsetEnt P Finset.univ

/-- Unweighted Graph Recovery Energy `J_{G, r}(P) := (r log |Q| - H(X_V)) + D_G(P)`. -/
noncomputable def graphRecoveryEnergy [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    (adj : V → V → Prop) [DecidableRel adj] (r : ℝ) (P : FinDist (V → Q)) : ℝ :=
  (r * Real.log (Fintype.card Q : ℝ) - subsetEnt P Finset.univ) + totalRecoveryEnt adj P

/-- A code `C ⊆ (V → Q)` is locally recoverable on `(V, adj)` if every vertex symbol is
uniquely determined by its neighbors' symbols across all codewords in `C`. -/
def IsRecoverableCode (adj : V → V → Prop) (C : Finset (V → Q)) : Prop :=
  ∀ x : V, ∀ c₁ ∈ C, ∀ c₂ ∈ C, (∀ y : V, adj y x → c₁ y = c₂ y) → c₁ x = c₂ x

/-- Uniform distribution on a nonempty code `C ⊆ (V → Q)`, viewed directly as a `FinDist (V → Q)`. -/
noncomputable def uniformCodeDist [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    (C : Finset (V → Q)) (hC : C.Nonempty) : FinDist (V → Q) where
  p c := if c ∈ C then (1 : ℝ) / (C.card : ℝ) else 0
  nonneg c := by split_ifs <;> positivity
  sum_one := by
    have hpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hC.card_pos
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : Finset.univ.filter (fun c : V → Q => c ∈ C) = C := by
      ext c; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    field_simp [hpos.ne']

lemma distSupport_uniformCodeDist [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    (C : Finset (V → Q)) (hC : C.Nonempty) :
    distSupport (uniformCodeDist C hC) = C := by
  have hpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hC.card_pos
  ext c
  simp only [mem_distSupport, uniformCodeDist]
  by_cases hc : c ∈ C
  · simp [hc, hpos.ne']
  · simp [hc]

lemma isUniformOnSupport_uniformCodeDist [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    (C : Finset (V → Q)) (hC : C.Nonempty) :
    IsUniformOnSupport (uniformCodeDist C hC) := by
  intro c hc
  rw [distSupport_uniformCodeDist C hC] at hc ⊢
  simp [uniformCodeDist, hc]

lemma subsetEnt_univ [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    (P : FinDist (V → Q)) :
    subsetEnt P Finset.univ = P.ent := by
  unfold subsetEnt
  have hinj : Function.Injective (restrictX (coordVar (V := V) (Q := Q)) Finset.univ) := by
    intro c₁ c₂ h
    funext v
    exact congrFun h ⟨v, Finset.mem_univ v⟩
  have h1 : P.H (restrictX (coordVar (V := V) (Q := Q)) Finset.univ) = P.H id := by
    have hcomp : restrictX (coordVar (V := V) (Q := Q)) Finset.univ =
        restrictX (coordVar (V := V) (Q := Q)) Finset.univ ∘ id := rfl
    rw [hcomp]
    exact FinDist.H_comp_injective P id _ hinj
  have hid : P.H id = P.ent := by
    unfold FinDist.H FinDist.ent
    refine Finset.sum_congr rfl fun c _ => congrArg Real.negMulLog ?_
    simp [FinDist.map]
  rw [h1, hid]

lemma localRecoveryEnt_nonneg [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    (adj : V → V → Prop) [DecidableRel adj] (P : FinDist (V → Q)) (x : V) :
    0 ≤ localRecoveryEnt adj P x :=
  FinDist.H_cond_nonneg P _ _

lemma totalRecoveryEnt_nonneg [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    (adj : V → V → Prop) [DecidableRel adj] (P : FinDist (V → Q)) :
    0 ≤ totalRecoveryEnt adj P :=
  Finset.sum_nonneg fun x _ => localRecoveryEnt_nonneg adj P x

lemma localRecoveryEnt_eq_sub [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    (adj : V → V → Prop) [DecidableRel adj] (hirr : ∀ x : V, ¬ adj x x)
    (P : FinDist (V → Q)) (x : V) :
    localRecoveryEnt adj P x =
      subsetEnt P (insert x (nbrs adj x)) - subsetEnt P (nbrs adj x) := by
  unfold localRecoveryEnt subsetEnt FinDist.H_cond
  congr 1
  have hxnot : x ∉ nbrs adj x := by simp [nbrs, hirr x]
  let e : Q × (∀ _ : nbrs adj x, Q) ≃ (∀ _ : (insert x (nbrs adj x) : Finset V), Q) :=
    { toFun := fun p ⟨v, hv⟩ =>
        if hvx : v = x then p.1
        else p.2 ⟨v, (Finset.mem_insert.mp hv).resolve_left hvx⟩
      invFun := fun f =>
        (f ⟨x, Finset.mem_insert_self x _⟩,
         fun ⟨v, hv⟩ => f ⟨v, Finset.mem_insert_of_mem hv⟩)
      left_inv := fun ⟨q, f⟩ => by
        apply Prod.ext
        · simp
        · funext ⟨v, hv⟩
          have hvx : v ≠ x := fun h => hxnot (h ▸ hv)
          simp [hvx]
      right_inv := fun f => by
        funext ⟨v, hv⟩
        by_cases hvx : v = x
        · subst hvx; simp
        · simp [hvx] }
  have hcomp : restrictX (coordVar (V := V) (Q := Q)) (insert x (nbrs adj x)) =
      e ∘ (fun c => (coordVar x c, restrictX (coordVar (V := V) (Q := Q)) (nbrs adj x) c)) := by
    funext c ⟨v, hv⟩
    by_cases hvx : v = x
    · subst hvx; simp [e, restrictX, coordVar]
    · simp [e, hvx, restrictX, coordVar]
  rw [hcomp]
  exact (FinDist.H_comp_injective P _ e e.injective).symm

/-- Exact zero conditional entropy characterization: `H(f | g) = 0` iff `f` is a deterministic
function of `g` on the support of `P`. -/
lemma H_cond_eq_zero_iff {α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (P : FinDist Ω) (f : Ω → α) (g : Ω → β) :
    P.H_cond f g = 0 ↔
      ∀ ω₁ ω₂ : Ω, P.p ω₁ ≠ 0 → P.p ω₂ ≠ 0 → g ω₁ = g ω₂ → f ω₁ = f ω₂ := by
  have hcmi_eq : P.CMI f f g = P.H_cond f g := by
    unfold FinDist.CMI
    have hzero : P.H_cond f (fun ω => (f ω, g ω)) = 0 := by
      unfold FinDist.H_cond
      let e : α × β → α × (α × β) := fun p => (p.1, (p.1, p.2))
      have he : Function.Injective e := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
        simp only [e, Prod.mk.injEq] at h
        exact Prod.ext h.1 h.2.2
      have hcomp : (fun ω => (f ω, (f ω, g ω))) = e ∘ (fun ω => (f ω, g ω)) := rfl
      rw [hcomp, FinDist.H_comp_injective P _ e he, sub_self]
    rw [hzero, sub_zero]
  rw [← hcmi_eq, P.CMI_eq_zero_iff]
  constructor
  · intro h ω₁ ω₂ h1 h2 hg
    by_contra hne
    have hp1 : 0 < P.p ω₁ := lt_of_le_of_ne (P.nonneg ω₁) (Ne.symm h1)
    have hp2 : 0 < P.p ω₂ := lt_of_le_of_ne (P.nonneg ω₂) (Ne.symm h2)
    have hfg1 : 0 < P.prob (fun ω => (f ω, g ω)) (f ω₁, g ω₁) :=
      (P.prob_pos_iff _ _).mpr ⟨ω₁, rfl, hp1⟩
    have hfg2 : 0 < P.prob (fun ω => (f ω, g ω)) (f ω₂, g ω₁) :=
      (P.prob_pos_iff _ _).mpr ⟨ω₂, Prod.ext rfl hg.symm, hp2⟩
    have hleft : P.prob (fun ω => (f ω, (f ω, g ω))) (f ω₁, (f ω₂, g ω₁)) = 0 := by
      rw [P.prob_eq_zero_iff]
      intro ω hω
      have h1' : f ω = f ω₁ := (Prod.mk.inj hω).1
      have h2' : f ω = f ω₂ := (Prod.mk.inj (Prod.mk.inj hω).2).1
      exact absurd (h1'.symm.trans h2') hne
    have hmul := h (f ω₁) (f ω₂) (g ω₁)
    rw [hleft, zero_mul] at hmul
    have hpos : 0 < P.prob (fun ω => (f ω, g ω)) (f ω₁, g ω₁) *
        P.prob (fun ω => (f ω, g ω)) (f ω₂, g ω₁) := mul_pos hfg1 hfg2
    linarith
  · intro hdet a₁ a₂ b
    by_cases h12 : a₁ = a₂
    · subst h12
      have hdiag : P.prob (fun ω => (f ω, (f ω, g ω))) (a₁, (a₁, b)) =
          P.prob (fun ω => (f ω, g ω)) (a₁, b) := by
        simp only [FinDist.prob, FinDist.map]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hfg : f ω = a₁ ∧ g ω = b
        · simp [hfg.1, hfg.2]
        · simp [hfg]
      rw [hdiag]
      by_cases hp : P.prob (fun ω => (f ω, g ω)) (a₁, b) = 0
      · simp [hp]
      · have hpos : 0 < P.prob (fun ω => (f ω, g ω)) (a₁, b) :=
          lt_of_le_of_ne (P.prob_nonneg _ _) (Ne.symm hp)
        obtain ⟨ω₀, hω₀, hp₀⟩ := (P.prob_pos_iff _ _).mp hpos
        have hf₀ : f ω₀ = a₁ := (Prod.mk.inj hω₀).1
        have hg₀ : g ω₀ = b := (Prod.mk.inj hω₀).2
        have hgb : P.prob g b = P.prob (fun ω => (f ω, g ω)) (a₁, b) := by
          simp only [FinDist.prob, FinDist.map]
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases hωp : P.p ω = 0
          · simp [hωp]
          · by_cases hg : g ω = b
            · have hf : f ω = a₁ := (hdet ω ω₀ hωp hp₀.ne' (hg.trans hg₀.symm)).trans hf₀
              simp [hg, hf]
            · simp [hg]
        rw [hgb]
    · have hleft : P.prob (fun ω => (f ω, (f ω, g ω))) (a₁, (a₂, b)) = 0 := by
        rw [P.prob_eq_zero_iff]
        intro ω hω
        have h1' : f ω = a₁ := (Prod.mk.inj hω).1
        have h2' : f ω = a₂ := (Prod.mk.inj (Prod.mk.inj hω).2).1
        exact absurd (h1'.symm.trans h2') h12
      rw [hleft, zero_mul]
      by_cases hp1 : P.prob (fun ω => (f ω, g ω)) (a₁, b) = 0
      · rw [hp1, zero_mul]
      · have hpos1 : 0 < P.prob (fun ω => (f ω, g ω)) (a₁, b) :=
          lt_of_le_of_ne (P.prob_nonneg _ _) (Ne.symm hp1)
        obtain ⟨ω₁, hω₁, hpp1⟩ := (P.prob_pos_iff _ _).mp hpos1
        have hp2 : P.prob (fun ω => (f ω, g ω)) (a₂, b) = 0 := by
          rw [P.prob_eq_zero_iff]
          intro ω₂ hω₂
          by_contra hpp2
          have heq := hdet ω₁ ω₂ hpp1.ne' hpp2
            ((Prod.mk.inj hω₁).2.trans (Prod.mk.inj hω₂).2.symm)
          exact h12 (((Prod.mk.inj hω₁).1).symm.trans (heq.trans (Prod.mk.inj hω₂).1))
        rw [hp2, mul_zero]

/-- Vanishing total local recovery entropy is equivalent to exact local recoverability of `supp(P)`. -/
lemma totalRecoveryEnt_eq_zero_iff [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    (adj : V → V → Prop) [DecidableRel adj] (P : FinDist (V → Q)) :
    totalRecoveryEnt adj P = 0 ↔ IsRecoverableCode adj (distSupport P) := by
  unfold totalRecoveryEnt IsRecoverableCode
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ => localRecoveryEnt_nonneg adj P x)]
  constructor
  · intro h x c₁ hc₁ c₂ hc₂ hnbr
    have hx := (H_cond_eq_zero_iff P _ _).mp (h x (Finset.mem_univ x))
    refine hx c₁ c₂ ((mem_distSupport P c₁).mp hc₁) ((mem_distSupport P c₂).mp hc₂) ?_
    funext ⟨y, hy⟩
    exact hnbr y ((mem_nbrs adj x y).mp hy)
  · intro h x _
    unfold localRecoveryEnt
    rw [H_cond_eq_zero_iff]
    intro c₁ c₂ h1 h2 hres
    refine h x c₁ ((mem_distSupport P c₁).mpr h1) c₂ ((mem_distSupport P c₂).mpr h2) ?_
    intro y hy
    exact congrFun hres ⟨y, (mem_nbrs adj x y).mpr hy⟩

/-- Exact maximum-entropy characterization on the support of `P`:
`P.ent ≤ log |supp(P)|`, with equality iff `P` is uniform on `supp(P)`. -/
lemma ent_le_log_support_and_eq_iff [Fintype Ω] [DecidableEq Ω] (P : FinDist Ω) :
    P.ent ≤ Real.log ((distSupport P).card : ℝ) ∧
      (P.ent = Real.log ((distSupport P).card : ℝ) ↔ IsUniformOnSupport P) := by
  let S := distSupport P
  have hSne : S.Nonempty := distSupport_nonempty P
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSne.card_pos
  let p' : ↥S → ℝ := fun x => P.p x.1
  let q' : ↥S → ℝ := fun _ => (1 : ℝ) / (S.card : ℝ)
  have hp_sum : ∑ x : ↥S, p' x = 1 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach S (fun ω => P.p ω)]
    have hsplit : ∑ ω ∈ S, P.p ω = ∑ ω : Ω, P.p ω := by
      refine Finset.sum_subset (Finset.subset_univ S) (fun ω _ hω => ?_)
      by_contra hne
      exact hω ((mem_distSupport P ω).mpr hne)
    rw [hsplit, P.sum_one]
  have hq_sum : ∑ x : ↥S, q' x = 1 := by
    simp only [q', Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    field_simp [hScard_pos.ne']
  have hkl := FinDist.kl_nonneg_and_eq_zero_iff p' q'
    (fun x => P.nonneg x.1)
    (fun _ => by positivity)
    (hp_sum.trans hq_sum.symm)
    (fun _ _ => by positivity)
  have hkl_eq : ∑ x : ↥S, FinDist.klTerm (p' x) (q' x) = Real.log (S.card : ℝ) - P.ent := by
    have hterm : ∀ x : ↥S, FinDist.klTerm (p' x) (q' x) =
        p' x * Real.log (S.card : ℝ) - Real.negMulLog (p' x) := by
      intro x
      have hxpos : 0 < p' x :=
        lt_of_le_of_ne (P.nonneg x.1) (Ne.symm ((mem_distSupport P x.1).mp x.2))
      simp only [FinDist.klTerm, not_le.mpr hxpos, ↓reduceIte, q', one_div, div_inv_eq_mul,
        Real.log_mul hxpos.ne' hScard_pos.ne', Real.negMulLog]
      ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    congr 1
    rw [Finset.univ_eq_attach, Finset.sum_attach S (fun ω => Real.negMulLog (P.p ω))]
    unfold FinDist.ent
    refine Finset.sum_subset (Finset.subset_univ S) (fun ω _ hω => ?_)
    have hzero : P.p ω = 0 := by
      by_contra hne
      exact hω ((mem_distSupport P ω).mpr hne)
    simp [hzero]
  rw [hkl_eq] at hkl
  refine ⟨by linarith [hkl.1], ?_⟩
  constructor
  · intro heq ω hω
    have hz : Real.log (S.card : ℝ) - P.ent = 0 := by linarith
    exact hkl.2.mp hz ⟨ω, hω⟩
  · intro hunif
    have hz : Real.log (S.card : ℝ) - P.ent = 0 := hkl.2.mpr (fun x => hunif x.1 x.2)
    linarith

/-- Complete polymatroid and noisy-gain specification of `dualDistPolymatroid P` for ANY
distribution `P : FinDist (V → Q)` on ANY irreflexive graph `(V, adj)`. -/
lemma dualDistPolymatroid_spec
    [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (adj : V → V → Prop) [DecidableRel adj] (hirr : ∀ x : V, ¬ adj x x)
    (P : FinDist (V → Q)) :
    let F := dualDistPolymatroid P
    let R := Real.log (Fintype.card Q : ℝ)
    IsPolymatroid F ∧
    F Finset.univ = (Fintype.card V : ℝ) * R - subsetEnt P Finset.univ ∧
    (∀ (x : V) (S : Finset V), F (insert x S) ≤ F S + R) ∧
    (∀ (x : V) (S : Finset V), x ∉ S → (∀ y ∈ S, ¬ adj y x) →
      R - localRecoveryEnt adj P x ≤ F (insert x S) - F S) := by
  classical
  let X : ∀ _ : V, (V → Q) → Q := coordVar
  let H : Finset V → ℝ := subsetEnt P
  let F : Finset V → ℝ := dualDistPolymatroid P
  let R : ℝ := Real.log (Fintype.card Q : ℝ)
  obtain ⟨hH_poly, _, hH_unit, _⟩ := rvRestrictEntropy_isPolymatroid P X
  have hH_add_le : ∀ (A D : Finset V), H (A ∪ D) ≤ H A + (D.card : ℝ) * R := by
    intro A D
    induction D using Finset.induction with
    | empty => simp
    | @insert a D' ha ih =>
      have h1 : A ∪ insert a D' = insert a (A ∪ D') := by ext x; simp
      rw [h1, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      have hstep : H (insert a (A ∪ D')) ≤ H (A ∪ D') + R := hH_unit a (A ∪ D')
      linarith
  have hF_poly : IsPolymatroid F := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [F, dualDistPolymatroid]
      rw [Finset.card_empty, Finset.sdiff_empty]
      simp
    · intro A B hAB
      dsimp only [F, dualDistPolymatroid]
      have hsplit : Finset.univ \ A = (Finset.univ \ B) ∪ (B \ A) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases hxB : x ∈ B
        · simp [hxB]
        · have hxA : x ∉ A := fun h => hxB (hAB h)
          simp [hxB, hxA]
      have hsub := hH_add_le (Finset.univ \ B) (B \ A)
      rw [← hsplit] at hsub
      have hcard : ((B \ A).card : ℝ) = (B.card : ℝ) - (A.card : ℝ) := by
        rw [Finset.card_sdiff_of_subset hAB, Nat.cast_sub (Finset.card_le_card hAB)]
      dsimp only [H, R] at hsub
      rw [hcard] at hsub
      linarith
    · intro A B
      dsimp only [F, dualDistPolymatroid]
      have hcu : Finset.univ \ (A ∪ B) = (Finset.univ \ A) ∩ (Finset.univ \ B) := by
        ext x; simp
      have hci : Finset.univ \ (A ∩ B) = (Finset.univ \ A) ∪ (Finset.univ \ B) := by
        ext x; simp; tauto
      have hcard : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
        exact_mod_cast Finset.card_union_add_card_inter A B
      have hsm := hH_poly.submod (Finset.univ \ A) (Finset.univ \ B)
      have hcard_mul : ((A ∪ B).card : ℝ) * Real.log (Fintype.card Q : ℝ) +
          ((A ∩ B).card : ℝ) * Real.log (Fintype.card Q : ℝ) =
          (A.card : ℝ) * Real.log (Fintype.card Q : ℝ) +
          (B.card : ℝ) * Real.log (Fintype.card Q : ℝ) := by
        linear_combination hcard * Real.log (Fintype.card Q : ℝ)
      rw [hcu, hci]
      dsimp only [subsetEnt]
      linarith
  have hF_univ : F Finset.univ = (Fintype.card V : ℝ) * R - subsetEnt P Finset.univ := by
    dsimp only [F, dualDistPolymatroid, R]
    rw [Finset.card_univ, Finset.sdiff_self]
    have hempty : subsetEnt P ∅ = 0 := hH_poly.empty_eq
    rw [hempty, add_zero]
  have hF_unit : ∀ (x : V) (S : Finset V), F (insert x S) ≤ F S + R := by
    intro x S
    dsimp only [F, dualDistPolymatroid, R]
    have hsub : Finset.univ \ insert x S ⊆ Finset.univ \ S :=
      Finset.sdiff_subset_sdiff (Subset.refl _) (Finset.subset_insert x S)
    have hHmono : subsetEnt P (Finset.univ \ insert x S) ≤ subsetEnt P (Finset.univ \ S) :=
      hH_poly.mono hsub
    have hRnn : 0 ≤ Real.log (Fintype.card Q : ℝ) := by
      apply Real.log_nonneg
      exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := Q))
    by_cases hxS : x ∈ S
    · rw [Finset.insert_eq_of_mem hxS]; linarith
    · rw [Finset.card_insert_of_notMem hxS, Nat.cast_add, Nat.cast_one]; linarith
  have hF_gain : ∀ (x : V) (S : Finset V), x ∉ S → (∀ y ∈ S, ¬ adj y x) →
      R - localRecoveryEnt adj P x ≤ F (insert x S) - F S := by
    intro x S hxS hno
    dsimp only [F, dualDistPolymatroid, R]
    rw [localRecoveryEnt_eq_sub adj hirr P x, Finset.card_insert_of_notMem hxS,
      Nat.cast_add, Nat.cast_one]
    have hcomp : Finset.univ \ S = insert x (Finset.univ \ insert x S) := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hyx : y = x
      · subst hyx; simp [hxS]
      · simp [hyx]
    have hnbr_sub : nbrs adj x ⊆ Finset.univ \ insert x S := by
      intro y hy
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, fun hmem => ?_⟩
      rcases Finset.mem_insert.mp hmem with rfl | hyS
      · exact hirr y ((mem_nbrs adj y y).mp hy)
      · exact hno y hyS ((mem_nbrs adj x y).mp hy)
    have hmarg : subsetEnt P (insert x (Finset.univ \ insert x S)) -
        subsetEnt P (Finset.univ \ insert x S) ≤
        subsetEnt P (insert x (nbrs adj x)) - subsetEnt P (nbrs adj x) :=
      hH_poly.marginal_anti hnbr_sub (by simp)
    rw [hcomp]
    linarith
  exact ⟨hF_poly, hF_univ, hF_unit, hF_gain⟩

/-- Inductive set-gain lemma for any polymatroid `F` with single-vertex non-neighbor gain `w`:
adjoining an independent set `J` disjoint from `S` with no edges to `S` adds at least `∑_{x ∈ J} w x`. -/
lemma polymatroid_set_gain [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (F : Finset V → ℝ) (w : V → ℝ)
    (hgain : ∀ (x : V) (S : Finset V), x ∉ S → (∀ y ∈ S, ¬ adj y x) →
      w x ≤ F (insert x S) - F S)
    (S J : Finset V) (hdisj : Disjoint S J)
    (hno : ∀ x ∈ J, ∀ y ∈ S ∪ J, ¬ adj y x) :
    ∑ x ∈ J, w x ≤ F (S ∪ J) - F S := by
  induction J using Finset.induction with
  | empty => simp
  | @insert a J' ha ih =>
    have hdisj' : Disjoint S J' := Disjoint.mono_right (Finset.subset_insert a J') hdisj
    have hno' : ∀ x ∈ J', ∀ y ∈ S ∪ J', ¬ adj y x := fun x hx y hy =>
      hno x (Finset.mem_insert_of_mem hx) y
        (Finset.union_subset_union_right (Finset.subset_insert a J') hy)
    have hIH := ih hdisj' hno'
    have haS : a ∉ S := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self a J')
    have haSJ' : a ∉ S ∪ J' := by
      simp only [Finset.mem_union, not_or]; exact ⟨haS, ha⟩
    have hno_a : ∀ y ∈ S ∪ J', ¬ adj y a := fun y hy =>
      hno a (Finset.mem_insert_self a J') y
        (Finset.union_subset_union_right (Finset.subset_insert a J') hy)
    have hstep := hgain a (S ∪ J') haSJ' hno_a
    have hunion : S ∪ insert a J' = insert a (S ∪ J') := by ext x; simp
    rw [hunion, Finset.sum_insert ha]
    linarith

/-- Automorphism-averaged single-vertex noisy gain on a vertex-transitive graph. -/
lemma graphAutAvg_noisy_gain [Fintype V] [DecidableEq V] [Nonempty V]
    (adj : V → V → Prop)
    (htrans : ∀ u v : V, ∃ σ : GraphAut adj, σ.1 u = v)
    (F : Finset V → ℝ) (R : ℝ) (ε : V → ℝ)
    (hgain : ∀ (x : V) (S : Finset V), x ∉ S → (∀ y ∈ S, ¬ adj y x) →
      R - ε x ≤ F (insert x S) - F S)
    (x : V) (S : Finset V) (hxS : x ∉ S) (hno : ∀ y ∈ S, ¬ adj y x) :
    R - (∑ y : V, ε y) / (Fintype.card V : ℝ) ≤
      graphAutAvg adj F (insert x S) - graphAutAvg adj F S := by
  have hAutPos : (0 : ℝ) < (Fintype.card (GraphAut adj) : ℝ) := graphAut_card_pos adj
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  let epsAvg : V → ℝ := fun u =>
    (∑ σ : GraphAut adj, ε (σ.1 u)) / (Fintype.card (GraphAut adj) : ℝ)
  have heps_inv : ∀ (τ : GraphAut adj) (u : V), epsAvg (τ.1 u) = epsAvg u := by
    intro τ u
    dsimp only [epsAvg]
    congr 1
    exact Fintype.sum_equiv (graphAutMulRightEquiv τ) _ _ (fun σ => rfl)
  have heps_const : ∀ u v : V, epsAvg u = epsAvg v := by
    intro u v
    obtain ⟨τ, hτ⟩ := htrans u v
    rw [← hτ]
    exact (heps_inv τ u).symm
  have heps_sum : ∑ u : V, epsAvg u = ∑ y : V, ε y := by
    dsimp only [epsAvg]
    rw [← Finset.sum_div, Finset.sum_comm]
    have hinner : ∀ σ : GraphAut adj, ∑ u : V, ε (σ.1 u) = ∑ y : V, ε y := fun σ =>
      Fintype.sum_equiv σ.1 (fun u => ε (σ.1 u)) (fun y => ε y) (fun _ => rfl)
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hAutPos.ne']
  have heps_val : epsAvg x = (∑ y : V, ε y) / (Fintype.card V : ℝ) := by
    have h1 : (Fintype.card V : ℝ) * epsAvg x = ∑ u : V, epsAvg u := by
      calc (Fintype.card V : ℝ) * epsAvg x
          = ∑ _u : V, epsAvg x := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ u : V, epsAvg u := Finset.sum_congr rfl fun u _ => heps_const x u
    rw [h1.symm] at heps_sum
    exact (eq_div_iff hVpos.ne').mpr (by linarith)
  rw [← heps_val]
  unfold graphAutAvg
  dsimp only [epsAvg]
  rw [← sub_div]
  have hsum_le :
      (Fintype.card (GraphAut adj) : ℝ) * R - ∑ σ : GraphAut adj, ε (σ.1 x) ≤
        (∑ σ : GraphAut adj, F ((insert x S).image σ.1)) -
        (∑ σ : GraphAut adj, F (S.image σ.1)) := by
    rw [← Finset.sum_sub_distrib]
    have hR : (Fintype.card (GraphAut adj) : ℝ) * R = ∑ _σ : GraphAut adj, R := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hR, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [Finset.image_insert]
    refine hgain (σ.1 x) (S.image σ.1) ?_ ?_
    · intro hmem
      obtain ⟨y, hyS, hyx⟩ := Finset.mem_image.mp hmem
      exact hxS (σ.1.injective hyx ▸ hyS)
    · intro z hz
      obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hz
      rw [σ.2 y x]
      exact hno y hyS
  have hdiv := div_le_div_of_nonneg_right hsum_le hAutPos.le
  rw [sub_div, mul_div_cancel_left₀ _ hAutPos.ne'] at hdiv
  exact hdiv

end EntropyToolkit

/-! ## Section 2: Theorem 1 — Noisy Graph Storage Capacity, Coercive Energy & LP Lifting -/

section Theorem1NoisyCapacity

variable {V Q : Type*}

/-- **Core Noisy Minimizing-Pair Polymatroid Lemma (6-Line Book Proof, No Vertex-Transitivity):**
On any finite simple triangle-free graph `(V, adj)` with a nonedge where every nonedge `{u, v}`
satisfies `|N(u) \ N(v)| ≥ 2 ∨ |N(v) \ N(u)| ≥ 2`, for EVERY polymatroid `F : Finset V → ℝ`
and EVERY vertex weight function `w : V → ℝ` satisfying single-vertex non-neighbor gain
`F (insert x S) - F S ≥ w x`, there exists a nonedge `(u, v)` with
`w v + ∑ x ∈ N(u), w x ≤ F Finset.univ`. -/
theorem noisy_minimizing_pair_polymatroid_bound
    [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hsym : ∀ x y : V, adj x y → adj y x)
    (hirr : ∀ x : V, ¬ adj x x)
    (htf : ∀ a b c : V, adj a b → adj b c → ¬ adj a c)
    (hne : ∃ u v : V, u ≠ v ∧ ¬ adj u v)
    (hdiff : ∀ u v : V, u ≠ v → ¬ adj u v →
      2 ≤ (nbrs adj u \ nbrs adj v).card ∨ 2 ≤ (nbrs adj v \ nbrs adj u).card)
    (F : Finset V → ℝ) (hF : IsPolymatroid F) (w : V → ℝ)
    (hgain : ∀ (x : V) (S : Finset V), x ∉ S → (∀ y ∈ S, ¬ adj y x) →
      w x ≤ F (insert x S) - F S) :
    ∃ u v : V, u ≠ v ∧ ¬ adj u v ∧
      w v + ∑ x ∈ nbrs adj u, w x ≤ F Finset.univ := by
  let nonedges : Finset (V × V) := Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ adj p.1 p.2)
  have hne_set : nonedges.Nonempty := by
    obtain ⟨u₀, v₀, h1, h2⟩ := hne
    exact ⟨(u₀, v₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
    Finset.exists_min_image nonedges (fun p => F (nbrs adj p.1 ∪ nbrs adj p.2)) hne_set
  have hp₀_ne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀_mem).2.1
  have hp₀_na : ¬ adj p₀.1 p₀.2 := (Finset.mem_filter.mp hp₀_mem).2.2
  -- Orient `(u, v)` so that `D = N(u) \ N(v)` has cardinality `≥ 2`.
  have horient : ∃ u v : V, u ≠ v ∧ ¬ adj u v ∧
      2 ≤ (nbrs adj u \ nbrs adj v).card ∧
      ∀ p ∈ nonedges, F (nbrs adj u ∪ nbrs adj v) ≤ F (nbrs adj p.1 ∪ nbrs adj p.2) := by
    rcases hdiff p₀.1 p₀.2 hp₀_ne hp₀_na with h1 | h2
    · exact ⟨p₀.1, p₀.2, hp₀_ne, hp₀_na, h1, hp₀_min⟩
    · refine ⟨p₀.2, p₀.1, hp₀_ne.symm, fun h => hp₀_na (hsym _ _ h), h2, fun p hp => ?_⟩
      rw [Finset.union_comm]
      exact hp₀_min p hp
  obtain ⟨u, v, huv_ne, huv_na, hD_card, hmin⟩ := horient
  let Nu := nbrs adj u
  let Nv := nbrs adj v
  let D := Nu \ Nv
  let T := Nu ∩ Nv
  let A := (Nu ∪ Nv) \ T
  let B := Finset.univ \ insert v Nv
  -- Pick two distinct vertices `y, z ∈ D`.
  have hD_one_lt : 1 < D.card := by dsimp only [D, Nu, Nv]; omega
  obtain ⟨y, hyD, z, hzD, hyz_ne⟩ := Finset.one_lt_card.mp hD_one_lt
  have hyNu : y ∈ Nu := (Finset.mem_sdiff.mp hyD).1
  have hyNotNv : y ∉ Nv := (Finset.mem_sdiff.mp hyD).2
  have hzNu : z ∈ Nu := (Finset.mem_sdiff.mp hzD).1
  have hzNotNv : z ∉ Nv := (Finset.mem_sdiff.mp hzD).2
  -- `N(u)` is independent by triangle-freeness.
  have hNu_indep : ∀ a ∈ Nu, ∀ b ∈ Nu, ¬ adj a b := fun a ha b hb hab =>
    htf a b u hab ((mem_nbrs adj u b).mp hb) ((mem_nbrs adj u a).mp ha)
  -- `(y, z)` is a nonedge.
  have hyz_na : ¬ adj y z := hNu_indep y hyNu z hzNu
  have hyz_mem : (y, z) ∈ nonedges :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz_ne, hyz_na⟩
  -- Key set identities: `A ∩ B = D`, `A ∪ B = univ \ insert v T`, `A ∪ T = Nu ∪ Nv`.
  have hv_notNu : v ∉ Nu := fun h => huv_na (hsym _ _ ((mem_nbrs adj u v).mp h))
  have hv_notNv : v ∉ Nv := fun h => hirr v ((mem_nbrs adj v v).mp h)
  have hAB_inter : A ∩ B = D := by
    ext x
    simp only [A, B, D, T, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_univ, true_and, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨⟨hxU, _⟩, ⟨_, hxNv⟩⟩
      exact ⟨hxU.resolve_right hxNv, hxNv⟩
    · rintro ⟨hxNu, hxNv⟩
      refine ⟨⟨Or.inl hxNu, fun h => hxNv h.2⟩, ⟨fun h => hv_notNu (h ▸ hxNu), hxNv⟩⟩
  have hAB_union : A ∪ B = Finset.univ \ insert v T := by
    ext x
    simp only [A, B, T, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
      Finset.mem_univ, true_and, Finset.mem_insert, not_or]
    constructor
    · rintro (⟨hxU, hxT⟩ | ⟨hxv, hxNv⟩)
      · refine ⟨fun h => ?_, hxT⟩
        subst h
        exact hxU.elim hv_notNu hv_notNv
      · exact ⟨hxv, fun h => hxNv h.2⟩
    · rintro ⟨hxv, hxT⟩
      by_cases hxNv : x ∈ Nv
      · exact Or.inl ⟨Or.inr hxNv, hxT⟩
      · exact Or.inr ⟨hxv, hxNv⟩
  have hAT_union : A ∪ T = Nu ∪ Nv := by
    ext x
    simp only [A, T, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hAT_disj : Disjoint A T := Finset.sdiff_disjoint
  -- Neither `y` nor `z` sees `v` or `T`, so `N(y) ∪ N(z) ⊆ A ∪ B`.
  have hNyz_sub : nbrs adj y ∪ nbrs adj z ⊆ A ∪ B := by
    rw [hAB_union]
    intro w hw
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hmem => ?_⟩
    rcases Finset.mem_union.mp hw with hwy | hwz
    · have hwy' : adj w y := (mem_nbrs adj y w).mp hwy
      rcases Finset.mem_insert.mp hmem with hwv | hwT
      · rw [hwv] at hwy'; exact hyNotNv ((mem_nbrs adj v y).mpr (hsym _ _ hwy'))
      · exact hNu_indep w (Finset.mem_inter.mp hwT).1 y hyNu hwy'
    · have hwz' : adj w z := (mem_nbrs adj z w).mp hwz
      rcases Finset.mem_insert.mp hmem with hwv | hwT
      · rw [hwv] at hwz'; exact hzNotNv ((mem_nbrs adj v z).mpr (hsym _ _ hwz'))
      · exact hNu_indep w (Finset.mem_inter.mp hwT).1 z hzNu hwz'
  -- Step 1: Monotonicity + minimality of `(u, v)`.
  have hstep1 : F (Nu ∪ Nv) ≤ F (A ∪ B) :=
    (hmin (y, z) hyz_mem).trans (hF.mono hNyz_sub)
  -- Step 2: Gain of `T` onto `A` (`T` has no edges to `A ∪ T = Nu ∪ Nv` by triangle-freeness).
  have hT_no : ∀ t ∈ T, ∀ x ∈ A ∪ T, ¬ adj x t := by
    intro t ht x hx hxt
    rw [hAT_union] at hx
    rcases Finset.mem_union.mp hx with hxNu | hxNv
    · exact hNu_indep x hxNu t (Finset.mem_inter.mp ht).1 hxt
    · exact htf x t v hxt ((mem_nbrs adj v t).mp (Finset.mem_inter.mp ht).2)
        ((mem_nbrs adj v x).mp hxNv)
  have hstep2 : ∑ t ∈ T, w t ≤ F (Nu ∪ Nv) - F A := by
    rw [← hAT_union]
    exact polymatroid_set_gain adj F w hgain A T hAT_disj hT_no
  -- Step 3: Gain of `D` onto `∅` (`D ⊆ Nu` is independent).
  have hstep3 : ∑ d ∈ D, w d ≤ F D := by
    have h0 := polymatroid_set_gain adj F w hgain ∅ D (Finset.disjoint_empty_left D)
      (fun d hd x hx => by
        rw [Finset.empty_union] at hx
        exact hNu_indep x (Finset.mem_sdiff.mp hx).1 d (Finset.mem_sdiff.mp hd).1)
    rw [Finset.empty_union, hF.empty_eq, sub_zero] at h0
    exact h0
  -- Step 4: Submodularity on `A` and `B`, splitting `Nu = T ∪ D`.
  have hsubmod := hF.submod A B
  rw [hAB_inter] at hsubmod
  have hTD_disj : Disjoint T D := by
    rw [Finset.disjoint_left]
    intro x hxT hxD
    exact (Finset.mem_sdiff.mp hxD).2 (Finset.mem_inter.mp hxT).2
  have hTD_union : T ∪ D = Nu := by
    ext x
    simp only [T, D, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases h : x ∈ Nv <;> simp [h]
  have hsum_Nu : ∑ x ∈ Nu, w x = (∑ t ∈ T, w t) + ∑ d ∈ D, w d := by
    rw [← hTD_union, Finset.sum_union hTD_disj]
  -- Step 5: Gain of `v` onto `B = univ \ insert v Nv`, then monotonicity `insert v B ⊆ univ`.
  have hv_notB : v ∉ B := by simp [B]
  have hv_noB : ∀ x ∈ B, ¬ adj x v := by
    intro x hx hxv
    have hx_not := (Finset.mem_sdiff.mp hx).2
    exact hx_not (Finset.mem_insert_of_mem ((mem_nbrs adj v x).mpr hxv))
  have hstep5 : w v ≤ F (insert v B) - F B := hgain v B hv_notB hv_noB
  have hmono_univ : F (insert v B) ≤ F Finset.univ := hF.mono (Finset.subset_univ _)
  exact ⟨u, v, huv_ne, huv_na, by linarith⟩

/-- **Theorem 1.1 (General Triangle-Free Noisy Graph Storage Capacity — NO Vertex-Transitivity):**
For ANY finite simple triangle-free graph `(V, adj)` with a nonedge, minimum degree `δ`, and
every nonedge `{u, v}` having `|N(u) \ N(v)| ≥ 2 ∨ |N(v) \ N(u)| ≥ 2`, ANY nonempty finite
alphabet `Q`, and **ANY** probability distribution `P : FinDist (V → Q)`, there exists a nonedge
`(u, v)` such that
`H(X_V) ≤ (|V| - δ - 1) log |Q| + H(X_v | X_{N(v)}) + ∑_{x ∈ N(u)} H(X_x | X_{N(x)})`
`       ≤ (|V| - δ - 1) log |Q| + D_G(P)`. -/
theorem noisy_minimizing_pair_entropy_bound
    [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (adj : V → V → Prop) [DecidableRel adj]
    (hsym : ∀ x y : V, adj x y → adj y x)
    (hirr : ∀ x : V, ¬ adj x x)
    (htf : ∀ a b c : V, adj a b → adj b c → ¬ adj a c)
    (hne : ∃ u v : V, u ≠ v ∧ ¬ adj u v)
    (δ : ℕ) (hdeg : ∀ x : V, δ ≤ (nbrs adj x).card)
    (hdiff : ∀ u v : V, u ≠ v → ¬ adj u v →
      2 ≤ (nbrs adj u \ nbrs adj v).card ∨ 2 ≤ (nbrs adj v \ nbrs adj u).card)
    (P : FinDist (V → Q)) :
    ∃ u v : V, u ≠ v ∧ ¬ adj u v ∧
      subsetEnt P Finset.univ ≤
        ((Fintype.card V : ℝ) - (δ : ℝ) - 1) * Real.log (Fintype.card Q : ℝ) +
          localRecoveryEnt adj P v + ∑ x ∈ nbrs adj u, localRecoveryEnt adj P x ∧
      subsetEnt P Finset.univ ≤
        ((Fintype.card V : ℝ) - (δ : ℝ) - 1) * Real.log (Fintype.card Q : ℝ) +
          totalRecoveryEnt adj P := by
  let R := Real.log (Fintype.card Q : ℝ)
  have hRnn : 0 ≤ R := by
    apply Real.log_nonneg
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := Q))
  obtain ⟨hF_poly, hF_univ, _, hF_gain⟩ := dualDistPolymatroid_spec adj hirr P
  obtain ⟨u, v, huv_ne, huv_na, hbound⟩ :=
    noisy_minimizing_pair_polymatroid_bound adj hsym hirr htf hne hdiff
      (dualDistPolymatroid P) hF_poly (fun x => R - localRecoveryEnt adj P x) hF_gain
  rw [hF_univ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hbound
  have hdeg_u : (δ : ℝ) ≤ ((nbrs adj u).card : ℝ) := by exact_mod_cast hdeg u
  have hdeg_mul : (δ : ℝ) * R ≤ ((nbrs adj u).card : ℝ) * R :=
    mul_le_mul_of_nonneg_right hdeg_u hRnn
  have hv_notNu : v ∉ nbrs adj u := fun h => huv_na (hsym _ _ ((mem_nbrs adj u v).mp h))
  have hsum_le :
      localRecoveryEnt adj P v + ∑ x ∈ nbrs adj u, localRecoveryEnt adj P x ≤
        totalRecoveryEnt adj P := by
    unfold totalRecoveryEnt
    rw [← Finset.sum_insert hv_notNu]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => localRecoveryEnt_nonneg adj P x)
  exact ⟨u, v, huv_ne, huv_na, by linarith, by linarith⟩

/-- **Theorem 1.2a (Sharp Vertex-Transitive Noisy Graph Storage Converse):**
For ANY finite simple triangle-free vertex-transitive `k`-regular graph with a nonedge where
every nonedge satisfies `|N(u) \ N(v)| ≥ 2 ∨ |N(v) \ N(u)| ≥ 2`, and **ANY** distribution
`P : FinDist (V → Q)`:
`H(X_V) ≤ (|V| - k - 1) log |Q| + ((k + 1) / |V|) * D_G(P)`. -/
theorem noisy_vertex_transitive_sharp_bound
    [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (adj : V → V → Prop) [DecidableRel adj]
    (hsym : ∀ x y : V, adj x y → adj y x)
    (hirr : ∀ x : V, ¬ adj x x)
    (htf : ∀ a b c : V, adj a b → adj b c → ¬ adj a c)
    (hne : ∃ u v : V, u ≠ v ∧ ¬ adj u v)
    (htrans : ∀ u v : V, ∃ σ : GraphAut adj, σ.1 u = v)
    (k : ℕ) (hk : ∀ x : V, (nbrs adj x).card = k)
    (hdiff : ∀ u v : V, u ≠ v → ¬ adj u v →
      2 ≤ (nbrs adj u \ nbrs adj v).card ∨ 2 ≤ (nbrs adj v \ nbrs adj u).card)
    (P : FinDist (V → Q)) :
    subsetEnt P Finset.univ ≤
      ((Fintype.card V : ℝ) - (k : ℝ) - 1) * Real.log (Fintype.card Q : ℝ) +
        (((k : ℝ) + 1) / (Fintype.card V : ℝ)) * totalRecoveryEnt adj P := by
  have : Nonempty V := by obtain ⟨u, _, _, _⟩ := hne; exact ⟨u⟩
  let R := Real.log (Fintype.card Q : ℝ)
  let F := dualDistPolymatroid P
  let Favg := graphAutAvg adj F
  obtain ⟨hF_poly, hF_univ, _, hF_gain⟩ := dualDistPolymatroid_spec adj hirr P
  have hFavg_poly : IsPolymatroid Favg := graphAutAvg_isPolymatroid adj hF_poly
  have hFavg_univ : Favg Finset.univ = F Finset.univ := graphAutAvg_univ adj F
  let w0 : ℝ := R - totalRecoveryEnt adj P / (Fintype.card V : ℝ)
  have hFavg_gain : ∀ (x : V) (S : Finset V), x ∉ S → (∀ y ∈ S, ¬ adj y x) →
      w0 ≤ Favg (insert x S) - Favg S :=
    fun x S hxS hno =>
      graphAutAvg_noisy_gain adj htrans F R (localRecoveryEnt adj P) hF_gain x S hxS hno
  obtain ⟨u, v, _, _, hbound⟩ :=
    noisy_minimizing_pair_polymatroid_bound adj hsym hirr htf hne hdiff
      Favg hFavg_poly (fun _ => w0) hFavg_gain
  rw [hFavg_univ, Finset.sum_const, hk u, nsmul_eq_mul] at hbound
  dsimp only [F, w0, R] at hbound
  rw [hF_univ] at hbound
  have hmul : ((k : ℝ) + 1) * (totalRecoveryEnt adj P / (Fintype.card V : ℝ)) =
      (((k : ℝ) + 1) / (Fintype.card V : ℝ)) * totalRecoveryEnt adj P := by ring
  linarith

/-- **Sharpness at the Fully Noisy Endpoint (`ε̄ = 1`):**
For the uniform i.i.d. distribution `P = uniformFinDist (V → Q)` on ANY irreflexive graph,
`H(X_V) = |V| log |Q|` and `D_G(P) = |V| log |Q|`, achieving **exact equality** in
`noisy_vertex_transitive_sharp_bound`! -/
theorem noisy_vertex_transitive_sharp_at_uniform
    [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (adj : V → V → Prop) [DecidableRel adj] (hirr : ∀ x : V, ¬ adj x x)
    (k : ℕ) (hV : 0 < Fintype.card V) :
    let P : FinDist (V → Q) := uniformFinDist (V → Q)
    subsetEnt P Finset.univ = (Fintype.card V : ℝ) * Real.log (Fintype.card Q : ℝ) ∧
    totalRecoveryEnt adj P = (Fintype.card V : ℝ) * Real.log (Fintype.card Q : ℝ) ∧
    subsetEnt P Finset.univ =
      ((Fintype.card V : ℝ) - (k : ℝ) - 1) * Real.log (Fintype.card Q : ℝ) +
        (((k : ℝ) + 1) / (Fintype.card V : ℝ)) * totalRecoveryEnt adj P := by
  let P : FinDist (V → Q) := uniformFinDist (V → Q)
  have hVne : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
  have hH_sub : ∀ S : Finset V, subsetEnt P S = (S.card : ℝ) * Real.log (Fintype.card Q : ℝ) := by
    intro S
    unfold subsetEnt
    -- Every fiber of `restrictX coordVar S` has constant cardinality `|Q|^(|V| - |S|)`.
    have hprob : ∀ y : (∀ _ : S, Q),
        P.prob (restrictX (coordVar (V := V) (Q := Q)) S) y =
          (1 : ℝ) / ((Fintype.card (∀ _ : S, Q) : ℝ)) := by
      intro y
      simp only [FinDist.prob, FinDist.map, P, uniformFinDist]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      let e : { c : V → Q // restrictX (coordVar (V := V) (Q := Q)) S c = y } ≃
          (∀ _ : (Finset.univ \ S : Finset V), Q) :=
        { toFun := fun c ⟨v, _⟩ => c.1 v
          invFun := fun f =>
            ⟨fun v => if hv : v ∈ S then y ⟨v, hv⟩ else f ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩,
             by funext ⟨v, hv⟩; simp [restrictX, coordVar, hv]⟩
          left_inv := fun ⟨c, hc⟩ => by
            apply Subtype.ext; funext v
            by_cases hv : v ∈ S
            · simp only [hv, ↓reduceDIte]; exact (congrFun hc ⟨v, hv⟩).symm
            · simp [hv]
          right_inv := fun f => by
            funext ⟨v, hv⟩
            have hnot : v ∉ S := (Finset.mem_sdiff.mp hv).2
            simp [hnot] }
      have hcard_filt :
          (Finset.univ.filter (fun c : V → Q => restrictX (coordVar (V := V) (Q := Q)) S c = y)).card =
            (Fintype.card Q) ^ (Fintype.card V - S.card) := by
        rw [← Fintype.card_subtype, Fintype.card_congr e]
        simp [Fintype.card_pi]
      rw [hcard_filt]
      have hQpos : (0 : ℝ) < (Fintype.card Q : ℝ) := by exact_mod_cast Fintype.card_pos (α := Q)
      have hcard_le : S.card ≤ Fintype.card V := by
        simpa [Finset.card_univ] using Finset.card_le_univ S
      have hpow_split :
          ((Fintype.card Q : ℝ) ^ (Fintype.card V - S.card)) *
            ((Fintype.card Q : ℝ) ^ S.card) = (Fintype.card Q : ℝ) ^ (Fintype.card V) := by
        rw [← pow_add, Nat.sub_add_cancel hcard_le]
      simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        Nat.cast_pow]
      have hpow1 : (Fintype.card Q : ℝ) ^ S.card ≠ 0 := pow_ne_zero _ hQpos.ne'
      have hpow2 : (Fintype.card Q : ℝ) ^ Fintype.card V ≠ 0 := pow_ne_zero _ hQpos.ne'
      rw [mul_one_div, div_eq_div_iff hpow2 hpow1]
      linarith
    have hmap_eq : P.map (restrictX (coordVar (V := V) (Q := Q)) S) =
        uniformFinDist (∀ _ : S, Q) := by
      cases hP : P.map (restrictX (coordVar (V := V) (Q := Q)) S) with
      | mk p _ _ =>
        congr 1
        funext y
        have hy := hprob y
        unfold FinDist.prob at hy
        rw [hP] at hy
        exact hy
    unfold FinDist.H
    rw [hmap_eq, ent_uniformFinDist]
    simp [Fintype.card_pi, Real.log_pow]
  have hHV : subsetEnt P Finset.univ = (Fintype.card V : ℝ) * Real.log (Fintype.card Q : ℝ) := by
    rw [hH_sub Finset.univ, Finset.card_univ]
  have hDG : totalRecoveryEnt adj P = (Fintype.card V : ℝ) * Real.log (Fintype.card Q : ℝ) := by
    unfold totalRecoveryEnt
    have hloc : ∀ x : V, localRecoveryEnt adj P x = Real.log (Fintype.card Q : ℝ) := by
      intro x
      rw [localRecoveryEnt_eq_sub adj hirr P x, hH_sub, hH_sub]
      have hxnot : x ∉ nbrs adj x := by simp [nbrs, hirr x]
      rw [Finset.card_insert_of_notMem hxnot, Nat.cast_add, Nat.cast_one]
      ring
    simp_rw [hloc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine ⟨hHV, hDG, ?_⟩
  rw [hHV, hDG]
  field_simp [hVne]
  ring

/-- **Theorem 1.2b (Exact Coercivity & Zero-Set Characterization of Graph Recovery Energy):**
On any finite simple triangle-free vertex-transitive `k`-regular graph with a nonedge satisfying
the nonedge-difference condition (`|N(u)\N(v)| ≥ 2 ∨ |N(v)\N(u)| ≥ 2`), for EVERY probability
distribution `P : FinDist (V → Q)`:
1. `0 < 1 - (k + 1) / |V|` (strict coercivity constant, automatic from having a nonedge!),
2. `(1 - (k + 1) / |V|) * D_G(P) ≤ J_G(P)` and `0 ≤ J_G(P)`,
3. **`J_G(P) = 0 ↔`** `supp(P)` is an exact locally recoverable storage code of optimal size
   `|Q| ^ (|V| - k - 1)` AND `P` is uniform on `supp(P)`! -/
theorem graph_recovery_energy_coercive
    [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (adj : V → V → Prop) [DecidableRel adj]
    (hsym : ∀ x y : V, adj x y → adj y x)
    (hirr : ∀ x : V, ¬ adj x x)
    (htf : ∀ a b c : V, adj a b → adj b c → ¬ adj a c)
    (hne : ∃ u v : V, u ≠ v ∧ ¬ adj u v)
    (htrans : ∀ u v : V, ∃ σ : GraphAut adj, σ.1 u = v)
    (k : ℕ) (hk : ∀ x : V, (nbrs adj x).card = k)
    (hdiff : ∀ u v : V, u ≠ v → ¬ adj u v →
      2 ≤ (nbrs adj u \ nbrs adj v).card ∨ 2 ≤ (nbrs adj v \ nbrs adj u).card)
    (P : FinDist (V → Q)) :
    let J := graphRecoveryEnergy adj ((Fintype.card V : ℝ) - (k : ℝ) - 1) P
    0 < 1 - ((k : ℝ) + 1) / (Fintype.card V : ℝ) ∧
    (1 - ((k : ℝ) + 1) / (Fintype.card V : ℝ)) * totalRecoveryEnt adj P ≤ J ∧
    0 ≤ J ∧
    (J = 0 ↔
      IsRecoverableCode adj (distSupport P) ∧
      (distSupport P).card = (Fintype.card Q) ^ (Fintype.card V - k - 1) ∧
      IsUniformOnSupport P) := by
  -- First derive `k + 2 ≤ |V|` automatically from existence of a nonedge + irreflexivity + `k`-regularity.
  have hk2_le : k + 2 ≤ Fintype.card V := by
    obtain ⟨u, v, huv_ne, huv_na⟩ := hne
    have hu_not : u ∉ nbrs adj u := fun h => hirr u ((mem_nbrs adj u u).mp h)
    have hv_not : v ∉ nbrs adj u := fun h => huv_na (hsym _ _ ((mem_nbrs adj u v).mp h))
    have hv_not_ins : v ∉ insert u (nbrs adj u) := by
      simp only [Finset.mem_insert, not_or]; exact ⟨huv_ne.symm, hv_not⟩
    have hcard := Finset.card_le_univ (insert v (insert u (nbrs adj u)))
    rw [Finset.card_insert_of_notMem hv_not_ins, Finset.card_insert_of_notMem hu_not, hk u] at hcard
    omega
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hcoerc_pos : 0 < 1 - ((k : ℝ) + 1) / (Fintype.card V : ℝ) := by
    rw [sub_pos, div_lt_one hVpos]
    exact_mod_cast (by omega : k + 1 < Fintype.card V)
  have hbound := noisy_vertex_transitive_sharp_bound adj hsym hirr htf hne htrans k hk hdiff P
  have hDG_nn := totalRecoveryEnt_nonneg adj P
  have hcoerc :
      (1 - ((k : ℝ) + 1) / (Fintype.card V : ℝ)) * totalRecoveryEnt adj P ≤
        graphRecoveryEnergy adj ((Fintype.card V : ℝ) - (k : ℝ) - 1) P := by
    unfold graphRecoveryEnergy
    linarith
  have hJ_nn : 0 ≤ graphRecoveryEnergy adj ((Fintype.card V : ℝ) - (k : ℝ) - 1) P :=
    le_trans (mul_nonneg hcoerc_pos.le hDG_nn) hcoerc
  have hnat_cast : ((Fintype.card V - k - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - (k : ℝ) - 1 := by
    have h1 : k + 1 ≤ Fintype.card V := by omega
    rw [Nat.sub_sub, Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨hcoerc_pos, hcoerc, hJ_nn, ?_⟩
  constructor
  · intro hJ0
    -- Step 1: Coercivity forces `D_G(P) = 0`, hence `supp(P)` is locally recoverable.
    have hDG_le : (1 - ((k : ℝ) + 1) / (Fintype.card V : ℝ)) * totalRecoveryEnt adj P ≤ 0 := by
      linarith
    have hDG0 : totalRecoveryEnt adj P = 0 := by
      by_contra hne0
      have hpos : 0 < totalRecoveryEnt adj P := lt_of_le_of_ne hDG_nn (Ne.symm hne0)
      linarith [mul_pos hcoerc_pos hpos]
    have hrec : IsRecoverableCode adj (distSupport P) :=
      (totalRecoveryEnt_eq_zero_iff adj P).mp hDG0
    -- Step 2: `P.ent = (|V| - k - 1) log |Q| = log (|Q| ^ (|V| - k - 1))`.
    have hent_eq : P.ent = Real.log (((Fintype.card Q) ^ (Fintype.card V - k - 1) : ℕ) : ℝ) := by
      have hHV : subsetEnt P Finset.univ =
          ((Fintype.card V : ℝ) - (k : ℝ) - 1) * Real.log (Fintype.card Q : ℝ) := by
        unfold graphRecoveryEnergy at hJ0
        linarith
      rw [← subsetEnt_univ P, hHV, ← hnat_cast, Nat.cast_pow, Real.log_pow]
    -- Step 3: Lower bound `|Q|^(|V|-k-1) ≤ |supp(P)|` from `P.ent ≤ log |supp(P)|`.
    have hS_ne : (distSupport P).Nonempty := distSupport_nonempty P
    have hS_pos : (0 : ℝ) < ((distSupport P).card : ℝ) := by exact_mod_cast hS_ne.card_pos
    have hQpow_pos : (0 : ℝ) < (((Fintype.card Q) ^ (Fintype.card V - k - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_pos (Fintype.card_pos (α := Q))
    obtain ⟨hent_le, hent_iff⟩ := ent_le_log_support_and_eq_iff P
    have hcard_ge : (Fintype.card Q) ^ (Fintype.card V - k - 1) ≤ (distSupport P).card := by
      have hlog_le : Real.log (((Fintype.card Q) ^ (Fintype.card V - k - 1) : ℕ) : ℝ) ≤
          Real.log ((distSupport P).card : ℝ) := by linarith
      exact_mod_cast (Real.log_le_log_iff hQpow_pos hS_pos).mp hlog_le
    -- Step 4: Upper bound `|supp(P)| ≤ |Q|^(|V|-k-1)` by applying our sharp bound to `Unif(supp(P))`.
    let U := uniformCodeDist (distSupport P) hS_ne
    have hU_supp : distSupport U = distSupport P := distSupport_uniformCodeDist _ hS_ne
    have hU_DG0 : totalRecoveryEnt adj U = 0 :=
      (totalRecoveryEnt_eq_zero_iff adj U).mpr (by rw [hU_supp]; exact hrec)
    have hU_ent : subsetEnt U Finset.univ = Real.log ((distSupport P).card : ℝ) := by
      rw [subsetEnt_univ U]
      have hiff := (ent_le_log_support_and_eq_iff U).2.mpr (isUniformOnSupport_uniformCodeDist _ hS_ne)
      rwa [hU_supp] at hiff
    have hU_bound := noisy_vertex_transitive_sharp_bound adj hsym hirr htf hne htrans k hk hdiff U
    rw [hU_ent, hU_DG0, mul_zero, add_zero, ← hnat_cast, ← Real.log_pow, ← Nat.cast_pow] at hU_bound
    have hcard_le : (distSupport P).card ≤ (Fintype.card Q) ^ (Fintype.card V - k - 1) := by
      exact_mod_cast (Real.log_le_log_iff hS_pos hQpow_pos).mp hU_bound
    have hcard_eq : (distSupport P).card = (Fintype.card Q) ^ (Fintype.card V - k - 1) :=
      le_antisymm hcard_le hcard_ge
    -- Step 5: Equality `P.ent = log |supp(P)|` forces uniformity on `supp(P)`.
    have hunif : IsUniformOnSupport P := hent_iff.mp (by rw [hent_eq, hcard_eq])
    exact ⟨hrec, hcard_eq, hunif⟩
  · rintro ⟨hrec, hcard_eq, hunif⟩
    have hDG0 : totalRecoveryEnt adj P = 0 := (totalRecoveryEnt_eq_zero_iff adj P).mpr hrec
    have hent_eq : subsetEnt P Finset.univ =
        ((Fintype.card V : ℝ) - (k : ℝ) - 1) * Real.log (Fintype.card Q : ℝ) := by
      rw [subsetEnt_univ P, (ent_le_log_support_and_eq_iff P).2.mpr hunif, hcard_eq,
        Nat.cast_pow, Real.log_pow, hnat_cast]
    unfold graphRecoveryEnergy
    linarith

/-- Structure packaging an `Aut(G)`-invariant gain + submodularity + upper LP certificate on a
finite graph `(V, adj)`, directly modeling the exact certificates of `check_bounds.py` (Gewirtz,
Hoffman–Singleton, `M₂₂`, etc.). -/
structure GraphNoisyLPCertificate {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) where
  c₀ : ℝ
  hc₀ : 0 < c₀
  Isub : Type
  Iup : Type
  Igain : Type
  [fSub : Fintype Isub]
  [fUp : Fintype Iup]
  [fGain : Fintype Igain]
  wSub : Isub → ℝ
  subA : Isub → Finset V
  subB : Isub → Finset V
  hwSub : ∀ i, 0 ≤ wSub i
  wUp : Iup → ℝ
  upS : Iup → Finset V
  upT : Iup → Finset V
  hwUp : ∀ i, 0 ≤ wUp i
  hupSub : ∀ i, upS i ⊆ upT i
  wGain : Igain → ℝ
  gainS : Igain → Finset V
  gainT : Igain → Finset V
  gainJ : Igain → Finset V
  hwGain : ∀ i, 0 ≤ wGain i
  hgainSub : ∀ i, gainS i ⊆ gainT i
  hgainJ : ∀ i, gainJ i ⊆ gainT i \ gainS i
  hgainIndep : ∀ i, ∀ v ∈ gainJ i, ∀ u ∈ gainS i ∪ gainJ i, ¬ adj u v
  cert_eq : ∀ f : Finset V → ℝ,
    (∀ (σ : GraphAut adj) (A : Finset V), f (A.image σ.1) = f A) →
    c₀ * (f Finset.univ - f ∅) =
      (∑ i : Isub, wSub i * (f (subA i) + f (subB i) - f (subA i ∪ subB i) - f (subA i ∩ subB i))) +
      (∑ i : Iup, wUp i * (f (upS i) - f (upT i))) +
      (∑ i : Igain, wGain i * (f (gainT i) - f (gainS i)))

attribute [instance] GraphNoisyLPCertificate.fSub GraphNoisyLPCertificate.fUp
  GraphNoisyLPCertificate.fGain

/-- Total normalized gain weight `L_gain = (∑ w_i |J_i|) / c₀`. -/
noncomputable def GraphNoisyLPCertificate.Lgain {V : Type*} [Fintype V] [DecidableEq V]
    {adj : V → V → Prop} (cert : GraphNoisyLPCertificate adj) : ℝ :=
  (∑ i : cert.Igain, cert.wGain i * ((cert.gainJ i).card : ℝ)) / cert.c₀

/-- Total normalized upper-step weight `L_up = (∑ w_i |T_i \ S_i|) / c₀`. -/
noncomputable def GraphNoisyLPCertificate.Lup {V : Type*} [Fintype V] [DecidableEq V]
    {adj : V → V → Prop} (cert : GraphNoisyLPCertificate adj) : ℝ :=
  (∑ i : cert.Iup, cert.wUp i * (((cert.upT i \ cert.upS i).card : ℝ))) / cert.c₀

/-- Net noiseless dual bound `B / c₀ = L_gain - L_up` (so `gn_q(G) ≤ |V| - B/c₀`). -/
noncomputable def GraphNoisyLPCertificate.Bdiv {V : Type*} [Fintype V] [DecidableEq V]
    {adj : V → V → Prop} (cert : GraphNoisyLPCertificate adj) : ℝ :=
  cert.Lgain - cert.Lup

/-- **Theorem 1.3 (General Vertex-Transitive Noisy LP Certificate Lifting Lemma):**
Any `Aut(G)`-invariant gain + submodularity + upper LP certificate proving `c₀ f(V) ≥ B` with
total gain weight `L_gain = (∑ w_i |J_i|) / c₀` automatically lifts to the noisy converse
`H(X_V) ≤ (|V| - B/c₀) log |Q| + (L_gain / |V|) D_G(P)` and coercivity
`(1 - L_gain / |V|) D_G(P) ≤ J_{G, |V| - B/c₀}(P)` for EVERY distribution `P : FinDist (V → Q)`!
In particular, this lifts the exact certificates of Gewirtz (`L_gain = 18`, coercivity `19/28`),
Hoffman–Singleton (`L_gain = 50/3`, coercivity `2/3`), and `M₂₂` (`L_gain = 716/27`, coercivity
`1363/2079`). -/
theorem noisy_lp_certificate_lifting
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (adj : V → V → Prop) [DecidableRel adj]
    (hirr : ∀ x : V, ¬ adj x x)
    (htrans : ∀ u v : V, ∃ σ : GraphAut adj, σ.1 u = v)
    (cert : GraphNoisyLPCertificate adj)
    (P : FinDist (V → Q)) :
    subsetEnt P Finset.univ ≤
      ((Fintype.card V : ℝ) - cert.Bdiv) * Real.log (Fintype.card Q : ℝ) +
        (cert.Lgain / (Fintype.card V : ℝ)) * totalRecoveryEnt adj P ∧
    (1 - cert.Lgain / (Fintype.card V : ℝ)) * totalRecoveryEnt adj P ≤
      graphRecoveryEnergy adj ((Fintype.card V : ℝ) - cert.Bdiv) P := by
  let R := Real.log (Fintype.card Q : ℝ)
  let F := dualDistPolymatroid P
  let f := graphAutAvg adj F
  obtain ⟨hF_poly, hF_univ, hF_unit, hF_gain⟩ := dualDistPolymatroid_spec adj hirr P
  have hf_poly : IsPolymatroid f := graphAutAvg_isPolymatroid adj hF_poly
  have hf_unit : ∀ (x : V) (S : Finset V), f (insert x S) ≤ f S + R :=
    graphAutAvg_unit_marginal adj hF_unit
  have hf_inv : ∀ (σ : GraphAut adj) (A : Finset V), f (A.image σ.1) = f A :=
    fun σ A => graphAutAvg_invariant adj F σ A
  have hf_univ : f Finset.univ = (Fintype.card V : ℝ) * R - subsetEnt P Finset.univ := by
    dsimp only [f, F, R]
    rw [graphAutAvg_univ adj (dualDistPolymatroid P), hF_univ]
  have hf_empty : f ∅ = 0 := hf_poly.empty_eq
  -- Set-level upper step: `S ⊆ T → -(|T \ S| * R) ≤ f S - f T`.
  have hf_up : ∀ (S T : Finset V), S ⊆ T →
      -((T \ S).card : ℝ) * R ≤ f S - f T := by
    intro S T hST
    have hadd : ∀ D : Finset V, f (S ∪ D) ≤ f S + (D.card : ℝ) * R := by
      intro D
      induction D using Finset.induction with
      | empty => simp
      | @insert a D' ha ih =>
        have h1 : S ∪ insert a D' = insert a (S ∪ D') := by ext x; simp
        rw [h1, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
        linarith [hf_unit a (S ∪ D')]
    have hsplit : S ∪ (T \ S) = T := Finset.union_sdiff_of_subset hST
    have h := hadd (T \ S)
    rw [hsplit] at h
    linarith
  -- Set-level noisy gain step: `S ⊆ T`, `J ⊆ T \ S`, `J` independent with no edges to `S`.
  let w0 : ℝ := R - totalRecoveryEnt adj P / (Fintype.card V : ℝ)
  have hf_single_gain : ∀ (x : V) (S : Finset V), x ∉ S → (∀ y ∈ S, ¬ adj y x) →
      w0 ≤ f (insert x S) - f S :=
    fun x S hxS hno =>
      graphAutAvg_noisy_gain adj htrans F R (localRecoveryEnt adj P) hF_gain x S hxS hno
  have hf_gain : ∀ (S T J : Finset V), S ⊆ T → J ⊆ T \ S →
      (∀ v ∈ J, ∀ u ∈ S ∪ J, ¬ adj u v) →
      (J.card : ℝ) * w0 ≤ f T - f S := by
    intro S T J hST hJ hno
    have hdisj : Disjoint S J := by
      rw [Finset.disjoint_right]
      intro v hv
      exact (Finset.mem_sdiff.mp (hJ hv)).2
    have hSJ_sub : S ∪ J ⊆ T := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxS | hxJ
      · exact hST hxS
      · exact (Finset.mem_sdiff.mp (hJ hxJ)).1
    have hset := polymatroid_set_gain adj f (fun _ => w0) hf_single_gain S J hdisj hno
    rw [Finset.sum_const, nsmul_eq_mul] at hset
    have hmono : f (S ∪ J) ≤ f T := hf_poly.mono hSJ_sub
    linarith
  -- Evaluate the certificate identity on `f`.
  have hcert := cert.cert_eq f hf_inv
  rw [hf_empty, sub_zero] at hcert
  have hsub_ge : 0 ≤ ∑ i : cert.Isub,
      cert.wSub i * (f (cert.subA i) + f (cert.subB i) -
        f (cert.subA i ∪ cert.subB i) - f (cert.subA i ∩ cert.subB i)) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (cert.hwSub i) ?_
    linarith [hf_poly.submod (cert.subA i) (cert.subB i)]
  have hup_ge : -(∑ i : cert.Iup, cert.wUp i * ((cert.upT i \ cert.upS i).card : ℝ)) * R ≤
      ∑ i : cert.Iup, cert.wUp i * (f (cert.upS i) - f (cert.upT i)) := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (hf_up (cert.upS i) (cert.upT i) (cert.hupSub i))
      (cert.hwUp i)
    linarith
  have hgain_ge : (∑ i : cert.Igain, cert.wGain i * ((cert.gainJ i).card : ℝ)) * w0 ≤
      ∑ i : cert.Igain, cert.wGain i * (f (cert.gainT i) - f (cert.gainS i)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := mul_le_mul_of_nonneg_left
      (hf_gain (cert.gainS i) (cert.gainT i) (cert.gainJ i)
        (cert.hgainSub i) (cert.hgainJ i) (cert.hgainIndep i))
      (cert.hwGain i)
    linarith
  have htotal : (∑ i : cert.Igain, cert.wGain i * ((cert.gainJ i).card : ℝ)) * w0 -
      (∑ i : cert.Iup, cert.wUp i * ((cert.upT i \ cert.upS i).card : ℝ)) * R ≤
      cert.c₀ * f Finset.univ := by linarith
  have hdiv := div_le_div_of_nonneg_right htotal cert.hc₀.le
  rw [mul_div_cancel_left₀ _ cert.hc₀.ne', sub_div, mul_div_right_comm, mul_div_right_comm] at hdiv
  change cert.Lgain * w0 - cert.Lup * R ≤ f Finset.univ at hdiv
  rw [hf_univ] at hdiv
  have hbound : subsetEnt P Finset.univ ≤
      ((Fintype.card V : ℝ) - cert.Bdiv) * R +
        (cert.Lgain / (Fintype.card V : ℝ)) * totalRecoveryEnt adj P := by
    dsimp only [GraphNoisyLPCertificate.Bdiv, w0] at hdiv ⊢
    have hmul : cert.Lgain * (totalRecoveryEnt adj P / (Fintype.card V : ℝ)) =
        (cert.Lgain / (Fintype.card V : ℝ)) * totalRecoveryEnt adj P := by ring
    linarith
  refine ⟨hbound, ?_⟩
  unfold graphRecoveryEnergy
  dsimp only [R] at hbound
  linarith

/-- Non-vacuous concrete instantiation of `GraphNoisyLPCertificate` on `K₂` (`Fin 2`, `adj := (· ≠ ·)`):
achieves exact `Bdiv = 1`, `Lgain = 1`, `H(X₀, X₁) ≤ log |Q| + (1/2) D_{K₂}(P)` and `(1/2)`-coercivity. -/
theorem noisy_lp_certificate_K2_witness
    {Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (P : FinDist (Fin 2 → Q)) :
    subsetEnt P Finset.univ ≤
      Real.log (Fintype.card Q : ℝ) + (1 / 2 : ℝ) * totalRecoveryEnt (fun x y : Fin 2 => x ≠ y) P ∧
    (1 / 2 : ℝ) * totalRecoveryEnt (fun x y : Fin 2 => x ≠ y) P ≤
      graphRecoveryEnergy (fun x y : Fin 2 => x ≠ y) 1 P := by
  let adj2 : Fin 2 → Fin 2 → Prop := fun x y => x ≠ y
  let cert : GraphNoisyLPCertificate adj2 :=
    { c₀ := 1
      hc₀ := zero_lt_one
      Isub := Empty
      Iup := Empty
      Igain := Fin 2
      wSub := Empty.elim
      subA := Empty.elim
      subB := Empty.elim
      hwSub := fun i => i.elim
      wUp := Empty.elim
      upS := Empty.elim
      upT := Empty.elim
      hwUp := fun i => i.elim
      hupSub := fun i => i.elim
      wGain := fun _ => 1
      gainS := fun i => if i = 0 then ∅ else {0}
      gainT := fun i => if i = 0 then {0} else Finset.univ
      gainJ := fun i => if i = 0 then {0} else ∅
      hwGain := fun _ => zero_le_one
      hgainSub := fun i => by fin_cases i <;> decide
      hgainJ := fun i => by fin_cases i <;> decide
      hgainIndep := fun i => by fin_cases i <;> decide
      cert_eq := fun f _ => by
        simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.sum_univ_two, one_mul,
          Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
        ring }
  have htrans : ∀ u v : Fin 2, ∃ σ : GraphAut adj2, σ.1 u = v := by
    intro u v
    by_cases h : u = v
    · subst h; exact ⟨⟨1, fun _ _ => Iff.rfl⟩, rfl⟩
    · refine ⟨⟨Equiv.swap u v, fun x y => ?_⟩, Equiv.swap_apply_left u v⟩
      simp [adj2, (Equiv.swap u v).injective.ne_iff]
  have hlift := noisy_lp_certificate_lifting adj2 (fun _ h => h rfl) htrans cert P
  have hLgain : cert.Lgain = 1 := by
    simp [GraphNoisyLPCertificate.Lgain, cert, Fin.sum_univ_two]
  have hBdiv : cert.Bdiv = 1 := by
    simp [GraphNoisyLPCertificate.Bdiv, GraphNoisyLPCertificate.Lup, hLgain, cert]
  have hcard2 : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
  rw [hLgain, hBdiv, hcard2] at hlift
  norm_num at hlift
  exact hlift

end Theorem1NoisyCapacity

/-! ## Section 3: Theorem 2 — Clebsch Recovery Energy Zero-Set & Switch-Law Rigidity -/

section Theorem2ClebschBridge

/-- Unweighted Graph Recovery Energy on the 16-vertex Clebsch graph (`|V| - k - 1 = 10`). -/
noncomputable def clebschRecoveryEnergy {Q : Type*} [Fintype Q] [DecidableEq Q]
    (P : FinDist (Fin 16 → Q)) : ℝ :=
  graphRecoveryEnergy clebschAdj 10 P

lemma clebschAdj_xor_trans (d x y : Fin 16) :
    clebschAdj (xor16 x d) (xor16 y d) ↔ clebschAdj x y := by
  revert d x y; decide

lemma clebschAdj_vertex_transitive :
    ∀ u v : Fin 16, ∃ σ : GraphAut clebschAdj, σ.1 u = v := by
  intro u v
  let d := xor16 u v
  let f : Fin 16 → Fin 16 := fun x => xor16 x d
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 := congrArg (fun t => xor16 t d) hab
    simpa [f, xor16_cancel_right] using h1
  have hadj : ∀ x y : Fin 16, clebschAdj (f x) (f y) ↔ clebschAdj x y :=
    fun x y => clebschAdj_xor_trans d x y
  refine ⟨mkGraphAut (adj := clebschAdj) f hinj hadj, ?_⟩
  change xor16 u (xor16 u v) = v
  exact xor16_cancel_left u v

lemma clebschAdj_nonedge_diff :
    ∀ u v : Fin 16, u ≠ v → ¬ clebschAdj u v →
      2 ≤ (nbrs clebschAdj u \ nbrs clebschAdj v).card ∨
        2 ≤ (nbrs clebschAdj v \ nbrs clebschAdj u).card := by
  decide

lemma clebschAdj_has_nonedge : ∃ u v : Fin 16, u ≠ v ∧ ¬ clebschAdj u v :=
  ⟨0, 3, by decide, by decide⟩

lemma clebschAdj_deg : ∀ x : Fin 16, (nbrs clebschAdj x).card = 5 := by
  decide

/-- **Theorem 2a (Strict `5/8`-Coercivity of the Clebsch Recovery Energy):**
For ANY nonempty finite alphabet `Q` and ANY distribution `P : FinDist (Fin 16 → Q)`:
`J_Clebsch(P) ≥ (5 / 8) * D_Clebsch(P) ≥ 0`. -/
theorem clebsch_recovery_energy_coercive
    {Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (P : FinDist (Fin 16 → Q)) :
    (5 / 8 : ℝ) * totalRecoveryEnt clebschAdj P ≤ clebschRecoveryEnergy P ∧
      0 ≤ clebschRecoveryEnergy P := by
  have hco := graph_recovery_energy_coercive clebschAdj
    clebsch_triangle_free.2.1 clebsch_triangle_free.1 clebsch_triangle_free.2.2.2
    clebschAdj_has_nonedge clebschAdj_vertex_transitive 5 clebschAdj_deg clebschAdj_nonedge_diff P
  dsimp only at hco
  have h10 : ((Fintype.card (Fin 16) : ℝ) - ((5 : ℕ) : ℝ) - 1) = (10 : ℝ) := by norm_num
  have h58 : 1 - (((5 : ℕ) : ℝ) + 1) / (Fintype.card (Fin 16) : ℝ) = (5 / 8 : ℝ) := by norm_num
  unfold clebschRecoveryEnergy
  rw [h10, h58] at hco
  exact ⟨hco.2.1, hco.2.2.1⟩

/-- **Theorem 2b (Program 1 × Program 3 — Exact Zero-Set Rigidity of Clebsch Recovery Energy):**
For ANY nonempty finite alphabet `Q` and ANY probability distribution `P : FinDist (Fin 16 → Q)`,
`J_Clebsch(P) = 0` **if and only if** there exist a finite abelian group structure `inst` on `Q`
and coordinate bijections `π : Fin 16 → (Q ≃ Q)` such that `supp(P)` is coordinatewise equivalent
via `π` to the neighbor-sum code `clebschGroupCode Q` AND `P` is uniform (`1 / |Q|^10`) on its
support! -/
theorem clebsch_zero_energy_iff_abelian_group
    {Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (P : FinDist (Fin 16 → Q)) :
    clebschRecoveryEnergy P = 0 ↔
      ∃ (inst : AddCommGroup Q) (π : Fin 16 → (Q ≃ Q)),
        (∀ c : Fin 16 → Q, P.p c ≠ 0 ↔
          (fun v => π v (c v)) ∈ @clebschGroupCode Q inst _ _) ∧
        (∀ c : Fin 16 → Q, P.p c ≠ 0 → P.p c = (1 : ℝ) / ((Fintype.card Q : ℝ) ^ 10)) := by
  have hco := graph_recovery_energy_coercive clebschAdj
    clebsch_triangle_free.2.1 clebsch_triangle_free.1 clebsch_triangle_free.2.2.2
    clebschAdj_has_nonedge clebschAdj_vertex_transitive 5 clebschAdj_deg clebschAdj_nonedge_diff P
  have h10 : ((Fintype.card (Fin 16) : ℝ) - (5 : ℝ) - 1) = (10 : ℝ) := by norm_num
  have h10nat : Fintype.card (Fin 16) - 5 - 1 = 10 := by decide
  have hiff : clebschRecoveryEnergy P = 0 ↔
      IsRecoverableCode clebschAdj (distSupport P) ∧
      (distSupport P).card = (Fintype.card Q) ^ 10 ∧
      IsUniformOnSupport P := by
    unfold clebschRecoveryEnergy
    rw [← h10, ← h10nat]
    exact hco.2.2.2
  rw [hiff]
  constructor
  · rintro ⟨hrec, hcard, hunif⟩
    obtain ⟨inst, π, hπ⟩ := clebsch_optimal_code_abelian_rigidity (distSupport P) hrec hcard
    refine ⟨inst, π, ?_, ?_⟩
    · intro c
      rw [← mem_distSupport P c]
      exact hπ c
    · intro c hc
      have h := hunif c ((mem_distSupport P c).mpr hc)
      rw [hcard, Nat.cast_pow] at h
      exact h
  · rintro ⟨inst, π, hsupp, hunif⟩
    let _ : AddCommGroup Q := inst
    have hmem_iff : ∀ c : Fin 16 → Q,
        c ∈ distSupport P ↔ (fun v => π v (c v)) ∈ @clebschGroupCode Q inst _ _ := fun c => by
      rw [mem_distSupport]; exact hsupp c
    -- Local recoverability of `distSupport P`.
    have hrec : IsRecoverableCode clebschAdj (distSupport P) := by
      intro x c₁ hc₁ c₂ hc₂ hnbr
      have hd₁ := (Finset.mem_filter.mp ((hmem_iff c₁).mp hc₁)).2 x
      have hd₂ := (Finset.mem_filter.mp ((hmem_iff c₂).mp hc₂)).2 x
      have hsum_eq :
          (∑ y ∈ Finset.univ.filter (fun y => clebschAdj y x), π y (c₁ y)) =
          (∑ y ∈ Finset.univ.filter (fun y => clebschAdj y x), π y (c₂ y)) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [hnbr y (Finset.mem_filter.mp hy).2]
      exact (π x).injective (hd₁.trans (hsum_eq.trans hd₂.symm))
    -- Exact cardinality `|distSupport P| = |Q|^10`.
    let relab : (Fin 16 → Q) ≃ (Fin 16 → Q) :=
      { toFun := fun c v => π v (c v)
        invFun := fun d v => (π v).symm (d v)
        left_inv := fun c => funext fun v => (π v).symm_apply_apply (c v)
        right_inv := fun d => funext fun v => (π v).apply_symm_apply (d v) }
    have himg : (distSupport P).image relab = @clebschGroupCode Q inst _ _ := by
      ext d
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact (hmem_iff c).mp hc
      · intro hd
        refine ⟨relab.symm d, ?_, relab.apply_symm_apply d⟩
        rw [hmem_iff]
        have heq : (fun v => π v (relab.symm d v)) = d := relab.apply_symm_apply d
        rwa [heq]
    have hcard : (distSupport P).card = (Fintype.card Q) ^ 10 := by
      calc (distSupport P).card
          = ((distSupport P).image relab).card :=
            (Finset.card_image_of_injective _ relab.injective).symm
        _ = (@clebschGroupCode Q inst _ _).card := by rw [himg]
        _ = (Fintype.card Q) ^ 10 := clebschGroupCode_card_exact Q
    -- Uniformity on `distSupport P`.
    have hunif' : IsUniformOnSupport P := by
      intro c hc
      rw [hcard, Nat.cast_pow]
      exact hunif c ((mem_distSupport P c).mp hc)
    exact ⟨hrec, hcard, hunif'⟩

/-- Canonical coordinate readout of a code `C : Finset (V → Q)` for Program 4's `AnswerTransport`. -/
abbrev codeRead {V Q : Type*} (C : Finset (V → Q)) : V → ↥C → Q :=
  fun v c => c.val v

/-- Every neighbor-sum abelian-group Clebsch code carries a canonical compatible left loop
(`AnswerTransport.Transport`) given by coordinatewise addition. -/
lemma clebschGroupCode_has_transport
    (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    ∃ (e : ↥(clebschGroupCode G)) (f : ↥(clebschGroupCode G) → ↥(clebschGroupCode G) → ↥(clebschGroupCode G)),
      AnswerTransport.Transport (codeRead (clebschGroupCode G)) e f := by
  have hzero_mem : (fun _ : Fin 16 => (0 : G)) ∈ clebschGroupCode G := by
    simp [clebschGroupCode]
  have hadd_mem : ∀ c₁ c₂ : ↥(clebschGroupCode G),
      (fun v : Fin 16 => c₁.val v + c₂.val v) ∈ clebschGroupCode G := by
    intro c₁ c₂
    simp only [clebschGroupCode, Finset.mem_filter, Finset.mem_univ, true_and]
    intro x
    have h1 := (Finset.mem_filter.mp c₁.property).2 x
    have h2 := (Finset.mem_filter.mp c₂.property).2 x
    rw [Finset.sum_add_distrib, ← h1, ← h2]
  have hneg_mem : ∀ c : ↥(clebschGroupCode G),
      (fun v : Fin 16 => -(c.val v)) ∈ clebschGroupCode G := by
    intro c
    simp only [clebschGroupCode, Finset.mem_filter, Finset.mem_univ, true_and]
    intro x
    have h1 := (Finset.mem_filter.mp c.property).2 x
    rw [Finset.sum_neg_distrib, ← h1]
  let e : ↥(clebschGroupCode G) := ⟨fun _ => 0, hzero_mem⟩
  let f : ↥(clebschGroupCode G) → ↥(clebschGroupCode G) → ↥(clebschGroupCode G) :=
    fun c₁ c₂ => ⟨fun v => c₁.val v + c₂.val v, hadd_mem c₁ c₂⟩
  refine ⟨e, f, ?_, ?_, ?_, ?_⟩
  · intro v x x' y y' hx hy
    exact congrArg₂ (· + ·) hx hy
  · intro x
    apply Subtype.ext; funext v; exact add_zero (x.val v)
  · intro y
    apply Subtype.ext; funext v; exact zero_add (y.val v)
  · intro x
    let negX : ↥(clebschGroupCode G) := ⟨fun v => -(x.val v), hneg_mem x⟩
    refine Function.bijective_iff_has_inverse.mpr ⟨f negX, ?_, ?_⟩
    · intro y; apply Subtype.ext; funext v; exact neg_add_cancel_left (x.val v) (y.val v)
    · intro y; apply Subtype.ext; funext v; exact add_neg_cancel_left (x.val v) (y.val v)

/-- Transport a compatible left loop across any coordinatewise bijection `π : V → (Q ≃ Q)`. -/
lemma transport_of_coordBijection
    {V Q : Type*} {C D : Finset (V → Q)}
    (π : V → (Q ≃ Q))
    (hπ : ∀ c : V → Q, c ∈ C ↔ (fun v => π v (c v)) ∈ D)
    {eD : ↥D} {fD : ↥D → ↥D → ↥D}
    (hfD : AnswerTransport.Transport (codeRead D) eD fD) :
    ∃ (eC : ↥C) (fC : ↥C → ↥C → ↥C), AnswerTransport.Transport (codeRead C) eC fC := by
  let e : ↥C ≃ ↥D :=
    { toFun := fun c => ⟨fun v => π v (c.val v), (hπ c.val).mp c.property⟩
      invFun := fun d => ⟨fun v => (π v).symm (d.val v), by
        rw [hπ]
        have heq : (fun v => π v ((π v).symm (d.val v))) = d.val :=
          funext fun v => (π v).apply_symm_apply (d.val v)
        rw [heq]; exact d.property⟩
      left_inv := fun c => Subtype.ext (funext fun v => (π v).symm_apply_apply (c.val v))
      right_inv := fun d => Subtype.ext (funext fun v => (π v).apply_symm_apply (d.val v)) }
  let eC : ↥C := e.symm eD
  let fC : ↥C → ↥C → ↥C := fun x y => e.symm (fD (e x) (e y))
  refine ⟨eC, fC, ?_, ?_, ?_, ?_⟩
  · intro v x x' y y' hx hy
    have hx' : codeRead D v (e x) = codeRead D v (e x') := congrArg (π v) hx
    have hy' : codeRead D v (e y) = codeRead D v (e y') := congrArg (π v) hy
    have hD := hfD.compatible v (e x) (e x') (e y) (e y') hx' hy'
    exact (π v).injective (by
      change π v ((π v).symm ((fD (e x) (e y)).val v)) =
        π v ((π v).symm ((fD (e x') (e y')).val v))
      rw [(π v).apply_symm_apply, (π v).apply_symm_apply]
      exact hD)
  · intro x
    simp only [fC, eC, Equiv.apply_symm_apply, hfD.right_id, Equiv.symm_apply_apply]
  · intro y
    simp only [fC, eC, Equiv.apply_symm_apply, hfD.left_id, Equiv.symm_apply_apply]
  · intro x
    exact e.symm.bijective.comp ((hfD.bijective (e x)).comp e.bijective)

/-- **Theorem 2c (Program 1 × Program 3 × Program 4 — Zero-Energy Clebsch Support Satisfies the Switch Law):**
For ANY finite alphabet `Q` and ANY probability distribution `P : FinDist (Fin 16 → Q)` with
vanishing Clebsch recovery energy `clebschRecoveryEnergy P = 0`, the support code `C = distSupport P`
automatically satisfies Program 4's global **Switch Law** (`AnswerCounts.Local` across ALL finite
linked/pinned diagrams in any universe)! -/
theorem clebsch_zero_energy_support_satisfies_switchLaw
    {Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (P : FinDist (Fin 16 → Q))
    (hJ : clebschRecoveryEnergy P = 0)
    {I : Type*} [Fintype I]
    (pins : I → Fin 16 → Q → Prop) (links : Fin 16 → I → I → Prop) :
    AnswerCounts.Local
      (AnswerTransport.solutions (codeRead (distSupport P)) pins links)
      (AnswerTransport.observe (codeRead (distSupport P))) := by
  obtain ⟨inst, π, hsupp, _⟩ := (clebsch_zero_energy_iff_abelian_group P).mp hJ
  let _ : AddCommGroup Q := inst
  obtain ⟨eD, fD, hfD⟩ := clebschGroupCode_has_transport Q
  have hmem : ∀ c : Fin 16 → Q,
      c ∈ distSupport P ↔ (fun v => π v (c v)) ∈ @clebschGroupCode Q inst _ _ := fun c => by
    rw [mem_distSupport]; exact hsupp c
  obtain ⟨eC, fC, hfC⟩ := transport_of_coordBijection π hmem hfD
  exact AnswerTransport.all_local hfC pins links

/-- **Theorem 2d (Optimal Clebsch Storage Codes Satisfy Program 4's Global Switch Law):**
Every nonempty Clebsch code `C ⊆ (Fin 16 → Q)` with zero recovery energy
`clebschRecoveryEnergy (uniformCodeDist C hC) = 0` satisfies Program 4's global Switch Law
(`AnswerCounts.Local`) on all finite linked/pinned diagrams! -/
theorem clebsch_zero_energy_satisfies_switchLaw
    {Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (C : Finset (Fin 16 → Q)) (hC : C.Nonempty)
    (hJ : clebschRecoveryEnergy (uniformCodeDist C hC) = 0)
    {I : Type*} [Fintype I]
    (pins : I → Fin 16 → Q → Prop) (links : Fin 16 → I → I → Prop) :
    AnswerCounts.Local
      (AnswerTransport.solutions (codeRead C) pins links)
      (AnswerTransport.observe (codeRead C)) := by
  have hsupp : distSupport (uniformCodeDist C hC) = C := distSupport_uniformCodeDist C hC
  have h := clebsch_zero_energy_support_satisfies_switchLaw (uniformCodeDist C hC) hJ pins links
  rwa [hsupp] at h

end Theorem2ClebschBridge

/-! ## Section 4: Theorem 3 — Uniform Switch-Law Characterization of the Group Homomorphism Complexity Boundary -/

section Theorem3GroupTableSwitchLaw

universe u

/-- Multiplication-table observation records `R_G = {(a, b, a * b) : a, b ∈ G} ⊆ G^3` of a group `G`. -/
def GroupTriple (G : Type u) [Mul G] : Type u :=
  { t : G × G × G // t.1 * t.2.1 = t.2.2 }

noncomputable instance {G : Type u} [Mul G] [Fintype G] : Fintype (GroupTriple G) := by
  classical
  unfold GroupTriple
  infer_instance

/-- Coordinate readout `Fin 3 → R_G → G` returning `(a, b, a * b)` respectively. -/
def groupTableRead (G : Type u) [Mul G] : Fin 3 → GroupTriple G → G
  | ⟨0, _⟩, t => t.1.1
  | ⟨1, _⟩, t => t.1.2.1
  | ⟨2, _⟩, t => t.1.2.2

/-- Identity record `(1, 1, 1) ∈ R_G`. -/
def groupTableId (G : Type u) [MulOneClass G] : GroupTriple G :=
  ⟨(1, 1, 1), one_mul 1⟩

/-- Smart constructor `(a, b, a * b) ∈ R_G`. -/
def mkGroupTriple {G : Type u} [Mul G] (a b : G) : GroupTriple G :=
  ⟨(a, b, a * b), rfl⟩

lemma groupTableRead_separates (G : Type u) [Mul G] :
    AnswerTransport.Separates (groupTableRead G) := by
  intro x y h
  apply Subtype.ext
  exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))

/-- **Theorem 3.1 (Program 2 × Program 4 — Exact Switch-Law ↔ Compatible Left Loop ↔ Abelian
Equivalence for ALL Finite Groups):**
For **every** finite group `G`, the following three properties of its multiplication-table
observation system `R_G = {(a, b, a * b)}` are equivalent:
1. `R_G` satisfies Program 4's global **Switch Law** (`AnswerCounts.Local` on all finite
   linked/pinned diagrams),
2. `R_G` admits a compatible left loop (`AnswerTransport.Transport`),
3. `G` is **abelian** (`∀ a b : G, a * b = b * a`) — the exact tractability boundary of Program 2's
   `Epi`, `#Hom`, and `#Epi` problems! -/
theorem group_table_switchLaw_iff_comm
    (G : Type u) [Group G] [Fintype G] :
    ((∀ (I : Type u) [Fintype I] (pins : I → Fin 3 → G → Prop) (links : Fin 3 → I → I → Prop),
        AnswerCounts.Local
          (AnswerTransport.solutions (groupTableRead G) pins links)
          (AnswerTransport.observe (groupTableRead G))) ↔
      (∃ (e : GroupTriple G) (f : GroupTriple G → GroupTriple G → GroupTriple G),
        AnswerTransport.Transport (groupTableRead G) e f)) ∧
    ((∃ (e : GroupTriple G) (f : GroupTriple G → GroupTriple G → GroupTriple G),
        AnswerTransport.Transport (groupTableRead G) e f) ↔
      (∀ a b : G, a * b = b * a)) := by
  have hsep := groupTableRead_separates G
  have hcrit := AnswerTransport.all_criterion (read := groupTableRead G) hsep (groupTableId G)
  have h12 :
      (∀ (I : Type u) [Fintype I] (pins : I → Fin 3 → G → Prop) (links : Fin 3 → I → I → Prop),
        AnswerCounts.Local
          (AnswerTransport.solutions (groupTableRead G) pins links)
          (AnswerTransport.observe (groupTableRead G))) ↔
      (∃ (e : GroupTriple G) (f : GroupTriple G → GroupTriple G → GroupTriple G),
        AnswerTransport.Transport (groupTableRead G) e f) := by
    constructor
    · intro h
      obtain ⟨f, hf⟩ := hcrit.mp h
      exact ⟨groupTableId G, f, hf⟩
    · rintro ⟨e, f, hf⟩ I _ pins links
      exact AnswerTransport.all_local hf pins links
  refine ⟨h12, ?_⟩
  constructor
  · -- Compatible left loop on `R_G` ⇒ `G` is abelian (4-line Eckmann–Hilton!).
    intro hex
    obtain ⟨f, hf⟩ := hcrit.mp (h12.mpr hex)
    -- Induced binary operations on the three columns using identity `(1, 1, 1)`.
    let op0 : G → G → G := fun x y => groupTableRead G 0 (f (mkGroupTriple x 1) (mkGroupTriple y 1))
    let op1 : G → G → G := fun x y => groupTableRead G 1 (f (mkGroupTriple 1 x) (mkGroupTriple 1 y))
    let op2 : G → G → G := fun x y => groupTableRead G 2 (f (mkGroupTriple x 1) (mkGroupTriple y 1))
    have h0_eq : ∀ a₁ b₁ a₂ b₂ : G,
        groupTableRead G 0 (f (mkGroupTriple a₁ b₁) (mkGroupTriple a₂ b₂)) = op0 a₁ a₂ :=
      fun a₁ b₁ a₂ b₂ => hf.compatible 0 _ _ _ _ rfl rfl
    have h1_eq : ∀ a₁ b₁ a₂ b₂ : G,
        groupTableRead G 1 (f (mkGroupTriple a₁ b₁) (mkGroupTriple a₂ b₂)) = op1 b₁ b₂ :=
      fun a₁ b₁ a₂ b₂ => hf.compatible 1 _ _ _ _ rfl rfl
    have h2_eq : ∀ a₁ b₁ a₂ b₂ : G,
        groupTableRead G 2 (f (mkGroupTriple a₁ b₁) (mkGroupTriple a₂ b₂)) = op2 (a₁ * b₁) (a₂ * b₂) := by
      intro a₁ b₁ a₂ b₂
      refine hf.compatible 2 _ _ _ _ ?_ ?_
      · change a₁ * b₁ = (a₁ * b₁) * 1; rw [mul_one]
      · change a₂ * b₂ = (a₂ * b₂) * 1; rw [mul_one]
    have hinter : ∀ a₁ b₁ a₂ b₂ : G,
        op2 (a₁ * b₁) (a₂ * b₂) = op0 a₁ a₂ * op1 b₁ b₂ := by
      intro a₁ b₁ a₂ b₂
      have hprop := (f (mkGroupTriple a₁ b₁) (mkGroupTriple a₂ b₂)).property
      have h0 := h0_eq a₁ b₁ a₂ b₂
      have h1 := h1_eq a₁ b₁ a₂ b₂
      have h2 := h2_eq a₁ b₁ a₂ b₂
      change groupTableRead G 0 _ * groupTableRead G 1 _ = groupTableRead G 2 _ at hprop
      rw [h0, h1, h2] at hprop
      exact hprop.symm
    have h0_rid : ∀ x : G, op0 x 1 = x := fun x => by
      dsimp only [op0]
      have hid : mkGroupTriple (1 : G) 1 = groupTableId G := Subtype.ext (by simp [mkGroupTriple, groupTableId])
      rw [hid, hf.right_id]; rfl
    have h0_lid : ∀ x : G, op0 1 x = x := fun x => by
      dsimp only [op0]
      have hid : mkGroupTriple (1 : G) 1 = groupTableId G := Subtype.ext (by simp [mkGroupTriple, groupTableId])
      rw [hid, hf.left_id]; rfl
    have h1_rid : ∀ x : G, op1 x 1 = x := fun x => by
      dsimp only [op1]
      have hid : mkGroupTriple (1 : G) 1 = groupTableId G := Subtype.ext (by simp [mkGroupTriple, groupTableId])
      rw [hid, hf.right_id]; rfl
    have h1_lid : ∀ x : G, op1 1 x = x := fun x => by
      dsimp only [op1]
      have hid : mkGroupTriple (1 : G) 1 = groupTableId G := Subtype.ext (by simp [mkGroupTriple, groupTableId])
      rw [hid, hf.left_id]; rfl
    have hop2_eq_mul : ∀ a b : G, op2 a b = a * b := by
      intro a b
      have h := hinter a 1 1 b
      rw [mul_one, one_mul, h0_rid a, h1_lid b] at h
      exact h
    intro a b
    have h := hinter 1 a b 1
    rw [one_mul, mul_one, h0_lid b, h1_rid a, hop2_eq_mul a b] at h
    exact h
  · -- Abelian `G` ⇒ coordinatewise multiplication is a compatible left loop on `R_G`.
    intro hcomm
    let f : GroupTriple G → GroupTriple G → GroupTriple G := fun x y =>
      ⟨(x.1.1 * y.1.1, x.1.2.1 * y.1.2.1, x.1.2.2 * y.1.2.2), by
        rw [← x.2, ← y.2]
        calc (x.1.1 * y.1.1) * (x.1.2.1 * y.1.2.1)
            = x.1.1 * (y.1.1 * x.1.2.1) * y.1.2.1 := by simp only [mul_assoc]
          _ = x.1.1 * (x.1.2.1 * y.1.1) * y.1.2.1 := by rw [hcomm y.1.1 x.1.2.1]
          _ = (x.1.1 * x.1.2.1) * (y.1.1 * y.1.2.1) := by simp only [mul_assoc]⟩
    refine ⟨groupTableId G, f, ?_, ?_, ?_, ?_⟩
    · intro c x x' y y' hx hy
      fin_cases c
      · change x.1.1 * y.1.1 = x'.1.1 * y'.1.1; exact congrArg₂ (· * ·) hx hy
      · change x.1.2.1 * y.1.2.1 = x'.1.2.1 * y'.1.2.1; exact congrArg₂ (· * ·) hx hy
      · change x.1.2.2 * y.1.2.2 = x'.1.2.2 * y'.1.2.2; exact congrArg₂ (· * ·) hx hy
    · intro x
      apply Subtype.ext
      exact Prod.ext (mul_one x.1.1) (Prod.ext (mul_one x.1.2.1) (mul_one x.1.2.2))
    · intro y
      apply Subtype.ext
      exact Prod.ext (one_mul y.1.1) (Prod.ext (one_mul y.1.2.1) (one_mul y.1.2.2))
    · intro x
      let invX : GroupTriple G :=
        ⟨(x.1.1⁻¹, x.1.2.1⁻¹, x.1.2.2⁻¹), by
          rw [← x.2, mul_inv_rev, hcomm x.1.2.1⁻¹ x.1.1⁻¹]⟩
      refine Function.bijective_iff_has_inverse.mpr ⟨f invX, ?_, ?_⟩
      · intro y
        apply Subtype.ext
        exact Prod.ext (inv_mul_cancel_left x.1.1 y.1.1)
          (Prod.ext (inv_mul_cancel_left x.1.2.1 y.1.2.1) (inv_mul_cancel_left x.1.2.2 y.1.2.2))
      · intro y
        apply Subtype.ext
        exact Prod.ext (mul_inv_cancel_left x.1.1 y.1.1)
          (Prod.ext (mul_inv_cancel_left x.1.2.1 y.1.2.1) (mul_inv_cancel_left x.1.2.2 y.1.2.2))

/-- Explicit 4-copy (`I = Fin 4`) same-column link relation encoding conjugation `w = x b x⁻¹`:
- Copy 0: `(x, b, x b)`
- Copy 1: `(w, x, w x)`
- Copy 2: `(x, 1, x)` (transfers `x` from col 0 to col 2 when col 1 is pinned to `1`)
- Copy 3: `(1, x, x)` (transfers `x` from col 2 to col 1 when col 0 is pinned to `1`)
Zero diagram pins are needed (`pins = fun _ _ _ => False`); `AnswerCounts.Local`'s pin predicate
fixes `(2, 1) = 1` and `(3, 0) = 1` relative to the all-identity reference assignment! -/
def conj4Links : Fin 3 → Fin 4 → Fin 4 → Prop
  | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ => True
  | ⟨2, _⟩, ⟨2, _⟩, ⟨3, _⟩ => True
  | ⟨1, _⟩, ⟨3, _⟩, ⟨1, _⟩ => True
  | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ => True
  | _, _, _ => False

/-- Explicit conjugacy-class finset `{x * b * x⁻¹ | x ∈ G}`. -/
def conjClassFinset (G : Type u) [Group G] [Fintype G] [DecidableEq G] (b : G) : Finset G :=
  Finset.univ.image (fun x : G => x * b * x⁻¹)

/-- Parametric legal solution `z_{x, b} : Fin 4 → R_G` realizing conjugation `w = x b x⁻¹`. -/
def conj4Sol {G : Type u} [Group G] (x b : G) : Fin 4 → GroupTriple G
  | ⟨0, _⟩ => mkGroupTriple x b
  | ⟨1, _⟩ => ⟨(x * b * x⁻¹, x, x * b), by dsimp only; rw [inv_mul_cancel_right]⟩
  | ⟨2, _⟩ => ⟨(x, 1, x), mul_one x⟩
  | ⟨3, _⟩ => ⟨(1, x, x), one_mul x⟩

/-- **Theorem 3.2 (Uniform 4-Copy Zero-Pin Conjugacy-Class Obstruction for EVERY Non-Abelian Finite Group):**
For **every** finite group `G` (`[Group G] [Fintype G] [DecidableEq G]`) that is non-abelian
(`∃ x b : G, x * b ≠ b * x`), the explicit **4-copy zero-pin** diagram `conj4Links` on `R_G`
explicitly violates `AnswerCounts.Local`! Moreover, under the two-slot pin `P = {(2, 1), (3, 0)}`
anchored at the all-identity assignment `r = conj4Sol 1 1`:
- For EVERY `b : G`, the partner set from slot `(0, 1)` (reading `b`) to slot `(1, 0)` (reading
  `w`) equals the exact conjugacy class `conjClassFinset G b`;
- At `b = 1`, the partner count is **`1`**;
- At any non-central `b` (`x * b ≠ b * x`), the partner count is **`|b^G| ≥ 2`**! -/
theorem nonabelian_group_table_uniform_4copy_obstruction
    (G : Type u) [Group G] [Fintype G] [DecidableEq G]
    (hnonab : ∃ x b : G, x * b ≠ b * x) :
    let sol := AnswerTransport.solutions (groupTableRead G) (fun _ _ _ => False) conj4Links
    let r : Fin 4 → GroupTriple G := conj4Sol 1 1
    let P : Fin 4 × Fin 3 → Prop := fun s => s = (2, 1) ∨ s = (3, 0)
    let W := sol.filter (fun u => ∀ k, P k →
      AnswerTransport.observe (groupTableRead G) u k =
      AnswerTransport.observe (groupTableRead G) r k)
    ¬ AnswerCounts.Local sol (AnswerTransport.observe (groupTableRead G)) ∧
    r ∈ W ∧
    (∀ b : G, conj4Sol 1 b ∈ W ∧
      AnswerCounts.partners W
        (fun u => AnswerTransport.observe (groupTableRead G) u (0, 1))
        (fun u => AnswerTransport.observe (groupTableRead G) u (1, 0))
        (conj4Sol 1 b) = conjClassFinset G b) ∧
    (conjClassFinset G 1).card = 1 ∧
    (∃ b : G, 2 ≤ (conjClassFinset G b).card) := by
  classical
  let sol := AnswerTransport.solutions (groupTableRead G) (fun _ _ _ => False) conj4Links
  let r : Fin 4 → GroupTriple G := conj4Sol 1 1
  let P : Fin 4 × Fin 3 → Prop := fun s => s = (2, 1) ∨ s = (3, 0)
  let W := sol.filter (fun u => ∀ k, P k →
    AnswerTransport.observe (groupTableRead G) u k =
    AnswerTransport.observe (groupTableRead G) r k)
  -- Helper: `conj4Sol x b` is always in `sol` and in `W`.
  have hmem_sol : ∀ x b : G, conj4Sol x b ∈ sol := by
    intro x b
    simp only [sol, AnswerTransport.solutions, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun _ _ _ h => h.elim, ?_⟩
    intro c i j hlink
    fin_cases c <;> fin_cases i <;> fin_cases j <;> simp only [conj4Links] at hlink <;> rfl
  have hmem_W : ∀ x b : G, conj4Sol x b ∈ W := by
    intro x b
    refine Finset.mem_filter.mpr ⟨hmem_sol x b, ?_⟩
    intro k hk
    rcases hk with rfl | rfl <;> rfl
  -- Helper: every `u ∈ W` satisfies `u(1).col0 = x * u(0).col1 * x⁻¹` where `x = u(0).col0`.
  have hconj_of_W : ∀ u ∈ W,
      AnswerTransport.observe (groupTableRead G) u (1, 0) =
        AnswerTransport.observe (groupTableRead G) u (0, 0) *
        AnswerTransport.observe (groupTableRead G) u (0, 1) *
        (AnswerTransport.observe (groupTableRead G) u (0, 0))⁻¹ := by
    intro u hu
    obtain ⟨hsol, hpin⟩ := Finset.mem_filter.mp hu
    have hlinks := (Finset.mem_filter.mp hsol).2.2
    have hp21 : groupTableRead G 1 (u 2) = 1 := hpin (2, 1) (Or.inl rfl)
    have hp30 : groupTableRead G 0 (u 3) = 1 := hpin (3, 0) (Or.inr rfl)
    have hl0 : groupTableRead G 0 (u 0) = groupTableRead G 0 (u 2) := hlinks 0 0 2 trivial
    have hl1 : groupTableRead G 2 (u 2) = groupTableRead G 2 (u 3) := hlinks 2 2 3 trivial
    have hl2 : groupTableRead G 1 (u 3) = groupTableRead G 1 (u 1) := hlinks 1 3 1 trivial
    have hl3 : groupTableRead G 2 (u 0) = groupTableRead G 2 (u 1) := hlinks 2 0 1 trivial
    have hu0 : groupTableRead G 0 (u 0) * groupTableRead G 1 (u 0) = groupTableRead G 2 (u 0) :=
      (u 0).property
    have hu1 : groupTableRead G 0 (u 1) * groupTableRead G 1 (u 1) = groupTableRead G 2 (u 1) :=
      (u 1).property
    have hu2 : groupTableRead G 0 (u 2) * groupTableRead G 1 (u 2) = groupTableRead G 2 (u 2) :=
      (u 2).property
    have hu3 : groupTableRead G 0 (u 3) * groupTableRead G 1 (u 3) = groupTableRead G 2 (u 3) :=
      (u 3).property
    rw [hp21, mul_one] at hu2
    rw [hp30, one_mul] at hu3
    have hx_eq : groupTableRead G 1 (u 1) = groupTableRead G 0 (u 0) :=
      hl2.symm.trans (hu3.trans (hl1.symm.trans (hu2.symm.trans hl0.symm)))
    have hprod : groupTableRead G 0 (u 1) * groupTableRead G 0 (u 0) =
        groupTableRead G 0 (u 0) * groupTableRead G 1 (u 0) := by
      calc groupTableRead G 0 (u 1) * groupTableRead G 0 (u 0)
          = groupTableRead G 0 (u 1) * groupTableRead G 1 (u 1) := by rw [hx_eq]
        _ = groupTableRead G 2 (u 1) := hu1
        _ = groupTableRead G 2 (u 0) := hl3.symm
        _ = groupTableRead G 0 (u 0) * groupTableRead G 1 (u 0) := hu0.symm
    exact eq_mul_inv_of_mul_eq hprod
  -- Exact partner set characterization for every `b : G`.
  have hpartners : ∀ b : G,
      AnswerCounts.partners W
        (fun u => AnswerTransport.observe (groupTableRead G) u (0, 1))
        (fun u => AnswerTransport.observe (groupTableRead G) u (1, 0))
        (conj4Sol 1 b) = conjClassFinset G b := by
    intro b
    ext w
    simp only [AnswerCounts.partners, conjClassFinset, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, ⟨huW, hub⟩, rfl⟩
      refine ⟨AnswerTransport.observe (groupTableRead G) u (0, 0), ?_⟩
      have h1 := hconj_of_W u huW
      have hub' : AnswerTransport.observe (groupTableRead G) u (0, 1) = b := hub
      rw [hub'] at h1
      exact h1.symm
    · rintro ⟨x, rfl⟩
      exact ⟨conj4Sol x b, ⟨hmem_W x b, rfl⟩, rfl⟩
  -- Partner count at `1` is `1`.
  have hcard1 : (conjClassFinset G 1).card = 1 := by
    have hset : conjClassFinset G 1 = {1} := by
      ext w
      simp [conjClassFinset, eq_comm]
    rw [hset, Finset.card_singleton]
  -- Partner count at any non-central `b` is `≥ 2`.
  obtain ⟨x₀, b₀, hxb⟩ := hnonab
  have hcard2 : 2 ≤ (conjClassFinset G b₀).card := by
    have hb₀_mem : b₀ ∈ conjClassFinset G b₀ :=
      Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by simp⟩
    have hconj_mem : x₀ * b₀ * x₀⁻¹ ∈ conjClassFinset G b₀ :=
      Finset.mem_image.mpr ⟨x₀, Finset.mem_univ x₀, rfl⟩
    have hne : x₀ * b₀ * x₀⁻¹ ≠ b₀ := by
      intro heq
      have h := congrArg (· * x₀) heq
      simp only [inv_mul_cancel_right] at h
      exact hxb h
    have hsub : ({b₀, x₀ * b₀ * x₀⁻¹} : Finset G) ⊆ conjClassFinset G b₀ := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hb₀_mem
      · rw [Finset.mem_singleton.mp hw']; exact hconj_mem
    have hpair := Finset.card_le_card hsub
    rw [Finset.card_pair hne.symm] at hpair
    exact hpair
  -- Therefore `Local` fails!
  have hnotLocal : ¬ AnswerCounts.Local sol (AnswerTransport.observe (groupTableRead G)) := by
    intro hLoc
    have hreg : AnswerCounts.Regular W
        (fun u => AnswerTransport.observe (groupTableRead G) u (0, 1))
        (fun u => AnswerTransport.observe (groupTableRead G) u (1, 0)) := by
      convert hLoc r (hmem_sol 1 1) P (0, 1) (1, 0)
    have heq := hreg (conj4Sol 1 1) (hmem_W 1 1) (conj4Sol 1 b₀) (hmem_W 1 b₀)
    rw [hpartners 1, hpartners b₀, hcard1] at heq
    omega
  exact ⟨hnotLocal, hmem_W 1 1, fun b => ⟨hmem_W 1 b, hpartners b⟩, hcard1, ⟨b₀, hcard2⟩⟩

/-- **Theorem 3.2b (Constant-Size 4-Copy Collapse of the Switch Law on Group Multiplication Tables):**
On `R_G` for ANY finite group `G` of ANY order, the single fixed 4-copy zero-pin diagram
`conj4Links` is BOTH necessary and sufficient for the full global Switch Law, for the existence
of a compatible left loop (`Transport`), and for commutativity of `G`! -/
theorem group_table_4copy_switchLaw_iff_comm
    (G : Type u) [Group G] [Fintype G] [DecidableEq G] :
    AnswerCounts.Local
      (AnswerTransport.solutions (groupTableRead G) (fun _ _ _ => False) conj4Links)
      (AnswerTransport.observe (groupTableRead G)) ↔
    (∀ a b : G, a * b = b * a) := by
  constructor
  · intro hLoc
    by_contra h
    push Not at h
    exact (nonabelian_group_table_uniform_4copy_obstruction G h).1 hLoc
  · intro hcomm
    obtain ⟨e, f, hf⟩ := (group_table_switchLaw_iff_comm G).2.mpr hcomm
    exact AnswerTransport.all_local hf (fun _ _ _ => False) conj4Links

/-- **Theorem 3.3 (Direct Formal Bridge Between Program 4's Switch Law and Program 2's
`GroupMaps` Complexity Dichotomy):**
For **every** finite group `G : Type` (`[Group G] [Fintype G] [DecidableEq G]`):
1. If `R_G` satisfies Program 4's Switch Law, then Program 2's `GroupMaps.Easy.abelian` supplies
   a single polynomial-size finite row solver answering all six homomorphism/epimorphism decision,
   counting, and modular problems;
2. If `R_G` violates Program 4's Switch Law (which by Theorem 3.2 already occurs on the explicit
   4-copy diagram `conj4Links`), then BOTH Program 2's NP-hardness reduction for `Epi`
   (`GroupMaps.Endpoints.onto_reduction`) AND `#P`-hardness reduction for `#Hom` and `#Epi`
   (`GroupMaps.Endpoints.exact`) apply to `G`! -/
theorem group_table_switchLaw_complexity_dichotomy
    (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    ((∀ (I : Type) [Fintype I] (pins : I → Fin 3 → G → Prop) (links : Fin 3 → I → I → Prop),
        AnswerCounts.Local
          (AnswerTransport.solutions (groupTableRead G) pins links)
          (AnswerTransport.observe (groupTableRead G))) →
      ∃ d : GroupMaps.Easy.Data,
        ∀ (Y : Type) [Finite Y] [DecidableEq Y] (ys : List Y), GroupMaps.Row.Enum ys →
          ∀ (P : GroupMaps.Sparse.Pres Y) (k : ℕ),
            GroupMaps.Sparse.Compiler.Specification
              (PresentedGroup (GroupMaps.Sparse.rels P)) G k (d.read ys P k)) ∧
    ((¬ ∀ (I : Type) [Fintype I] (pins : I → Fin 3 → G → Prop) (links : Fin 3 → I → I → Prop),
        AnswerCounts.Local
          (AnswerTransport.solutions (groupTableRead G) pins links)
          (AnswerTransport.observe (groupTableRead G))) →
      (∀ (m n : ℕ) (C : GroupMaps.Paths.Circuit m n),
        ∃ s, GroupMaps.Endpoints.proper s
            (GroupMaps.Decision.SparseDecision.cost (m + n) (Nat.card G)
              (GroupMaps.Decision.SAT.compact G)) ∧
          ((∃ w, C.accepts w = true) ↔ GroupMaps.Endpoints.yes G .onto s)) ∧
      (∃ D : GroupMaps.Plan G, D.R.powerset.card ≤ 2 ^ Nat.card (GroupMaps.MinNormal G) ∧
        ∀ (m n : ℕ) (C : GroupMaps.Paths.Circuit m n),
          GroupMaps.Endpoints.small D C ∧
          ∀ flag, D.exactDecoder (GroupMaps.wireCount C.encode)
            (fun S => GroupMaps.Endpoints.oracle G flag
              (GroupMaps.Endpoints.packet (D.query C.encode S))) = C.paths)) := by
  have hiff := group_table_switchLaw_iff_comm G
  constructor
  · intro hSW
    have hcomm : ∀ a b : G, a * b = b * a := hiff.2.mp (hiff.1.mp hSW)
    let _ : CommGroup G := { ‹Group G› with mul_comm := hcomm }
    exact GroupMaps.Easy.abelian G
  · intro hNotSW
    have hnonab : ∃ a b : G, a * b ≠ b * a := by
      by_contra h
      push Not at h
      exact hNotSW (hiff.1.mpr (hiff.2.mpr h))
    have hnoncomm : ∃ a b : G, ¬ Commute a b := by
      obtain ⟨a, b, hab⟩ := hnonab
      exact ⟨a, b, hab⟩
    exact ⟨fun m n C => GroupMaps.Endpoints.onto_reduction G hnonab C,
      GroupMaps.Endpoints.exact G hnoncomm⟩

end Theorem3GroupTableSwitchLaw

end MathDiscovery.FlagshipEnhancements.CrossPaperBridge
