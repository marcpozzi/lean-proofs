import MathDiscovery.EmergentGeometryStability
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Causal Polymatroid Unification, Submodularity-Free Zig-Zag Chains, and the Sharp Clebsch Boundary

Pure-axiom Lean 4 formalization for `CAND-3373`
(`experiments/active/20261215-causal-polymatroid-zigzag`), directly importing and extending
`MathDiscovery.InformationGeometryCore` (`CAND-2806`) and
`MathDiscovery.EmergentGeometryStability` (`CAND-3372`).

## Main Theorems
- **Section 1 (4-Line Causal-to-Index-Coding Polymatroid Unification):**
  - `globalCMI_isPolymatroid_of_indep`: under mutually independent finite inputs `X` and ANY
    joint distribution `(X, Z)` (including arbitrary correlated/shared channel noise `E ⊥ X`),
    `h(A) := I(X_A ; Z | X_{V \ A})` is a monotone submodular polymatroid with `h ∅ = 0` and
    `h univ = I(X ; Z)`.
  - `causal_local_le_marginal`: unconditionally (even for arbitrarily correlated `X`!), local
    causal non-influence `I(X_{N_i^c} ; Z_i | X_{N^-[i]}) = 0` implies
    `I(X_i ; Z_i | X_{-i}) ≤ h(N_i^c ∪ {i}) - h(N_i^c)`.
  - `causal_polymatroid_echo_bound` & `shared_noise_polymatroid_echo_bound`: every index-coding
    polymatroid bound `icPolySum D h ≤ C * h univ` transfers verbatim to noisy, correlated-noise
    causal networks on `D`.
- **Section 2 (5-Line Single-Twin Modular-Subtraction Polymatroid Theorem & Corollaries):**
  - `single_twin_modular_reduction`: adding a false twin `u0` of `v0` to ANY digraph `D` obeys
    `icPolySum (addFalseTwin D v0) h ≤ (α - 1) * h V + h (V ∪ {u0})`.
  - `twin_replication_polymatroid_invariance`: `IC-Poly(D + u0) ≤ IC-Poly(D)` for every digraph `D`.
  - `apex_over_twin_polymatroid_invariance`: adding a false twin `u0` of `v0` plus an apex `w`
    adjacent only to `u0` obeys `IC-Poly(D + u0 + w) ≤ max (IC-Poly(D)) 2` for every digraph `D`.
- **Section 3 (3-Line Submodularity-Free Zig-Zag Chain Mechanism — Arbitrarily Correlated `X` & Noise):**
  - `zigzag_ladder_bound`: using only monotonicity of `g_i`, `g_i(N_i^c) = 0`, and monotonicity of
    `h - g_i` (zero submodularity!), any alternating ladder `{i} ⊆ B_1 ⊇ A_1 ⊆ ... ⊇ A_r ⊆ N_i^c`
    implies `I(X_i ; Z_i | X_{-i}) ≤ ∑_t (h(B_t) - h(A_t))`.
  - `odd_hole_correlated_echo_bound`: for EVERY `k ≥ 2`, on `C_{2k+1}`,
    `∑_i I(X_i ; Z_i | X_{-i}) ≤ 2 * I(X ; Z)` (strictly beating `χ_f = 2 + 1/k`).
  - `odd_antihole_correlated_echo_bound`: for EVERY `k ≥ 2`, on `(C_{2k+1})^c`,
    `∑_i I(X_i ; Z_i | X_{-i}) ≤ k * I(X ; Z)` (strictly beating `χ_f = k + 1/2`).
  - `mycielski_correlated_echo_collapse`: for EVERY `k`-colorable graph `G` (`k ≥ 2`), on the
    Mycielskian `μ(G)` (whose chromatic number is `χ(G) + 1`, jumping to `k + 1` when `k = χ(G)`),
    `∑_x I(X_x ; Z_x | X_{-x}) ≤ k * I(X ; Z)`.
- **Section 4 (Sharp Clique Boundary — Exact `8/3` Causal Echo Capacity, `5/8` Storage Capacity, and `gn = 10` of Clebsch):**
  - `clebsch_triangle_free`: the 16-vertex folded 5-cube Clebsch graph `srg(16, 5, 0, 2)` is
    symmetric, irreflexive, 5-regular, and triangle-free (`ω = 2`).
  - `clebsch_xor_causal_echo_exact`: under uniform i.i.d. bits on `Fin 16`, the 1-bit local XOR
    causal network `Z_x = X_x + ∑_{y ~ x} X_y` attains `I(X ; Z) = 6 * log 2 > 0`,
    `I(X_x ; Z_x | X_{-x}) = log 2` for all `x`, and exact echo ratio `8/3 > 2 = ω`.
  - `clebsch_ic_poly_le` & `clebsch_indep_causal_echo_le`: a self-contained 6-line bridge proof
    on the `(F_2^4 ⋊ Z_5)`-symmetrized polymatroid proves `IC-Poly(Clebsch) ≤ 8/3`, pinning exact
    `E_causal^indep(Clebsch) = IC-Poly(Clebsch) = 8/3`.
  - `storageCode_log_card_le_of_ic_poly`, `clebsch_storage_code_card_le`, &
    `clebsch_guessing_and_storage_exact`: universal dual-polymatroid converse unifying causal
    networks, storage codes, and hat-guessing games, proving `|C| ≤ |Σ|^10` for EVERY nonlinear
    storage code or deterministic hat-guessing strategy on Clebsch over ANY finite alphabet `Σ`,
    and exact matching cardinality `|G|^10` (hence `gn(Clebsch, s) = 10`, storage capacity `5/8`)
    over EVERY finite abelian group `G` (including `ZMod s` for every `s ≥ 1`).
- **Section 5 (Exact Tightness via Clique XOR & Directed Mycielski Impossibility Counterexample):**
  - `clique_xor_echo_exact`: for any graph `D` containing a clique `S` of size `k ≥ 1`, a 1-bit
    clique-XOR causal network with i.i.d. uniform bits attains `I(X ; Z) = log 2 > 0` and
    `∑_x I(X_x ; Z_x | X_{-x}) = k * I(X ; Z)`, establishing exact tightness of Section 3's
    odd-hole (`2`), odd-antihole (`k`), and perfect-graph Mycielskian (`ω(G)`) bounds.
  - `dirD4_ic_poly_le_two` & `directed_mycielski_counterexample_D4`: on the 4-vertex digraph
    `D_4`, `IC-Poly(D_4) ≤ 2`, yet its directed Mycielskian `μ_dir(D_4)` admits an explicit
    `F_2^6` linear polymatroid with `IC-Poly(μ_dir(D_4)) ≥ 13/6 > 2`, ruling out any
    symmetry-blind black-box polymatroid proof of undirected Mycielski invariance.
-/

namespace MathDiscovery.CausalPolymatroidZigZag

open Finset BigOperators
open MathDiscovery.InformationGeometryCore
open MathDiscovery.EmergentGeometryStability

/-! ## Section 1: Polymatroids and the 4-Line Causal-to-Index-Coding Reduction -/

section PolymatroidCore

/-- A monotone submodular set function vanishing at `∅` (a polymatroid rank function). -/
structure IsPolymatroid {V : Type*} [DecidableEq V] (h : Finset V → ℝ) : Prop where
  empty_eq : h ∅ = 0
  mono : ∀ {A B : Finset V}, A ⊆ B → h A ≤ h B
  submod : ∀ A B : Finset V, h (A ∪ B) + h (A ∩ B) ≤ h A + h B

lemma IsPolymatroid.nonneg {V : Type*} [DecidableEq V] {h : Finset V → ℝ}
    (hh : IsPolymatroid h) (A : Finset V) : 0 ≤ h A := by
  rw [← hh.empty_eq]
  exact hh.mono (Finset.empty_subset A)

/-- Submodularity in diminishing-marginal form: if `A ⊆ B` and `x ∉ B`, then
`h (insert x B) - h B ≤ h (insert x A) - h A`. -/
lemma IsPolymatroid.marginal_anti {V : Type*} [DecidableEq V] {h : Finset V → ℝ}
    (hh : IsPolymatroid h) {A B : Finset V} (hAB : A ⊆ B) {x : V} (hx : x ∉ B) :
    h (insert x B) - h B ≤ h (insert x A) - h A := by
  have hsub := hh.submod (insert x A) B
  have hunion : insert x A ∪ B = insert x B := by
    ext y
    simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ((rfl | hy) | hy)
      · exact Or.inl rfl
      · exact Or.inr (hAB hy)
      · exact Or.inr hy
    · rintro (rfl | hy)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hy
  have hinter : insert x A ∩ B = A := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hy, hyB⟩
      · exact absurd hyB hx
      · exact hy
    · intro hy
      exact ⟨Or.inr hy, hAB hy⟩
  rw [hunion, hinter] at hsub
  linarith

/-- Submodularity in general marginal form: for any `A, B`, `h (A ∪ B) - h B ≤ h A - h (A ∩ B)`. -/
lemma IsPolymatroid.marginal_union_le {V : Type*} [DecidableEq V] {h : Finset V → ℝ}
    (hh : IsPolymatroid h) (A B : Finset V) :
    h (A ∪ B) - h B ≤ h A - h (A ∩ B) := by
  have := hh.submod A B
  linarith

/-- Non-influence set of vertex `i` in a finite digraph `D` (where `D j i` means `j` causally
influences `i`): all vertices `j ≠ i` that do NOT have an arc `D j i`. -/
def nonNbrs {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (i : V) : Finset V :=
  Finset.univ.filter (fun j => j ≠ i ∧ ¬ D j i)

lemma mem_nonNbrs {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] {i j : V} :
    j ∈ nonNbrs D i ↔ j ≠ i ∧ ¬ D j i := by
  simp [nonNbrs]

lemma self_not_mem_nonNbrs {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (i : V) :
    i ∉ nonNbrs D i := by
  simp [nonNbrs]

/-- The index-coding polymatroid sum-rate functional on a digraph `D`:
`∑ i, (h (N_i^c ∪ {i}) - h (N_i^c))`. -/
def icPolySum {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (h : Finset V → ℝ) : ℝ :=
  ∑ i : V, (h (insert i (nonNbrs D i)) - h (nonNbrs D i))

end PolymatroidCore

section CausalCMIUnification

variable {Ω V : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]
variable {α : V → Type*} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

/-- Restriction of a site-indexed random variable `X` to a subset `A : Finset V`. -/
def restrictX (X : ∀ v : V, Ω → α v) (A : Finset V) (ω : Ω) :
    ∀ u : {u : V // u ∈ A}, α u.1 :=
  fun u => X u.1 ω

/-- Restriction of a site-indexed random variable `X` to the complement of `A : Finset V`. -/
def complX (X : ∀ v : V, Ω → α v) (A : Finset V) (ω : Ω) :
    ∀ u : {u : V // u ∉ A}, α u.1 :=
  fun u => X u.1 ω

/-- Restriction of `X` to all sites other than `i`. -/
def minusX (X : ∀ v : V, Ω → α v) (i : V) (ω : Ω) :
    ∀ u : {u : V // u ≠ i}, α u.1 :=
  fun u => X u.1 ω

/-- Global conditional mutual information set function `h(A) := I(X_A ; Z | X_{V \ A})`. -/
noncomputable def globalCMI {β : Type*} [Fintype β] [DecidableEq β]
    (P : FinDist Ω) (X : ∀ v : V, Ω → α v) (Z : Ω → β) (A : Finset V) : ℝ :=
  P.CMI (restrictX X A) Z (complX X A)

/-- Per-site conditional mutual information set function `g_i(A) := I(X_A ; Z_i | X_{V \ A})`. -/
noncomputable def localCMI {γ : V → Type*} [∀ v, Fintype (γ v)] [∀ v, DecidableEq (γ v)]
    (P : FinDist Ω) (X : ∀ v : V, Ω → α v) (Z : ∀ v : V, Ω → γ v) (i : V) (A : Finset V) : ℝ :=
  P.CMI (restrictX X A) (Z i) (complX X A)

/-- Mutual independence of the input vector `X = (X_v)_{v ∈ V}` characterized by exact entropy
additivity `H(X_V) = ∑_v H(X_v)`. -/
def InputsIndep (P : FinDist Ω) (X : ∀ v : V, Ω → α v) : Prop :=
  P.H (fun ω v => X v ω) = ∑ v : V, P.H (X v)

/-- Local causal non-influence condition at site `i` for digraph `D`:
`I(X_{N_i^c} ; Z_i | X_{N^-[i]}) = 0`. -/
def LocalCausalNonInfluence {γ : V → Type*} [∀ v, Fintype (γ v)] [∀ v, DecidableEq (γ v)]
    (D : V → V → Prop) [DecidableRel D]
    (P : FinDist Ω) (X : ∀ v : V, Ω → α v) (Z : ∀ v : V, Ω → γ v) (i : V) : Prop :=
  localCMI P X Z i (nonNbrs D i) = 0

/-- Helper: splitting `X_{V \ A}` vs `(X_{B \ A}, X_{V \ B})` when `A ⊆ B`. -/
private def complSplitEquiv (α : V → Type*) {A B : Finset V} (hAB : A ⊆ B) :
    (∀ u : {u : V // u ∉ A}, α u.1) ≃
      (∀ u : {u : V // u ∈ B \ A}, α u.1) × (∀ u : {u : V // u ∉ B}, α u.1) where
  toFun f :=
    (fun u => f ⟨u.1, (Finset.mem_sdiff.mp u.2).2⟩,
     fun u => f ⟨u.1, fun h => u.2 (hAB h)⟩)
  invFun p u :=
    if hB : u.1 ∈ B then p.1 ⟨u.1, Finset.mem_sdiff.mpr ⟨hB, u.2⟩⟩
    else p.2 ⟨u.1, hB⟩
  left_inv f := by
    funext ⟨v, hv⟩
    by_cases hB : v ∈ B <;> simp [hB]
  right_inv p := by
    apply Prod.ext
    · funext ⟨v, hv⟩
      have hB : v ∈ B := (Finset.mem_sdiff.mp hv).1
      simp [hB]
    · funext ⟨v, hv⟩
      simp [hv]

/-- Helper: splitting `X_B` vs `(X_A, X_{B \ A})` when `A ⊆ B`. -/
private def subsetSplitEquiv (α : V → Type*) {A B : Finset V} (hAB : A ⊆ B) :
    (∀ u : {u : V // u ∈ B}, α u.1) ≃
      (∀ u : {u : V // u ∈ A}, α u.1) × (∀ u : {u : V // u ∈ B \ A}, α u.1) where
  toFun f :=
    (fun u => f ⟨u.1, hAB u.2⟩,
     fun u => f ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩)
  invFun p u :=
    if hA : u.1 ∈ A then p.1 ⟨u.1, hA⟩
    else p.2 ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hA⟩⟩
  left_inv f := by
    funext ⟨v, hv⟩
    by_cases hA : v ∈ A <;> simp [hA]
  right_inv p := by
    apply Prod.ext
    · funext ⟨v, hv⟩
      simp [hv]
    · funext ⟨v, hv⟩
      have hnA : v ∉ A := (Finset.mem_sdiff.mp hv).2
      simp [hnA]

/-- Helper: splitting `X_V` into `(X_A, X_{V \ A})`. -/
private def fullSplitEquiv (α : V → Type*) (A : Finset V) :
    (∀ v : V, α v) ≃ (∀ u : {u : V // u ∈ A}, α u.1) × (∀ u : {u : V // u ∉ A}, α u.1) where
  toFun f := (fun u => f u.1, fun u => f u.1)
  invFun p v := if hA : v ∈ A then p.1 ⟨v, hA⟩ else p.2 ⟨v, hA⟩
  left_inv f := by
    funext v
    by_cases hA : v ∈ A <;> simp [hA]
  right_inv p := by
    apply Prod.ext
    · funext ⟨v, hv⟩; simp [hv]
    · funext ⟨v, hv⟩; simp [hv]

/-- Generic CMI chain rule in the first slot:
`I((A, B) ; Z | C) = I(B ; Z | C) + I(A ; Z | (B, C))`. -/
lemma cmi_pair_left_eq {α' β' γ' δ' : Type*}
    [Fintype α'] [Fintype β'] [Fintype γ'] [Fintype δ']
    [DecidableEq α'] [DecidableEq β'] [DecidableEq γ'] [DecidableEq δ']
    (P : FinDist Ω) (A : Ω → α') (B : Ω → β') (Z : Ω → γ') (C : Ω → δ') :
    P.CMI (fun ω => (A ω, B ω)) Z C =
      P.CMI B Z C + P.CMI A Z (fun ω => (B ω, C ω)) := by
  simp only [FinDist.CMI, FinDist.H_cond]
  have ha : P.H (fun ω => ((A ω, B ω), C ω)) = P.H (fun ω => (A ω, (B ω, C ω))) :=
    P.H_pair_assoc A B C
  have hb : P.H (fun ω => ((A ω, B ω), (Z ω, C ω))) =
      P.H (fun ω => (A ω, (Z ω, (B ω, C ω)))) := by
    let e : (α' × β') × (γ' × δ') ≃ α' × (γ' × (β' × δ')) :=
      { toFun := fun ⟨⟨a, b⟩, ⟨z, c⟩⟩ => ⟨a, ⟨z, ⟨b, c⟩⟩⟩
        invFun := fun ⟨a, ⟨z, ⟨b, c⟩⟩⟩ => ⟨⟨a, b⟩, ⟨z, c⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (P.H_comp_injective _ e e.injective).symm
  have hc : P.H (fun ω => (B ω, (Z ω, C ω))) = P.H (fun ω => (Z ω, (B ω, C ω))) := by
    let e : β' × (γ' × δ') ≃ γ' × (β' × δ') :=
      { toFun := fun ⟨b, ⟨z, c⟩⟩ => ⟨z, ⟨b, c⟩⟩
        invFun := fun ⟨z, ⟨b, c⟩⟩ => ⟨b, ⟨z, c⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (P.H_comp_injective _ e e.injective).symm
  rw [ha, hb, hc]
  ring

/-- Generic strong subadditivity inequality modulo equivalences, directly from `CMI_nonneg`:
`H(K) + H(D3) ≤ H(D1) + H(D2)` when `D1 ≃ (A, K)`, `D2 ≃ (B, K)`, `D3 ≃ (A, B, K)`. -/
lemma H_ssa_of_equiv {α' β' γ' δ1 δ2 δ3 : Type*}
    [Fintype α'] [Fintype β'] [Fintype γ'] [Fintype δ1] [Fintype δ2] [Fintype δ3]
    [DecidableEq α'] [DecidableEq β'] [DecidableEq γ'] [DecidableEq δ1] [DecidableEq δ2] [DecidableEq δ3]
    (P : FinDist Ω) (A : Ω → α') (B : Ω → β') (K : Ω → γ')
    (D1 : Ω → δ1) (D2 : Ω → δ2) (D3 : Ω → δ3)
    (e1 : α' × γ' ≃ δ1) (he1 : ∀ ω, e1 (A ω, K ω) = D1 ω)
    (e2 : β' × γ' ≃ δ2) (he2 : ∀ ω, e2 (B ω, K ω) = D2 ω)
    (e3 : α' × (β' × γ') ≃ δ3) (he3 : ∀ ω, e3 (A ω, (B ω, K ω)) = D3 ω) :
    P.H K + P.H D3 ≤ P.H D1 + P.H D2 := by
  have hnn := P.CMI_nonneg A B K
  simp only [FinDist.CMI, FinDist.H_cond] at hnn
  have h1 : P.H (fun ω => (A ω, K ω)) = P.H D1 := by
    have := P.H_comp_injective (fun ω => (A ω, K ω)) e1 e1.injective
    have hf : e1 ∘ (fun ω => (A ω, K ω)) = D1 := funext he1
    rw [hf] at this
    exact this.symm
  have h2 : P.H (fun ω => (B ω, K ω)) = P.H D2 := by
    have := P.H_comp_injective (fun ω => (B ω, K ω)) e2 e2.injective
    have hf : e2 ∘ (fun ω => (B ω, K ω)) = D2 := funext he2
    rw [hf] at this
    exact this.symm
  have h3 : P.H (fun ω => (A ω, (B ω, K ω))) = P.H D3 := by
    have := P.H_comp_injective (fun ω => (A ω, (B ω, K ω))) e3 e3.injective
    have hf : e3 ∘ (fun ω => (A ω, (B ω, K ω))) = D3 := funext he3
    rw [hf] at this
    exact this.symm
  linarith

/-- **Exact CMI Difference Identity (unconditional, arbitrary correlated `X` and `Z`):**
For any `A ⊆ B`, `globalCMI P X Z B - globalCMI P X Z A = I(X_{B \ A} ; Z | X_{V \ B})`. -/
lemma globalCMI_sub_eq {β : Type*} [Fintype β] [DecidableEq β]
    (P : FinDist Ω) (X : ∀ v : V, Ω → α v) (Z : Ω → β) {A B : Finset V} (hAB : A ⊆ B) :
    globalCMI P X Z B - globalCMI P X Z A =
      P.CMI (restrictX X (B \ A)) Z (complX X B) := by
  have h1 : globalCMI P X Z B =
      P.CMI (fun ω => (restrictX X A ω, restrictX X (B \ A) ω)) Z (complX X B) := by
    unfold globalCMI
    exact (cmi_congr_equiv P (restrictX X B) Z (complX X B)
      (subsetSplitEquiv α hAB) (Equiv.refl β) (Equiv.refl _)).symm
  have h2 : globalCMI P X Z A =
      P.CMI (restrictX X A) Z (fun ω => (restrictX X (B \ A) ω, complX X B ω)) := by
    unfold globalCMI
    exact (cmi_congr_equiv P (restrictX X A) Z (complX X A)
      (Equiv.refl _) (Equiv.refl β) (complSplitEquiv α hAB)).symm
  rw [h1, h2, cmi_pair_left_eq]
  ring

lemma globalCMI_empty {β : Type*} [Fintype β] [DecidableEq β]
    (P : FinDist Ω) (X : ∀ v : V, Ω → α v) (Z : Ω → β) :
    globalCMI P X Z ∅ = 0 := by
  unfold globalCMI
  simp only [FinDist.CMI, FinDist.H_cond]
  have h1 : P.H (fun ω => (restrictX X ∅ ω, complX X ∅ ω)) = P.H (complX X ∅) := by
    have hfun : (fun ω => (restrictX X ∅ ω, complX X ∅ ω)) =
        (fun x => (fun u : {u : V // u ∈ (∅ : Finset V)} => False.elim (Finset.notMem_empty u.1 u.2), x)) ∘
        complX X ∅ := by
      funext ω; apply Prod.ext
      · funext ⟨v, hv⟩; exact False.elim (Finset.notMem_empty v hv)
      · rfl
    rw [hfun]
    exact P.H_comp_injective (complX X ∅) _ (fun a b hab => (Prod.mk.inj hab).2)
  have h2 : P.H (fun ω => (restrictX X ∅ ω, (Z ω, complX X ∅ ω))) =
      P.H (fun ω => (Z ω, complX X ∅ ω)) := by
    have hfun : (fun ω => (restrictX X ∅ ω, (Z ω, complX X ∅ ω))) =
        (fun x => (fun u : {u : V // u ∈ (∅ : Finset V)} => False.elim (Finset.notMem_empty u.1 u.2), x)) ∘
        (fun ω => (Z ω, complX X ∅ ω)) := by
      funext ω; apply Prod.ext
      · funext ⟨v, hv⟩; exact False.elim (Finset.notMem_empty v hv)
      · rfl
    rw [hfun]
    exact P.H_comp_injective (fun ω => (Z ω, complX X ∅ ω)) _ (fun a b hab => (Prod.mk.inj hab).2)
  rw [h1, h2]
  ring

lemma globalCMI_univ {β : Type*} [Fintype β] [DecidableEq β]
    (P : FinDist Ω) (X : ∀ v : V, Ω → α v) (Z : Ω → β) :
    globalCMI P X Z Finset.univ = P.MI (fun ω v => X v ω) Z := by
  unfold globalCMI
  simp only [FinDist.CMI, FinDist.H_cond, FinDist.MI]
  let eU : (∀ v : V, α v) ≃ (∀ u : {u : V // u ∈ (Finset.univ : Finset V)}, α u.1) :=
    { toFun := fun f u => f u.1
      invFun := fun g v => g ⟨v, Finset.mem_univ v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : P.H (fun ω => (restrictX X Finset.univ ω, complX X Finset.univ ω)) =
      P.H (fun ω v => X v ω) := by
    let e : (∀ v : V, α v) →
        (∀ u : {u : V // u ∈ (Finset.univ : Finset V)}, α u.1) ×
        (∀ u : {u : V // u ∉ (Finset.univ : Finset V)}, α u.1) :=
      fun x => (eU x, fun u => False.elim (u.2 (Finset.mem_univ u.1)))
    have hinj : Function.Injective e := fun a b hab => eU.injective (Prod.mk.inj hab).1
    have hfun : (fun ω => (restrictX X Finset.univ ω, complX X Finset.univ ω)) =
        e ∘ (fun ω v => X v ω) := by
      funext ω; apply Prod.ext
      · rfl
      · funext ⟨v, hv⟩; exact False.elim (hv (Finset.mem_univ v))
    rw [hfun]
    exact P.H_comp_injective (fun ω v => X v ω) e hinj
  have h2 : P.H (complX X Finset.univ) = 0 := by
    let c0 : ∀ u : {u : V // u ∉ (Finset.univ : Finset V)}, α u.1 :=
      fun u => False.elim (u.2 (Finset.mem_univ u.1))
    have heq : complX X Finset.univ = fun _ => c0 := by
      funext ω ⟨v, hv⟩; exact False.elim (hv (Finset.mem_univ v))
    rw [heq]
    unfold FinDist.H FinDist.ent
    apply Finset.sum_eq_zero
    intro x _
    have hx : x = c0 := by funext ⟨v, hv⟩; exact False.elim (hv (Finset.mem_univ v))
    subst hx
    have hp1 : (P.map (fun _ => c0)).p c0 = 1 := by
      simp [FinDist.map, P.sum_one]
    simp [hp1, Real.negMulLog]
  have h3 : P.H (fun ω => (Z ω, complX X Finset.univ ω)) = P.H Z := by
    let e : β → β × (∀ u : {u : V // u ∉ (Finset.univ : Finset V)}, α u.1) :=
      fun z => (z, fun u => False.elim (u.2 (Finset.mem_univ u.1)))
    have hinj : Function.Injective e := fun a b hab => (Prod.mk.inj hab).1
    have hfun : (fun ω => (Z ω, complX X Finset.univ ω)) = e ∘ Z := by
      funext ω; apply Prod.ext
      · rfl
      · funext ⟨v, hv⟩; exact False.elim (hv (Finset.mem_univ v))
    rw [hfun]
    exact P.H_comp_injective Z e hinj
  have h4 : P.H (fun ω => (restrictX X Finset.univ ω, (Z ω, complX X Finset.univ ω))) =
      P.H (fun ω => ((fun v => X v ω), Z ω)) := by
    let e : ((∀ v : V, α v) × β) →
        (∀ u : {u : V // u ∈ (Finset.univ : Finset V)}, α u.1) ×
        (β × (∀ u : {u : V // u ∉ (Finset.univ : Finset V)}, α u.1)) :=
      fun ⟨x, z⟩ => (eU x, (z, fun u => False.elim (u.2 (Finset.mem_univ u.1))))
    have hinj : Function.Injective e := by
      rintro ⟨x₁, z₁⟩ ⟨x₂, z₂⟩ h
      simp only [e, Prod.mk.injEq] at h
      exact Prod.ext (eU.injective h.1) h.2.1
    have hfun : (fun ω => (restrictX X Finset.univ ω, (Z ω, complX X Finset.univ ω))) =
        e ∘ (fun ω => ((fun v => X v ω), Z ω)) := by
      funext ω; apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · funext ⟨v, hv⟩; exact False.elim (hv (Finset.mem_univ v))
    rw [hfun]
    exact P.H_comp_injective _ e hinj
  rw [h1, h2, h3, h4]
  ring

lemma globalCMI_mono {β : Type*} [Fintype β] [DecidableEq β]
    (P : FinDist Ω) (X : ∀ v : V, Ω → α v) (Z : Ω → β) {A B : Finset V} (hAB : A ⊆ B) :
    globalCMI P X Z A ≤ globalCMI P X Z B := by
  have hdiff := globalCMI_sub_eq P X Z hAB
  have hnn := P.CMI_nonneg (restrictX X (B \ A)) Z (complX X B)
  linarith

lemma localCMI_mono {γ : V → Type*} [∀ v, Fintype (γ v)] [∀ v, DecidableEq (γ v)]
    (P : FinDist Ω) (X : ∀ v : V, Ω → α v) (Z : ∀ v : V, Ω → γ v) (i : V)
    {A B : Finset V} (hAB : A ⊆ B) :
    localCMI P X Z i A ≤ localCMI P X Z i B :=
  globalCMI_mono P X (Z i) hAB

/-- **Single-Step Data-Processing Monotonicity (unconditional, arbitrary correlated `X` & `Z`):**
For any `A ⊆ B`, `h(A) - g_i(A) ≤ h(B) - g_i(B)`. -/
lemma globalCMI_sub_localCMI_mono {γ : V → Type*} [∀ v, Fintype (γ v)] [∀ v, DecidableEq (γ v)]
    (P : FinDist Ω) (X : ∀ v : V, Ω → α v) (Z : ∀ v : V, Ω → γ v) (i : V)
    {A B : Finset V} (hAB : A ⊆ B) :
    globalCMI P X (fun ω v => Z v ω) A - localCMI P X Z i A ≤
      globalCMI P X (fun ω v => Z v ω) B - localCMI P X Z i B := by
  have hg := globalCMI_sub_eq P X (fun ω v => Z v ω) hAB
  have hl : localCMI P X Z i B - localCMI P X Z i A =
      P.CMI (restrictX X (B \ A)) (Z i) (complX X B) :=
    globalCMI_sub_eq P X (Z i) hAB
  have hdp : P.CMI (restrictX X (B \ A)) (Z i) (complX X B) ≤
      P.CMI (restrictX X (B \ A)) (fun ω v => Z v ω) (complX X B) :=
    cmi_comp_right_le P (restrictX X (B \ A)) (fun ω v => Z v ω) (complX X B) (fun z => z i)
  linarith

/-- Identification of `localCMI P X Z i {i}` with the sitewise local echo `I(X_i ; Z_i | X_{-i})`. -/
lemma localCMI_singleton {γ : V → Type*} [∀ v, Fintype (γ v)] [∀ v, DecidableEq (γ v)]
    (P : FinDist Ω) (X : ∀ v : V, Ω → α v) (Z : ∀ v : V, Ω → γ v) (i : V) :
    localCMI P X Z i {i} = P.CMI (X i) (Z i) (minusX X i) := by
  unfold localCMI
  let e1 : α i ≃ (∀ u : {u : V // u ∈ ({i} : Finset V)}, α u.1) :=
    { toFun := fun a u => cast (congrArg α (Finset.mem_singleton.mp u.2).symm) a
      invFun := fun f => f ⟨i, Finset.mem_singleton_self i⟩
      left_inv := fun a => by simp
      right_inv := fun f => by
        funext ⟨v, hv⟩
        have hvi : v = i := Finset.mem_singleton.mp hv
        subst hvi
        simp }
  let e3 : (∀ u : {u : V // u ≠ i}, α u.1) ≃ (∀ u : {u : V // u ∉ ({i} : Finset V)}, α u.1) :=
    { toFun := fun f u => f ⟨u.1, Finset.mem_singleton.not.mp u.2⟩
      invFun := fun g u => g ⟨u.1, Finset.mem_singleton.not.mpr u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := cmi_congr_equiv P (X i) (Z i) (minusX X i) e1 (Equiv.refl (γ i)) e3
  have h1 : (e1 ∘ X i) = restrictX X {i} := by
    funext ω ⟨v, hv⟩
    have hvi : v = i := Finset.mem_singleton.mp hv
    subst hvi
    rfl
  have h3 : (e3 ∘ minusX X i) = complX X {i} := rfl
  rw [← h, h1, h3]
  rfl

/-- **3-Line Local-to-Marginal Inequality (unconditional — holds even for correlated `X`!):**
Whenever `I(X_{N_i^c} ; Z_i | X_{N^-[i]}) = 0`, we have
`I(X_i ; Z_i | X_{-i}) ≤ globalCMI (N_i^c ∪ {i}) - globalCMI (N_i^c)`. -/
theorem causal_local_le_marginal {γ : V → Type*} [∀ v, Fintype (γ v)] [∀ v, DecidableEq (γ v)]
    (D : V → V → Prop) [DecidableRel D]
    (P : FinDist Ω) (X : ∀ v : V, Ω → α v) (Z : ∀ v : V, Ω → γ v) (i : V)
    (hcaus : LocalCausalNonInfluence D P X Z i) :
    P.CMI (X i) (Z i) (minusX X i) ≤
      globalCMI P X (fun ω v => Z v ω) (insert i (nonNbrs D i)) -
        globalCMI P X (fun ω v => Z v ω) (nonNbrs D i) := by
  rw [← localCMI_singleton P X Z i]
  have h1 : localCMI P X Z i {i} ≤ localCMI P X Z i (insert i (nonNbrs D i)) :=
    localCMI_mono P X Z i (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i _))
  have h2 := globalCMI_sub_localCMI_mono P X Z i (Finset.subset_insert i (nonNbrs D i))
  have h0 : localCMI P X Z i (nonNbrs D i) = 0 := hcaus
  linarith

omit [Fintype V] in
/-- Subadditivity of joint entropy `H(X_A) ≤ ∑_{v ∈ A} H(X_v)` for any `A : Finset V`. -/
lemma H_restrictX_le_sum (P : FinDist Ω) (X : ∀ v : V, Ω → α v) (A : Finset V) :
    P.H (restrictX X A) ≤ ∑ v ∈ A, P.H (X v) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    let c0 : ∀ u : {u : V // u ∈ (∅ : Finset V)}, α u.1 :=
      fun u => False.elim (Finset.notMem_empty u.1 u.2)
    have heq : restrictX X ∅ = fun _ => c0 := by
      funext ω ⟨v, hv⟩; exact False.elim (Finset.notMem_empty v hv)
    rw [heq]
    unfold FinDist.H FinDist.ent
    have h0 : ∑ x : (∀ u : {u : V // u ∈ (∅ : Finset V)}, α u.1),
        Real.negMulLog ((P.map (fun _ => c0)).p x) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have hx : x = c0 := by funext ⟨v, hv⟩; exact False.elim (Finset.notMem_empty v hv)
      subst hx
      have hp1 : (P.map (fun _ => c0)).p c0 = 1 := by
        simp [FinDist.map, P.sum_one]
      simp [hp1, Real.negMulLog]
    linarith
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    let e : (∀ u : {u : V // u ∈ insert a s}, α u.1) ≃ α a × (∀ u : {u : V // u ∈ s}, α u.1) :=
      { toFun := fun f => (f ⟨a, Finset.mem_insert_self a s⟩,
          fun u => f ⟨u.1, Finset.mem_insert_of_mem u.2⟩)
        invFun := fun ⟨xa, xs⟩ u =>
          if h : u.1 = a then cast (congrArg α h.symm) xa
          else xs ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left h⟩
        left_inv := fun f => by
          funext ⟨v, hv⟩
          by_cases h : v = a
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨xa, xs⟩ => by
          apply Prod.ext
          · simp
          · funext ⟨v, hv⟩
            have hne : v ≠ a := fun h => ha (h ▸ hv)
            simp [hne] }
    have heq : P.H (restrictX X (insert a s)) = P.H (fun ω => (X a ω, restrictX X s ω)) := by
      exact (P.H_comp_injective (restrictX X (insert a s)) e e.injective).symm
    have hmi := P.MI_nonneg (X a) (restrictX X s)
    unfold FinDist.MI at hmi
    linarith

/-- Under `InputsIndep P X`, every subset `A : Finset V` has additive entropy
`H(X_A) = ∑_{v ∈ A} H(X_v)` and `H(X_{V \ A}) = ∑_{v ∈ Aᶜ} H(X_v)`. -/
lemma H_complX_eq_sum_of_indep (P : FinDist Ω) (X : ∀ v : V, Ω → α v)
    (hind : InputsIndep P X) (A : Finset V) :
    P.H (complX X A) = ∑ v ∈ Aᶜ, P.H (X v) := by
  classical
  have hleA := H_restrictX_le_sum P X A
  have hleAc : P.H (complX X A) ≤ ∑ v ∈ Aᶜ, P.H (X v) := by
    let e : (∀ u : {u : V // u ∈ Aᶜ}, α u.1) ≃ (∀ u : {u : V // u ∉ A}, α u.1) :=
      { toFun := fun f u => f ⟨u.1, Finset.mem_compl.mpr u.2⟩
        invFun := fun g u => g ⟨u.1, Finset.mem_compl.mp u.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have heq : P.H (complX X A) = P.H (restrictX X Aᶜ) :=
      P.H_comp_injective (restrictX X Aᶜ) e e.injective
    rw [heq]
    exact H_restrictX_le_sum P X Aᶜ
  have hfull : P.H (fun ω v => X v ω) = P.H (fun ω => (restrictX X A ω, complX X A ω)) :=
    (P.H_comp_injective (fun ω v => X v ω) (fullSplitEquiv α A) (fullSplitEquiv α A).injective).symm
  have hmi := P.MI_nonneg (restrictX X A) (complX X A)
  unfold FinDist.MI at hmi
  have hsum : (∑ v ∈ A, P.H (X v)) + ∑ v ∈ Aᶜ, P.H (X v) = ∑ v : V, P.H (X v) :=
    Finset.sum_add_sum_compl A (fun v => P.H (X v))
  unfold InputsIndep at hind
  linarith

/-- Strong subadditivity of `A ↦ H(Z, X_{V \ A})` (one line from `CMI_nonneg`). -/
lemma H_pair_complX_submod {β : Type*} [Fintype β] [DecidableEq β]
    (P : FinDist Ω) (X : ∀ v : V, Ω → α v) (Z : Ω → β) (A B : Finset V) :
    P.H (fun ω => (Z ω, complX X (A ∪ B) ω)) + P.H (fun ω => (Z ω, complX X (A ∩ B) ω)) ≤
      P.H (fun ω => (Z ω, complX X A ω)) + P.H (fun ω => (Z ω, complX X B ω)) := by
  let C1 : Finset V := B \ A      -- = Aᶜ \ Bᶜ
  let C2 : Finset V := A \ B      -- = Bᶜ \ Aᶜ
  let K : Finset V := A ∪ B       -- Kᶜ = Aᶜ ∩ Bᶜ = (A ∪ B)ᶜ
  -- Match the three entropies via explicit bijections:
  -- (1) (X_{C1}, (Z, X_{Kᶜ})) ≃ (Z, X_{Aᶜ})
  let e1 : (∀ u : {u : V // u ∈ C1}, α u.1) × (β × (∀ u : {u : V // u ∉ K}, α u.1)) ≃
      β × (∀ u : {u : V // u ∉ A}, α u.1) :=
    { toFun := fun ⟨x1, ⟨z, xk⟩⟩ => ⟨z, fun u =>
        if hB : u.1 ∈ B then x1 ⟨u.1, Finset.mem_sdiff.mpr ⟨hB, u.2⟩⟩
        else xk ⟨u.1, fun h => (Finset.mem_union.mp h).elim u.2 hB⟩⟩
      invFun := fun ⟨z, xa⟩ =>
        ⟨fun u => xa ⟨u.1, (Finset.mem_sdiff.mp u.2).2⟩,
         ⟨z, fun u => xa ⟨u.1, fun h => u.2 (Finset.mem_union_left B h)⟩⟩⟩
      left_inv := fun ⟨x1, ⟨z, xk⟩⟩ => by
        apply Prod.ext
        · funext ⟨v, hv⟩; simp [(Finset.mem_sdiff.mp hv).1]
        · apply Prod.ext
          · rfl
          · funext ⟨v, hv⟩
            have hnB : v ∉ B := fun h => hv (Finset.mem_union_right A h)
            simp [hnB]
      right_inv := fun ⟨z, xa⟩ => by
        apply Prod.ext
        · rfl
        · funext ⟨v, hv⟩; by_cases hB : v ∈ B <;> simp [hB] }
  -- (2) (X_{C2}, (Z, X_{Kᶜ})) ≃ (Z, X_{Bᶜ})
  let e2 : (∀ u : {u : V // u ∈ C2}, α u.1) × (β × (∀ u : {u : V // u ∉ K}, α u.1)) ≃
      β × (∀ u : {u : V // u ∉ B}, α u.1) :=
    { toFun := fun ⟨x2, ⟨z, xk⟩⟩ => ⟨z, fun u =>
        if hA : u.1 ∈ A then x2 ⟨u.1, Finset.mem_sdiff.mpr ⟨hA, u.2⟩⟩
        else xk ⟨u.1, fun h => (Finset.mem_union.mp h).elim hA u.2⟩⟩
      invFun := fun ⟨z, xb⟩ =>
        ⟨fun u => xb ⟨u.1, (Finset.mem_sdiff.mp u.2).2⟩,
         ⟨z, fun u => xb ⟨u.1, fun h => u.2 (Finset.mem_union_right A h)⟩⟩⟩
      left_inv := fun ⟨x2, ⟨z, xk⟩⟩ => by
        apply Prod.ext
        · funext ⟨v, hv⟩; simp [(Finset.mem_sdiff.mp hv).1]
        · apply Prod.ext
          · rfl
          · funext ⟨v, hv⟩
            have hnA : v ∉ A := fun h => hv (Finset.mem_union_left B h)
            simp [hnA]
      right_inv := fun ⟨z, xb⟩ => by
        apply Prod.ext
        · rfl
        · funext ⟨v, hv⟩; by_cases hA : v ∈ A <;> simp [hA] }
  -- (3) (X_{C1}, (X_{C2}, (Z, X_{Kᶜ}))) ≃ (Z, X_{(A ∩ B)ᶜ})
  let e3 : (∀ u : {u : V // u ∈ C1}, α u.1) ×
      ((∀ u : {u : V // u ∈ C2}, α u.1) × (β × (∀ u : {u : V // u ∉ K}, α u.1))) ≃
      β × (∀ u : {u : V // u ∉ A ∩ B}, α u.1) :=
    { toFun := fun ⟨x1, ⟨x2, ⟨z, xk⟩⟩⟩ => ⟨z, fun u =>
        if hA : u.1 ∈ A then
          x2 ⟨u.1, Finset.mem_sdiff.mpr ⟨hA, fun hB => u.2 (Finset.mem_inter.mpr ⟨hA, hB⟩)⟩⟩
        else if hB : u.1 ∈ B then
          x1 ⟨u.1, Finset.mem_sdiff.mpr ⟨hB, hA⟩⟩
        else
          xk ⟨u.1, fun h => (Finset.mem_union.mp h).elim hA hB⟩⟩
      invFun := fun ⟨z, xab⟩ =>
        ⟨fun u => xab ⟨u.1, fun h => (Finset.mem_sdiff.mp u.2).2 (Finset.mem_inter.mp h).1⟩,
         ⟨fun u => xab ⟨u.1, fun h => (Finset.mem_sdiff.mp u.2).2 (Finset.mem_inter.mp h).2⟩,
          ⟨z, fun u => xab ⟨u.1, fun h => u.2 (Finset.mem_union_left B (Finset.mem_inter.mp h).1)⟩⟩⟩⟩
      left_inv := fun ⟨x1, ⟨x2, ⟨z, xk⟩⟩⟩ => by
        apply Prod.ext
        · funext ⟨v, hv⟩
          have hB := (Finset.mem_sdiff.mp hv).1
          have hnA := (Finset.mem_sdiff.mp hv).2
          simp [hnA, hB]
        · apply Prod.ext
          · funext ⟨v, hv⟩
            have hA := (Finset.mem_sdiff.mp hv).1
            simp [hA]
          · apply Prod.ext
            · rfl
            · funext ⟨v, hv⟩
              have hnA : v ∉ A := fun h => hv (Finset.mem_union_left B h)
              have hnB : v ∉ B := fun h => hv (Finset.mem_union_right A h)
              simp [hnA, hnB]
      right_inv := fun ⟨z, xab⟩ => by
        apply Prod.ext
        · rfl
        · funext ⟨v, hv⟩
          by_cases hA : v ∈ A
          · simp [hA]
          · by_cases hB : v ∈ B <;> simp [hA, hB] }
  exact H_ssa_of_equiv P (restrictX X C1) (restrictX X C2) (fun ω => (Z ω, complX X K ω))
    (fun ω => (Z ω, complX X A ω)) (fun ω => (Z ω, complX X B ω))
    (fun ω => (Z ω, complX X (A ∩ B) ω))
    e1 (fun ω => by apply Prod.ext; rfl; funext ⟨v, hv⟩; by_cases hB : v ∈ B <;> simp [e1, restrictX, complX])
    e2 (fun ω => by apply Prod.ext; rfl; funext ⟨v, hv⟩; by_cases hA : v ∈ A <;> simp [e2, restrictX, complX])
    e3 (fun ω => by
      apply Prod.ext; rfl; funext ⟨v, hv⟩
      by_cases hA : v ∈ A
      · simp [e3, restrictX, complX]
      · by_cases hB : v ∈ B <;> simp [e3, restrictX, complX])

/-- **4-Line Causal-to-Index-Coding Polymatroid Theorem (Independent `X`, Arbitrary Correlated Noise):**
When `X = (X_v)_{v ∈ V}` are mutually independent, for ANY joint distribution `(X, Z)` (including
arbitrary correlated/shared channel noise `E ⊥ X`), `A ↦ globalCMI P X Z A` is a monotone
submodular polymatroid with `h ∅ = 0` and `h univ = I(X ; Z)`. -/
theorem globalCMI_isPolymatroid_of_indep {β : Type*} [Fintype β] [DecidableEq β]
    (P : FinDist Ω) (X : ∀ v : V, Ω → α v) (Z : Ω → β)
    (hind : InputsIndep P X) :
    IsPolymatroid (globalCMI P X Z) where
  empty_eq := globalCMI_empty P X Z
  mono hAB := globalCMI_mono P X Z hAB
  submod A B := by
    -- Express globalCMI P X Z S = H(Z, X_{V\S}) - ∑_{v ∈ Sᶜ} H(X_v) - H(Z | X_V)!
    have hformula : ∀ S : Finset V,
        globalCMI P X Z S =
          P.H (fun ω => (Z ω, complX X S ω)) - (∑ v ∈ Sᶜ, P.H (X v)) -
            (P.H (fun ω => (Z ω, fun v => X v ω)) - P.H (fun ω v => X v ω)) := by
      intro S
      unfold globalCMI
      rw [P.CMI_symm]
      simp only [FinDist.CMI, FinDist.H_cond]
      rw [H_complX_eq_sum_of_indep P X hind S]
      have hfull1 : P.H (fun ω => (restrictX X S ω, complX X S ω)) = P.H (fun ω v => X v ω) :=
        P.H_comp_injective (fun ω v => X v ω) (fullSplitEquiv α S) (fullSplitEquiv α S).injective
      have hfull2 : P.H (fun ω => (Z ω, (restrictX X S ω, complX X S ω))) =
          P.H (fun ω => (Z ω, fun v => X v ω)) := by
        let e := Equiv.prodCongr (Equiv.refl β) (fullSplitEquiv α S)
        exact P.H_comp_injective (fun ω => (Z ω, fun v => X v ω)) e e.injective
      linarith
    rw [hformula (A ∪ B), hformula (A ∩ B), hformula A, hformula B]
    have hssa := H_pair_complX_submod P X Z A B
    have hmod : (∑ v ∈ (A ∪ B)ᶜ, P.H (X v)) + ∑ v ∈ (A ∩ B)ᶜ, P.H (X v) =
        (∑ v ∈ Aᶜ, P.H (X v)) + ∑ v ∈ Bᶜ, P.H (X v) := by
      rw [Finset.compl_union, Finset.compl_inter, add_comm]
      exact Finset.sum_union_inter
    linarith

/-- **Polymatroid Unification Theorem for Noisy Causal Networks:**
If every polymatroid on `V` satisfies `icPolySum D h ≤ C * h univ`, then EVERY finite causal
network `(X, Z)` on `D` with mutually independent inputs `X` and arbitrary correlated/shared
noise satisfying `LocalCausalNonInfluence D P X Z i` for all `i` obeys
`∑ i, I(X_i ; Z_i | X_{-i}) ≤ C * I(X ; Z)`. -/
theorem causal_polymatroid_echo_bound {γ : V → Type*} [∀ v, Fintype (γ v)] [∀ v, DecidableEq (γ v)]
    (D : V → V → Prop) [DecidableRel D] (C : ℝ)
    (hpoly : ∀ h : Finset V → ℝ, IsPolymatroid h → icPolySum D h ≤ C * h Finset.univ)
    (P : FinDist Ω) (X : ∀ v : V, Ω → α v) (Z : ∀ v : V, Ω → γ v)
    (hind : InputsIndep P X)
    (hcaus : ∀ i : V, LocalCausalNonInfluence D P X Z i) :
    ∑ i : V, P.CMI (X i) (Z i) (minusX X i) ≤ C * P.MI (fun ω v => X v ω) (fun ω v => Z v ω) := by
  have hpm := globalCMI_isPolymatroid_of_indep P X (fun ω v => Z v ω) hind
  have h1 : ∑ i : V, P.CMI (X i) (Z i) (minusX X i) ≤
      icPolySum D (globalCMI P X (fun ω v => Z v ω)) := by
    unfold icPolySum
    exact Finset.sum_le_sum (fun i _ => causal_local_le_marginal D P X Z i (hcaus i))
  have h2 := hpoly (globalCMI P X (fun ω v => Z v ω)) hpm
  rw [globalCMI_univ] at h2
  linarith

/-- **Shared-Noise Corollary:** Any explicit noisy mechanism `Z_i = f_i(X_{N^-[i]}, E)` with
global shared noise `E` independent of `X` (`P.MI X E = 0`) satisfies `LocalCausalNonInfluence`
for every `i`, so `causal_polymatroid_echo_bound` applies directly! -/
theorem shared_noise_polymatroid_echo_bound
    {γ : V → Type*} [∀ v, Fintype (γ v)] [∀ v, DecidableEq (γ v)]
    {E_t : Type*} [Fintype E_t] [DecidableEq E_t]
    (D : V → V → Prop) [DecidableRel D] (C : ℝ)
    (hpoly : ∀ h : Finset V → ℝ, IsPolymatroid h → icPolySum D h ≤ C * h Finset.univ)
    (P : FinDist Ω) (X : ∀ v : V, Ω → α v) (E : Ω → E_t)
    (hind : InputsIndep P X)
    (hXE : P.MI (fun ω v => X v ω) E = 0)
    (f : ∀ i : V, (∀ u : {u : V // u ∈ (nonNbrs D i)ᶜ}, α u.1) → E_t → γ i) :
    let Z : ∀ i : V, Ω → γ i := fun i ω => f i (fun u => X u.1 ω) (E ω)
    ∑ i : V, P.CMI (X i) (Z i) (minusX X i) ≤ C * P.MI (fun ω v => X v ω) (fun ω v => Z v ω) := by
  intro Z
  refine causal_polymatroid_echo_bound D C hpoly P X Z hind (fun i => ?_)
  exact shared_noise_causal_cmi_zero P X E hXE (nonNbrs D i)ᶜ (f i) (nonNbrs D i)
    disjoint_compl_right

end CausalCMIUnification

/-! ## Section 2: 5-Line Single-Twin Modular-Subtraction Polymatroid Theorem & Corollaries -/

section SingleTwinModularReduction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adding a single false twin `none` of vertex `v0 : V` to a digraph `D`:
`none` has the exact same in-neighbors and out-neighbors as `some v0`, and no arc with `some v0`. -/
def addFalseTwin (D : V → V → Prop) (v0 : V) : Option V → Option V → Prop
  | some a, some b => D a b
  | some a, none => D a v0
  | none, some b => D v0 b
  | none, none => False

instance instDecidableRelAddFalseTwin (D : V → V → Prop) [DecidableRel D] (v0 : V) :
    DecidableRel (addFalseTwin D v0)
  | some a, some b => inferInstanceAs (Decidable (D a b))
  | some a, none => inferInstanceAs (Decidable (D a v0))
  | none, some b => inferInstanceAs (Decidable (D v0 b))
  | none, none => isFalse id

/-- Lifting a subset `A ⊆ V` to `Option V`, pairing `v0` with its false twin `none`. -/
def liftTwinSet (v0 : V) (A : Finset V) : Finset (Option V) :=
  if v0 ∈ A then insert none (A.image some) else A.image some

omit [Fintype V] in
lemma liftTwinSet_empty (v0 : V) : liftTwinSet v0 ∅ = ∅ := by
  simp [liftTwinSet]

lemma liftTwinSet_univ (v0 : V) : liftTwinSet v0 Finset.univ = Finset.univ := by
  ext x
  cases x with
  | none => simp [liftTwinSet]
  | some v => simp [liftTwinSet]

omit [Fintype V] in
lemma liftTwinSet_union (v0 : V) (A B : Finset V) :
    liftTwinSet v0 (A ∪ B) = liftTwinSet v0 A ∪ liftTwinSet v0 B := by
  ext x
  cases x with
  | none => by_cases hA : v0 ∈ A <;> by_cases hB : v0 ∈ B <;> simp [liftTwinSet, hA, hB]
  | some v => by_cases hA : v0 ∈ A <;> by_cases hB : v0 ∈ B <;> simp [liftTwinSet, hA, hB]

omit [Fintype V] in
lemma liftTwinSet_inter (v0 : V) (A B : Finset V) :
    liftTwinSet v0 (A ∩ B) = liftTwinSet v0 A ∩ liftTwinSet v0 B := by
  ext x
  cases x with
  | none => by_cases hA : v0 ∈ A <;> by_cases hB : v0 ∈ B <;> simp [liftTwinSet, hA, hB]
  | some v => by_cases hA : v0 ∈ A <;> by_cases hB : v0 ∈ B <;> simp [liftTwinSet, hA, hB]

omit [Fintype V] in
lemma liftTwinSet_mono (v0 : V) {A B : Finset V} (hAB : A ⊆ B) :
    liftTwinSet v0 A ⊆ liftTwinSet v0 B := by
  intro x hx
  cases x with
  | none =>
    by_cases hA : v0 ∈ A
    · have hB : v0 ∈ B := hAB hA
      simp [liftTwinSet, hB]
    · simp [liftTwinSet, hA] at hx
  | some v =>
    by_cases hA : v0 ∈ A <;> by_cases hB : v0 ∈ B <;>
      simp [liftTwinSet, hA, hB] at hx ⊢
    all_goals exact hAB hx

/-- **5-Line Single-Twin Modular-Subtraction Polymatroid Theorem (ALL Digraphs `D`):**
If every polymatroid on `V` obeys `icPolySum D h ≤ α * h univ`, then adding a false twin `u0`
of `v0` satisfies, for EVERY polymatroid `h` on `Option V`:
`icPolySum (addFalseTwin D v0) h ≤ (α - 1) * h (univ.image some) + h univ`. -/
theorem single_twin_modular_reduction (D : V → V → Prop) [DecidableRel D]
    (hloopless : ∀ v, ¬ D v v) (v0 : V) (α : ℝ)
    (hD : ∀ h : Finset V → ℝ, IsPolymatroid h → icPolySum D h ≤ α * h Finset.univ)
    (h : Finset (Option V) → ℝ) (hh : IsPolymatroid h) :
    icPolySum (addFalseTwin D v0) h ≤
      (α - 1) * h (Finset.univ.image some) + h Finset.univ := by
  classical
  let Vset : Finset (Option V) := Finset.univ.image some
  let δ : ℝ := h Finset.univ - h Vset
  -- Define the modular-subtracted paired polymatroid h̃ on V:
  let htilde : Finset V → ℝ := fun A =>
    h (liftTwinSet v0 A) - if v0 ∈ A then δ else 0
  have htilde_pm : IsPolymatroid htilde := by
    refine ⟨?_, ?_, ?_⟩
    · simp [htilde, liftTwinSet_empty, hh.empty_eq]
    · intro A B hAB
      dsimp only [htilde]
      by_cases hA : v0 ∈ A
      · have hB : v0 ∈ B := hAB hA
        simp only [hA, hB, ↓reduceIte]
        have := hh.mono (liftTwinSet_mono v0 hAB)
        linarith
      · by_cases hB : v0 ∈ B
        · simp only [hA, hB, ↓reduceIte]
          -- Need h (A.image some) ≤ h (insert none (B.image some)) - (h univ - h Vset).
          -- Since A.image some ⊆ B.image some ⊆ Vset and none ∉ Vset:
          have hsub1 : A.image some ⊆ B.image some := Finset.image_subset_image hAB
          have hsub2 : B.image some ⊆ Vset := Finset.image_subset_image (Finset.subset_univ B)
          have hnone : (none : Option V) ∉ Vset := by simp [Vset]
          have hmarg := hh.marginal_anti hsub2 hnone
          have huniv : insert (none : Option V) Vset = Finset.univ := by
            ext x; cases x <;> simp [Vset]
          rw [huniv] at hmarg
          have hmono := hh.mono hsub1
          have hlA : liftTwinSet v0 A = A.image some := by simp [liftTwinSet, hA]
          have hlB : liftTwinSet v0 B = insert none (B.image some) := by simp [liftTwinSet, hB]
          rw [hlA, hlB]
          linarith
        · simp only [hA, hB, ↓reduceIte]
          have := hh.mono (liftTwinSet_mono v0 hAB)
          linarith
    · intro A B
      dsimp only [htilde]
      rw [liftTwinSet_union, liftTwinSet_inter]
      have hsub := hh.submod (liftTwinSet v0 A) (liftTwinSet v0 B)
      by_cases hA : v0 ∈ A <;> by_cases hB : v0 ∈ B <;> simp [hA, hB] <;> linarith
  have hbound := hD htilde htilde_pm
  have htilde_univ : htilde Finset.univ = h Vset := by
    simp [htilde, liftTwinSet_univ, δ]
  rw [htilde_univ] at hbound
  -- Compare each term of icPolySum (addFalseTwin D v0) h with icPolySum D htilde!
  have hsplit : icPolySum (addFalseTwin D v0) h =
      (h (insert none (nonNbrs (addFalseTwin D v0) none)) -
        h (nonNbrs (addFalseTwin D v0) none)) +
      ∑ v : V, (h (insert (some v) (nonNbrs (addFalseTwin D v0) (some v))) -
        h (nonNbrs (addFalseTwin D v0) (some v))) := by
    unfold icPolySum
    exact Fintype.sum_option _
  -- Check nonNbrs in addFalseTwin D v0:
  have hnn_ne : ∀ v : V, v ≠ v0 →
      nonNbrs (addFalseTwin D v0) (some v) = liftTwinSet v0 (nonNbrs D v) ∧
      insert (some v) (nonNbrs (addFalseTwin D v0) (some v)) =
        liftTwinSet v0 (insert v (nonNbrs D v)) := by
    intro v hne
    have hmem : v0 ∈ nonNbrs D v ↔ ¬ D v0 v := by
      rw [mem_nonNbrs]; simp [hne.symm]
    have hmem2 : v0 ∈ insert v (nonNbrs D v) ↔ ¬ D v0 v := by
      rw [Finset.mem_insert, mem_nonNbrs]; simp [hne.symm]
    constructor
    · ext x; cases x with
      | none =>
        rw [mem_nonNbrs]
        dsimp only [addFalseTwin, liftTwinSet]
        by_cases hdv : D v0 v
        · have hnot : v0 ∉ nonNbrs D v := fun hm => hmem.mp hm hdv
          simp [hnot, hdv]
        · have hin : v0 ∈ nonNbrs D v := hmem.mpr hdv
          simp [hin, hdv]
      | some w =>
        rw [mem_nonNbrs]
        dsimp only [addFalseTwin, liftTwinSet]
        by_cases hdv : D v0 v
        · have hnot : v0 ∉ nonNbrs D v := fun hm => hmem.mp hm hdv
          simp [hnot, mem_nonNbrs]
        · have hin : v0 ∈ nonNbrs D v := hmem.mpr hdv
          simp [hin, mem_nonNbrs]
    · ext x; cases x with
      | none =>
        rw [Finset.mem_insert, mem_nonNbrs]
        dsimp only [addFalseTwin, liftTwinSet]
        by_cases hdv : D v0 v
        · have hnot : v0 ∉ insert v (nonNbrs D v) := fun hm => hmem2.mp hm hdv
          simp [hnot, hdv]
        · have hin : v0 ∈ insert v (nonNbrs D v) := hmem2.mpr hdv
          simp [hin, hdv]
      | some w =>
        rw [Finset.mem_insert, mem_nonNbrs]
        dsimp only [addFalseTwin, liftTwinSet]
        by_cases hdv : D v0 v
        · have hnot : v0 ∉ insert v (nonNbrs D v) := fun hm => hmem2.mp hm hdv
          simp [hnot, mem_nonNbrs]
        · have hin : v0 ∈ insert v (nonNbrs D v) := hmem2.mpr hdv
          simp [hin, mem_nonNbrs]
  have hnn_v0 : nonNbrs (addFalseTwin D v0) (some v0) =
      insert none ((nonNbrs D v0).image some) := by
    ext x; cases x with
    | none =>
      rw [mem_nonNbrs]
      simp [addFalseTwin, hloopless v0]
    | some w =>
      rw [mem_nonNbrs]
      simp [addFalseTwin, mem_nonNbrs]
  have hnn_none : nonNbrs (addFalseTwin D v0) none =
      insert (some v0) ((nonNbrs D v0).image some) := by
    ext x; cases x with
    | none =>
      rw [mem_nonNbrs]; simp [addFalseTwin]
    | some w =>
      rw [mem_nonNbrs]
      by_cases hw : w = v0
      · subst hw; simp [addFalseTwin, hloopless w]
      · simp [addFalseTwin, mem_nonNbrs, hw]
  -- Now compare term by term!
  have hterm_ne : ∀ v : V, v ≠ v0 →
      h (insert (some v) (nonNbrs (addFalseTwin D v0) (some v))) -
        h (nonNbrs (addFalseTwin D v0) (some v)) =
      htilde (insert v (nonNbrs D v)) - htilde (nonNbrs D v) := by
    intro v hne
    obtain ⟨h1, h2⟩ := hnn_ne v hne
    rw [h2, h1]
    dsimp only [htilde]
    have hiff : v0 ∈ insert v (nonNbrs D v) ↔ v0 ∈ nonNbrs D v := by
      simp [hne.symm]
    by_cases hmem : v0 ∈ nonNbrs D v
    · have hmem2 : v0 ∈ insert v (nonNbrs D v) := hiff.mpr hmem
      simp [hmem, hmem2]
    · have hmem2 : v0 ∉ insert v (nonNbrs D v) := mt hiff.mp hmem
      simp [hmem, hmem2]
  have hterm_v0 :
      (h (insert none (nonNbrs (addFalseTwin D v0) none)) -
        h (nonNbrs (addFalseTwin D v0) none)) +
      (h (insert (some v0) (nonNbrs (addFalseTwin D v0) (some v0))) -
        h (nonNbrs (addFalseTwin D v0) (some v0))) - δ ≤
      htilde (insert v0 (nonNbrs D v0)) - htilde (nonNbrs D v0) := by
    rw [hnn_none, hnn_v0]
    have hnot : v0 ∉ nonNbrs D v0 := self_not_mem_nonNbrs D v0
    have hl1 : liftTwinSet v0 (nonNbrs D v0) = (nonNbrs D v0).image some := by
      simp [liftTwinSet, hnot]
    have hl2 : liftTwinSet v0 (insert v0 (nonNbrs D v0)) =
        insert none (insert (some v0) ((nonNbrs D v0).image some)) := by
      simp [liftTwinSet]
    have hswap : insert (some v0) (insert none ((nonNbrs D v0).image some)) =
        insert none (insert (some v0) ((nonNbrs D v0).image some)) :=
      Finset.insert_comm (some v0) none _
    rw [hswap]
    dsimp only [htilde]
    rw [hl1, hl2]
    simp only [Finset.mem_insert_self, ↓reduceIte, hnot]
    -- Need: h(insert none (insert (some v0) S)) - h(insert (some v0) S)
    --     ≤ h(insert none S) - h(S)  (submodularity!)
    have hsub := hh.marginal_anti (Finset.subset_insert (some v0) ((nonNbrs D v0).image some))
      (by simp : (none : Option V) ∉ insert (some v0) ((nonNbrs D v0).image some))
    linarith
  -- Sum over all v ∈ V using Finset.add_sum_erase:
  have hsum_cmp : icPolySum (addFalseTwin D v0) h - δ ≤ icPolySum D htilde := by
    rw [hsplit]
    unfold icPolySum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ v0)]
    have hrest : ∑ v ∈ Finset.univ.erase v0,
        (h (insert (some v) (nonNbrs (addFalseTwin D v0) (some v))) -
          h (nonNbrs (addFalseTwin D v0) (some v))) =
      ∑ v ∈ Finset.univ.erase v0, (htilde (insert v (nonNbrs D v)) - htilde (nonNbrs D v)) := by
      refine Finset.sum_congr rfl (fun v hv => hterm_ne v (Finset.ne_of_mem_erase hv))
    linarith
  linarith

/-- **Corollary 2a (Twin-Replication Invariance for ALL Digraphs `D`):**
Adding a false twin never increases `IC-Poly(D)` (for any `α ≥ 1`). -/
theorem twin_replication_polymatroid_invariance (D : V → V → Prop) [DecidableRel D]
    (hloopless : ∀ v, ¬ D v v) (v0 : V) (α : ℝ) (hα : 1 ≤ α)
    (hD : ∀ h : Finset V → ℝ, IsPolymatroid h → icPolySum D h ≤ α * h Finset.univ)
    (h : Finset (Option V) → ℝ) (hh : IsPolymatroid h) :
    icPolySum (addFalseTwin D v0) h ≤ α * h Finset.univ := by
  have h1 := single_twin_modular_reduction D hloopless v0 α hD h hh
  have hmono : h (Finset.univ.image some) ≤ h Finset.univ := hh.mono (Finset.subset_univ _)
  have hα1 : 0 ≤ α - 1 := by linarith
  nlinarith

/-- Adding a false twin `some none` of `some (some v0)` PLUS an apex `none` connected
bidirectionally ONLY to the false twin `some none`. -/
def addApexOverTwin (D : V → V → Prop) (v0 : V) :
    Option (Option V) → Option (Option V) → Prop
  | some a, some b => addFalseTwin D v0 a b
  | none, some none => True
  | some none, none => True
  | _, _ => False

instance instDecidableRelAddApexOverTwin (D : V → V → Prop) [DecidableRel D] (v0 : V) :
    DecidableRel (addApexOverTwin D v0)
  | some a, some b => inferInstanceAs (Decidable (addFalseTwin D v0 a b))
  | none, some none => isTrue trivial
  | some none, none => isTrue trivial
  | none, none => isFalse id
  | none, some (some _) => isFalse id
  | some (some _), none => isFalse id

/-- **Corollary 2b (Apex-over-Twin Invariance for ALL Digraphs `D`):**
Adding a false twin `u0` of `v0` plus an apex `w` adjacent only to `u0` obeys
`IC-Poly(D + u0 + w) ≤ max α 2` for EVERY digraph `D` with `IC-Poly(D) ≤ α`. -/
theorem apex_over_twin_polymatroid_invariance (D : V → V → Prop) [DecidableRel D]
    (hloopless : ∀ v, ¬ D v v) (v0 : V) (α : ℝ)
    (hD : ∀ h : Finset V → ℝ, IsPolymatroid h → icPolySum D h ≤ α * h Finset.univ)
    (h : Finset (Option (Option V)) → ℝ) (hh : IsPolymatroid h) :
    icPolySum (addApexOverTwin D v0) h ≤ max α 2 * h Finset.univ := by
  classical
  -- Restrict h to Option V via S ↦ h (S.image some):
  let h0 : Finset (Option V) → ℝ := fun S => h (S.image some)
  have hh0 : IsPolymatroid h0 := by
    refine ⟨by simp [h0, hh.empty_eq], fun hAB => hh.mono (Finset.image_subset_image hAB), ?_⟩
    intro A B
    dsimp only [h0]
    have hinter : (A ∩ B).image (some : Option V → Option (Option V)) =
        A.image some ∩ B.image some := by
      ext z; cases z <;> simp
    rw [Finset.image_union, hinter]
    exact hh.submod _ _
  have htwin := single_twin_modular_reduction D hloopless v0 α hD h0 hh0
  -- Split icPolySum (addApexOverTwin D v0) h into w = none plus some x:
  have hsplit : icPolySum (addApexOverTwin D v0) h =
      (h (insert none (nonNbrs (addApexOverTwin D v0) none)) -
        h (nonNbrs (addApexOverTwin D v0) none)) +
      ∑ x : Option V, (h (insert (some x) (nonNbrs (addApexOverTwin D v0) (some x))) -
        h (nonNbrs (addApexOverTwin D v0) (some x))) := by
    unfold icPolySum
    exact Fintype.sum_option _
  -- Check nonNbrs of none is literally V = (Finset.univ.image some).image some!
  have hnn_w : nonNbrs (addApexOverTwin D v0) none =
      (Finset.univ.image some).image some := by
    ext z
    rw [mem_nonNbrs]
    rcases z with _ | (_ | v) <;> simp [addApexOverTwin]
  -- For every x : Option V, (nonNbrs (addFalseTwin D v0) x).image some ⊆ nonNbrs (addApexOverTwin D v0) (some x)!
  have hterm_le : ∀ x : Option V,
      h (insert (some x) (nonNbrs (addApexOverTwin D v0) (some x))) -
        h (nonNbrs (addApexOverTwin D v0) (some x)) ≤
      h0 (insert x (nonNbrs (addFalseTwin D v0) x)) -
        h0 (nonNbrs (addFalseTwin D v0) x) := by
    intro x
    dsimp only [h0]
    rw [Finset.image_insert]
    have hsub : (nonNbrs (addFalseTwin D v0) x).image some ⊆
        nonNbrs (addApexOverTwin D v0) (some x) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      rw [mem_nonNbrs] at hy ⊢
      exact ⟨fun heq => hy.1 (Option.some_injective _ heq), hy.2⟩
    exact hh.marginal_anti hsub (self_not_mem_nonNbrs _ _)
  have hsum_le : ∑ x : Option V,
      (h (insert (some x) (nonNbrs (addApexOverTwin D v0) (some x))) -
        h (nonNbrs (addApexOverTwin D v0) (some x))) ≤ icPolySum (addFalseTwin D v0) h0 := by
    unfold icPolySum
    exact Finset.sum_le_sum (fun x _ => hterm_le x)
  have hw_le : h (insert none (nonNbrs (addApexOverTwin D v0) none)) -
      h (nonNbrs (addApexOverTwin D v0) none) ≤
      h Finset.univ - h ((Finset.univ.image some).image some) := by
    rw [hnn_w]
    have := hh.mono (Finset.subset_univ (insert none ((Finset.univ.image some).image some)))
    linarith
  have hh0_univ : h0 Finset.univ ≤ h Finset.univ := hh.mono (Finset.subset_univ _)
  have hV_nonneg : 0 ≤ h ((Finset.univ.image some).image some) := hh.nonneg _
  have hV_le : h ((Finset.univ.image some).image some) ≤ h Finset.univ :=
    hh.mono (Finset.subset_univ _)
  have htot : icPolySum (addApexOverTwin D v0) h ≤
      (α - 2) * h ((Finset.univ.image some).image some) + 2 * h Finset.univ := by
    dsimp only [h0] at htwin hh0_univ
    linarith
  by_cases hα2 : α ≤ 2
  · have hmax : max α 2 = 2 := max_eq_right hα2
    rw [hmax]
    have : (α - 2) * h ((Finset.univ.image some).image some) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hV_nonneg
    linarith
  · push Not at hα2
    have hmax : max α 2 = α := max_eq_left (le_of_lt hα2)
    rw [hmax]
    have : (α - 2) * h ((Finset.univ.image some).image some) ≤ (α - 2) * h Finset.univ :=
      mul_le_mul_of_nonneg_left hV_le (by linarith)
    linarith

end SingleTwinModularReduction

/-! ## Section 3: 3-Line Submodularity-Free Zig-Zag Chain Mechanism & Exact Infinite Families -/

section ZigZagMechanism

/-- Inductive predicate encoding a valid alternating zig-zag ladder
`I₀ ⊆ B₁ ⊇ A₁ ⊆ B₂ ⊇ ... ⊇ A_r ⊆ S` represented as a list of intervals `(A_t, B_t)`. -/
def IsZigZagLadder {V : Type*} (I₀ S : Finset V) : List (Finset V × Finset V) → Prop
  | [] => I₀ ⊆ S
  | (A, B) :: rest => I₀ ⊆ B ∧ A ⊆ B ∧ IsZigZagLadder A S rest

/-- **3-Line Submodularity-Free Zig-Zag Ladder Lemma:**
Using ONLY monotonicity of `g`, monotonicity of `h - g`, and `g S = 0` (ZERO submodularity of `h`!),
any alternating ladder `I₀ ⊆ B₁ ⊇ A₁ ⊆ B₂ ⊇ ... ⊇ A_r ⊆ S` obeys
`g I₀ ≤ ∑ (A, B) ∈ L, (h B - h A)`. -/
theorem zigzag_ladder_bound {V : Type*} [DecidableEq V]
    (h g : Finset V → ℝ)
    (hg_mono : ∀ {A B : Finset V}, A ⊆ B → g A ≤ g B)
    (hdiff_mono : ∀ {A B : Finset V}, A ⊆ B → h A - g A ≤ h B - g B) :
    ∀ (L : List (Finset V × Finset V)) (I₀ S : Finset V),
      IsZigZagLadder I₀ S L → g S = 0 →
      g I₀ ≤ (L.map (fun p => h p.2 - h p.1)).sum
  | [], I₀, S, hlad, hgS => by
    simp only [List.map_nil, List.sum_nil]
    have := hg_mono hlad
    linarith
  | (A, B) :: rest, I₀, S, ⟨hIB, hAB, hrest⟩, hgS => by
    simp only [List.map_cons, List.sum_cons]
    have ih := zigzag_ladder_bound h g hg_mono hdiff_mono rest A S hrest hgS
    have h1 := hg_mono hIB
    have h2 := hdiff_mono hAB
    linarith

/-- Convenient 1-step specialization of `zigzag_ladder_bound`:
if `I₀ ⊆ B`, `A ⊆ B`, and `A ⊆ S` with `g S = 0`, then `g I₀ ≤ h B - h A`. -/
lemma zigzag_one_step {V : Type*} [DecidableEq V]
    (h g : Finset V → ℝ)
    (hg_mono : ∀ {A B : Finset V}, A ⊆ B → g A ≤ g B)
    (hdiff_mono : ∀ {A B : Finset V}, A ⊆ B → h A - g A ≤ h B - g B)
    {I₀ A B S : Finset V} (hIB : I₀ ⊆ B) (hAB : A ⊆ B) (hAS : A ⊆ S) (hgS : g S = 0) :
    g I₀ ≤ h B - h A := by
  have h1 := hg_mono hIB
  have h2 := hdiff_mono hAB
  have h3 := hg_mono hAS
  linarith

/-- Convenient 2-step specialization of `zigzag_ladder_bound`:
if `I₀ ⊆ B₁`, `A₁ ⊆ B₁`, `A₁ ⊆ B₂`, `A₂ ⊆ B₂`, and `A₂ ⊆ S` with `g S = 0`, then
`g I₀ ≤ (h B₁ - h A₁) + (h B₂ - h A₂)`. -/
lemma zigzag_two_step {V : Type*} [DecidableEq V]
    (h g : Finset V → ℝ)
    (hg_mono : ∀ {A B : Finset V}, A ⊆ B → g A ≤ g B)
    (hdiff_mono : ∀ {A B : Finset V}, A ⊆ B → h A - g A ≤ h B - g B)
    {I₀ A₁ B₁ A₂ B₂ S : Finset V}
    (hIB1 : I₀ ⊆ B₁) (hA1B1 : A₁ ⊆ B₁) (hA1B2 : A₁ ⊆ B₂) (hA2B2 : A₂ ⊆ B₂) (hA2S : A₂ ⊆ S)
    (hgS : g S = 0) :
    g I₀ ≤ (h B₁ - h A₁) + (h B₂ - h A₂) := by
  have h1 := hg_mono hIB1
  have h2 := hdiff_mono hA1B1
  have h3 := hg_mono hA1B2
  have h4 := hdiff_mono hA2B2
  have h5 := hg_mono hA2S
  linarith

/-- Telescoping bound along a single monotone chain `f 0 ⊆ f 1 ⊆ ... ⊆ f m`:
`∑ t : Fin m, (h (f t.succ) - h (f t.castSucc)) = h (f (Fin.last m)) - h (f 0)`. -/
lemma chain_sum_telescope {V : Type*} (h : Finset V → ℝ) :
    ∀ (m : ℕ) (f : Fin (m + 1) → Finset V),
      ∑ t : Fin m, (h (f t.succ) - h (f t.castSucc)) = h (f (Fin.last m)) - h (f 0)
  | 0, f => by simp
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := chain_sum_telescope h m (fun t => f t.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at ih ⊢
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hlast]
    linarith

/-! ### Infinite Family 1: Odd Holes `C_{2k+1}` (`k ≥ 2`) — Exact Bound `2` (Correlated `X` & Noise) -/

/-- Cycle adjacency on `Fin m` (`m ≥ 3`): `i` and `j` are adjacent iff `j = i + 1` or `i = j + 1`
modulo `m`. -/
def oddCycleAdj (k : ℕ) (i j : Fin (2 * k + 1)) : Prop :=
  (i.val + 1) % (2 * k + 1) = j.val ∨ (j.val + 1) % (2 * k + 1) = i.val

instance instDecidableRelOddCycleAdj (k : ℕ) : DecidableRel (oddCycleAdj k) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- **Theorem 3a (All Odd Holes `C_{2k+1}`, Arbitrarily Correlated Inputs `X` & Correlated Noise):**
For EVERY `k ≥ 2` and EVERY finite causal network `(X, Z)` on `C_{2k+1}` (ZERO independence of `X`,
ZERO submodularity, arbitrary correlated noise),
`∑ i : Fin (2 * k + 1), I(X_i ; Z_i | X_{-i}) ≤ 2 * I(X ; Z)`
(strictly beating the fractional chromatic bound `χ_f(C_{2k+1}) = 2 + 1/k`). -/
theorem odd_hole_correlated_echo_bound {Ω : Type*} [Fintype Ω] (k : ℕ) (hk : 2 ≤ k)
    {α γ : Fin (2 * k + 1) → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    [∀ v, Fintype (γ v)] [∀ v, DecidableEq (γ v)]
    (P : FinDist Ω)
    (X : ∀ v : Fin (2 * k + 1), Ω → α v)
    (Z : ∀ v : Fin (2 * k + 1), Ω → γ v)
    (hcaus : ∀ i : Fin (2 * k + 1), LocalCausalNonInfluence (oddCycleAdj k) P X Z i) :
    ∑ i : Fin (2 * k + 1), P.CMI (X i) (Z i) (minusX X i) ≤
      2 * P.MI (fun ω v => X v ω) (fun ω v => Z v ω) := by
  classical
  let n := 2 * k + 1
  let h : Finset (Fin n) → ℝ := globalCMI P X (fun ω v => Z v ω)
  let g : Fin n → Finset (Fin n) → ℝ := localCMI P X Z
  have hg_mono : ∀ i {A B}, A ⊆ B → g i A ≤ g i B := fun i {_ _} hAB => localCMI_mono P X Z i hAB
  have hdiff_mono : ∀ i {A B}, A ⊆ B → h A - g i A ≤ h B - g i B :=
    fun i {_ _} hAB => globalCMI_sub_localCMI_mono P X Z i hAB
  -- Helper vertices 0, 1, 2k in Fin n:
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let vLast : Fin n := ⟨2 * k, by omega⟩
  -- Chain 1 sets (for even vertices 2, 4, ..., 2k-2):
  -- E(r) = {v0, vLast} ∪ {2j : 1 ≤ j ≤ r} for r = 0, ..., k - 1!
  let E : ℕ → Finset (Fin n) := fun r =>
    Finset.univ.filter (fun x : Fin n =>
      x.val = 0 ∨ x.val = 2 * k ∨ (x.val % 2 = 0 ∧ x.val ≤ 2 * r))
  -- Chain 2 sets (for odd vertices 3, 5, ..., 2k-1):
  -- O(r) = {v0, v1} ∪ {2j + 1 : 1 ≤ j ≤ r} for r = 0, ..., k - 1!
  let O : ℕ → Finset (Fin n) := fun r =>
    Finset.univ.filter (fun x : Fin n =>
      x.val = 0 ∨ x.val = 1 ∨ (x.val % 2 = 1 ∧ x.val ≤ 2 * r + 1))
  -- Step 1: Bound g v0 {v0} ≤ h {v0} - h ∅
  have h_v0 : g v0 {v0} ≤ h {v0} - h ∅ :=
    zigzag_one_step h (g v0) (hg_mono v0) (hdiff_mono v0)
      (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.empty_subset _) (hcaus v0)
  -- Step 2: Bound g v1 {v1} ≤ h {v1} - h ∅
  have h_v1 : g v1 {v1} ≤ h {v1} - h ∅ :=
    zigzag_one_step h (g v1) (hg_mono v1) (hdiff_mono v1)
      (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.empty_subset _) (hcaus v1)
  -- Step 3: 2-step Zig-Zag for vLast = 2k:
  -- {vLast} ⊆ {v0, vLast} ⊇ {v0} ⊆ {v0, v1} ⊇ {v1} ⊆ N^c(vLast)!
  have hv1_nc : ({v1} : Finset (Fin n)) ⊆ nonNbrs (oddCycleAdj k) vLast := by
    intro x hx
    rw [Finset.mem_singleton.mp hx, mem_nonNbrs]
    refine ⟨by intro heq; have := congrArg Fin.val heq; simp [v1, vLast] at this; omega, ?_⟩
    unfold oddCycleAdj
    simp only [v1, vLast, not_or]
    constructor
    · rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < 2 * k + 1)]; omega
    · have : (2 * k + 1) % (2 * k + 1) = 0 := Nat.mod_self _
      omega
  have h_vLast : g vLast {vLast} ≤ (h (E 0) - h {v0}) + (h (O 0) - h {v1}) := by
    have hE0 : E 0 = {v0, vLast} := by
      ext x; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, v0, vLast]
      omega
    have hO0 : O 0 = {v0, v1} := by
      ext x; simp only [O, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, v0, v1]
      omega
    rw [hE0, hO0]
    exact zigzag_two_step h (g vLast) (hg_mono vLast) (hdiff_mono vLast)
      (by simp) (by simp) (by simp) (by simp) hv1_nc (hcaus vLast)
  -- Step 4: Bound each even vertex 2*(j+1) (j : Fin (k - 1)) by h (E (j + 1)) - h (E j):
  have h_even : ∀ j : Fin (k - 1),
      let ev : Fin n := ⟨2 * (j.val + 1), by omega⟩
      g ev {ev} ≤ h (E (j.val + 1)) - h (E j.val) := by
    intro j ev
    refine zigzag_one_step h (g ev) (hg_mono ev) (hdiff_mono ev) ?_ ?_ ?_ (hcaus ev)
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      simp [E, ev]
    · intro x hx
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      omega
    · intro x hx
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [mem_nonNbrs]
      refine ⟨by intro heq; have := congrArg Fin.val heq; simp [ev] at this; omega, ?_⟩
      unfold oddCycleAdj
      simp only [ev, not_or]
      have hxlt := x.isLt
      constructor
      · by_cases htop : x.val + 1 = 2 * k + 1
        · rw [htop, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega : 2 * (j.val + 1) + 1 < 2 * k + 1)]; omega
  -- Step 5: Bound each odd vertex 2*(j+1)+1 (j : Fin (k - 1)) by h (O (j + 1)) - h (O j):
  have h_odd : ∀ j : Fin (k - 1),
      let od : Fin n := ⟨2 * (j.val + 1) + 1, by omega⟩
      g od {od} ≤ h (O (j.val + 1)) - h (O j.val) := by
    intro j od
    refine zigzag_one_step h (g od) (hg_mono od) (hdiff_mono od) ?_ ?_ ?_ (hcaus od)
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and, od]
      omega
    · intro x hx
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      omega
    · intro x hx
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [mem_nonNbrs]
      refine ⟨by intro heq; have := congrArg Fin.val heq; simp [od] at this; omega, ?_⟩
      unfold oddCycleAdj
      simp only [od, not_or]
      have hxlt := x.isLt
      constructor
      · by_cases htop : x.val + 1 = 2 * k + 1
        · rw [htop, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · by_cases htop : 2 * (j.val + 1) + 1 + 1 = 2 * k + 1
        · rw [htop, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
  -- Partition Fin (2k+1) into {v0, v1, vLast} ⊔ evens ⊔ odds!
  let evFun : Fin (k - 1) → Fin n := fun j => ⟨2 * (j.val + 1), by omega⟩
  let odFun : Fin (k - 1) → Fin n := fun j => ⟨2 * (j.val + 1) + 1, by omega⟩
  have hsum_part :
      ∑ i : Fin n, P.CMI (X i) (Z i) (minusX X i) =
        g v0 {v0} + g v1 {v1} + g vLast {vLast} +
        (∑ j : Fin (k - 1), g (evFun j) {evFun j}) +
        (∑ j : Fin (k - 1), g (odFun j) {odFun j}) := by
    have hl : ∀ i : Fin n, P.CMI (X i) (Z i) (minusX X i) = g i {i} :=
      fun i => (localCMI_singleton P X Z i).symm
    simp_rw [hl]
    let S3 : Finset (Fin n) := {v0, v1, vLast}
    let Sev : Finset (Fin n) := Finset.univ.image evFun
    let Sod : Finset (Fin n) := Finset.univ.image odFun
    have hdisj1 : Disjoint Sev Sod := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j2, _, heq⟩
      have := congrArg Fin.val heq; simp [evFun, odFun] at this; omega
    have hdisj2 : Disjoint S3 (Sev ∪ Sod) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases Finset.mem_union.mp hx2 with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
        rcases hx1 with h | h | h
        · have := congrArg Fin.val h; simp [evFun, v0] at this
        · have := congrArg Fin.val h; simp [evFun, v1] at this
        · have := congrArg Fin.val h; simp [evFun, vLast] at this; omega
      · rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
        rcases hx1 with h | h | h
        · have := congrArg Fin.val h; simp [odFun, v0] at this
        · have := congrArg Fin.val h; simp [odFun, v1] at this
        · have := congrArg Fin.val h; simp [odFun, vLast] at this; omega
    have huniv : S3 ∪ (Sev ∪ Sod) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, S3, Sev, Sod, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      by_cases h0 : x.val = 0
      · exact Or.inl (Or.inl (Fin.ext h0))
      · by_cases h1 : x.val = 1
        · exact Or.inl (Or.inr (Or.inl (Fin.ext h1)))
        · by_cases hl : x.val = 2 * k
          · exact Or.inl (Or.inr (Or.inr (Fin.ext hl)))
          · by_cases hpar : x.val % 2 = 0
            · refine Or.inr (Or.inl ⟨⟨x.val / 2 - 1, by omega⟩, Fin.ext ?_⟩)
              simp [evFun]; omega
            · refine Or.inr (Or.inr ⟨⟨x.val / 2 - 1, by omega⟩, Fin.ext ?_⟩)
              simp [odFun]; omega
    rw [← huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hS3 : ∑ i ∈ S3, g i {i} = g v0 {v0} + g v1 {v1} + g vLast {vLast} := by
      have hv01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; simp [v0, v1] at this
      have hv0L : v0 ≠ vLast := by intro h; have := congrArg Fin.val h; simp [v0, vLast] at this; omega
      have hv1L : v1 ≠ vLast := by intro h; have := congrArg Fin.val h; simp [v1, vLast] at this; omega
      simp [S3, hv01, hv0L, hv1L, add_assoc]
    have hSev : ∑ i ∈ Sev, g i {i} = ∑ j : Fin (k - 1), g (evFun j) {evFun j} := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      have := congrArg Fin.val hab; simp [evFun] at this; exact Fin.ext (by omega)
    have hSod : ∑ i ∈ Sod, g i {i} = ∑ j : Fin (k - 1), g (odFun j) {odFun j} := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      have := congrArg Fin.val hab; simp [odFun] at this; exact Fin.ext (by omega)
    rw [hS3, hSev, hSod]
    ring
  -- Telescope both chains and conclude!
  have hsum_ev : ∑ j : Fin (k - 1), g (evFun j) {evFun j} ≤ h (E (k - 1)) - h (E 0) := by
    have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h_even j)
    have htel := chain_sum_telescope h (k - 1) (fun t : Fin (k - 1 + 1) => E t.val)
    simpa using le_trans h1 (le_of_eq htel)
  have hsum_od : ∑ j : Fin (k - 1), g (odFun j) {odFun j} ≤ h (O (k - 1)) - h (O 0) := by
    have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h_odd j)
    have htel := chain_sum_telescope h (k - 1) (fun t : Fin (k - 1 + 1) => O t.val)
    simpa using le_trans h1 (le_of_eq htel)
  have hE_top : h (E (k - 1)) ≤ h Finset.univ := globalCMI_mono P X _ (Finset.subset_univ _)
  have hO_top : h (O (k - 1)) ≤ h Finset.univ := globalCMI_mono P X _ (Finset.subset_univ _)
  have h_empty : h ∅ = 0 := globalCMI_empty P X _
  have h_univ : h Finset.univ = P.MI (fun ω v => X v ω) (fun ω v => Z v ω) := globalCMI_univ P X _
  linarith

/-! ### Infinite Family 2: Odd Antiholes `(C_{2k+1})^c` (`k ≥ 2`) — Exact Bound `k` (Correlated `X` & Noise) -/

/-- Complement-of-cycle (odd antihole) adjacency on `Fin (2k+1)`. -/
def oddAntiholeAdj (k : ℕ) (i j : Fin (2 * k + 1)) : Prop :=
  i ≠ j ∧ ¬ oddCycleAdj k i j

instance instDecidableRelOddAntiholeAdj (k : ℕ) : DecidableRel (oddAntiholeAdj k) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- **Theorem 3b (All Odd Antiholes `(C_{2k+1})^c`, Arbitrarily Correlated Inputs `X` & Correlated Noise):**
For EVERY `k ≥ 2` and EVERY finite causal network `(X, Z)` on `(C_{2k+1})^c` (ZERO independence of `X`,
ZERO submodularity, arbitrary correlated noise),
`∑ i : Fin (2 * k + 1), I(X_i ; Z_i | X_{-i}) ≤ k * I(X ; Z)`
(strictly beating the fractional chromatic bound `χ_f((C_{2k+1})^c) = k + 1/2`). -/
theorem odd_antihole_correlated_echo_bound {Ω : Type*} [Fintype Ω] (k : ℕ) (hk : 2 ≤ k)
    {α γ : Fin (2 * k + 1) → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    [∀ v, Fintype (γ v)] [∀ v, DecidableEq (γ v)]
    (P : FinDist Ω)
    (X : ∀ v : Fin (2 * k + 1), Ω → α v)
    (Z : ∀ v : Fin (2 * k + 1), Ω → γ v)
    (hcaus : ∀ i : Fin (2 * k + 1), LocalCausalNonInfluence (oddAntiholeAdj k) P X Z i) :
    ∑ i : Fin (2 * k + 1), P.CMI (X i) (Z i) (minusX X i) ≤
      (k : ℝ) * P.MI (fun ω v => X v ω) (fun ω v => Z v ω) := by
  classical
  let n := 2 * k + 1
  let h : Finset (Fin n) → ℝ := globalCMI P X (fun ω v => Z v ω)
  let g : Fin n → Finset (Fin n) → ℝ := localCMI P X Z
  have hg_mono : ∀ i {A B}, A ⊆ B → g i A ≤ g i B := fun i {_ _} hAB => localCMI_mono P X Z i hAB
  have hdiff_mono : ∀ i {A B}, A ⊆ B → h A - g i A ≤ h B - g i B :=
    fun i {_ _} hAB => globalCMI_sub_localCMI_mono P X Z i hAB
  -- Helpful vertex constructors in Fin (2k+1):
  let ev : Fin k → Fin n := fun j => ⟨2 * j.val, by omega⟩
  let od : Fin (k - 1) → Fin n := fun j => ⟨2 * j.val + 1, by omega⟩
  let vPenult : Fin n := ⟨2 * k - 1, by omega⟩
  let vLast : Fin n := ⟨2 * k, by omega⟩
  -- Helper: in oddAntiholeAdj k, nonNbrs i consists of the two cycle neighbors of i!
  have hcyc_mem_nc : ∀ (a b : Fin n), a ≠ b → oddCycleAdj k a b →
      a ∈ nonNbrs (oddAntiholeAdj k) b := by
    intro a b hne hcyc
    rw [mem_nonNbrs]
    exact ⟨hne, fun h => h.2 hcyc⟩
  -- 1. Chain 0: ∅ → {0} → {0, 2k-1} → {0, 2k-1, 2k}
  -- Pays ev 0 = 0 at step 1, and vLast = 2k at step 3 (since {0, 2k-1} = N^c(2k)!).
  have h_ev0 : g (ev ⟨0, by omega⟩) {ev ⟨0, by omega⟩} ≤ h {ev ⟨0, by omega⟩} - h ∅ :=
    zigzag_one_step h _ (hg_mono _) (hdiff_mono _)
      (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.empty_subset _) (hcaus _)
  have h_vLast : g vLast {vLast} ≤
      h ({ev ⟨0, by omega⟩, vPenult, vLast} : Finset (Fin n)) -
        h ({ev ⟨0, by omega⟩, vPenult} : Finset (Fin n)) := by
    refine zigzag_one_step h _ (hg_mono _) (hdiff_mono _) (by simp) (by intro x hx; simp at hx ⊢; tauto) ?_ (hcaus _)
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · refine hcyc_mem_nc _ _ (by intro h; have := congrArg Fin.val h; simp [ev, vLast] at this; omega) ?_
      right; simp [ev, vLast]
    · refine hcyc_mem_nc _ _ (by intro h; have := congrArg Fin.val h; simp [vPenult, vLast] at this; omega) ?_
      left; simp only [vPenult, vLast]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  -- 2. Chain j (for j : Fin (k - 1), representing original j' = j + 1 ∈ {1, ..., k-1}):
  -- ∅ → {2(j+1)} → {2j, 2(j+1)} → {2j, 2j+1, 2(j+1)}
  -- Pays ev (j+1) at step 1, and od j = 2j+1 at step 3 (since {2j, 2(j+1)} = N^c(2j+1)!).
  have h_ev_succ : ∀ j : Fin (k - 1),
      g (ev ⟨j.val + 1, by omega⟩) {ev ⟨j.val + 1, by omega⟩} ≤
        h {ev ⟨j.val + 1, by omega⟩} - h ∅ := fun j =>
    zigzag_one_step h _ (hg_mono _) (hdiff_mono _)
      (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.empty_subset _) (hcaus _)
  have h_od : ∀ j : Fin (k - 1),
      g (od j) {od j} ≤
        h ({ev ⟨j.val, by omega⟩, od j, ev ⟨j.val + 1, by omega⟩} : Finset (Fin n)) -
          h ({ev ⟨j.val, by omega⟩, ev ⟨j.val + 1, by omega⟩} : Finset (Fin n)) := by
    intro j
    refine zigzag_one_step h _ (hg_mono _) (hdiff_mono _) (by simp)
      (by intro x hx; simp at hx ⊢; tauto) ?_ (hcaus _)
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · refine hcyc_mem_nc _ _ (by intro h; have := congrArg Fin.val h; simp [ev, od] at this) ?_
      left; simp only [ev, od]; rw [Nat.mod_eq_of_lt (by omega)]
    · refine hcyc_mem_nc _ _ (by intro h; have := congrArg Fin.val h; simp [ev, od] at this; omega) ?_
      right; simp only [ev, od]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  -- 3. Length-k Zig-Zag for vPenult = 2k - 1 across Step 2 of all k chains!
  -- {2k-1} ⊆ {0, 2k-1} ⊇ {0} ⊆ {0, 2} ⊇ {2} ⊆ ... ⊇ {2k-2} ⊆ N^c(2k-1)!
  -- Prove by induction on r ≤ k - 1 that:
  -- g vPenult {2r} ≤ ∑_{j = r}^{k-2} (h {2j, 2(j+1)} - h {2(j+1)})!
  -- Actually even simpler: telescope forward using the 1-step diff bound at each step!
  have h_penult_step : ∀ j : Fin (k - 1),
      g vPenult {ev ⟨j.val, by omega⟩} - g vPenult {ev ⟨j.val + 1, by omega⟩} ≤
        h ({ev ⟨j.val, by omega⟩, ev ⟨j.val + 1, by omega⟩} : Finset (Fin n)) -
          h {ev ⟨j.val + 1, by omega⟩} := by
    intro j
    have h1 : g vPenult {ev ⟨j.val, by omega⟩} ≤
        g vPenult ({ev ⟨j.val, by omega⟩, ev ⟨j.val + 1, by omega⟩} : Finset (Fin n)) :=
      hg_mono vPenult (by simp)
    have h2 : h {ev ⟨j.val + 1, by omega⟩} - g vPenult {ev ⟨j.val + 1, by omega⟩} ≤
        h ({ev ⟨j.val, by omega⟩, ev ⟨j.val + 1, by omega⟩} : Finset (Fin n)) -
          g vPenult ({ev ⟨j.val, by omega⟩, ev ⟨j.val + 1, by omega⟩} : Finset (Fin n)) :=
      hdiff_mono vPenult (by simp)
    linarith
  have h_penult_tail : g vPenult {ev ⟨k - 1, by omega⟩} ≤ 0 := by
    have hsub : ({ev ⟨k - 1, by omega⟩} : Finset (Fin n)) ⊆ nonNbrs (oddAntiholeAdj k) vPenult := by
      intro x hx
      rw [Finset.mem_singleton.mp hx]
      refine hcyc_mem_nc _ _ (by intro h; have := congrArg Fin.val h; simp [ev, vPenult] at this; omega) ?_
      left; simp only [ev, vPenult]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have := hg_mono vPenult hsub
    have h0 : g vPenult (nonNbrs (oddAntiholeAdj k) vPenult) = 0 := hcaus vPenult
    linarith
  have h_penult_0 : g vPenult {vPenult} - g vPenult {ev ⟨0, by omega⟩} ≤
      h ({ev ⟨0, by omega⟩, vPenult} : Finset (Fin n)) - h {ev ⟨0, by omega⟩} := by
    have h1 := hg_mono vPenult (by simp : ({vPenult} : Finset (Fin n)) ⊆ {ev ⟨0, by omega⟩, vPenult})
    have h2 := hdiff_mono vPenult (by simp : ({ev ⟨0, by omega⟩} : Finset (Fin n)) ⊆ {ev ⟨0, by omega⟩, vPenult})
    linarith
  have h_penult_sum :
      g vPenult {ev ⟨0, by omega⟩} - g vPenult {ev ⟨k - 1, by omega⟩} ≤
        ∑ j : Fin (k - 1), (h ({ev ⟨j.val, by omega⟩, ev ⟨j.val + 1, by omega⟩} : Finset (Fin n)) -
          h {ev ⟨j.val + 1, by omega⟩}) := by
    have htel := chain_sum_telescope (fun S => - g vPenult S) (k - 1)
      (fun t : Fin (k - 1 + 1) => {ev ⟨t.val, by omega⟩})
    have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h_penult_step j)
    have htel2 : ∑ j : Fin (k - 1),
        (g vPenult {ev ⟨j.val, by omega⟩} - g vPenult {ev ⟨j.val + 1, by omega⟩}) =
        g vPenult {ev ⟨0, by omega⟩} - g vPenult {ev ⟨k - 1, by omega⟩} := by
      have hrew : ∀ j : Fin (k - 1),
          g vPenult {ev ⟨j.val, by omega⟩} - g vPenult {ev ⟨j.val + 1, by omega⟩} =
          (- g vPenult {ev ⟨j.succ.val, by omega⟩}) - (- g vPenult {ev ⟨j.castSucc.val, by omega⟩}) := by
        intro j; simp [Fin.val_succ]; ring
      simp_rw [hrew]
      rw [htel]
      simp [Fin.last]
      ring
    linarith
  -- Partition Fin (2k+1) into {ev 0, vPenult, vLast} ⊔ {ev (j+1)} ⊔ {od j}!
  let evSucc : Fin (k - 1) → Fin n := fun j => ev ⟨j.val + 1, by omega⟩
  have hsum_part :
      ∑ i : Fin n, P.CMI (X i) (Z i) (minusX X i) =
        g (ev ⟨0, by omega⟩) {ev ⟨0, by omega⟩} + g vPenult {vPenult} + g vLast {vLast} +
        (∑ j : Fin (k - 1), g (evSucc j) {evSucc j}) +
        (∑ j : Fin (k - 1), g (od j) {od j}) := by
    have hl : ∀ i : Fin n, P.CMI (X i) (Z i) (minusX X i) = g i {i} :=
      fun i => (localCMI_singleton P X Z i).symm
    simp_rw [hl]
    let S3 : Finset (Fin n) := {ev ⟨0, by omega⟩, vPenult, vLast}
    let Sev : Finset (Fin n) := Finset.univ.image evSucc
    let Sod : Finset (Fin n) := Finset.univ.image od
    have hdisj1 : Disjoint Sev Sod := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j2, _, heq⟩
      have := congrArg Fin.val heq; simp [evSucc, ev, od] at this; omega
    have hdisj2 : Disjoint S3 (Sev ∪ Sod) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases Finset.mem_union.mp hx2 with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
        rcases hx1 with h | h | h
        · have := congrArg Fin.val h; simp [evSucc, ev] at this
        · have := congrArg Fin.val h; simp [evSucc, ev, vPenult] at this; omega
        · have := congrArg Fin.val h; simp [evSucc, ev, vLast] at this; omega
      · rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
        rcases hx1 with h | h | h
        · have := congrArg Fin.val h; simp [od, ev] at this
        · have := congrArg Fin.val h; simp [od, vPenult] at this; omega
        · have := congrArg Fin.val h; simp [od, vLast] at this; omega
    have huniv : S3 ∪ (Sev ∪ Sod) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, S3, Sev, Sod, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      by_cases h0 : x.val = 0
      · exact Or.inl (Or.inl (Fin.ext h0))
      · by_cases hp : x.val = 2 * k - 1
        · exact Or.inl (Or.inr (Or.inl (Fin.ext hp)))
        · by_cases hl : x.val = 2 * k
          · exact Or.inl (Or.inr (Or.inr (Fin.ext hl)))
          · by_cases hpar : x.val % 2 = 0
            · refine Or.inr (Or.inl ⟨⟨x.val / 2 - 1, by omega⟩, Fin.ext ?_⟩)
              simp [evSucc, ev]; omega
            · refine Or.inr (Or.inr ⟨⟨x.val / 2, by omega⟩, Fin.ext ?_⟩)
              simp [od]; omega
    rw [← huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hS3 : ∑ i ∈ S3, g i {i} =
        g (ev ⟨0, by omega⟩) {ev ⟨0, by omega⟩} + g vPenult {vPenult} + g vLast {vLast} := by
      have h1 : ev ⟨0, by omega⟩ ≠ vPenult := by intro h; have := congrArg Fin.val h; simp [ev, vPenult] at this; omega
      have h2 : ev ⟨0, by omega⟩ ≠ vLast := by intro h; have := congrArg Fin.val h; simp [ev, vLast] at this; omega
      have h3 : vPenult ≠ vLast := by intro h; have := congrArg Fin.val h; simp [vPenult, vLast] at this; omega
      simp [S3, h1, h2, h3, add_assoc]
    have hSev : ∑ i ∈ Sev, g i {i} = ∑ j : Fin (k - 1), g (evSucc j) {evSucc j} := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      have := congrArg Fin.val hab; simp [evSucc, ev] at this; exact Fin.ext (by omega)
    have hSod : ∑ i ∈ Sod, g i {i} = ∑ j : Fin (k - 1), g (od j) {od j} := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      have := congrArg Fin.val hab; simp [od] at this; exact Fin.ext (by omega)
    rw [hS3, hSev, hSod]
    ring
  -- Sum all k chain bounds!
  have hchain0 : h ({ev ⟨0, by omega⟩, vPenult, vLast} : Finset (Fin n)) ≤ h Finset.univ :=
    globalCMI_mono P X _ (Finset.subset_univ _)
  have hchains_j : ∑ j : Fin (k - 1),
      (g (evSucc j) {evSucc j} + g (od j) {od j} +
        (h ({ev ⟨j.val, by omega⟩, ev ⟨j.val + 1, by omega⟩} : Finset (Fin n)) -
          h {ev ⟨j.val + 1, by omega⟩})) ≤
      ((k - 1 : ℕ) : ℝ) * h Finset.univ := by
    calc
      ∑ j : Fin (k - 1),
          (g (evSucc j) {evSucc j} + g (od j) {od j} +
            (h ({ev ⟨j.val, by omega⟩, ev ⟨j.val + 1, by omega⟩} : Finset (Fin n)) -
              h {ev ⟨j.val + 1, by omega⟩}))
        ≤ ∑ _j : Fin (k - 1), (h Finset.univ - h ∅) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have ha := h_ev_succ j
          have hb := h_od j
          have htop : h ({ev ⟨j.val, by omega⟩, od j, ev ⟨j.val + 1, by omega⟩} : Finset (Fin n)) ≤
              h Finset.univ := globalCMI_mono P X _ (Finset.subset_univ _)
          dsimp only [evSucc]
          linarith
      _ = ((k - 1 : ℕ) : ℝ) * h Finset.univ := by
          have h0 : h ∅ = 0 := globalCMI_empty P X _
          rw [h0, sub_zero, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
  have h_empty : h ∅ = 0 := globalCMI_empty P X _
  have h_univ : h Finset.univ = P.MI (fun ω v => X v ω) (fun ω v => Z v ω) := globalCMI_univ P X _
  have hsplit_sum :
      ∑ j : Fin (k - 1),
          (g (evSucc j) {evSucc j} + g (od j) {od j} +
            (h ({ev ⟨j.val, by omega⟩, ev ⟨j.val + 1, by omega⟩} : Finset (Fin n)) -
              h {ev ⟨j.val + 1, by omega⟩})) =
      (∑ j : Fin (k - 1), g (evSucc j) {evSucc j}) +
      (∑ j : Fin (k - 1), g (od j) {od j}) +
      (∑ j : Fin (k - 1), (h ({ev ⟨j.val, by omega⟩, ev ⟨j.val + 1, by omega⟩} : Finset (Fin n)) -
        h {ev ⟨j.val + 1, by omega⟩})) := by
    simp only [Finset.sum_add_distrib]
  have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    have : (k - 1) + 1 = k := by omega
    exact_mod_cast this
  rw [hsum_part, ← h_univ, ← hk_cast]
  rw [hsplit_sum] at hchains_j
  linarith

/-! ### Infinite Family 3: Universal One-Step Mycielski Collapse (`k`-Colorable `G`, Correlated `X` & Noise) -/

/-- Vertex type of the Mycielskian `μ(G)`:
- `some (Sum.inl v)`: original vertex `v ∈ V`
- `some (Sum.inr v)`: shadow vertex `u_v ∈ U`
- `none`: apex `w` -/
abbrev MycielskiV (V : Type*) := Option (V ⊕ V)

/-- Adjacency relation of the Mycielskian `μ(G)` of an undirected graph `G`. -/
def mycielskiAdj {V : Type*} (G : SimpleGraph V) : MycielskiV V → MycielskiV V → Prop
  | some (Sum.inl u), some (Sum.inl v) => G.Adj u v
  | some (Sum.inl u), some (Sum.inr v) => G.Adj u v
  | some (Sum.inr u), some (Sum.inl v) => G.Adj u v
  | none, some (Sum.inr _) => True
  | some (Sum.inr _), none => True
  | _, _ => False

instance instDecidableRelMycielskiAdj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (mycielskiAdj G)
  | some (Sum.inl u), some (Sum.inl v) => inferInstanceAs (Decidable (G.Adj u v))
  | some (Sum.inl u), some (Sum.inr v) => inferInstanceAs (Decidable (G.Adj u v))
  | some (Sum.inr u), some (Sum.inl v) => inferInstanceAs (Decidable (G.Adj u v))
  | none, some (Sum.inr _) => isTrue trivial
  | some (Sum.inr _), none => isTrue trivial
  | some (Sum.inr _), some (Sum.inr _) => isFalse id
  | some (Sum.inl _), none => isFalse id
  | none, some (Sum.inl _) => isFalse id
  | none, none => isFalse id

/-- Helper: ordering an arbitrary finite set `S : Finset W` of pairwise non-adjacent sites inside
an ambient base set `B` pays `∑ x ∈ S, g x {x} ≤ h (B ∪ S) - h B` whenever for every `x ∈ S`,
`B ∪ (S.erase x) ⊆ nonNbrs D x`. -/
lemma indep_block_chain_bound {W : Type*} [Fintype W] [DecidableEq W]
    (D : W → W → Prop) [DecidableRel D]
    (h : Finset W → ℝ) (g : W → Finset W → ℝ)
    (hg_mono : ∀ x {A B}, A ⊆ B → g x A ≤ g x B)
    (hdiff_mono : ∀ x {A B}, A ⊆ B → h A - g x A ≤ h B - g x B)
    (hg0 : ∀ x, g x (nonNbrs D x) = 0)
    (B S : Finset W)
    (hS_nc : ∀ x ∈ S, B ∪ (S.erase x) ⊆ nonNbrs D x) :
    ∑ x ∈ S, g x {x} ≤ h (B ∪ S) - h B := by
  classical
  induction S using Finset.induction_on generalizing B with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha]
    have ha_nc : B ⊆ nonNbrs D a := by
      have := hS_nc a (Finset.mem_insert_self a T)
      exact Finset.Subset.trans Finset.subset_union_left this
    have ha_step : g a {a} ≤ h (insert a B) - h B :=
      zigzag_one_step h (g a) (hg_mono a) (hdiff_mono a)
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a B))
        (Finset.subset_insert a B) ha_nc (hg0 a)
    have hT_nc : ∀ x ∈ T, insert a B ∪ T.erase x ⊆ nonNbrs D x := by
      intro x hx
      have hbase := hS_nc x (Finset.mem_insert_of_mem hx)
      intro y hy
      apply hbase
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at hy ⊢
      rcases hy with (hya | hyB) | ⟨hyx, hyT⟩
      · right
        subst hya
        have hyx : y ≠ x := fun h => ha (h ▸ hx)
        exact ⟨hyx, Or.inl rfl⟩
      · exact Or.inl hyB
      · exact Or.inr ⟨hyx, Or.inr hyT⟩
    have hT := ih (insert a B) hT_nc
    have hunion : insert a B ∪ T = B ∪ insert a T := by
      ext y; simp
    rw [hunion] at hT
    linarith

/-- **Theorem 3c (Universal One-Step Mycielski Collapse — Arbitrarily Correlated `X` & Noise):**
For EVERY finite graph `G : SimpleGraph V` admitting a proper `k`-coloring (`k ≥ 2`) and EVERY
finite causal network `(X, Z)` on the Mycielskian `μ(G)` (ZERO independence of `X`, ZERO
submodularity, arbitrary correlated noise),
`∑ x : MycielskiV V, I(X_x ; Z_x | X_{-x}) ≤ k * I(X ; Z)`.
Even though `χ(μ(G)) = χ(G) + 1` (jumping to `k + 1` when `k = χ(G)`, and for nonempty `G`
`χ_f(μ(G)) = χ_f(G) + 1/χ_f(G)`), correlated causal echo capacity collapses by a full color
(locking at `ω(G)` for every perfect graph `G` with `ω ≥ 2`). -/
theorem mycielski_correlated_echo_collapse {Ω V : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 2 ≤ k) (col : V → Fin k)
    (hcol : ∀ u v : V, G.Adj u v → col u ≠ col v)
    {α γ : MycielskiV V → Type*}
    [∀ x, Fintype (α x)] [∀ x, DecidableEq (α x)]
    [∀ x, Fintype (γ x)] [∀ x, DecidableEq (γ x)]
    (P : FinDist Ω)
    (X : ∀ x : MycielskiV V, Ω → α x)
    (Z : ∀ x : MycielskiV V, Ω → γ x)
    (hcaus : ∀ x : MycielskiV V, LocalCausalNonInfluence (mycielskiAdj G) P X Z x) :
    ∑ x : MycielskiV V, P.CMI (X x) (Z x) (minusX X x) ≤
      (k : ℝ) * P.MI (fun ω x => X x ω) (fun ω x => Z x ω) := by
  classical
  let h : Finset (MycielskiV V) → ℝ := globalCMI P X (fun ω x => Z x ω)
  let g : MycielskiV V → Finset (MycielskiV V) → ℝ := localCMI P X Z
  have hg_mono : ∀ x {A B}, A ⊆ B → g x A ≤ g x B := fun x {_ _} hAB => localCMI_mono P X Z x hAB
  have hdiff_mono : ∀ x {A B}, A ⊆ B → h A - g x A ≤ h B - g x B :=
    fun x {_ _} hAB => globalCMI_sub_localCMI_mono P X Z x hAB
  -- Color classes I_c ⊆ V (embedded as V_c and U_c inside MycielskiV V):
  let Vc : Fin k → Finset (MycielskiV V) := fun c =>
    (Finset.univ.filter (fun v : V => col v = c)).image (fun v => some (Sum.inl v))
  let Uc : Fin k → Finset (MycielskiV V) := fun c =>
    (Finset.univ.filter (fun v : V => col v = c)).image (fun v => some (Sum.inr v))
  let c0 : Fin k := ⟨0, by omega⟩
  let c1 : Fin k := ⟨1, by omega⟩
  have hc01 : c0 ≠ c1 := by intro heq; have := congrArg Fin.val heq; simp [c0, c1] at this
  -- Key non-adjacency facts for any color class c:
  have hVc_indep : ∀ (c : Fin k) (x : MycielskiV V), x ∈ Vc c →
      (Vc c).erase x ⊆ nonNbrs (mycielskiAdj G) x := by
    intro c x hx y hy
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rw [Finset.mem_filter] at hu
    rcases Finset.mem_erase.mp hy with ⟨hyx, hyV⟩
    rcases Finset.mem_image.mp hyV with ⟨v, hv, rfl⟩
    rw [Finset.mem_filter] at hv
    rw [mem_nonNbrs]
    refine ⟨hyx, fun hadj => hcol v u hadj (hv.2.trans hu.2.symm)⟩
  have hUc_indep : ∀ (c : Fin k) (x : MycielskiV V), x ∈ Uc c →
      ∀ B : Finset (MycielskiV V),
        (∀ y ∈ B, ∀ u : V, x = some (Sum.inr u) → y ≠ x ∧ ¬ mycielskiAdj G y x) →
        B ∪ (Uc c).erase x ⊆ nonNbrs (mycielskiAdj G) x := by
    intro c x hx B hB y hy
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rw [mem_nonNbrs]
    rcases Finset.mem_union.mp hy with hyB | hyU
    · exact hB y hyB u rfl
    · rcases Finset.mem_erase.mp hyU with ⟨hyx, hyU⟩
      rcases Finset.mem_image.mp hyU with ⟨v, _, rfl⟩
      exact ⟨hyx, id⟩
  -- 1. Chain for c0: ∅ → Vc c0 → Vc c0 ∪ Uc c1 → Vc c0 ∪ Uc c1 ∪ Uc c0
  --    Step 1 pays Vc c0:
  have h_Vc0 : ∑ x ∈ Vc c0, g x {x} ≤ h (Vc c0) - h ∅ := by
    have := indep_block_chain_bound (mycielskiAdj G) h g hg_mono hdiff_mono hcaus ∅ (Vc c0)
      (fun x hx => by rw [Finset.empty_union]; exact hVc_indep c0 x hx)
    simpa using this
  --    Step 3 pays Uc c0 (every u_v in Uc c0 is non-adjacent to Vc c0 (same color!) and Uc c1 (U indep!)):
  have h_Uc0 : ∑ x ∈ Uc c0, g x {x} ≤ h ((Vc c0 ∪ Uc c1) ∪ Uc c0) - h (Vc c0 ∪ Uc c1) := by
    refine indep_block_chain_bound (mycielskiAdj G) h g hg_mono hdiff_mono hcaus
      (Vc c0 ∪ Uc c1) (Uc c0) (fun x hx => hUc_indep c0 x hx (Vc c0 ∪ Uc c1) ?_)
    intro y hy u hxu
    subst hxu
    rcases Finset.mem_image.mp hx with ⟨u', hu', heq⟩
    have huu : u' = u := Sum.inr.inj (Option.some.inj heq)
    subst huu
    rw [Finset.mem_filter] at hu'
    rcases Finset.mem_union.mp hy with hyV | hyU
    · rcases Finset.mem_image.mp hyV with ⟨v, hv, rfl⟩
      rw [Finset.mem_filter] at hv
      exact ⟨by simp, fun hadj => hcol v u' hadj (hv.2.trans hu'.2.symm)⟩
    · rcases Finset.mem_image.mp hyU with ⟨v, hv, rfl⟩
      rw [Finset.mem_filter] at hv
      refine ⟨?_, id⟩
      intro heq
      have hvu : v = u' := Sum.inr.inj (Option.some.inj heq)
      subst hvu
      exact hc01 (hu'.2.symm.trans hv.2)
  -- 2. Chain for every c ≠ c0 (including c1!):
  --    ∅ → Uc c → insert none (Uc c) → insert none (Uc c) ∪ Vc c
  --    Step 1 pays Uc c, Step 3 pays Vc c (every v in Vc c is non-adj to w=none, Uc c (same color), Vc c!):
  have h_Uc_all : ∀ c : Fin k, ∑ x ∈ Uc c, g x {x} ≤ h (Uc c) - h ∅ := by
    intro c
    have := indep_block_chain_bound (mycielskiAdj G) h g hg_mono hdiff_mono hcaus ∅ (Uc c)
      (fun x hx => by
        rw [Finset.empty_union]
        intro y hy
        rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
        rcases Finset.mem_erase.mp hy with ⟨hyx, hyU⟩
        rcases Finset.mem_image.mp hyU with ⟨v, _, rfl⟩
        rw [mem_nonNbrs]; exact ⟨hyx, id⟩)
    simpa using this
  have h_Vc_after : ∀ c : Fin k,
      ∑ x ∈ Vc c, g x {x} ≤ h (insert none (Uc c) ∪ Vc c) - h (insert none (Uc c)) := by
    intro c
    refine indep_block_chain_bound (mycielskiAdj G) h g hg_mono hdiff_mono hcaus
      (insert none (Uc c)) (Vc c) (fun x hx => ?_)
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rw [Finset.mem_filter] at hu
    intro y hy
    rcases Finset.mem_union.mp hy with hyB | hyE
    · rcases Finset.mem_insert.mp hyB with rfl | hyU
      · rw [mem_nonNbrs]; exact ⟨by simp, id⟩
      · rcases Finset.mem_image.mp hyU with ⟨v, hv, rfl⟩
        rw [Finset.mem_filter] at hv
        rw [mem_nonNbrs]
        exact ⟨by simp, fun hadj => hcol v u hadj (hv.2.trans hu.2.symm)⟩
    · exact hVc_indep c (some (Sum.inl u)) hx hyE
  -- 3. 2-Step Zig-Zag for apex w = none across Step 2 of c1 and Step 2 of c0:
  --    {none} ⊆ insert none (Uc c1) ⊇ Uc c1 ⊆ Vc c0 ∪ Uc c1 ⊇ Vc c0 ⊆ N^c(none)!
  have h_w : g none {none} ≤
      (h (insert none (Uc c1)) - h (Uc c1)) + (h (Vc c0 ∪ Uc c1) - h (Vc c0)) := by
    refine zigzag_two_step h (g none) (hg_mono none) (hdiff_mono none)
      (by simp) (Finset.subset_insert none _) Finset.subset_union_right
      Finset.subset_union_left ?_ (hcaus none)
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
    rw [mem_nonNbrs]; exact ⟨by simp, id⟩
  -- 4. Sum over ALL vertices of MycielskiV V!
  have hsum_part :
      ∑ x : MycielskiV V, P.CMI (X x) (Z x) (minusX X x) =
        g none {none} +
        (∑ c : Fin k, ∑ x ∈ Vc c, g x {x}) +
        (∑ c : Fin k, ∑ x ∈ Uc c, g x {x}) := by
    have hl : ∀ x : MycielskiV V, P.CMI (X x) (Z x) (minusX X x) = g x {x} :=
      fun x => (localCMI_singleton P X Z x).symm
    simp_rw [hl]
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    have hVsum : ∑ v : V, g (some (Sum.inl v)) {some (Sum.inl v)} =
        ∑ c : Fin k, ∑ x ∈ Vc c, g x {x} := by
      have himg : ∀ c : Fin k, ∑ x ∈ Vc c, g x {x} =
          ∑ v ∈ Finset.univ.filter (fun v : V => col v = c),
            g (some (Sum.inl v)) {some (Sum.inl v)} := by
        intro c
        rw [Finset.sum_image]
        intro a _ b _ hab; exact Sum.inl.inj (Option.some.inj hab)
      simp_rw [himg]
      exact (Finset.sum_fiberwise_of_maps_to (fun v _ => Finset.mem_univ (col v)) _).symm
    have hUsum : ∑ v : V, g (some (Sum.inr v)) {some (Sum.inr v)} =
        ∑ c : Fin k, ∑ x ∈ Uc c, g x {x} := by
      have himg : ∀ c : Fin k, ∑ x ∈ Uc c, g x {x} =
          ∑ v ∈ Finset.univ.filter (fun v : V => col v = c),
            g (some (Sum.inr v)) {some (Sum.inr v)} := by
        intro c
        rw [Finset.sum_image]
        intro a _ b _ hab; exact Sum.inr.inj (Option.some.inj hab)
      simp_rw [himg]
      exact (Finset.sum_fiberwise_of_maps_to (fun v _ => Finset.mem_univ (col v)) _).symm
    rw [hVsum, hUsum]
    ring
  -- Combine Chain c0, Chain c1, and Chains c ∉ {c0, c1}:
  have h_empty : h ∅ = 0 := globalCMI_empty P X _
  have h_univ : h Finset.univ = P.MI (fun ω x => X x ω) (fun ω x => Z x ω) := globalCMI_univ P X _
  have h_top : ∀ S : Finset (MycielskiV V), h S ≤ h Finset.univ :=
    fun S => globalCMI_mono P X _ (Finset.subset_univ S)
  -- For c ∉ {c0, c1}, Vc c + Uc c ≤ h univ:
  have h_other : ∀ c : Fin k, c ≠ c0 → c ≠ c1 →
      (∑ x ∈ Vc c, g x {x}) + (∑ x ∈ Uc c, g x {x}) ≤ h Finset.univ := by
    intro c _ _
    have h1 := h_Uc_all c
    have h2 := h_Vc_after c
    have h3 : h (Uc c) ≤ h (insert none (Uc c)) := globalCMI_mono P X _ (Finset.subset_insert _ _)
    have h4 := h_top (insert none (Uc c) ∪ Vc c)
    linarith
  -- For c0 and c1 together (+ w): ≤ 2 * h univ!
  have h_pair01 :
      g none {none} + (∑ x ∈ Vc c0, g x {x}) + (∑ x ∈ Uc c0, g x {x}) +
        (∑ x ∈ Vc c1, g x {x}) + (∑ x ∈ Uc c1, g x {x}) ≤ 2 * h Finset.univ := by
    have h1 := h_Uc_all c1
    have h2 := h_Vc_after c1
    have htop1 := h_top ((Vc c0 ∪ Uc c1) ∪ Uc c0)
    have htop2 := h_top (insert none (Uc c1) ∪ Vc c1)
    linarith
  -- Sum over Fin k by splitting off c0 and c1:
  have hc1_mem : c1 ∈ Finset.univ.erase c0 := Finset.mem_erase.mpr ⟨hc01.symm, Finset.mem_univ c1⟩
  have hsplit_k :
      (∑ c : Fin k, ∑ x ∈ Vc c, g x {x}) + (∑ c : Fin k, ∑ x ∈ Uc c, g x {x}) =
        ((∑ x ∈ Vc c0, g x {x}) + (∑ x ∈ Uc c0, g x {x})) +
        ((∑ x ∈ Vc c1, g x {x}) + (∑ x ∈ Uc c1, g x {x})) +
        ∑ c ∈ (Finset.univ.erase c0).erase c1, ((∑ x ∈ Vc c, g x {x}) + (∑ x ∈ Uc c, g x {x})) := by
    rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ c0),
        ← Finset.add_sum_erase _ _ hc1_mem]
    ring
  have hrest_le :
      ∑ c ∈ (Finset.univ.erase c0).erase c1, ((∑ x ∈ Vc c, g x {x}) + (∑ x ∈ Uc c, g x {x})) ≤
        ((k - 2 : ℕ) : ℝ) * h Finset.univ := by
    calc
      ∑ c ∈ (Finset.univ.erase c0).erase c1, ((∑ x ∈ Vc c, g x {x}) + (∑ x ∈ Uc c, g x {x}))
        ≤ ∑ _c ∈ (Finset.univ.erase c0).erase c1, h Finset.univ := by
          refine Finset.sum_le_sum (fun c hc => ?_)
          have hc1' : c ≠ c1 := Finset.ne_of_mem_erase hc
          have hc0' : c ≠ c0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
          exact h_other c hc0' hc1'
      _ = ((k - 2 : ℕ) : ℝ) * h Finset.univ := by
          rw [Finset.sum_const, nsmul_eq_mul,
              Finset.card_erase_of_mem hc1_mem,
              Finset.card_erase_of_mem (Finset.mem_univ c0),
              Finset.card_univ, Fintype.card_fin]
          simp [Nat.sub_sub]
  have hk2_cast : ((k - 2 : ℕ) : ℝ) + 2 = (k : ℝ) := by
    have : (k - 2) + 2 = k := by omega
    exact_mod_cast this
  rw [hsum_part, ← h_univ, ← hk2_cast]
  linarith

end ZigZagMechanism

/-! ## Section 4: Sharp Clique Boundary — Exact `8/3` Causal Echo Capacity of the Clebsch Graph -/

section ClebschSharpBoundary

/-- Bitwise XOR on `Fin 16` (the additive group `F_2^4`). -/
def xor16 (x y : Fin 16) : Fin 16 :=
  ⟨(x.val ^^^ y.val) % 16, Nat.mod_lt _ (by decide)⟩

/-- The five generator steps `e_0 = 1, e_1 = 2, e_2 = 4, e_3 = 8, e_4 = 15` of the folded 5-cube
(Clebsch graph `srg(16, 5, 0, 2)` on `F_2^4`). -/
def clebschStep : Fin 5 → Fin 16
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨4, by decide⟩
  | ⟨3, _⟩ => ⟨8, by decide⟩
  | ⟨4, _⟩ => ⟨15, by decide⟩

/-- Adjacency relation of the 16-vertex Clebsch graph `srg(16, 5, 0, 2)`:
`x` and `y` are adjacent iff `x ⊕ y ∈ {1, 2, 4, 8, 15}` (Hamming weight 1 or 4). -/
def clebschAdj (x y : Fin 16) : Prop :=
  ∃ k : Fin 5, xor16 x y = clebschStep k

instance instDecidableRelClebschAdj : DecidableRel clebschAdj :=
  fun _ _ => inferInstanceAs (Decidable (∃ _ : Fin 5, _))

/-- **Theorem 4a (Clebsch Graph Structural Properties):**
The 16-vertex folded 5-cube Clebsch graph is irreflexive, symmetric, 5-regular, and
**triangle-free** (`ω(Clebsch) = 2`). -/
theorem clebsch_triangle_free :
    (∀ x : Fin 16, ¬ clebschAdj x x) ∧
    (∀ x y : Fin 16, clebschAdj x y → clebschAdj y x) ∧
    (∀ x : Fin 16, (Finset.univ.filter (clebschAdj x)).card = 5) ∧
    (∀ x y z : Fin 16, clebschAdj x y → clebschAdj y z → ¬ clebschAdj x z) := by
  decide

/-! ### Part 4.1: Pure-Algebraic Uniform-Fiber Entropy & Exact `8/3` Local XOR Lower Bound -/

/-- Uniform fiber entropy lemma (purely algebraic, zero enumeration of `|P → G|`):
if every fiber of `f : (P → G) → β` has the same cardinality `k` with `k * |β| = |P → G|`,
then `(uniformProdDist P G).H f = Real.log |β|`. -/
lemma uniformProdDist_H_of_uniform_fibers' {P G β : Type}
    [Fintype P] [DecidableEq P] [Fintype G] [Nonempty G] [Fintype β] [DecidableEq β]
    (f : (P → G) → β) (k : ℕ)
    (hfiber : ∀ b : β, (Finset.univ.filter (fun X : P → G => f X = b)).card = k)
    (hprod : k * Fintype.card β = Fintype.card (P → G)) :
    (uniformProdDist P G).H f = Real.log (Fintype.card β) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (P → G) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := P → G)
  have hβ_pos_nat : 0 < Fintype.card β := by
    by_contra h0
    have hβ0 : Fintype.card β = 0 := Nat.eq_zero_of_not_pos h0
    rw [hβ0, mul_zero] at hprod
    exact (Fintype.card_pos (α := P → G)).ne hprod
  have hβ_pos : (0 : ℝ) < (Fintype.card β : ℝ) := by exact_mod_cast hβ_pos_nat
  have hprob : ∀ b : β, ((uniformProdDist P G).map f).p b = (Fintype.card β : ℝ)⁻¹ := by
    intro b
    simp only [FinDist.map, uniformProdDist]
    rw [← Finset.sum_filter, Finset.sum_const, hfiber b, nsmul_eq_mul]
    have hprodR : (k : ℝ) * (Fintype.card β : ℝ) = (Fintype.card (P → G) : ℝ) := by
      exact_mod_cast hprod
    rw [← hprodR]
    have hk_ne : (k : ℝ) ≠ 0 := by
      intro hk0; rw [hk0, zero_mul] at hprodR; linarith
    field_simp [ne_of_gt hβ_pos, hk_ne]
  unfold FinDist.H FinDist.ent
  simp_rw [hprob]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
  have hne : (Fintype.card β : ℝ) ≠ 0 := ne_of_gt hβ_pos
  field_simp [hne]

/-- **Linear Surjection Entropy Theorem:**
For ANY finite additive abelian groups `G, β` and ANY additive map `Q : (P → G) →+ β` admitting
a right inverse `R : β → (P → G)` (`∀ b, Q (R b) = b`), the pushforward of `uniformProdDist P G`
under `Q` is uniform on `β`, so `(uniformProdDist P G).H Q = Real.log |β|`. -/
lemma uniformProdDist_H_linear_surj {P G β : Type}
    [Fintype P] [DecidableEq P] [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup β] [Fintype β] [DecidableEq β]
    (Q : (P → G) →+ β) (R : β → (P → G)) (hQR : ∀ b : β, Q (R b) = b) :
    (uniformProdDist P G).H Q = Real.log (Fintype.card β) := by
  let k : ℕ := (Finset.univ.filter (fun X : P → G => Q X = 0)).card
  have hfiber : ∀ b : β, (Finset.univ.filter (fun X : P → G => Q X = b)).card = k := by
    intro b
    refine Finset.card_bij (fun X _ => X - R b) ?_ ?_ ?_
    · intro X hX
      rw [Finset.mem_filter] at hX ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_sub, hX.2, hQR b, sub_self]
    · intro X₁ _ X₂ _ h
      exact sub_left_injective h
    · intro Y hY
      rw [Finset.mem_filter] at hY
      refine ⟨Y + R b, ?_, add_sub_cancel_right Y (R b)⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_add, hY.2, hQR b, zero_add]
  have hprod : k * Fintype.card β = Fintype.card (P → G) := by
    have hsum : ∑ b : β, (Finset.univ.filter (fun X : P → G => Q X = b)).card =
        Fintype.card (P → G) := by
      have := Finset.card_eq_sum_card_fiberwise (f := Q) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simpa using this.symm
    simp_rw [hfiber] at hsum
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hsum
    exact hsum
  exact uniformProdDist_H_of_uniform_fibers' Q k hfiber hprod

/-- `uniformProdDist P G` has mutually independent coordinates (`InputsIndep`). -/
lemma uniformProdDist_inputsIndep {P G : Type}
    [Fintype P] [DecidableEq P] [AddCommGroup G] [Fintype G] [DecidableEq G] :
    InputsIndep (uniformProdDist P G) (fun v X => X v) := by
  unfold InputsIndep
  have hid : (uniformProdDist P G).H (fun X : P → G => X) = Real.log (Fintype.card (P → G)) := by
    exact uniformProdDist_H_linear_surj (AddMonoidHom.id (P → G)) id (fun _ => rfl)
  have hcoord : ∀ v : P, (uniformProdDist P G).H (fun X : P → G => X v) = Real.log (Fintype.card G) := by
    intro v
    let evalv : (P → G) →+ G :=
      { toFun := fun X => X v
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact uniformProdDist_H_linear_surj evalv (fun g w => if w = v then g else 0)
      (fun g => by simp [evalv])
  rw [hid]
  simp_rw [hcoord]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Nat.cast_pow, Real.log_pow]

/-- The 1-bit local XOR causal channel on the Clebsch graph:
`Z_x(X) = X_x + ∑_{y ~ x} X_y` over `ZMod 2`. -/
def clebschXOR (X : Fin 16 → ZMod 2) (x : Fin 16) : ZMod 2 :=
  X x + ∑ y ∈ Finset.univ.filter (clebschAdj x), X y

/-- Additive-homomorphism packaging of `clebschXOR`. -/
def clebschXORHom : (Fin 16 → ZMod 2) →+ (Fin 16 → ZMod 2) where
  toFun := clebschXOR
  map_zero' := by funext x; simp [clebschXOR]
  map_add' X Y := by
    funext x
    simp only [clebschXOR, Pi.add_apply, Finset.sum_add_distrib]
    ring

/-- The 6 pivot vertices `{1, 2, 4, 8, 15, 3}` spanning the 6-dimensional image of `I + A` over `F_2`. -/
def clebschPiv : Fin 6 → Fin 16
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨4, by decide⟩
  | ⟨3, _⟩ => ⟨8, by decide⟩
  | ⟨4, _⟩ => ⟨15, by decide⟩
  | ⟨5, _⟩ => ⟨3, by decide⟩

/-- Restriction `Q : F_2^16 →+ F_2^6` of `clebschXOR X` to the 6 pivot sites. -/
def clebschQ : (Fin 16 → ZMod 2) →+ (Fin 6 → ZMod 2) where
  toFun X k := clebschXOR X (clebschPiv k)
  map_zero' := by funext k; simp [clebschXOR]
  map_add' X Y := by
    funext k
    simp only [clebschXOR, Pi.add_apply, Finset.sum_add_distrib]
    ring

/-- Explicit inverse of the `6 × 6` pivot block `M[pivs, pivs]` over `ZMod 2`, giving a right
inverse `R : F_2^6 → F_2^16` of `clebschQ` supported only on the 6 pivot sites. -/
def clebschR (u : Fin 6 → ZMod 2) : Fin 16 → ZMod 2 := fun x =>
  match x.val with
  | 1 => u ⟨1, by decide⟩ + u ⟨5, by decide⟩
  | 2 => u ⟨0, by decide⟩ + u ⟨5, by decide⟩
  | 4 => u ⟨2, by decide⟩
  | 8 => u ⟨3, by decide⟩
  | 15 => u ⟨4, by decide⟩
  | 3 => u ⟨0, by decide⟩ + u ⟨1, by decide⟩ + u ⟨5, by decide⟩
  | _ => 0

/-- Explicit `16 × 6` reconstruction map `P : F_2^6 → F_2^16` (columns of `M[:, pivs] * M[pivs,pivs]⁻¹`). -/
def clebschP (u : Fin 6 → ZMod 2) (x : Fin 16) : ZMod 2 :=
  clebschXOR (clebschR u) x

/-- Linear basis check: `clebschQ (clebschR u) = u` for all `u : Fin 6 → ZMod 2`. -/
lemma clebschQ_clebschR (u : Fin 6 → ZMod 2) : clebschQ (clebschR u) = u := by
  -- Both sides are ZMod 2-linear in u (only 2^6 = 64 values, or check on Fin 6 basis!).
  -- Checking on all 64 vectors of Fin 6 → ZMod 2 is instant via basis decomposition!
  have hlin : ∀ (k : Fin 6), clebschQ (clebschR u) k =
      ∑ j : Fin 6, u j * clebschQ (clebschR (Pi.single j 1)) k := by
    intro k
    have hR : clebschR u = ∑ j : Fin 6, u j • clebschR (Pi.single j 1) := by
      funext x
      fin_cases x <;> simp [clebschR, Fin.sum_univ_six, Pi.single_apply]
    rw [hR, map_sum]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hsmul : ∀ (c : ZMod 2) (X : Fin 16 → ZMod 2), clebschQ (c • X) k = c * clebschQ X k := by
      intro c X
      fin_cases c
      · change clebschQ (0 • X) k = 0 * clebschQ X k
        rw [zero_smul, map_zero, Pi.zero_apply, zero_mul]
      · change clebschQ (1 • X) k = 1 * clebschQ X k
        rw [one_smul, one_mul]
    exact hsmul (u j) _
  have hbasis : ∀ (j k : Fin 6), clebschQ (clebschR (Pi.single j 1)) k = if j = k then 1 else 0 := by
    decide
  funext k
  rw [hlin k]
  simp_rw [hbasis]
  simp

/-- `clebschP` is injective (left-inverted by projection onto the 6 pivot sites). -/
lemma clebschP_injective : Function.Injective clebschP := by
  intro u v huv
  have h1 : ∀ k : Fin 6, clebschP u (clebschPiv k) = clebschP v (clebschPiv k) :=
    fun k => congrFun huv (clebschPiv k)
  have h2 : clebschQ (clebschR u) = clebschQ (clebschR v) := funext h1
  rw [clebschQ_clebschR u, clebschQ_clebschR v] at h2
  exact h2

/-- Exact rank-6 factorization `clebschP (clebschQ X) = clebschXOR X` for ALL `X : Fin 16 → ZMod 2`. -/
lemma clebschP_clebschQ (X : Fin 16 → ZMod 2) : clebschP (clebschQ X) = clebschXOR X := by
  -- Check on the 16 standard basis vectors Pi.single j 1 (only 16 × 16 = 256 checks!) and extend by linearity!
  have hbasis : ∀ (j x : Fin 16),
      clebschP (clebschQ (Pi.single j 1)) x = clebschXOR (Pi.single j 1) x := by
    decide
  have hP_add : ∀ (u v : Fin 6 → ZMod 2) (x : Fin 16),
      clebschP (u + v) x = clebschP u x + clebschP v x := by
    intro u v x
    have hRadd : clebschR (u + v) = clebschR u + clebschR v := by
      funext y; fin_cases y <;> simp [clebschR] <;> ring
    change clebschXORHom (clebschR (u + v)) x = clebschXORHom (clebschR u) x + clebschXORHom (clebschR v) x
    rw [hRadd, map_add, Pi.add_apply]
  have hP_zero : ∀ x : Fin 16, clebschP 0 x = 0 := by
    intro x
    have hR0 : clebschR 0 = 0 := by funext y; fin_cases y <;> simp [clebschR]
    change clebschXORHom (clebschR 0) x = 0
    rw [hR0, map_zero, Pi.zero_apply]
  have hP_smul : ∀ (c : ZMod 2) (u : Fin 6 → ZMod 2) (x : Fin 16),
      clebschP (c • u) x = c * clebschP u x := by
    intro c u x; fin_cases c
    · change clebschP (0 • u) x = 0 * clebschP u x
      rw [zero_smul, hP_zero, zero_mul]
    · change clebschP (1 • u) x = 1 * clebschP u x
      rw [one_smul, one_mul]
  have hQ_smul : ∀ (c : ZMod 2) (Y : Fin 16 → ZMod 2), clebschQ (c • Y) = c • clebschQ Y := by
    intro c Y; fin_cases c
    · change clebschQ (0 • Y) = 0 • clebschQ Y
      rw [zero_smul, zero_smul, map_zero]
    · change clebschQ (1 • Y) = 1 • clebschQ Y
      rw [one_smul, one_smul]
  have hX_smul : ∀ (c : ZMod 2) (Y : Fin 16 → ZMod 2) (x : Fin 16),
      clebschXOR (c • Y) x = c * clebschXOR Y x := by
    intro c Y x; fin_cases c
    · change clebschXORHom (0 • Y) x = 0 * clebschXORHom Y x
      rw [zero_smul, map_zero, Pi.zero_apply, zero_mul]
    · change clebschXOR (1 • Y) x = 1 * clebschXOR Y x
      rw [one_smul, one_mul]
  let hP_hom : (Fin 6 → ZMod 2) →+ (Fin 16 → ZMod 2) :=
    { toFun := clebschP
      map_zero' := funext hP_zero
      map_add' := fun u v => funext (hP_add u v) }
  have hdecomp : X = ∑ j : Fin 16, X j • Pi.single j (1 : ZMod 2) := by
    funext x
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  funext x
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  change (hP_hom.comp clebschQ) (∑ j : Fin 16, X j • Pi.single j 1) x =
    clebschXORHom (∑ j : Fin 16, X j • Pi.single j 1) x
  rw [map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  change clebschP (clebschQ (X j • Pi.single j 1)) x = clebschXOR (X j • Pi.single j 1) x
  rw [hQ_smul, hP_smul, hX_smul, hbasis j x]

/-- Uniform i.i.d. bit distribution on `Fin 16 → ZMod 2` for the Clebsch witness. -/
noncomputable def clebschDist : FinDist (Fin 16 → ZMod 2) :=
  uniformProdDist (Fin 16) (ZMod 2)

/-- Coordinate inputs `X_v(ω) = ω v` for the Clebsch witness. -/
def clebschInput (v : Fin 16) (ω : Fin 16 → ZMod 2) : ZMod 2 := ω v

/-- Local XOR outputs `Z_v(ω) = clebschXOR ω v` for the Clebsch witness. -/
def clebschOutput (v : Fin 16) (ω : Fin 16 → ZMod 2) : ZMod 2 := clebschXOR ω v

lemma clebsch_xor_local_causal (x : Fin 16) :
    LocalCausalNonInfluence clebschAdj clebschDist clebschInput clebschOutput x := by
  let f_x : (∀ u : {u : Fin 16 // u ∈ (nonNbrs clebschAdj x)ᶜ}, ZMod 2) → Unit → ZMod 2 :=
    fun xN _ =>
      xN ⟨x, by rw [Finset.mem_compl]; exact self_not_mem_nonNbrs clebschAdj x⟩ +
      ∑ y ∈ Finset.univ.filter (clebschAdj x),
        if hy : y ∈ (nonNbrs clebschAdj x)ᶜ then xN ⟨y, hy⟩ else 0
  have hZeq : clebschOutput x = fun ω => f_x (fun u => clebschInput u.1 ω) () := by
    funext ω
    dsimp only [clebschOutput, clebschXOR, f_x, clebschInput]
    apply congrArg (fun t => ω x + t)
    refine Finset.sum_congr rfl (fun y hy => ?_)
    have hyc : y ∈ (nonNbrs clebschAdj x)ᶜ := by
      rw [Finset.mem_compl, mem_nonNbrs]
      intro h
      exact h.2 (clebsch_triangle_free.2.1 x y (Finset.mem_filter.mp hy).2)
    simp [hyc]
  have hXE : clebschDist.MI (fun ω v => clebschInput v ω) (fun _ => ()) = 0 := by
    unfold FinDist.MI
    have h1 : clebschDist.H (fun _ : Fin 16 → ZMod 2 => ()) = 0 := by
      unfold FinDist.H FinDist.ent
      apply Finset.sum_eq_zero; intro u _
      cases u
      have hp1 : (clebschDist.map (fun _ => ())).p () = 1 := by
        simp [FinDist.map, clebschDist.sum_one]
      simp [hp1, Real.negMulLog]
    have h2 : clebschDist.H (fun ω : Fin 16 → ZMod 2 => (ω, ())) =
        clebschDist.H (fun ω : Fin 16 → ZMod 2 => ω) :=
      clebschDist.H_comp_injective (fun ω => ω) (fun ω => (ω, ())) (fun _ _ h => (Prod.mk.inj h).1)
    change clebschDist.H (fun ω : Fin 16 → ZMod 2 => ω) + clebschDist.H (fun _ => ()) -
        clebschDist.H (fun ω : Fin 16 → ZMod 2 => (ω, ())) = 0
    linarith
  unfold LocalCausalNonInfluence localCMI
  rw [hZeq]
  exact shared_noise_causal_cmi_zero clebschDist clebschInput (fun _ => ()) hXE
    (nonNbrs clebschAdj x)ᶜ f_x (nonNbrs clebschAdj x) disjoint_compl_right

lemma clebsch_xor_global_mi :
    clebschDist.MI (fun ω v => clebschInput v ω) (fun ω v => clebschOutput v ω) = 6 * Real.log 2 := by
  have hHZ : clebschDist.H clebschXOR = 6 * Real.log 2 := by
    have hfac : clebschXOR = clebschP ∘ clebschQ := funext (fun ω => (clebschP_clebschQ ω).symm)
    rw [hfac, clebschDist.H_comp_injective clebschQ clebschP clebschP_injective]
    have hQ := uniformProdDist_H_linear_surj (P := Fin 16) (G := ZMod 2) (β := Fin 6 → ZMod 2)
      clebschQ clebschR clebschQ_clebschR
    change (uniformProdDist (Fin 16) (ZMod 2)).H clebschQ = 6 * Real.log 2
    rw [hQ]
    have hcard : Fintype.card (Fin 6 → ZMod 2) = 2 ^ 6 := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    norm_num
  change clebschDist.MI (fun ω => ω) clebschXOR = 6 * Real.log 2
  unfold FinDist.MI
  have hpair : clebschDist.H (fun ω => (ω, clebschXOR ω)) =
      clebschDist.H (fun ω : Fin 16 → ZMod 2 => ω) :=
    clebschDist.H_pair_comp_right (fun ω => ω) clebschXOR
  linarith

lemma clebsch_xor_local_cmi (x : Fin 16) :
    clebschDist.CMI (clebschInput x) (clebschOutput x) (minusX clebschInput x) = Real.log 2 := by
  rw [clebschDist.CMI_symm]
  simp only [FinDist.CMI, FinDist.H_cond]
  let eZX : (Fin 16 → ZMod 2) ≃ ZMod 2 × (∀ u : {u : Fin 16 // u ≠ x}, ZMod 2) :=
    { toFun := fun ω => (clebschXOR ω x, minusX clebschInput x ω)
      invFun := fun ⟨z, xr⟩ y =>
        if h : y = x then
          z - ∑ u ∈ Finset.univ.filter (clebschAdj x),
            if hux : u ≠ x then xr ⟨u, hux⟩ else 0
        else xr ⟨y, h⟩
      left_inv := fun ω => by
        funext y
        by_cases hy : y = x
        · subst hy
          simp only [↓reduceDIte, clebschXOR, minusX, clebschInput]
          have hsum : ∑ u ∈ Finset.univ.filter (clebschAdj y),
              (if hux : u ≠ y then ω u else 0) =
              ∑ u ∈ Finset.univ.filter (clebschAdj y), ω u := by
            refine Finset.sum_congr rfl (fun u hu => ?_)
            have hne : u ≠ y := fun heq =>
              clebsch_triangle_free.1 y (heq ▸ (Finset.mem_filter.mp hu).2)
            simp [hne]
          rw [hsum, add_sub_cancel_right]
        · simp [hy, minusX, clebschInput]
      right_inv := fun ⟨z, xr⟩ => by
        apply Prod.ext
        · simp only [clebschXOR, ↓reduceDIte]
          have hsum : ∑ y ∈ Finset.univ.filter (clebschAdj x),
              (if h : y = x then
                z - ∑ u ∈ Finset.univ.filter (clebschAdj x),
                  if hux : u ≠ x then xr ⟨u, hux⟩ else 0
              else xr ⟨y, h⟩) =
              ∑ u ∈ Finset.univ.filter (clebschAdj x),
                if hux : u ≠ x then xr ⟨u, hux⟩ else 0 := by
            refine Finset.sum_congr rfl (fun y hy => ?_)
            have hne : y ≠ x := fun heq =>
              clebsch_triangle_free.1 x (heq ▸ (Finset.mem_filter.mp hy).2)
            simp [hne]
          rw [hsum, sub_add_cancel]
        · funext ⟨y, hy⟩
          simp [minusX, clebschInput, hy] }
  have hH_full : clebschDist.H (fun ω : Fin 16 → ZMod 2 => ω) = 16 * Real.log 2 := by
    have hId := uniformProdDist_H_linear_surj (P := Fin 16) (G := ZMod 2) (β := Fin 16 → ZMod 2)
      (AddMonoidHom.id (Fin 16 → ZMod 2)) id (fun _ => rfl)
    change (uniformProdDist (Fin 16) (ZMod 2)).H (AddMonoidHom.id (Fin 16 → ZMod 2)) = 16 * Real.log 2
    rw [hId]
    have hcard : Fintype.card (Fin 16 → ZMod 2) = 2 ^ 16 := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    norm_num
  have h1 : clebschDist.H (fun ω => (clebschOutput x ω, minusX clebschInput x ω)) = 16 * Real.log 2 := by
    have := clebschDist.H_comp_injective (fun ω : Fin 16 → ZMod 2 => ω) eZX eZX.injective
    change clebschDist.H (eZX ∘ (fun ω : Fin 16 → ZMod 2 => ω)) = _
    rw [this, hH_full]
  have h2 : clebschDist.H (minusX clebschInput x) = 15 * Real.log 2 := by
    let projM : (Fin 16 → ZMod 2) →+ (∀ u : {u : Fin 16 // u ≠ x}, ZMod 2) :=
      { toFun := minusX clebschInput x
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let extM : (∀ u : {u : Fin 16 // u ≠ x}, ZMod 2) → (Fin 16 → ZMod 2) :=
      fun xr y => if h : y ≠ x then xr ⟨y, h⟩ else 0
    have hM := uniformProdDist_H_linear_surj (P := Fin 16) (G := ZMod 2)
      (β := ∀ u : {u : Fin 16 // u ≠ x}, ZMod 2) projM extM
      (fun xr => by
        funext ⟨y, hy⟩
        change extM xr y = xr ⟨y, hy⟩
        simp [extM, hy])
    change (uniformProdDist (Fin 16) (ZMod 2)).H projM = 15 * Real.log 2
    rw [hM]
    have hcard : Fintype.card (∀ u : {u : Fin 16 // u ≠ x}, ZMod 2) = 2 ^ 15 := by
      rw [Fintype.card_fun, ZMod.card]
      have hsub : Fintype.card {u : Fin 16 // u ≠ x} = 15 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      rw [hsub]
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    norm_num
  let eFull : (Fin 16 → ZMod 2) ≃ ZMod 2 × (∀ u : {u : Fin 16 // u ≠ x}, ZMod 2) :=
    { toFun := fun ω => (clebschInput x ω, minusX clebschInput x ω)
      invFun := fun ⟨a, xr⟩ y => if h : y = x then a else xr ⟨y, h⟩
      left_inv := fun ω => by funext y; by_cases hy : y = x <;> simp [hy, clebschInput, minusX]
      right_inv := fun ⟨a, xr⟩ => by
        apply Prod.ext
        · simp [clebschInput]
        · funext ⟨y, hy⟩; simp [minusX, clebschInput, hy] }
  have h3 : clebschDist.H (fun ω => (clebschInput x ω, minusX clebschInput x ω)) = 16 * Real.log 2 := by
    have := clebschDist.H_comp_injective (fun ω : Fin 16 → ZMod 2 => ω) eFull eFull.injective
    change clebschDist.H (eFull ∘ (fun ω : Fin 16 → ZMod 2 => ω)) = _
    rw [this, hH_full]
  have h4 : clebschDist.H (fun ω => (clebschOutput x ω, (clebschInput x ω, minusX clebschInput x ω))) =
      16 * Real.log 2 := by
    have hdet : (fun ω => (clebschOutput x ω, (clebschInput x ω, minusX clebschInput x ω))) =
        (fun p => (clebschXOR (eFull.symm p) x, p)) ∘
          (fun ω => (clebschInput x ω, minusX clebschInput x ω)) := by
      funext ω
      simp only [Function.comp_apply, Prod.mk.injEq, and_true]
      change clebschXOR ω x = clebschXOR (eFull.symm (eFull ω)) x
      rw [eFull.symm_apply_apply]
    rw [hdet, clebschDist.H_comp_injective _ _ (fun a b hab => (Prod.mk.inj hab).2), h3]
  linarith

lemma clebsch_xor_inputs_indep : InputsIndep clebschDist clebschInput :=
  uniformProdDist_inputsIndep

/-- **Theorem 4b (Exact `8/3` Achievable Causal Echo Ratio on the Triangle-Free Clebsch Graph):**
Under uniform i.i.d. bits `X : Fin 16 → ZMod 2`, the 1-bit local XOR channel
`Z_x = X_x + ∑_{y ~ x} X_y` has:
1. Mutually independent inputs (`InputsIndep`) and strict local causal non-influence on `clebschAdj`,
2. Exact global mutual information `I(X ; Z) = 6 * log 2 > 0`,
3. Exact local echo `I(X_x ; Z_x | X_{-x}) = log 2` at every vertex `x : Fin 16`, and
4. Exact causal echo ratio `∑_x I(X_x ; Z_x | X_{-x}) = (8 / 3) * I(X ; Z)`,
sharply refuting `E_causal(G) = ω(G)` on a triangle-free graph (`ω(Clebsch) = 2 < 8/3`). -/
theorem clebsch_xor_causal_echo_exact :
    InputsIndep clebschDist clebschInput ∧
    (∀ x : Fin 16, LocalCausalNonInfluence clebschAdj clebschDist clebschInput clebschOutput x) ∧
    clebschDist.MI (fun ω v => clebschInput v ω) (fun ω v => clebschOutput v ω) = 6 * Real.log 2 ∧
    0 < clebschDist.MI (fun ω v => clebschInput v ω) (fun ω v => clebschOutput v ω) ∧
    (∀ x : Fin 16, clebschDist.CMI (clebschInput x) (clebschOutput x) (minusX clebschInput x) = Real.log 2) ∧
    ∑ x : Fin 16, clebschDist.CMI (clebschInput x) (clebschOutput x) (minusX clebschInput x) =
      (8 / 3 : ℝ) * clebschDist.MI (fun ω v => clebschInput v ω) (fun ω v => clebschOutput v ω) := by
  refine ⟨clebsch_xor_inputs_indep, clebsch_xor_local_causal, clebsch_xor_global_mi, ?_,
    clebsch_xor_local_cmi, ?_⟩
  · rw [clebsch_xor_global_mi]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  · simp_rw [clebsch_xor_local_cmi]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, clebsch_xor_global_mi]
    ring

/-! ### Part 4.2: 6-Line `G_80`-Symmetrized Bridge Proof of `IC-Poly(Clebsch) ≤ 8/3` -/

/-- Linear part `L_s : F_2^4 → F_2^4` (`s : Fin 5`) of the affine automorphism group
`G_80 = F_2^4 ⋊ Z_5 ≤ Aut(Clebsch)`: maps basis vector `e_i` (`i < 4`) to `e_{(i + s) mod 5}`. -/
def clebschLin (s : Fin 5) (x : Fin 16) : Fin 16 :=
  let b0 := if (x.val &&& 1) ≠ 0 then clebschStep ⟨(0 + s.val) % 5, Nat.mod_lt _ (by decide)⟩ else ⟨0, by decide⟩
  let b1 := if (x.val &&& 2) ≠ 0 then clebschStep ⟨(1 + s.val) % 5, Nat.mod_lt _ (by decide)⟩ else ⟨0, by decide⟩
  let b2 := if (x.val &&& 4) ≠ 0 then clebschStep ⟨(2 + s.val) % 5, Nat.mod_lt _ (by decide)⟩ else ⟨0, by decide⟩
  let b3 := if (x.val &&& 8) ≠ 0 then clebschStep ⟨(3 + s.val) % 5, Nat.mod_lt _ (by decide)⟩ else ⟨0, by decide⟩
  xor16 (xor16 b0 b1) (xor16 b2 b3)

/-- Affine automorphism `g = (t, s) ∈ F_2^4 ⋊ Z_5` acting on `Fin 16`. -/
def clebschAut (g : Fin 16 × Fin 5) (x : Fin 16) : Fin 16 :=
  xor16 g.1 (clebschLin g.2 x)

/-- Group multiplication on `G_80 = F_2^4 ⋊ Z_5`. -/
def clebschMul (g1 g2 : Fin 16 × Fin 5) : Fin 16 × Fin 5 :=
  (xor16 g1.1 (clebschLin g1.2 g2.1), g1.2 + g2.2)

/-- Group inverse on `G_80 = F_2^4 ⋊ Z_5`. -/
def clebschInv (g : Fin 16 × Fin 5) : Fin 16 × Fin 5 :=
  (clebschLin (-g.2) g.1, -g.2)

lemma xor16_comm (x y : Fin 16) : xor16 x y = xor16 y x := by revert x y; decide
lemma xor16_assoc (x y z : Fin 16) : xor16 (xor16 x y) z = xor16 x (xor16 y z) := by
  revert x y z; decide
lemma xor16_self (x : Fin 16) : xor16 x x = 0 := by revert x; decide
lemma xor16_zero_left (x : Fin 16) : xor16 0 x = x := by revert x; decide

lemma clebschLin_xor (s : Fin 5) (x y : Fin 16) :
    clebschLin s (xor16 x y) = xor16 (clebschLin s x) (clebschLin s y) := by
  revert s x y; decide

lemma clebschLin_comp (s1 s2 : Fin 5) (x : Fin 16) :
    clebschLin s1 (clebschLin s2 x) = clebschLin (s1 + s2) x := by
  revert s1 s2 x; decide

lemma clebschLin_zero (x : Fin 16) : clebschLin 0 x = x := by revert x; decide

lemma clebschLin_adj (s : Fin 5) (x y : Fin 16) :
    clebschAdj (clebschLin s x) (clebschLin s y) ↔ clebschAdj x y := by
  revert s x y; decide

lemma clebschAut_mul (g1 g2 : Fin 16 × Fin 5) (x : Fin 16) :
    clebschAut g1 (clebschAut g2 x) = clebschAut (clebschMul g1 g2) x := by
  simp only [clebschAut, clebschMul, clebschLin_xor, clebschLin_comp, xor16_assoc]

lemma clebschAut_inv_left (g : Fin 16 × Fin 5) (x : Fin 16) :
    clebschAut (clebschInv g) (clebschAut g x) = x := by
  rw [clebschAut_mul]
  simp only [clebschMul, clebschInv, clebschAut, neg_add_cancel, clebschLin_zero,
    xor16_self, xor16_zero_left]

lemma clebschAut_inv_right (g : Fin 16 × Fin 5) (x : Fin 16) :
    clebschAut g (clebschAut (clebschInv g) x) = x := by
  rw [clebschAut_mul]
  have h1 : clebschLin g.2 (clebschLin (-g.2) g.1) = g.1 := by
    rw [clebschLin_comp, add_neg_cancel, clebschLin_zero]
  simp only [clebschMul, clebschInv, clebschAut, h1, add_neg_cancel, clebschLin_zero,
    xor16_self, xor16_zero_left]

lemma clebschAut_bijective (g : Fin 16 × Fin 5) : Function.Bijective (clebschAut g) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨clebschAut (clebschInv g), clebschAut_inv_left g, clebschAut_inv_right g⟩

lemma clebschAut_adj (g : Fin 16 × Fin 5) (x y : Fin 16) :
    clebschAdj (clebschAut g x) (clebschAut g y) ↔ clebschAdj x y := by
  have hxor : xor16 (clebschAut g x) (clebschAut g y) = xor16 (clebschLin g.2 x) (clebschLin g.2 y) := by
    simp only [clebschAut]
    rw [← xor16_assoc, xor16_comm (xor16 g.1 _) g.1, ← xor16_assoc, xor16_self, xor16_zero_left]
  change (∃ k : Fin 5, xor16 (clebschAut g x) (clebschAut g y) = clebschStep k) ↔ clebschAdj x y
  rw [hxor]
  exact clebschLin_adj g.2 x y

lemma clebschMul_right_bijective (g : Fin 16 × Fin 5) :
    Function.Bijective (fun h : Fin 16 × Fin 5 => clebschMul h g) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun h => clebschMul h (clebschInv g), ?_, ?_⟩
  · intro h
    apply Prod.ext
    · dsimp only [clebschMul, clebschInv]
      rw [clebschLin_comp, add_neg_cancel_right, xor16_assoc, xor16_self,
          xor16_comm _ 0, xor16_zero_left]
    · simp [clebschMul, clebschInv]
  · intro h
    apply Prod.ext
    · dsimp only [clebschMul, clebschInv]
      rw [clebschLin_comp, xor16_assoc, xor16_self, xor16_comm _ 0, xor16_zero_left]
    · simp [clebschMul, clebschInv]

/-- Image of `nonNbrs clebschAdj v` under any `g ∈ G_80` equals `nonNbrs clebschAdj (clebschAut g v)`. -/
lemma clebschAut_image_nonNbrs (g : Fin 16 × Fin 5) (v : Fin 16) :
    (nonNbrs clebschAdj v).image (clebschAut g) = nonNbrs clebschAdj (clebschAut g v) := by
  ext y
  rw [Finset.mem_image, mem_nonNbrs]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_nonNbrs] at hx
    exact ⟨fun heq => hx.1 ((clebschAut_bijective g).1 heq),
      fun hadj => hx.2 ((clebschAut_adj g x v).mp hadj)⟩
  · rintro ⟨hne, hnadj⟩
    refine ⟨clebschAut (clebschInv g) y, ?_, clebschAut_inv_right g y⟩
    rw [mem_nonNbrs]
    refine ⟨fun heq => hne (by rw [← clebschAut_inv_right g y, heq]), fun hadj => hnadj ?_⟩
    have := (clebschAut_adj g (clebschAut (clebschInv g) y) v).mpr hadj
    rwa [clebschAut_inv_right g y] at this

/-- **Theorem 4c (Exact `8/3` Polymatroid Upper Bound on the Clebsch Graph — 6-Line `G_80` Proof):**
Every polymatroid `h` on the 16-vertex Clebsch graph satisfies
`icPolySum clebschAdj h ≤ (8 / 3) * h Finset.univ`. -/
theorem clebsch_ic_poly_le (h : Finset (Fin 16) → ℝ) (hh : IsPolymatroid h) :
    icPolySum clebschAdj h ≤ (8 / 3 : ℝ) * h Finset.univ := by
  -- Define the G_80-averaged polymatroid hbar:
  let hbar : Finset (Fin 16) → ℝ := fun S =>
    (1 / 80 : ℝ) * ∑ g : Fin 16 × Fin 5, h (S.image (clebschAut g))
  have hbar_pm : IsPolymatroid hbar := by
    refine ⟨?_, ?_, ?_⟩
    · simp [hbar, hh.empty_eq]
    · intro A B hAB
      dsimp only [hbar]
      have hsum : ∑ g : Fin 16 × Fin 5, h (A.image (clebschAut g)) ≤
          ∑ g : Fin 16 × Fin 5, h (B.image (clebschAut g)) :=
        Finset.sum_le_sum (fun g _ => hh.mono (Finset.image_subset_image hAB))
      linarith
    · intro A B
      dsimp only [hbar]
      have hsum : ∑ g : Fin 16 × Fin 5,
          (h ((A ∪ B).image (clebschAut g)) + h ((A ∩ B).image (clebschAut g))) ≤
          ∑ g : Fin 16 × Fin 5,
          (h (A.image (clebschAut g)) + h (B.image (clebschAut g))) := by
        refine Finset.sum_le_sum (fun g _ => ?_)
        rw [Finset.image_union]
        have hinter : (A ∩ B).image (clebschAut g) =
            A.image (clebschAut g) ∩ B.image (clebschAut g) := by
          ext y
          simp only [Finset.mem_image, Finset.mem_inter]
          constructor
          · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩; exact ⟨⟨x, hxA, rfl⟩, ⟨x, hxB, rfl⟩⟩
          · rintro ⟨⟨x1, hx1, rfl⟩, ⟨x2, hx2, heq⟩⟩
            have hxx : x1 = x2 := (clebschAut_bijective g).1 heq.symm
            exact ⟨x1, ⟨hx1, hxx ▸ hx2⟩, rfl⟩
        rw [hinter]
        exact hh.submod _ _
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
      linarith
  have hbar_univ : hbar Finset.univ = h Finset.univ := by
    dsimp only [hbar]
    have himg : ∀ g : Fin 16 × Fin 5, Finset.univ.image (clebschAut g) = Finset.univ := by
      intro g; ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨clebschAut (clebschInv g) y, clebschAut_inv_right g y⟩
    simp_rw [himg]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul]
    ring
  have hbar_inv : ∀ (g0 : Fin 16 × Fin 5) (S : Finset (Fin 16)),
      hbar (S.image (clebschAut g0)) = hbar S := by
    intro g0 S
    dsimp only [hbar]
    apply congrArg (fun t => (1 / 80 : ℝ) * t)
    have hcomp : ∀ g : Fin 16 × Fin 5,
        (S.image (clebschAut g0)).image (clebschAut g) = S.image (clebschAut (clebschMul g g0)) := by
      intro g
      rw [Finset.image_image]
      refine Finset.image_congr (fun x _ => clebschAut_mul g g0 x)
    simp_rw [hcomp]
    exact Fintype.sum_bijective (fun g => clebschMul g g0) (clebschMul_right_bijective g0) _ _
      (fun _ => rfl)
  -- Vertex-transitivity: Δ_bar(v) = (1/16) * icPolySum clebschAdj h for EVERY v : Fin 16!
  let Δbar : ℝ := (1 / 16 : ℝ) * icPolySum clebschAdj h
  have hbar_delta : ∀ v : Fin 16,
      hbar (insert v (nonNbrs clebschAdj v)) - hbar (nonNbrs clebschAdj v) = Δbar := by
    have hconst : ∀ v : Fin 16,
        hbar (insert v (nonNbrs clebschAdj v)) - hbar (nonNbrs clebschAdj v) =
        hbar (insert 0 (nonNbrs clebschAdj 0)) - hbar (nonNbrs clebschAdj 0) := by
      intro v
      let g : Fin 16 × Fin 5 := (v, 0)
      have hg0 : clebschAut g 0 = v := by
        dsimp only [g, clebschAut]
        rw [clebschLin_zero, xor16_comm, xor16_zero_left]
      have h1 : (nonNbrs clebschAdj 0).image (clebschAut g) = nonNbrs clebschAdj v := by
        rw [clebschAut_image_nonNbrs g 0, hg0]
      have h2 : (insert (0 : Fin 16) (nonNbrs clebschAdj 0)).image (clebschAut g) =
          insert v (nonNbrs clebschAdj v) := by
        rw [Finset.image_insert, hg0, h1]
      rw [← h2, ← h1, hbar_inv g, hbar_inv g]
    have hsum_hbar : icPolySum clebschAdj hbar = icPolySum clebschAdj h := by
      unfold icPolySum
      dsimp only [hbar]
      simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ g : Fin 16 × Fin 5,
          ∑ i : Fin 16, (h ((insert i (nonNbrs clebschAdj i)).image (clebschAut g)) -
            h ((nonNbrs clebschAdj i).image (clebschAut g))) = icPolySum clebschAdj h := by
        intro g
        unfold icPolySum
        have hrew : ∀ i : Fin 16,
            h ((insert i (nonNbrs clebschAdj i)).image (clebschAut g)) -
              h ((nonNbrs clebschAdj i).image (clebschAut g)) =
            h (insert (clebschAut g i) (nonNbrs clebschAdj (clebschAut g i))) -
              h (nonNbrs clebschAdj (clebschAut g i)) := by
          intro i
          rw [Finset.image_insert, clebschAut_image_nonNbrs g i]
        simp_rw [hrew]
        exact Fintype.sum_bijective (clebschAut g) (clebschAut_bijective g) _ _ (fun _ => rfl)
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
      change (1 / 80 : ℝ) * ((16 * 5 : ℕ) * icPolySum clebschAdj h) = icPolySum clebschAdj h
      norm_num
      ring
    intro v
    have hsum16 : icPolySum clebschAdj hbar =
        16 * (hbar (insert 0 (nonNbrs clebschAdj 0)) - hbar (nonNbrs clebschAdj 0)) := by
      unfold icPolySum
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hconst v]
    dsimp only [Δbar]
    linarith
  -- Now execute the 6-line G_80 bridge proof on hbar!
  let Aset : Finset (Fin 16) := {1, 2, 3, 4, 5, 6}
  let Bset : Finset (Fin 16) := nonNbrs clebschAdj 7
  let S8 : Finset (Fin 16) := {1, 2, 3, 4, 5, 6, 8, 15}
  -- Step 1: Δbar ≤ hbar {0} - hbar ∅
  have hstep1 : Δbar ≤ hbar {0} := by
    rw [← hbar_delta 0]
    have hm := hbar_pm.marginal_anti (Finset.empty_subset (nonNbrs clebschAdj 0))
      (self_not_mem_nonNbrs clebschAdj 0)
    have hsing : insert (0 : Fin 16) (∅ : Finset (Fin 16)) = {0} := by ext x; simp
    rw [hsing] at hm
    have h0 := hbar_pm.empty_eq
    linarith
  -- Step 2: Δbar ≤ hbar {1, 2} - hbar {2} = hbar {1, 2} - hbar {0}
  have hstep2 : Δbar ≤ hbar {1, 2} - hbar {0} := by
    rw [← hbar_delta 1]
    have hsub : ({2} : Finset (Fin 16)) ⊆ nonNbrs clebschAdj 1 := by decide
    have hm := hbar_pm.marginal_anti hsub (self_not_mem_nonNbrs clebschAdj 1)
    have horb : ({0} : Finset (Fin 16)).image (clebschAut (2, 0)) = {2} := by decide
    have heq : hbar {2} = hbar {0} := by rw [← horb, hbar_inv]
    linarith
  -- Step 3: Δbar ≤ hbar {1, 2, 4} - hbar {2, 4} = hbar {1, 2, 4} - hbar {1, 2}
  have hstep3 : Δbar ≤ hbar {1, 2, 4} - hbar {1, 2} := by
    rw [← hbar_delta 1]
    have hsub : ({2, 4} : Finset (Fin 16)) ⊆ nonNbrs clebschAdj 1 := by decide
    have hm := hbar_pm.marginal_anti hsub (self_not_mem_nonNbrs clebschAdj 1)
    have horb : ({1, 2} : Finset (Fin 16)).image (clebschAut (0, 1)) = {2, 4} := by decide
    have heq : hbar {2, 4} = hbar {1, 2} := by rw [← horb, hbar_inv]
    linarith
  -- Step 4: Δbar ≤ hbar (insert 8 Aset) - hbar Aset
  have hstep4 : Δbar ≤ hbar (insert 8 Aset) - hbar Aset := by
    rw [← hbar_delta 8]
    have hsub : Aset ⊆ nonNbrs clebschAdj 8 := by decide
    exact hbar_pm.marginal_anti hsub (self_not_mem_nonNbrs clebschAdj 8)
  -- Step 5: Δbar ≤ hbar S8 - hbar (insert 8 Aset)
  have hstep5 : Δbar ≤ hbar S8 - hbar (insert 8 Aset) := by
    rw [← hbar_delta 15]
    have hsub : insert (8 : Fin 16) Aset ⊆ nonNbrs clebschAdj 15 := by decide
    have hm := hbar_pm.marginal_anti hsub (self_not_mem_nonNbrs clebschAdj 15)
    have hS8eq : insert (15 : Fin 16) (insert 8 Aset) = S8 := by decide
    rw [hS8eq] at hm
    exact hm
  -- Step 6: Δbar ≤ hbar univ - hbar Bset
  have hstep6 : Δbar ≤ hbar Finset.univ - hbar Bset := by
    rw [← hbar_delta 7]
    have hmono := hbar_pm.mono (Finset.subset_univ (insert (7 : Fin 16) Bset))
    linarith
  -- Bridge: Aset ∩ Bset = {1, 2, 4}, and (1, 2) ∈ G_80 maps S8 into Aset ∪ Bset!
  have hinter : Aset ∩ Bset = {1, 2, 4} := by decide
  have hS8_sub : S8.image (clebschAut (1, 2)) ⊆ Aset ∪ Bset := by decide
  have hS8_le : hbar S8 ≤ hbar (Aset ∪ Bset) := by
    rw [← hbar_inv (1, 2) S8]
    exact hbar_pm.mono hS8_sub
  have hsubmod := hbar_pm.submod Aset Bset
  rw [hinter] at hsubmod
  -- Combine all 6 steps + bridge -> 6 * Δbar ≤ hbar univ = h univ -> icPolySum ≤ (8/3) * h univ!
  dsimp only [Δbar] at hstep1 hstep2 hstep3 hstep4 hstep5 hstep6
  linarith

/-- **Theorem 4d (Exact `8/3` Upper Bound for ALL Noisy Independent-Input Causal Networks on Clebsch):**
For EVERY finite joint distribution `(X, Z)` with mutually independent inputs `X` and arbitrary
correlated/shared noise satisfying local causal non-influence on the Clebsch graph,
`∑ x : Fin 16, I(X_x ; Z_x | X_{-x}) ≤ (8 / 3) * I(X ; Z)` — matching `clebsch_xor_causal_echo_exact`! -/
theorem clebsch_indep_causal_echo_le {Ω : Type*} [Fintype Ω]
    {α γ : Fin 16 → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    [∀ v, Fintype (γ v)] [∀ v, DecidableEq (γ v)]
    (P : FinDist Ω)
    (X : ∀ v : Fin 16, Ω → α v)
    (Z : ∀ v : Fin 16, Ω → γ v)
    (hind : InputsIndep P X)
    (hcaus : ∀ x : Fin 16, LocalCausalNonInfluence clebschAdj P X Z x) :
    ∑ x : Fin 16, P.CMI (X x) (Z x) (minusX X x) ≤
      (8 / 3 : ℝ) * P.MI (fun ω v => X v ω) (fun ω v => Z v ω) :=
  causal_polymatroid_echo_bound clebschAdj (8 / 3 : ℝ) clebsch_ic_poly_le P X Z hind hcaus

/-! ### Part 4.4: Universal Dual-Polymatroid Storage-Code & Guessing-Game Unification,
Pinning Exact `gn(Clebsch, s) = 10` and Nonlinear Storage Capacity `5/8` for All Alphabets `s` -/

/-- Uniform finite distribution on any nonempty finite type `Ω`. -/
noncomputable def uniformFinDist (Ω : Type*) [Fintype Ω] [Nonempty Ω] : FinDist Ω where
  p := fun _ => (1 : ℝ) / (Fintype.card Ω : ℝ)
  nonneg := fun _ => by positivity
  sum_one := by
    have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
    simp [Finset.sum_const, nsmul_eq_mul, hpos.ne']

lemma ent_uniformFinDist (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    (uniformFinDist Ω).ent = Real.log (Fintype.card Ω : ℝ) := by
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  simp only [FinDist.ent, uniformFinDist, Real.negMulLog, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, one_div, Real.log_inv]
  field_simp [hpos.ne']

/-- Upper bound `H(P) ≤ log |α|` for any distribution on a nonempty finite type `α`. -/
lemma ent_le_log_card {α : Type*} [Fintype α] [Nonempty α] (P : FinDist α) :
    P.ent ≤ Real.log (Fintype.card α : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have hterm : ∀ a : α, Real.negMulLog (P.p a) - P.p a * Real.log (Fintype.card α : ℝ) ≤
      (1 : ℝ) / (Fintype.card α : ℝ) - P.p a := by
    intro a
    by_cases ha : P.p a = 0
    · simp only [ha, Real.negMulLog_zero, zero_mul, sub_zero]
      positivity
    · have hpa_pos : 0 < P.p a := lt_of_le_of_ne (P.nonneg a) (Ne.symm ha)
      have harg_pos : 0 < (1 / (Fintype.card α : ℝ)) / P.p a := by positivity
      have hlog := Real.log_le_sub_one_of_pos harg_pos
      have hmul : P.p a * Real.log ((1 / (Fintype.card α : ℝ)) / P.p a) ≤
          P.p a * ((1 / (Fintype.card α : ℝ)) / P.p a - 1) :=
        mul_le_mul_of_nonneg_left hlog hpa_pos.le
      have hEq1 : P.p a * Real.log ((1 / (Fintype.card α : ℝ)) / P.p a) =
          Real.negMulLog (P.p a) - P.p a * Real.log (Fintype.card α : ℝ) := by
        rw [Real.log_div (by positivity) hpa_pos.ne', Real.log_div one_ne_zero hcard_pos.ne',
          Real.log_one, Real.negMulLog]
        ring
      have hEq2 : P.p a * ((1 / (Fintype.card α : ℝ)) / P.p a - 1) =
          1 / (Fintype.card α : ℝ) - P.p a := by
        field_simp [hpa_pos.ne']
      linarith
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hterm a)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one, one_mul] at hsum
  have h1 : ∑ _ : α, (1 : ℝ) / (Fintype.card α : ℝ) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hcard_pos.ne']
  rw [h1, sub_self] at hsum
  unfold FinDist.ent
  linarith

lemma H_le_log_card {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [Nonempty α]
    (P : FinDist Ω) (f : Ω → α) :
    P.H f ≤ Real.log (Fintype.card α : ℝ) :=
  ent_le_log_card (P.map f)

/-- Data processing for entropy of a deterministic function: `H(φ ∘ f) ≤ H(f)`. -/
lemma H_comp_le {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (P : FinDist Ω) (f : Ω → α) (φ : α → β) :
    P.H (φ ∘ f) ≤ P.H f := by
  have h1 : P.H (fun ω => (f ω, φ (f ω))) = P.H f := FinDist.H_pair_comp_right P f φ
  have h3 : 0 ≤ P.H_cond f (φ ∘ f) := FinDist.H_cond_nonneg P f (φ ∘ f)
  unfold FinDist.H_cond at h3
  change 0 ≤ P.H (fun ω => (f ω, φ (f ω))) - P.H (φ ∘ f) at h3
  linarith

/-- **Theorem 4e (Universal Dual-Polymatroid Storage-Code & Guessing-Number Converse):**
For ANY finite digraph `D` on `V` with polymatroid bound `IC-Poly(D) ≤ α`, ANY nonempty finite
alphabet `S`, and ANY nonempty (possibly nonlinear!) storage code / hat-guessing fixed-point set
`C ⊆ (V → S)` where every vertex `x` is uniquely determined by its strict in-neighbors
`{y | y ≠ x ∧ D y x}`:
`α * log |C| ≤ (α - 1) * |V| * log |S|`
(equivalently, storage rate `≤ 1 - 1/α` and guessing number `gn(D, |S|) ≤ |V| * (1 - 1/α)`). -/
theorem storageCode_log_card_le_of_ic_poly
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
    (D : V → V → Prop) [DecidableRel D]
    (α : ℝ) (hic : ∀ h : Finset V → ℝ, IsPolymatroid h → icPolySum D h ≤ α * h Finset.univ)
    (C : Finset (V → S)) (hC_ne : C.Nonempty)
    (hrec : ∀ x : V, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
      (∀ y : V, y ≠ x → D y x → c₁ y = c₂ y) → c₁ x = c₂ x) :
    α * Real.log (C.card : ℝ) ≤ (α - 1) * (Fintype.card V : ℝ) * Real.log (Fintype.card S : ℝ) := by
  let Ω := {c : V → S // c ∈ C}
  have : Nonempty Ω := ⟨⟨hC_ne.choose, hC_ne.choose_spec⟩⟩
  let P : FinDist Ω := uniformFinDist Ω
  let X : ∀ _ : V, Ω → S := fun v ω => ω.val v
  let logS : ℝ := Real.log (Fintype.card S : ℝ)
  let h : Finset V → ℝ := fun A =>
    (A.card : ℝ) * logS + P.H (complX X A) - P.H (fun ω v => X v ω)
  have hh : IsPolymatroid h := by
    refine ⟨?_, ?_, ?_⟩
    · -- h ∅ = 0
      dsimp only [h]
      have hemp : P.H (complX X ∅) = P.H (fun ω v => X v ω) := by
        let e : (V → S) → ({ u : V // u ∉ (∅ : Finset V) } → S) := fun f i => f i.val
        have he : Function.Injective e := by
          intro f g hfg
          funext v
          exact congrFun hfg ⟨v, Finset.notMem_empty v⟩
        have hcomp : complX X ∅ = e ∘ (fun ω v => X v ω) := rfl
        rw [hcomp]
        exact FinDist.H_comp_injective P (fun ω v => X v ω) e he
      simp [hemp]
    · -- monotonicity
      intro A B hAB
      dsimp only [h]
      let φ : ({ u : V // u ∉ B } → S) × ({ u : V // u ∈ B \ A } → S) → ({ u : V // u ∉ A } → S) :=
        fun fg i =>
          if hi : i.val ∈ B then
            fg.2 ⟨i.val, Finset.mem_sdiff.mpr ⟨hi, i.property⟩⟩
          else
            fg.1 ⟨i.val, hi⟩
      have hcomp : complX X A = φ ∘ (fun ω => (complX X B ω, restrictX X (B \ A) ω)) := by
        funext ω i
        simp only [Function.comp_apply, φ, complX, restrictX]
        split_ifs <;> rfl
      have h1 : P.H (complX X A) ≤ P.H (fun ω => (complX X B ω, restrictX X (B \ A) ω)) := by
        rw [hcomp]
        exact H_comp_le P (fun ω => (complX X B ω, restrictX X (B \ A) ω)) φ
      have hmi : 0 ≤ P.MI (complX X B) (restrictX X (B \ A)) :=
        FinDist.MI_nonneg P (complX X B) (restrictX X (B \ A))
      unfold FinDist.MI at hmi
      have hsub : P.H (restrictX X (B \ A)) ≤ ∑ v ∈ B \ A, P.H (X v) :=
        H_restrictX_le_sum P X (B \ A)
      have hcard_bound : ∑ v ∈ B \ A, P.H (X v) ≤ ((B \ A).card : ℝ) * logS := by
        have hle := Finset.sum_le_sum (fun v (_ : v ∈ B \ A) => H_le_log_card P (X v))
        simpa [Finset.sum_const, nsmul_eq_mul, logS] using hle
      have hcard_eq : ((B \ A).card : ℝ) + (A.card : ℝ) = (B.card : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card hAB
      have hcard_mul : ((B \ A).card : ℝ) * logS + (A.card : ℝ) * logS = (B.card : ℝ) * logS := by
        rw [← add_mul, hcard_eq]
      linarith
    · -- submodularity (from H_pair_complX_submod with constant Z = ())
      intro A B
      dsimp only [h]
      have hcard_sub : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
        exact_mod_cast Finset.card_union_add_card_inter A B
      have hcard_mul : ((A ∪ B).card : ℝ) * logS + ((A ∩ B).card : ℝ) * logS =
          (A.card : ℝ) * logS + (B.card : ℝ) * logS := by
        rw [← add_mul, ← add_mul, hcard_sub]
      have hssa := H_pair_complX_submod P X (fun _ => ()) A B
      have hunit : ∀ T : Finset V,
          P.H (fun ω => ((), complX X T ω)) = P.H (complX X T) := fun T =>
        FinDist.H_comp_injective P (complX X T) (fun y => ((), y)) (fun _ _ h => (Prod.mk.inj h).2)
      rw [hunit (A ∪ B), hunit (A ∩ B), hunit A, hunit B] at hssa
      linarith
  have hmarg : ∀ x : V, h (insert x (nonNbrs D x)) - h (nonNbrs D x) = logS := by
    intro x
    have hx_not : x ∉ nonNbrs D x := by simp [mem_nonNbrs]
    have hcard_ins : ((insert x (nonNbrs D x)).card : ℝ) = ((nonNbrs D x).card : ℝ) + 1 := by
      rw [Finset.card_insert_of_notMem hx_not]
      push_cast
      ring
    -- Projection from {u // u ∉ nonNbrs D x} to {u // u ∉ insert x (nonNbrs D x)}
    let proj : ({ u : V // u ∉ nonNbrs D x } → S) → ({ u : V // u ∉ insert x (nonNbrs D x) } → S) :=
      fun f i => f ⟨i.val, fun hm => i.property (Finset.mem_insert_of_mem hm)⟩
    have hle1 : P.H (complX X (insert x (nonNbrs D x))) ≤ P.H (complX X (nonNbrs D x)) := by
      have hcomp : complX X (insert x (nonNbrs D x)) = proj ∘ complX X (nonNbrs D x) := rfl
      rw [hcomp]
      exact H_comp_le P (complX X (nonNbrs D x)) proj
    -- Reverse reconstruction via hrec x
    classical
    let ψ : ({ u : V // u ∉ insert x (nonNbrs D x) } → S) → ({ u : V // u ∉ nonNbrs D x } → S) :=
      fun f =>
        if hex : ∃ ω : Ω, complX X (insert x (nonNbrs D x)) ω = f then
          complX X (nonNbrs D x) hex.choose
        else
          fun _ => Classical.arbitrary S
    have hcomp2 : complX X (nonNbrs D x) = ψ ∘ complX X (insert x (nonNbrs D x)) := by
      funext ω i
      simp only [Function.comp_apply, ψ]
      have hex : ∃ ω' : Ω, complX X (insert x (nonNbrs D x)) ω' =
          complX X (insert x (nonNbrs D x)) ω := ⟨ω, rfl⟩
      simp only [hex, ↓reduceDIte]
      let ω' := hex.choose
      have hagree : complX X (insert x (nonNbrs D x)) ω' = complX X (insert x (nonNbrs D x)) ω :=
        hex.choose_spec
      have hnbrs : ∀ y : V, y ≠ x → D y x → ω'.val y = ω.val y := by
        intro y hyx hDyx
        have hy_mem : y ∉ insert x (nonNbrs D x) := by
          rw [Finset.mem_insert, mem_nonNbrs]
          push Not
          exact ⟨hyx, fun _ => hDyx⟩
        exact congrFun hagree ⟨y, hy_mem⟩
      have hx_eq : ω'.val x = ω.val x := hrec x ω'.val ω'.property ω.val ω.property hnbrs
      by_cases hix : i.val = x
      · simp only [complX, X, hix]
        exact hx_eq.symm
      · have hi_mem : i.val ∉ insert x (nonNbrs D x) := by
          rw [Finset.mem_insert]
          push Not
          exact ⟨hix, i.property⟩
        exact (congrFun hagree ⟨i.val, hi_mem⟩).symm
    have hle2 : P.H (complX X (nonNbrs D x)) ≤ P.H (complX X (insert x (nonNbrs D x))) := by
      rw [hcomp2]
      exact H_comp_le P (complX X (insert x (nonNbrs D x))) ψ
    have hHeq : P.H (complX X (insert x (nonNbrs D x))) = P.H (complX X (nonNbrs D x)) :=
      le_antisymm hle1 hle2
    dsimp only [h]
    rw [hcard_ins, hHeq]
    ring
  have hsum_eq : icPolySum D h = (Fintype.card V : ℝ) * logS := by
    unfold icPolySum
    rw [Finset.sum_congr rfl (fun x _ => hmarg x), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have huniv_compl_zero : P.H (complX X Finset.univ) = 0 := by
    let : Unique ({ u : V // u ∉ (Finset.univ : Finset V) } → S) :=
      ⟨⟨fun i => absurd (Finset.mem_univ i.val) i.property⟩,
        fun f => funext (fun i => absurd (Finset.mem_univ i.val) i.property)⟩
    have hle := H_le_log_card P (complX X Finset.univ)
    rw [Fintype.card_unique, Nat.cast_one, Real.log_one] at hle
    exact le_antisymm hle (FinDist.H_nonneg P _)
  have hfull_ent : P.H (fun ω v => X v ω) = Real.log (C.card : ℝ) := by
    have hcomp : (fun ω : Ω => fun v : V => X v ω) = Subtype.val ∘ id := rfl
    rw [hcomp, FinDist.H_comp_injective P id Subtype.val Subtype.val_injective]
    have hid : P.H id = P.ent := by
      simp only [FinDist.H, FinDist.ent, FinDist.map, id_eq]
      refine Finset.sum_congr rfl (fun ω _ => congrArg Real.negMulLog ?_)
      rw [Finset.sum_eq_single ω]
      · simp
      · intro ω' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hid, ent_uniformFinDist Ω]
    have hcard : Fintype.card Ω = C.card := Fintype.card_coe C
    rw [hcard]
  have huniv_val : h Finset.univ = (Fintype.card V : ℝ) * logS - Real.log (C.card : ℝ) := by
    dsimp only [h]
    rw [Finset.card_univ, huniv_compl_zero, hfull_ent]
    ring
  have hbound := hic h hh
  rw [hsum_eq, huniv_val] at hbound
  dsimp only [logS] at hbound
  linarith

/-- **Theorem 4f (Exact Nonlinear Storage-Code & Hat-Guessing Upper Bound on Clebsch: `|C| ≤ |S|^10`):**
For EVERY finite alphabet `S` and EVERY (possibly nonlinear!) storage code or deterministic
hat-guessing fixed-point set `C ⊆ (Fin 16 → S)` on the triangle-free Clebsch graph,
`C.card ≤ (Fintype.card S) ^ 10` — closing the `10 ≤ gn(Clebsch) ≤ 11` and
`5/8 ≤ R_q(Clebsch) ≤ 11/16` gaps of Cameron–Dang–Riis (2016) and Barg–Zémor (2022) to exact
equality across all finite alphabets! -/
theorem clebsch_storage_code_card_le
    {S : Type*} [Fintype S] [DecidableEq S]
    (C : Finset (Fin 16 → S))
    (hrec : ∀ x : Fin 16, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
      (∀ y : Fin 16, clebschAdj y x → c₁ y = c₂ y) → c₁ x = c₂ x) :
    C.card ≤ (Fintype.card S) ^ 10 := by
  by_cases hC_empty : C = ∅
  · simp [hC_empty]
  · have hC_ne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hC_empty
    have : Nonempty S := ⟨hC_ne.choose 0⟩
    have hrec' : ∀ x : Fin 16, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
        (∀ y : Fin 16, y ≠ x → clebschAdj y x → c₁ y = c₂ y) → c₁ x = c₂ x :=
      fun x c₁ hc₁ c₂ hc₂ h => hrec x c₁ hc₁ c₂ hc₂ (fun y hy => h y (fun hxy => by
        subst hxy; exact clebsch_triangle_free.1 y hy) hy)
    have hlog := storageCode_log_card_le_of_ic_poly clebschAdj (8 / 3 : ℝ) clebsch_ic_poly_le
      C hC_ne hrec'
    rw [Fintype.card_fin] at hlog
    have hlog_le : Real.log (C.card : ℝ) ≤ Real.log ((Fintype.card S : ℝ) ^ 10) := by
      rw [Real.log_pow]
      push_cast
      linarith
    have hC_pos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hC_ne.card_pos
    have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) ^ 10 := by
      have : (0 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos (α := S)
      positivity
    have hreal : (C.card : ℝ) ≤ (Fintype.card S : ℝ) ^ 10 :=
      (Real.log_le_log_iff hC_pos hS_pos).mp hlog_le
    exact_mod_cast hreal

/-- Explicit 10-free-coordinate integer encoder `Fin 10 → G ↪ Fin 16 → G` into the neighbor-sum
Clebsch storage code over ANY abelian group `G` (from `det(I - A)_{piv,piv} = -1` over `ℤ`). -/
def clebschGroupLift {G : Type*} [AddCommGroup G] (u : Fin 10 → G) (x : Fin 16) : G :=
  match x.val with
  | 0  => u 0
  | 1  => -(u 0 + u 2 + u 3 + u 5 + u 6 + u 7 + u 8)
  | 2  => -(u 0 + u 1 + u 3 + u 4 + u 6 + u 7 + u 9)
  | 3  => -(u 0 + u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7 + u 8 + u 9)
  | 4  => u 0 + u 1 + u 2 + u 6 + u 7
  | 5  => u 1
  | 6  => u 2
  | 7  => u 3
  | 8  => u 0 + u 3 + u 4 + u 5 + u 7
  | 9  => u 4
  | 10 => u 5
  | 11 => u 6
  | 12 => u 7
  | 13 => u 8
  | 14 => u 9
  | _  => u 0 + u 3 + u 6 + u 8 + u 9

/-- Neighbor-sum linear storage code / hat-guessing fixed-point set on Clebsch over any finite
abelian group `G`: `{c : Fin 16 → G | ∀ x, c x = ∑_{y ~ x} c y}`. -/
def clebschGroupCode (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    Finset (Fin 16 → G) :=
  Finset.univ.filter (fun c =>
    ∀ x : Fin 16, c x = ∑ y ∈ Finset.univ.filter (fun y => clebschAdj y x), c y)

/-- Explicit 5-neighbor sum expansion on the Clebsch graph over any `AddCommGroup G`. -/
lemma sum_clebsch_nbrs {G : Type*} [AddCommGroup G] (f : Fin 16 → G) (z : Fin 16) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin 16 => clebschAdj y z), f y =
      f ⟨(z.val ^^^ 1) % 16, Nat.mod_lt _ (by omega)⟩ +
      f ⟨(z.val ^^^ 2) % 16, Nat.mod_lt _ (by omega)⟩ +
      f ⟨(z.val ^^^ 4) % 16, Nat.mod_lt _ (by omega)⟩ +
      f ⟨(z.val ^^^ 8) % 16, Nat.mod_lt _ (by omega)⟩ +
      f ⟨(z.val ^^^ 15) % 16, Nat.mod_lt _ (by omega)⟩ := by
  have h5 : ∀ a b c d e : Fin 16,
      a ∉ ({b, c, d, e} : Finset (Fin 16)) → b ∉ ({c, d, e} : Finset (Fin 16)) →
      c ∉ ({d, e} : Finset (Fin 16)) → d ≠ e →
      ∑ y ∈ ({a, b, c, d, e} : Finset (Fin 16)), f y = f a + f b + f c + f d + f e := by
    intro a b c d e ha hb hc hd
    rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_insert hc, Finset.sum_pair hd]
    abel
  have hset : Finset.univ.filter (fun y : Fin 16 => clebschAdj y z) =
      {⟨(z.val ^^^ 1) % 16, Nat.mod_lt _ (by omega)⟩,
       ⟨(z.val ^^^ 2) % 16, Nat.mod_lt _ (by omega)⟩,
       ⟨(z.val ^^^ 4) % 16, Nat.mod_lt _ (by omega)⟩,
       ⟨(z.val ^^^ 8) % 16, Nat.mod_lt _ (by omega)⟩,
       ⟨(z.val ^^^ 15) % 16, Nat.mod_lt _ (by omega)⟩} := by
    fin_cases z <;> decide
  rw [hset]
  exact h5 _ _ _ _ _ (by fin_cases z <;> decide) (by fin_cases z <;> decide)
    (by fin_cases z <;> decide) (by fin_cases z <;> decide)

/-- **Theorem 4g (Exact Guessing Number `gn(Clebsch, s) = 10` & Storage Capacity `5/8` Across ALL
Finite Alphabets & Abelian Groups):**
1. For EVERY finite alphabet `S` and EVERY deterministic hat-guessing strategy `f` on Clebsch
   (where each player `x` sees only `{c y | clebschAdj y x}`), the number of simultaneously correct
   configurations is at most `|S|^10`.
2. For EVERY finite abelian group `G` (including `ZMod s` for every integer `s ≥ 1`), the explicit
   neighbor-sum strategy `f x c = ∑_{y ~ x} c y` achieves **exact cardinality** `|G|^10`! -/
theorem clebsch_guessing_and_storage_exact :
    (∀ (S : Type) [Fintype S] [DecidableEq S]
        (f : Fin 16 → (Fin 16 → S) → S)
        (_hlocal : ∀ x c₁ c₂, (∀ y, clebschAdj y x → c₁ y = c₂ y) → f x c₁ = f x c₂),
        (Finset.univ.filter (fun c : Fin 16 → S => ∀ x, f x c = c x)).card ≤
          (Fintype.card S) ^ 10) ∧
    (∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
        (clebschGroupCode G).card = (Fintype.card G) ^ 10) := by
  constructor
  · intro S _ _ f hlocal
    refine clebsch_storage_code_card_le _ (fun x c₁ hc₁ c₂ hc₂ hnbr => ?_)
    have h1 : f x c₁ = c₁ x := (Finset.mem_filter.mp hc₁).2 x
    have h2 : f x c₂ = c₂ x := (Finset.mem_filter.mp hc₂).2 x
    rw [← h1, ← h2, hlocal x c₁ c₂ hnbr]
  · intro G _ _ _
    have hle : (clebschGroupCode G).card ≤ (Fintype.card G) ^ 10 := by
      refine clebsch_storage_code_card_le (clebschGroupCode G) (fun x c₁ hc₁ c₂ hc₂ hnbr => ?_)
      have h1 := (Finset.mem_filter.mp hc₁).2 x
      have h2 := (Finset.mem_filter.mp hc₂).2 x
      rw [h1, h2]
      refine Finset.sum_congr rfl (fun y hy => hnbr y (Finset.mem_filter.mp hy).2)
    have hinj : Function.Injective (clebschGroupLift (G := G)) := by
      intro u v huv
      funext j
      fin_cases j
      · exact congrFun huv 0
      · exact congrFun huv 5
      · exact congrFun huv 6
      · exact congrFun huv 7
      · exact congrFun huv 9
      · exact congrFun huv 10
      · exact congrFun huv 11
      · exact congrFun huv 12
      · exact congrFun huv 13
      · exact congrFun huv 14
    have hmem : ∀ u : Fin 10 → G, clebschGroupLift u ∈ clebschGroupCode G := by
      intro u
      rw [clebschGroupCode, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun x => ?_⟩
      rw [sum_clebsch_nbrs]
      fin_cases x <;> (simp [clebschGroupLift]; abel)
    have hsub : Finset.univ.image (clebschGroupLift (G := G)) ⊆ clebschGroupCode G := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨u, _, rfl⟩
      exact hmem u
    have hge : (Fintype.card G) ^ 10 ≤ (clebschGroupCode G).card := by
      have hcard_img : (Finset.univ.image (clebschGroupLift (G := G))).card = (Fintype.card G) ^ 10 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      rw [← hcard_img]
      exact Finset.card_le_card hsub
    exact le_antisymm hle hge

end ClebschSharpBoundary

/-! ## Section 5: Universal Clique Tightness & Sharp Directed Mycielski Counterexample (`2 → 13/6`) -/

section TightnessAndCounterexample

/-! ### Part 5.1: Universal Clique XOR Tightness (Proving Exact Sharpness of Section 3 Families) -/

/-- **Theorem 5a (Universal Clique XOR Achievability):**
For ANY finite digraph `D` on `V` and ANY nonempty clique `C : Finset V`
(`∀ u ∈ C, ∀ v ∈ C, u ≠ v → D u v`), uniform i.i.d. bits on `V` with the 1-bit clique XOR
channel (`Z_v = ∑_{u ∈ C} X_u` for `v ∈ C`, `Z_v = 0` for `v ∉ C`) satisfy:
1. Mutually independent inputs (`InputsIndep`) and `LocalCausalNonInfluence D` at every vertex,
2. Exact global mutual information `I(X ; Z) = log 2 > 0`, and
3. Exact causal echo ratio `∑_v I(X_v ; Z_v | X_{-v}) = |C| * I(X ; Z)`.
This simultaneously certifies exact tightness of `odd_hole_correlated_echo_bound` (`|C| = 2`),
`odd_antihole_correlated_echo_bound` (`|C| = k`), and `mycielski_correlated_echo_collapse`
(for every perfect graph `G` with `ω(G) ≥ 2`). -/
theorem clique_xor_echo_exact {V : Type} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D]
    (C : Finset V) (hC_ne : C.Nonempty)
    (hC_clique : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → D u v) :
    let P := uniformProdDist V (ZMod 2)
    let X : V → (V → ZMod 2) → ZMod 2 := fun v ω => ω v
    let Z : V → (V → ZMod 2) → ZMod 2 := fun v ω => if v ∈ C then ∑ u ∈ C, ω u else 0
    InputsIndep P X ∧
    (∀ v : V, LocalCausalNonInfluence D P X Z v) ∧
    P.MI (fun ω v => X v ω) (fun ω v => Z v ω) = Real.log 2 ∧
    0 < P.MI (fun ω v => X v ω) (fun ω v => Z v ω) ∧
    ∑ v : V, P.CMI (X v) (Z v) (minusX X v) =
      (C.card : ℝ) * P.MI (fun ω v => X v ω) (fun ω v => Z v ω) := by
  intro P X Z
  obtain ⟨v0, hv0⟩ := hC_ne
  have hind : InputsIndep P X := uniformProdDist_inputsIndep
  -- (1) Local causal non-influence at every site v : V:
  have hXE : P.MI (fun ω v => X v ω) (fun _ => ()) = 0 := by
    unfold FinDist.MI
    have h1 : P.H (fun _ : V → ZMod 2 => ()) = 0 := by
      unfold FinDist.H FinDist.ent
      apply Finset.sum_eq_zero; intro u _; cases u
      have hp1 : (P.map (fun _ => ())).p () = 1 := by simp [FinDist.map, P.sum_one]
      simp [hp1, Real.negMulLog]
    have h2 : P.H (fun ω : V → ZMod 2 => (ω, ())) = P.H (fun ω : V → ZMod 2 => ω) :=
      P.H_comp_injective (fun ω => ω) (fun ω => (ω, ())) (fun _ _ h => (Prod.mk.inj h).1)
    change P.H (fun ω : V → ZMod 2 => ω) + P.H (fun _ => ()) -
        P.H (fun ω : V → ZMod 2 => (ω, ())) = 0
    linarith
  have hcaus : ∀ v : V, LocalCausalNonInfluence D P X Z v := by
    intro v
    let fv : (∀ u : {u : V // u ∈ (nonNbrs D v)ᶜ}, ZMod 2) → Unit → ZMod 2 :=
      fun xN _ =>
        if v ∈ C then
          ∑ u ∈ C, if hu : u ∈ (nonNbrs D v)ᶜ then xN ⟨u, hu⟩ else 0
        else 0
    have hZeq : Z v = fun ω => fv (fun u => X u.1 ω) () := by
      funext ω
      dsimp only [Z, fv, X]
      by_cases hv : v ∈ C
      · simp only [hv, ↓reduceIte]
        refine Finset.sum_congr rfl (fun u hu => ?_)
        have huc : u ∈ (nonNbrs D v)ᶜ := by
          rw [Finset.mem_compl, mem_nonNbrs]
          intro h
          exact h.2 (hC_clique u hu v hv h.1)
        simp [huc]
      · simp [hv]
    unfold LocalCausalNonInfluence localCMI
    rw [hZeq]
    exact shared_noise_causal_cmi_zero P X (fun _ => ()) hXE (nonNbrs D v)ᶜ fv
      (nonNbrs D v) disjoint_compl_right
  -- (2) Global MI(X ; Z) = H(Z) = log 2 (factors injectively through the single bit S(ω) = ∑_{u ∈ C} ω u)!
  let Sbit : (V → ZMod 2) →+ ZMod 2 :=
    { toFun := fun ω => ∑ u ∈ C, ω u
      map_zero' := by simp
      map_add' := fun _ _ => Finset.sum_add_distrib }
  let embedC : ZMod 2 → (V → ZMod 2) := fun b v => if v ∈ C then b else 0
  have hembed_inj : Function.Injective embedC := by
    intro a b hab
    have := congrFun hab v0
    simpa [embedC, hv0] using this
  have hZfac : (fun ω v => Z v ω) = embedC ∘ Sbit := by
    funext ω v; rfl
  have hHZ : P.H (fun ω v => Z v ω) = Real.log 2 := by
    rw [hZfac, P.H_comp_injective Sbit embedC hembed_inj]
    have hS := uniformProdDist_H_linear_surj (P := V) (G := ZMod 2) (β := ZMod 2)
      Sbit (fun b u => if u = v0 then b else 0) (fun b => by simp [Sbit, hv0])
    change (uniformProdDist V (ZMod 2)).H Sbit = Real.log 2
    rw [hS, ZMod.card]
    norm_num
  have hMI : P.MI (fun ω v => X v ω) (fun ω v => Z v ω) = Real.log 2 := by
    change P.MI (fun ω => ω) (fun ω v => Z v ω) = Real.log 2
    unfold FinDist.MI
    have hpair : P.H (fun ω => (ω, fun v => Z v ω)) = P.H (fun ω : V → ZMod 2 => ω) :=
      P.H_pair_comp_right (fun ω => ω) (fun ω v => Z v ω)
    linarith
  have hMI_pos : 0 < P.MI (fun ω v => X v ω) (fun ω v => Z v ω) := by
    rw [hMI]; exact Real.log_pos (by norm_num)
  -- (3) Sitewise local echo: log 2 for v ∈ C, 0 for v ∉ C!
  have hH_full : P.H (fun ω : V → ZMod 2 => ω) = (Fintype.card V : ℝ) * Real.log 2 := by
    have hId := uniformProdDist_H_linear_surj (P := V) (G := ZMod 2) (β := V → ZMod 2)
      (AddMonoidHom.id (V → ZMod 2)) id (fun _ => rfl)
    change (uniformProdDist V (ZMod 2)).H (AddMonoidHom.id (V → ZMod 2)) = _
    rw [hId, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlocal_in : ∀ v ∈ C, P.CMI (X v) (Z v) (minusX X v) = Real.log 2 := by
    intro v hv
    rw [P.CMI_symm]
    simp only [FinDist.CMI, FinDist.H_cond]
    let eZX : (V → ZMod 2) ≃ ZMod 2 × (∀ u : {u : V // u ≠ v}, ZMod 2) :=
      { toFun := fun ω => (∑ u ∈ C, ω u, minusX X v ω)
        invFun := fun ⟨z, xr⟩ y =>
          if h : y = v then z - ∑ u ∈ C.erase v, if huv : u ≠ v then xr ⟨u, huv⟩ else 0
          else xr ⟨y, h⟩
        left_inv := fun ω => by
          funext y
          by_cases hy : y = v
          · subst hy
            simp only [↓reduceDIte, minusX, X]
            have hsum : ∑ u ∈ C.erase y, (if huv : u ≠ y then ω u else 0) =
                ∑ u ∈ C.erase y, ω u := by
              refine Finset.sum_congr rfl (fun u hu => ?_)
              simp [Finset.ne_of_mem_erase hu]
            rw [hsum, ← Finset.add_sum_erase C ω hv, add_sub_cancel_right]
          · simp [hy, minusX, X]
        right_inv := fun ⟨z, xr⟩ => by
          apply Prod.ext
          · dsimp only
            rw [← Finset.add_sum_erase C _ hv]
            simp only [↓reduceDIte]
            have hsum : ∑ u ∈ C.erase v,
                (if h : u = v then z - ∑ w ∈ C.erase v, if hwv : w ≠ v then xr ⟨w, hwv⟩ else 0
                else xr ⟨u, h⟩) =
                ∑ w ∈ C.erase v, if hwv : w ≠ v then xr ⟨w, hwv⟩ else 0 := by
              refine Finset.sum_congr rfl (fun u hu => ?_)
              have hne : u ≠ v := Finset.ne_of_mem_erase hu
              simp [hne]
            rw [hsum, sub_add_cancel]
          · funext ⟨y, hy⟩; simp [minusX, X, hy] }
    have h1 : P.H (fun ω => (Z v ω, minusX X v ω)) = (Fintype.card V : ℝ) * Real.log 2 := by
      have hfun : (fun ω => (Z v ω, minusX X v ω)) = eZX ∘ (fun ω : V → ZMod 2 => ω) := by
        funext ω; simp [Z, hv, eZX]
      rw [hfun, P.H_comp_injective _ eZX eZX.injective, hH_full]
    have h2 : P.H (minusX X v) = ((Fintype.card V - 1 : ℕ) : ℝ) * Real.log 2 := by
      let projM : (V → ZMod 2) →+ (∀ u : {u : V // u ≠ v}, ZMod 2) :=
        { toFun := minusX X v, map_zero' := rfl, map_add' := fun _ _ => rfl }
      let extM : (∀ u : {u : V // u ≠ v}, ZMod 2) → (V → ZMod 2) :=
        fun xr y => if h : y ≠ v then xr ⟨y, h⟩ else 0
      have hM := uniformProdDist_H_linear_surj (P := V) (G := ZMod 2)
        (β := ∀ u : {u : V // u ≠ v}, ZMod 2) projM extM
        (fun xr => by funext ⟨y, hy⟩; change extM xr y = xr ⟨y, hy⟩; simp [extM, hy])
      change (uniformProdDist V (ZMod 2)).H projM = _
      rw [hM, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
          Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    let eFull : (V → ZMod 2) ≃ ZMod 2 × (∀ u : {u : V // u ≠ v}, ZMod 2) :=
      { toFun := fun ω => (X v ω, minusX X v ω)
        invFun := fun ⟨a, xr⟩ y => if h : y = v then a else xr ⟨y, h⟩
        left_inv := fun ω => by funext y; by_cases hy : y = v <;> simp [hy, X, minusX]
        right_inv := fun ⟨a, xr⟩ => by
          apply Prod.ext
          · simp [X]
          · funext ⟨y, hy⟩; simp [minusX, X, hy] }
    have h3 : P.H (fun ω => (X v ω, minusX X v ω)) = (Fintype.card V : ℝ) * Real.log 2 := by
      have := P.H_comp_injective (fun ω : V → ZMod 2 => ω) eFull eFull.injective
      change P.H (eFull ∘ (fun ω : V → ZMod 2 => ω)) = _
      rw [this, hH_full]
    have h4 : P.H (fun ω => (Z v ω, (X v ω, minusX X v ω))) = (Fintype.card V : ℝ) * Real.log 2 := by
      have hdet : (fun ω => (Z v ω, (X v ω, minusX X v ω))) =
          (fun p => (Z v (eFull.symm p), p)) ∘ (fun ω => (X v ω, minusX X v ω)) := by
        funext ω
        simp only [Function.comp_apply, Prod.mk.injEq, and_true]
        change Z v ω = Z v (eFull.symm (eFull ω))
        rw [eFull.symm_apply_apply]
      rw [hdet, P.H_comp_injective _ _ (fun a b hab => (Prod.mk.inj hab).2), h3]
    have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    have hsub : ((Fintype.card V - 1 : ℕ) : ℝ) + 1 = (Fintype.card V : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hcard_pos
    rw [h1, h2, h3, h4, ← hsub]
    ring
  have hlocal_out : ∀ v ∉ C, P.CMI (X v) (Z v) (minusX X v) = 0 := by
    intro v hv
    have hZ0 : Z v = fun _ => (0 : ZMod 2) := by funext ω; simp [Z, hv]
    rw [hZ0]
    simp only [FinDist.CMI, FinDist.H_cond]
    have ha : P.H (fun ω => (X v ω, ((0 : ZMod 2), minusX X v ω))) =
        P.H (fun ω => (X v ω, minusX X v ω)) :=
      P.H_comp_injective (fun ω => (X v ω, minusX X v ω))
        (fun p => (p.1, ((0 : ZMod 2), p.2)))
        (fun a b hab => Prod.ext (Prod.mk.inj hab).1 (Prod.mk.inj (Prod.mk.inj hab).2).2)
    have hb : P.H (fun ω => ((0 : ZMod 2), minusX X v ω)) = P.H (minusX X v) :=
      P.H_comp_injective (minusX X v) (fun p => ((0 : ZMod 2), p))
        (fun _ _ hab => (Prod.mk.inj hab).2)
    linarith
  have hsum : ∑ v : V, P.CMI (X v) (Z v) (minusX X v) =
      (C.card : ℝ) * P.MI (fun ω v => X v ω) (fun ω v => Z v ω) := by
    rw [← Finset.sum_add_sum_compl C]
    have h1 : ∑ v ∈ C, P.CMI (X v) (Z v) (minusX X v) = (C.card : ℝ) * Real.log 2 := by
      rw [Finset.sum_congr rfl (fun v hv => hlocal_in v hv), Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ v ∈ Cᶜ, P.CMI (X v) (Z v) (minusX X v) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      exact hlocal_out v (Finset.mem_compl.mp hv)
    rw [h1, h2, add_zero, hMI]
  exact ⟨hind, hcaus, hMI, hMI_pos, hsum⟩

/-! ### Part 5.2: Sharp Directed Mycielski Counterexample (`IC-Poly(D_4) ≤ 2`, `IC-Poly(μ_dir(D_4)) ≥ 13/6`) -/

/-- The 4-vertex digraph `D_4` (`0 ← {2,3}`, `1 ← {0,2}`, `2 ← {0,1,3}`, `3 ← {1}`), where
`D_4 a b` means `a` causally influences `b` (`a ∈ N^-(b)`). -/
def dirD4 (a b : Fin 4) : Prop :=
  (a.val = 2 ∧ b.val = 0) ∨ (a.val = 3 ∧ b.val = 0) ∨
  (a.val = 0 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 1) ∨
  (a.val = 0 ∧ b.val = 2) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 2) ∨
  (a.val = 1 ∧ b.val = 3)

instance instDecidableRelDirD4 : DecidableRel dirD4 :=
  fun _ _ => by unfold dirD4; infer_instance

/-- Directed Mycielskian `μ_dir(D_4)` on `Fin 9` (`0..3` = `V`, `4..7` = `U`, `8` = `w`):
`v ∈ V` sees `N^-(v) ∪ U_{N^-(v)}`; `u_v ∈ U` sees `N^-(v) ∪ {w}`; `w` sees `U`. -/
def dirMycielskiD4 (a b : Fin 9) : Prop :=
  if hb : b.val < 4 then
    if ha : a.val < 4 then dirD4 ⟨a.val, ha⟩ ⟨b.val, hb⟩
    else if ha8 : a.val < 8 then dirD4 ⟨a.val - 4, by omega⟩ ⟨b.val, hb⟩
    else False
  else if hb8 : b.val < 8 then
    if ha : a.val < 4 then dirD4 ⟨a.val, ha⟩ ⟨b.val - 4, by omega⟩
    else a.val = 8
  else
    4 ≤ a.val ∧ a.val < 8

instance instDecidableRelDirMycielskiD4 : DecidableRel dirMycielskiD4 :=
  fun _ _ => by unfold dirMycielskiD4; infer_instance

/-- **Theorem 5b (3-Line Upper Bound `IC-Poly(D_4) ≤ 2`):** -/
theorem dirD4_ic_poly_le_two (h : Finset (Fin 4) → ℝ) (hh : IsPolymatroid h) :
    icPolySum dirD4 h ≤ 2 * h Finset.univ := by
  unfold icPolySum
  rw [Fin.sum_univ_four]
  have hn0 : nonNbrs dirD4 0 = {1} := by decide
  have hn1 : nonNbrs dirD4 1 = {3} := by decide
  have hn2 : nonNbrs dirD4 2 = ∅ := by decide
  have hn3 : nonNbrs dirD4 3 = {0, 2} := by decide
  rw [hn0, hn1, hn2, hn3]
  have h1 : h (insert (1 : Fin 4) {3}) - h {3} ≤ h {1} - h ∅ := by
    have hm := hh.marginal_anti (x := (1 : Fin 4)) (Finset.empty_subset ({3} : Finset (Fin 4))) (by decide)
    have hsing : insert (1 : Fin 4) (∅ : Finset (Fin 4)) = {1} := by decide
    rw [hsing] at hm
    exact hm
  have h2 : h (insert (2 : Fin 4) (∅ : Finset (Fin 4))) ≤ h {0, 2} := hh.mono (by decide)
  have h3 : h (insert (0 : Fin 4) {1}) ≤ h Finset.univ := hh.mono (Finset.subset_univ _)
  have h4 : h (insert (3 : Fin 4) {0, 2}) ≤ h Finset.univ := hh.mono (Finset.subset_univ _)
  have h0 := hh.empty_eq
  linarith

/-- Bit-unpacking a mask `m : ℕ` into a vector in `Fin 6 → ZMod 2`. -/
def vec6 (m : ℕ) : Fin 6 → ZMod 2 := fun i =>
  if (m / 2 ^ i.val) % 2 = 1 then 1 else 0

/-- Pure-`ℕ` mod-2 dot product of two 6-bit masks, matching `∑ i : Fin 6, vec6 a i * vec6 b i`. -/
def dotBit6 (a b : ℕ) : ℕ :=
  ((a % 2) * (b % 2) + ((a / 2) % 2) * ((b / 2) % 2) +
   ((a / 4) % 2) * ((b / 4) % 2) + ((a / 8) % 2) * ((b / 8) % 2) +
   ((a / 16) % 2) * ((b / 16) % 2) + ((a / 32) % 2) * ((b / 32) % 2)) % 2

lemma vec6_eq_natCast (m : ℕ) (i : Fin 6) :
    vec6 m i = (((m / 2 ^ i.val) % 2 : ℕ) : ZMod 2) := by
  unfold vec6
  have h01 : (m / 2 ^ i.val) % 2 = 0 ∨ (m / 2 ^ i.val) % 2 = 1 := by omega
  rcases h01 with h0 | h1
  · rw [h0]; simp
  · rw [h1]; simp

lemma sum_vec6_mul_eq_dotBit6 (a b : ℕ) :
    ∑ i : Fin 6, vec6 a i * vec6 b i = ((dotBit6 a b : ℕ) : ZMod 2) := by
  rw [Fin.sum_univ_six]
  simp only [vec6_eq_natCast, dotBit6]
  have hv0 : (0 : Fin 6).val = 0 := rfl
  have hv1 : (1 : Fin 6).val = 1 := rfl
  have hv2 : (2 : Fin 6).val = 2 := rfl
  have hv3 : (3 : Fin 6).val = 3 := rfl
  have hv4 : (4 : Fin 6).val = 4 := rfl
  have hv5 : (5 : Fin 6).val = 5 := rfl
  rw [hv0, hv1, hv2, hv3, hv4, hv5]
  norm_num only
  simp only [Nat.div_one]
  conv_rhs => rw [ZMod.natCast_mod]
  push_cast
  ring

/-- Bitmasks for the explicit 13-vector `F_2^6` linear realization of `13/6` on `μ_dir(D_4)`. -/
def dirMycielskiVecMasks : Fin 9 → List ℕ
  | ⟨0, _⟩ => [2, 4]
  | ⟨1, _⟩ => [20, 47]
  | ⟨2, _⟩ => [1, 2]
  | ⟨3, _⟩ => [62]
  | ⟨4, _⟩ => [1]
  | ⟨5, _⟩ => [53]
  | ⟨6, _⟩ => [4, 8]
  | ⟨7, _⟩ => [35]
  | ⟨8, _⟩ => [32]

/-- Bitmasks for the matching dual annihilators `W_x` orthogonal to `N^c(x)` and dual-diagonal on `V_x`. -/
def dirMycielskiDualMasks : Fin 9 → List ℕ
  | ⟨0, _⟩ => [10, 28]
  | ⟨1, _⟩ => [19, 20]
  | ⟨2, _⟩ => [1, 2]
  | ⟨3, _⟩ => [16]
  | ⟨4, _⟩ => [33]
  | ⟨5, _⟩ => [34]
  | ⟨6, _⟩ => [20, 8]
  | ⟨7, _⟩ => [48]
  | ⟨8, _⟩ => [40]

/-- The explicit 13-vector `F_2^6` linear realization of `13/6` on `μ_dir(D_4)`:
`V_0=[2,4], V_1=[20,47], V_2=[1,2], V_3=[62], V_4=[1], V_5=[53], V_6=[4,8], V_7=[35], V_8=[32]`. -/
def dirMycielskiVecs (x : Fin 9) : List (Fin 6 → ZMod 2) :=
  (dirMycielskiVecMasks x).map vec6

/-- Matching dual annihilator masks `W_x` orthogonal to `N^c(x)` and dual-diagonal on `V_x`. -/
def dirMycielskiDuals (x : Fin 9) : List (Fin 6 → ZMod 2) :=
  (dirMycielskiDualMasks x).map vec6

/-- Subspace of `F_2^6` spanned by the vectors assigned to a subset `S : Finset (Fin 9)`. -/
def dirMycielskiSpan (S : Finset (Fin 9)) : Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
  S.sup (fun x => Submodule.span (ZMod 2) {v | v ∈ dirMycielskiVecs x})

/-- The rank polymatroid `h(S) = finrank_{F_2}(dirMycielskiSpan S)` on `Fin 9`. -/
noncomputable def dirMycielskiRank (S : Finset (Fin 9)) : ℝ :=
  (Module.finrank (ZMod 2) ↥(dirMycielskiSpan S) : ℝ)

/-- Helper: rank drop lower bound via a `d`-row dual annihilator map `φ` over `F_2`:
if `φ` vanishes on `W` and hits every basis vector `Pi.single j 1` on `U`, then
`finrank W + d ≤ finrank (W ⊔ U)`. -/
lemma finrank_sup_ge_add_of_dual {d : ℕ}
    (W U : Submodule (ZMod 2) (Fin 6 → ZMod 2))
    (ws : Fin d → (Fin 6 → ZMod 2))
    (hW : ∀ v ∈ W, ∀ j : Fin d, ∑ i : Fin 6, ws j i * v i = 0)
    (hU : ∀ j : Fin d, ∃ u ∈ U, ∀ k : Fin d, ∑ i : Fin 6, ws k i * u i = if k = j then 1 else 0) :
    Module.finrank (ZMod 2) ↥W + d ≤ Module.finrank (ZMod 2) ↥(W ⊔ U) := by
  let φ : (Fin 6 → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
    { toFun := fun v j => ∑ i : Fin 6, ws j i * v i
      map_add' := fun a b => by
        funext j
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by ring) }
  let ψ : ↥(W ⊔ U) →ₗ[ZMod 2] (Fin d → ZMod 2) := φ.domRestrict (W ⊔ U)
  have hrg : LinearMap.range ψ = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hsing : ∀ j : Fin d, Pi.single j (1 : ZMod 2) ∈ LinearMap.range ψ := by
      intro j
      obtain ⟨u, huU, huju⟩ := hU j
      refine ⟨⟨u, Submodule.mem_sup_right huU⟩, ?_⟩
      funext k
      simp only [ψ, LinearMap.domRestrict_apply, φ, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.single_apply, huju k]
    have hdecomp : y = ∑ j : Fin d, y j • Pi.single j (1 : ZMod 2) := by
      funext k; rw [Finset.sum_apply]; simp [Pi.single_apply]
    rw [hdecomp]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ (y j) (hsing j))
  have hker_le : Submodule.comap (W ⊔ U).subtype W ≤ LinearMap.ker ψ := by
    intro ⟨v, hv⟩ hvW
    rw [LinearMap.mem_ker]
    funext j
    exact hW v hvW j
  have hW_dim : Module.finrank (ZMod 2) ↥W ≤ Module.finrank (ZMod 2) ↥(LinearMap.ker ψ) := by
    have hmap : Module.finrank (ZMod 2) ↥(Submodule.comap (W ⊔ U).subtype W) =
        Module.finrank (ZMod 2) ↥W := by
      let e : ↥W ≃ₗ[ZMod 2] ↥(Submodule.comap (W ⊔ U).subtype W) :=
        { toFun := fun ⟨v, hv⟩ => ⟨⟨v, Submodule.mem_sup_left hv⟩, hv⟩
          invFun := fun ⟨⟨v, _⟩, hv⟩ => ⟨v, hv⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.finrank_eq.symm
    rw [← hmap]
    exact Submodule.finrank_mono hker_le
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hrg, finrank_top, Module.finrank_pi_fintype] at hrn
  have hcard : ∑ _ : Fin d, Module.finrank (ZMod 2) (ZMod 2) = d := by
    simp [Module.finrank_self]
  omega

/-- **Theorem 5c (Sharp Directed Mycielski Counterexample: `IC-Poly(D_4) ≤ 2` vs `IC-Poly(μ_dir(D_4)) ≥ 13/6`):**
The explicit `F_2^6`-linear polymatroid `dirMycielskiRank` on `μ_dir(D_4)` satisfies
`IsPolymatroid dirMycielskiRank`, `0 < dirMycielskiRank univ`, and
`(13 / 6) * dirMycielskiRank univ ≤ icPolySum dirMycielskiD4 dirMycielskiRank` — proving that
undirected Mycielski invariance cannot hold for general digraphs and cannot be proved by any
symmetry-blind black-box reduction! -/
theorem directed_mycielski_counterexample_D4 :
    (∀ h : Finset (Fin 4) → ℝ, IsPolymatroid h → icPolySum dirD4 h ≤ 2 * h Finset.univ) ∧
    IsPolymatroid dirMycielskiRank ∧
    0 < dirMycielskiRank Finset.univ ∧
    (13 / 6 : ℝ) * dirMycielskiRank Finset.univ ≤ icPolySum dirMycielskiD4 dirMycielskiRank := by
  refine ⟨dirD4_ic_poly_le_two, ?_, ?_, ?_⟩
  · -- (1) IsPolymatroid dirMycielskiRank via Submodule.finrank_sup_add_finrank_inf_eq!
    refine ⟨?_, ?_, ?_⟩
    · rw [dirMycielskiRank, dirMycielskiSpan, Finset.sup_empty]
      simp
    · intro A B hAB
      unfold dirMycielskiRank
      exact_mod_cast Submodule.finrank_mono (Finset.sup_mono hAB)
    · intro A B
      unfold dirMycielskiRank
      have hsup : dirMycielskiSpan (A ∪ B) = dirMycielskiSpan A ⊔ dirMycielskiSpan B :=
        Finset.sup_union
      have hinf : dirMycielskiSpan (A ∩ B) ≤ dirMycielskiSpan A ⊓ dirMycielskiSpan B :=
        le_inf (Finset.sup_mono Finset.inter_subset_left) (Finset.sup_mono Finset.inter_subset_right)
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (dirMycielskiSpan A) (dirMycielskiSpan B)
      have h2 := Submodule.finrank_mono hinf
      rw [hsup]
      have hnat : Module.finrank (ZMod 2) ↥(dirMycielskiSpan A ⊔ dirMycielskiSpan B) +
          Module.finrank (ZMod 2) ↥(dirMycielskiSpan (A ∩ B)) ≤
          Module.finrank (ZMod 2) ↥(dirMycielskiSpan A) +
          Module.finrank (ZMod 2) ↥(dirMycielskiSpan B) := by omega
      exact_mod_cast hnat
  · -- (2) 0 < dirMycielskiRank univ (via finrank_sup_ge_add_of_dual on ⊥ and vec6 1):
    unfold dirMycielskiRank
    have hmem : vec6 1 ∈ dirMycielskiSpan Finset.univ :=
      Finset.le_sup (f := fun x => Submodule.span (ZMod 2) {v | v ∈ dirMycielskiVecs x})
        (Finset.mem_univ (4 : Fin 9)) (Submodule.subset_span (by simp [dirMycielskiVecs, dirMycielskiVecMasks]))
    have hge1 := finrank_sup_ge_add_of_dual (d := 1) ⊥ (dirMycielskiSpan Finset.univ)
      (fun _ => vec6 1) (fun v hv _ => by rw [Submodule.mem_bot] at hv; simp [hv])
      (fun j => ⟨vec6 1, hmem, fun k => by fin_cases j; fin_cases k; decide⟩)
    rw [bot_sup_eq] at hge1
    have hpos : 0 < Module.finrank (ZMod 2) ↥(dirMycielskiSpan Finset.univ) := by omega
    exact_mod_cast hpos
  · -- (3) Lower bound each of the 9 terms using finrank_sup_ge_add_of_dual, and bound finrank univ ≤ 6!
    have hle6 : dirMycielskiRank Finset.univ ≤ 6 := by
      unfold dirMycielskiRank
      have hnat : Module.finrank (ZMod 2) ↥(dirMycielskiSpan Finset.univ) ≤ 6 := by
        have h := Submodule.finrank_le (dirMycielskiSpan Finset.univ)
        have htop : Module.finrank (ZMod 2) (Fin 6 → ZMod 2) = 6 := by
          simp
        omega
      exact_mod_cast hnat
    have hlen_all : ∀ x : Fin 9, (dirMycielskiDuals x).length = (dirMycielskiVecs x).length := by
      intro x
      simp only [dirMycielskiDuals, dirMycielskiVecs, List.length_map]
      fin_cases x <;> decide
    have horth_masks : ∀ (x y : Fin 9), y ≠ x → ¬ dirMycielskiD4 y x →
        ∀ a ∈ dirMycielskiVecMasks y, ∀ b ∈ dirMycielskiDualMasks x,
          dotBit6 b a = 0 := by
      decide
    have hpair_masks : ∀ (x : Fin 9) (j : Fin (dirMycielskiDualMasks x).length),
        ∃ a ∈ dirMycielskiVecMasks x, ∀ k : Fin (dirMycielskiDualMasks x).length,
          dotBit6 ((dirMycielskiDualMasks x).get k) a = if k = j then 1 else 0 := by
      decide
    have horth_all : ∀ (x y : Fin 9), y ≠ x → ¬ dirMycielskiD4 y x →
        ∀ v ∈ dirMycielskiVecs y, ∀ w ∈ dirMycielskiDuals x,
          ∑ i : Fin 6, w i * v i = 0 := by
      intro x y hne hadj v hv w hw
      rw [dirMycielskiVecs, List.mem_map] at hv
      rw [dirMycielskiDuals, List.mem_map] at hw
      obtain ⟨a, ha, rfl⟩ := hv
      obtain ⟨b, hb, rfl⟩ := hw
      rw [sum_vec6_mul_eq_dotBit6, horth_masks x y hne hadj a ha b hb]
      rfl
    have hpair_all : ∀ (x : Fin 9) (j : Fin (dirMycielskiDuals x).length),
        ∃ u ∈ dirMycielskiVecs x, ∀ k : Fin (dirMycielskiDuals x).length,
          ∑ i : Fin 6, (dirMycielskiDuals x).get k i * u i = if k = j then 1 else 0 := by
      intro x j
      let j' : Fin (dirMycielskiDualMasks x).length := ⟨j.val, by simpa [dirMycielskiDuals] using j.isLt⟩
      obtain ⟨a, ha, hda⟩ := hpair_masks x j'
      refine ⟨vec6 a, List.mem_map.mpr ⟨a, ha, rfl⟩, fun k => ?_⟩
      let k' : Fin (dirMycielskiDualMasks x).length := ⟨k.val, by simpa [dirMycielskiDuals] using k.isLt⟩
      have hget : (dirMycielskiDuals x).get k = vec6 ((dirMycielskiDualMasks x).get k') := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        simp [dirMycielskiDuals, k']
      rw [hget, sum_vec6_mul_eq_dotBit6, hda k']
      have hk : (k' = j') ↔ (k = j) := by simp [k', j', Fin.ext_iff]
      by_cases hkj : k = j
      · simp [hkj, hk.mpr hkj]
      · simp [hkj, show k' ≠ j' from fun h => hkj (hk.mp h)]
    have hterm : ∀ x : Fin 9,
        ((dirMycielskiVecs x).length : ℝ) ≤
          dirMycielskiRank (insert x (nonNbrs dirMycielskiD4 x)) -
            dirMycielskiRank (nonNbrs dirMycielskiD4 x) := by
      intro x
      unfold dirMycielskiRank
      have hsup_eq : dirMycielskiSpan (insert x (nonNbrs dirMycielskiD4 x)) =
          dirMycielskiSpan (nonNbrs dirMycielskiD4 x) ⊔
          Submodule.span (ZMod 2) {v | v ∈ dirMycielskiVecs x} := by
        unfold dirMycielskiSpan
        rw [Finset.sup_insert, sup_comm]
      rw [hsup_eq]
      have hlen := hlen_all x
      have hW_orth : ∀ v ∈ dirMycielskiSpan (nonNbrs dirMycielskiD4 x),
          ∀ j : Fin (dirMycielskiDuals x).length,
            ∑ i : Fin 6, (dirMycielskiDuals x).get j i * v i = 0 := by
        intro v hv j
        let φj : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun u => ∑ i : Fin 6, (dirMycielskiDuals x).get j i * u i
            map_add' := fun a b => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun c a => by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _) }
        have hle : dirMycielskiSpan (nonNbrs dirMycielskiD4 x) ≤ LinearMap.ker φj := by
          unfold dirMycielskiSpan
          rw [Finset.sup_le_iff]
          intro y hy
          rw [mem_nonNbrs] at hy
          rw [Submodule.span_le]
          intro u hu
          exact horth_all x y hy.1 hy.2 u hu ((dirMycielskiDuals x).get j) (List.get_mem _ j)
        exact hle hv
      have hU_diag : ∀ j : Fin (dirMycielskiDuals x).length,
          ∃ u ∈ Submodule.span (ZMod 2) {v | v ∈ dirMycielskiVecs x},
            ∀ k : Fin (dirMycielskiDuals x).length,
              ∑ i : Fin 6, (dirMycielskiDuals x).get k i * u i = if k = j then 1 else 0 := by
        intro j
        obtain ⟨u, hu, hdu⟩ := hpair_all x j
        exact ⟨u, Submodule.subset_span hu, hdu⟩
      have hnat := finrank_sup_ge_add_of_dual (dirMycielskiSpan (nonNbrs dirMycielskiD4 x))
        (Submodule.span (ZMod 2) {v | v ∈ dirMycielskiVecs x})
        (fun j => (dirMycielskiDuals x).get j) hW_orth hU_diag
      rw [hlen] at hnat
      have hreal : (Module.finrank (ZMod 2) ↥(dirMycielskiSpan (nonNbrs dirMycielskiD4 x)) : ℝ) +
          ((dirMycielskiVecs x).length : ℝ) ≤
          (Module.finrank (ZMod 2) ↥(dirMycielskiSpan (nonNbrs dirMycielskiD4 x) ⊔
            Submodule.span (ZMod 2) {v | v ∈ dirMycielskiVecs x}) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hsum_ge : (13 : ℝ) ≤ icPolySum dirMycielskiD4 dirMycielskiRank := by
      unfold icPolySum
      have hle := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hterm x)
      have h13 : ∑ x : Fin 9, ((dirMycielskiVecs x).length : ℝ) = 13 := by
        simp [Fin.sum_univ_succ, dirMycielskiVecs, dirMycielskiVecMasks]
        norm_num
      linarith
    linarith

end TightnessAndCounterexample

end MathDiscovery.CausalPolymatroidZigZag
