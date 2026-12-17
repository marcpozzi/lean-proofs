import MathDiscovery.InformationGeometryCore
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Track B: Correlated-Noise Multi-Tick Laws, 4-Tick Feit–Higman Obstruction,
# Generalized Polygon Resonance, and Pure-Axiom Quantitative Stability

Standalone pure-axiom Lean 4 formalization for `CAND-3372`
(`experiments/active/20261215-emergent-geometry-stability`), directly importing and extending
`MathDiscovery.InformationGeometryCore` (`CAND-2806`).

## Main Theorems
- **Section 1 (Universal Arbitrary-Correlated-Noise Causal CMI Laws — Solving `CAND-2806` Open Q #3):**
  - `cmi_le_of_cond_indep`: exact CMI chain-rule monotonicity `I(A; Z | B, C) ≤ I(A; Z | C)` when `I(B; Z | A, C) = 0`
  - `correlated_noise_acyclic_cmi_le_global_mi`: for ANY joint distribution `P` (arbitrarily correlated inputs `X`
    and arbitrarily correlated / shared noise across outputs `Z`) and ANY injective ordered list `v : Fin m → V`
    with `I(X_{<a}; Z_{v a} | X_{V \ <a}) = 0`, `∑ a, I(X_{v a}; Z_{v a} | X_{-v a}) ≤ I(X; Z)`
  - `shared_noise_causal_cmi_zero`: bridge showing `Z_j = g_j(X_{N_j}, E)` with `I(X; E) = 0` satisfies the
    causal `CMI = 0` hypothesis whenever `S ∩ N_j = ∅`
  - `correlated_noise_fractional_chromatic_bound`: fractional chromatic upper bound under arbitrary correlated noise
  - `correlated_noise_coloring_bound`: graph-coloring upper bound under arbitrary correlated noise
  - `correlated_noise_directed_random_perm_bound`: `∑ i, I(X_i; Z_i | X_{-i}) / (1 + r⁻_t(i)) ≤ I(X; Z)`
  - `correlated_noise_directed_max_indeg_bound`: `∑ i, I(X_i; Z_i | X_{-i}) ≤ (1 + k^t) · I(X; Z)`
- **Section 2 (4-Tick Feit–Higman Generalized Pentagon Obstruction & Reciprocal Ceiling):**
  - `no_thick_generalized_pentagon`: spectral `Δ = 5q²` impossibility of any thick generalized pentagon
    collinearity graph `A² = (q² + q - 1)I + (q - 2)A + J` on `1 + q + q² + q³ + q⁴` vertices (`q ≥ 2`)
  - `four_tick_reciprocal_feit_higman_obstruction`: for every bipartite graph of max degree `k = q + 1 ≥ 3`,
    the 4-tick conflict graph on `P` is `(q + q² + q³ + q⁴)`-colorable (via Brooks' theorem + Feit–Higman),
    forcing `∑_p I(X_p; Z_p | X_{-p}) ≤ (q + q² + q³ + q⁴) · I(X; Z) < (1 + q + q² + q³ + q⁴) · I(X; Z)`
    even under arbitrary correlated noise!
- **Section 3 (Generalized Polygon Polynomials, Abelian Readout Resonance & Symplectic `W(2)` Witness):**
  - `generalized_quadrangle_polynomial_and_resonance`: `M² = 2qM + (q + 1)J` and exact modulus resonance
    `m ∣ 2q ∧ Coprime (q + 1) m ↔ m ∣ q · gcd(2, q)`
  - `generalized_quadrangle_abelian_readout_iff`: for EVERY finite `AddCommGroup A`, passive 4-tick
    readout `M² X = c • ∑ X` with `c • ·` bijective on `A` iff `AddMonoid.exponent A ∣ q · gcd(2, q)`
  - `generalized_hexagon_polynomial_and_resonance`: `M³ - 4qM² + 3q²M = (q + 1)J`, exact distance expansion,
    and exact modulus resonance `↔ m ∣ q · gcd(4, q)`
  - `generalized_hexagon_abelian_readout_iff`: for EVERY finite `AddCommGroup A`, passive 6-tick
    readout `M³ X = c • ∑ X` with `c • ·` bijective on `A` iff `AddMonoid.exponent A ∣ q · gcd(4, q)`
  - `symplectic_W2_quadrangle_witness`: concrete kernel-verified 15-point / 15-line symplectic generalized
    quadrangle `W(2) = GQ(2, 2)` (totally isotropic for `w2Symp`, all GQ axioms, `M² = 4M + 3J`, exact
    `ZMod 4` 4-tick global-sum recovery)
  - `bijective_global_sum_echo_ratio`: for EVERY nonempty finite `P` and finite `AddCommGroup A` with
    `c • ·` bijective on `A`, uniform i.i.d. `X : P → A` attains exact Shannon echo ratio
    `∑_p I(X_p; Z_p | X_{-p}) = |P| · I(X; Z)` with `I(X; Z) = Real.log |A|` (strictly positive for `|A| ≥ 2`),
    specializing on `W(2)` over `ZMod 4` to `E_4 = 15` (`I(X; Z) = Real.log 4 > 0`)!
- **Section 4 (Pure-Axiom Discrete Pinsker's Inequality & Quantitative Stability Near Equality):**
  - `binary_pinsker`, `kl_sum_le_sum_kl`, `pinsker_inequality`: elementary calculus + log-sum proof of
    `(1/2) (∑_i |p_i - q_i|)² ≤ D_KL(p ‖ q)` (pure-axiom, zero `sorry`)
  - `mi_pinsker_l1` and `cmi_pinsker_l1`: L1 total-variation Pinsker bounds for `MI` and `CMI`
  - `exact_shannon_deficit_identity`: `I(X; Z) - I(X_p; Z_p | X_{-p}) = I(X; Z_{-p} | Z_p) + I(X_{-p}; Z_p)`
  - `quantitative_self_free_stability`: `O(√Δ)` approximate self-freeness near the global-sum ceiling
  - `quantitative_posterior_concentration`: `O(√Δ)` pairwise posterior agreement (for arbitrary noise) AND
    `O(√Δ)` emergent determinism concentration around `F_r(X)` (when `Z_p ⊥ Z_r | X`)
  - `site_deficit_posterior_concentration`: explicit bridge connecting site deficits `I(X; Z_{-p} | Z_p)`
    from `exact_shannon_deficit_identity` into `quantitative_posterior_concentration` for all `p ≠ r`!
-/

namespace MathDiscovery.EmergentGeometryStability

open Finset BigOperators
open MathDiscovery.InformationGeometryCore

/-! ## Section 1: Universal Arbitrary-Correlated-Noise Causal CMI Laws -/

section CorrelatedNoiseLaws

variable {Ω : Type*} [Fintype Ω]

/-- **Exact CMI Chain-Rule Identity:**
`I(A; Z | B, C) + I(B; Z | C) = I(A; Z | C) + I(B; Z | A, C)` for ANY joint distribution `P`. -/
lemma cmi_chain_swap {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (P : FinDist Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (Z : Ω → δ) :
    P.CMI A Z (fun ω => (B ω, C ω)) + P.CMI B Z C =
      P.CMI A Z C + P.CMI B Z (fun ω => (A ω, C ω)) := by
  rw [P.CMI_symm A Z (fun ω => (B ω, C ω)), P.CMI_symm B Z C,
      P.CMI_symm A Z C, P.CMI_symm B Z (fun ω => (A ω, C ω))]
  simp only [FinDist.CMI, FinDist.H_cond]
  have h1 : P.H (fun ω => (Z ω, (A ω, (B ω, C ω)))) = P.H (fun ω => (Z ω, (B ω, (A ω, C ω)))) := by
    let e : δ × α × β × γ ≃ δ × β × α × γ :=
      { toFun := fun ⟨z, a, b, c⟩ => ⟨z, b, a, c⟩
        invFun := fun ⟨z, b, a, c⟩ => ⟨z, a, b, c⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (P.H_comp_injective (fun ω => (Z ω, (A ω, (B ω, C ω)))) e e.injective).symm
  have h2 : P.H (fun ω => (A ω, (B ω, C ω))) = P.H (fun ω => (B ω, (A ω, C ω))) := by
    let e : α × β × γ ≃ β × α × γ :=
      { toFun := fun ⟨a, b, c⟩ => ⟨b, a, c⟩
        invFun := fun ⟨b, a, c⟩ => ⟨a, b, c⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (P.H_comp_injective (fun ω => (A ω, (B ω, C ω))) e e.injective).symm
  rw [h1, h2]
  ring

/-- **4-Line Monotonicity Core:** If `I(B; Z | A, C) = 0`, then `I(A; Z | B, C) ≤ I(A; Z | C)`. -/
lemma cmi_le_of_cond_indep {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (P : FinDist Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (Z : Ω → δ)
    (hind : P.CMI B Z (fun ω => (A ω, C ω)) = 0) :
    P.CMI A Z (fun ω => (B ω, C ω)) ≤ P.CMI A Z C := by
  have hsw := cmi_chain_swap P A B C Z
  have hnn : 0 ≤ P.CMI B Z C := P.CMI_nonneg B Z C
  linarith

/-- Data processing for conditional mutual information in the second slot:
`I(A; φ(Z) | C) ≤ I(A; Z | C)`. -/
lemma cmi_comp_right_le {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (P : FinDist Ω) (A : Ω → α) (Z : Ω → β) (C : Ω → γ) (φ : β → δ) :
    P.CMI A (φ ∘ Z) C ≤ P.CMI A Z C := by
  -- Use H(A | (Z, C)) ≤ H(A | (φ(Z), C)) since (φ(Z), C) is a deterministic function of (Z, C)!
  simp only [FinDist.CMI]
  have hle : P.H_cond A (fun ω => (Z ω, C ω)) ≤ P.H_cond A (fun ω => ((φ ∘ Z) ω, C ω)) :=
    P.H_cond_le_of_comp A (fun ω => (Z ω, C ω)) (fun zc : β × γ => (φ zc.1, zc.2))
  linarith

/-- CMI invariance under bijections in each argument. -/
lemma cmi_congr_equiv {α α' β β' γ γ' : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β'] [Fintype γ] [Fintype γ']
    [DecidableEq α] [DecidableEq α'] [DecidableEq β] [DecidableEq β'] [DecidableEq γ] [DecidableEq γ']
    (P : FinDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ)
    (e1 : α ≃ α') (e2 : β ≃ β') (e3 : γ ≃ γ') :
    P.CMI (e1 ∘ f) (e2 ∘ g) (e3 ∘ h) = P.CMI f g h := by
  simp only [FinDist.CMI, FinDist.H_cond]
  have h1 : P.H (fun ω => (e1 (f ω), e3 (h ω))) = P.H (fun ω => (f ω, h ω)) := by
    have := P.H_comp_injective (fun ω => (f ω, h ω)) (Equiv.prodCongr e1 e3) (Equiv.prodCongr e1 e3).injective
    simpa [Function.comp_def] using this
  have h2 : P.H (e3 ∘ h) = P.H h := P.H_comp_injective h e3 e3.injective
  have h3 : P.H (fun ω => (e1 (f ω), (e2 (g ω), e3 (h ω)))) = P.H (fun ω => (f ω, (g ω, h ω))) := by
    let e := Equiv.prodCongr e1 (Equiv.prodCongr e2 e3)
    have := P.H_comp_injective (fun ω => (f ω, (g ω, h ω))) e e.injective
    simpa [Function.comp_def, e] using this
  have h4 : P.H (fun ω => (e2 (g ω), e3 (h ω))) = P.H (fun ω => (g ω, h ω)) := by
    have := P.H_comp_injective (fun ω => (g ω, h ω)) (Equiv.prodCongr e2 e3) (Equiv.prodCongr e2 e3).injective
    simpa [Function.comp_def] using this
  change (P.H (fun ω => (e1 (f ω), e3 (h ω))) - P.H (e3 ∘ h)) -
      (P.H (fun ω => (e1 (f ω), (e2 (g ω), e3 (h ω)))) - P.H (fun ω => (e2 (g ω), e3 (h ω)))) = _
  rw [h1, h2, h3, h4]

/-- **Shared-Noise Causal Bridge:**
If `Z_j = g_j(X_{N_j}, E)` for ANY global shared noise `E` independent of `X` (`P.MI X E = 0`),
and `S ⊆ V` is disjoint from `N_j`, then `I(X_S ; Z_j | X_{V \ S}) = 0` (even if `X` coordinates are
arbitrarily correlated and all `Z_i` share the same noise `E`!). -/
theorem shared_noise_causal_cmi_zero {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    {γ E_t : Type*} [Fintype γ] [DecidableEq γ] [Fintype E_t] [DecidableEq E_t]
    (P : FinDist Ω) (X : ∀ v : V, Ω → α v) (E : Ω → E_t)
    (hXE : P.MI (fun ω v => X v ω) E = 0)
    (N : Finset V) (g : (∀ u : {u : V // u ∈ N}, α u.1) → E_t → γ)
    (S : Finset V) (hdisj : Disjoint S N) :
    P.CMI
      (fun ω (u : {u : V // u ∈ S}) => X u.1 ω)
      (fun ω => g (fun u => X u.1 ω) (E ω))
      (fun ω (u : {u : V // u ∉ S}) => X u.1 ω) = 0 := by
  classical
  -- Step 1: Z_j = φ(X_{V\S}, E) since N ⊆ V \ S.
  let φ : ((∀ u : {u : V // u ∉ S}, α u.1) × E_t) → γ :=
    fun ⟨xRest, e⟩ => g (fun u => xRest ⟨u.1, Finset.disjoint_right.mp hdisj u.2⟩) e
  have hZ : (fun ω => g (fun u => X u.1 ω) (E ω)) =
      φ ∘ (fun ω => ((fun u : {u : V // u ∉ S} => X u.1 ω), E ω)) := rfl
  -- Step 2: By data processing, CMI(X_S; Z_j | X_{V\S}) ≤ CMI(X_S; (X_{V\S}, E) | X_{V\S}) = CMI(X_S; E | X_{V\S}).
  have hle1 : P.CMI
      (fun ω (u : {u : V // u ∈ S}) => X u.1 ω)
      (fun ω => g (fun u => X u.1 ω) (E ω))
      (fun ω (u : {u : V // u ∉ S}) => X u.1 ω) ≤
      P.CMI
        (fun ω (u : {u : V // u ∈ S}) => X u.1 ω)
        (fun ω => ((fun u : {u : V // u ∉ S} => X u.1 ω), E ω))
        (fun ω (u : {u : V // u ∉ S}) => X u.1 ω) := by
    rw [hZ]
    exact cmi_comp_right_le P _ _ _ φ
  -- Step 3: CMI(X_S; (X_{V\S}, E) | X_{V\S}) = CMI(X_S; E | X_{V\S}) ≤ MI((X_S, X_{V\S}); E) = MI(X; E) = 0!
  have heq2 : P.CMI
      (fun ω (u : {u : V // u ∈ S}) => X u.1 ω)
      (fun ω => ((fun u : {u : V // u ∉ S} => X u.1 ω), E ω))
      (fun ω (u : {u : V // u ∉ S}) => X u.1 ω) =
      P.CMI
        (fun ω (u : {u : V // u ∈ S}) => X u.1 ω)
        E
        (fun ω (u : {u : V // u ∉ S}) => X u.1 ω) := by
    simp only [FinDist.CMI, FinDist.H_cond]
    have ha : P.H (fun ω => ((fun u : {u : V // u ∈ S} => X u.1 ω),
        (((fun u : {u : V // u ∉ S} => X u.1 ω), E ω), fun u : {u : V // u ∉ S} => X u.1 ω))) =
      P.H (fun ω => ((fun u : {u : V // u ∈ S} => X u.1 ω),
        (E ω, fun u : {u : V // u ∉ S} => X u.1 ω))) := by
      let f_inj : (∀ u : {u : V // u ∈ S}, α u.1) × E_t × (∀ u : {u : V // u ∉ S}, α u.1) →
          (∀ u : {u : V // u ∈ S}, α u.1) × ((∀ u : {u : V // u ∉ S}, α u.1) × E_t) × (∀ u : {u : V // u ∉ S}, α u.1) :=
        fun ⟨xs, e, xr⟩ => ⟨xs, ⟨xr, e⟩, xr⟩
      have hinj : Function.Injective f_inj := by
        rintro ⟨xs₁, e₁, xr₁⟩ ⟨xs₂, e₂, xr₂⟩ h
        simp only [f_inj, Prod.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1.2 h.2.2)
      exact P.H_comp_injective (fun ω => ((fun u : {u : V // u ∈ S} => X u.1 ω),
        (E ω, fun u : {u : V // u ∉ S} => X u.1 ω))) f_inj hinj
    have hb : P.H (fun ω => (((fun u : {u : V // u ∉ S} => X u.1 ω), E ω), fun u : {u : V // u ∉ S} => X u.1 ω)) =
      P.H (fun ω => (E ω, fun u : {u : V // u ∉ S} => X u.1 ω)) := by
      let f_inj : E_t × (∀ u : {u : V // u ∉ S}, α u.1) →
          ((∀ u : {u : V // u ∉ S}, α u.1) × E_t) × (∀ u : {u : V // u ∉ S}, α u.1) :=
        fun ⟨e, xr⟩ => ⟨⟨xr, e⟩, xr⟩
      have hinj : Function.Injective f_inj := by
        rintro ⟨e₁, xr₁⟩ ⟨e₂, xr₂⟩ h
        simp only [f_inj, Prod.mk.injEq] at h
        exact Prod.ext h.1.2 h.2
      exact P.H_comp_injective (fun ω => (E ω, fun u : {u : V // u ∉ S} => X u.1 ω)) f_inj hinj
    exact congrArg₂ (· - ·) (by congr 1) (congrArg₂ (· - ·) (by convert ha) (by convert hb))
  have hchain : P.MI (fun ω => ((fun u : {u : V // u ∈ S} => X u.1 ω), fun u : {u : V // u ∉ S} => X u.1 ω)) E =
      P.MI (fun ω (u : {u : V // u ∉ S}) => X u.1 ω) E +
      P.CMI (fun ω (u : {u : V // u ∈ S}) => X u.1 ω) E (fun ω (u : {u : V // u ∉ S}) => X u.1 ω) := by
    rw [P.MI_symm, P.MI_symm (fun ω (u : {u : V // u ∉ S}) => X u.1 ω) E, P.CMI_symm]
    have h := P.MI_pair_eq_add_CMI E (fun ω (u : {u : V // u ∉ S}) => X u.1 ω)
      (fun ω (u : {u : V // u ∈ S}) => X u.1 ω)
    have hsw : P.MI E (fun ω => ((fun u : {u : V // u ∈ S} => X u.1 ω), fun u : {u : V // u ∉ S} => X u.1 ω)) =
        P.MI E (fun ω => ((fun u : {u : V // u ∉ S} => X u.1 ω), fun u : {u : V // u ∈ S} => X u.1 ω)) := by
      simp only [FinDist.MI]
      have h1 := P.H_pair_swap (fun ω (u : {u : V // u ∈ S}) => X u.1 ω) (fun ω (u : {u : V // u ∉ S}) => X u.1 ω)
      have h2 : P.H (fun ω => (E ω, ((fun u : {u : V // u ∈ S} => X u.1 ω), fun u : {u : V // u ∉ S} => X u.1 ω))) =
          P.H (fun ω => (E ω, ((fun u : {u : V // u ∉ S} => X u.1 ω), fun u : {u : V // u ∈ S} => X u.1 ω))) := by
        let e := Equiv.prodCongr (Equiv.refl E_t)
          (Equiv.prodComm (∀ u : {u : V // u ∈ S}, α u.1) (∀ u : {u : V // u ∉ S}, α u.1))
        exact (P.H_comp_injective (fun ω => (E ω, ((fun u : {u : V // u ∈ S} => X u.1 ω),
          fun u : {u : V // u ∉ S} => X u.1 ω))) e e.injective).symm
      rw [h1, h2]
    rw [hsw, h]
  have hmi_eq : P.MI (fun ω => ((fun u : {u : V // u ∈ S} => X u.1 ω), fun u : {u : V // u ∉ S} => X u.1 ω)) E =
      P.MI (fun ω v => X v ω) E := by
    let splitEquiv : (∀ v : V, α v) ≃ (∀ u : {u : V // u ∈ S}, α u.1) × (∀ u : {u : V // u ∉ S}, α u.1) :=
      { toFun := fun x => (fun u => x u.1, fun u => x u.1)
        invFun := fun ⟨xs, xr⟩ v => if h : v ∈ S then xs ⟨v, h⟩ else xr ⟨v, h⟩
        left_inv := fun x => by funext v; by_cases h : v ∈ S <;> simp [h]
        right_inv := fun ⟨xs, xr⟩ => by
          apply Prod.ext
          · funext ⟨v, hv⟩; simp [hv]
          · funext ⟨v, hv⟩; simp [hv] }
    simp only [FinDist.MI]
    have h1 : P.H (fun ω => ((fun u : {u : V // u ∈ S} => X u.1 ω), fun u : {u : V // u ∉ S} => X u.1 ω)) =
        P.H (fun ω v => X v ω) := P.H_comp_injective (fun ω v => X v ω) splitEquiv splitEquiv.injective
    have h2 : P.H (fun ω => (((fun u : {u : V // u ∈ S} => X u.1 ω), fun u : {u : V // u ∉ S} => X u.1 ω), E ω)) =
        P.H (fun ω => ((fun v => X v ω), E ω)) := by
      let e := Equiv.prodCongr splitEquiv (Equiv.refl E_t)
      exact P.H_comp_injective (fun ω => ((fun v => X v ω), E ω)) e e.injective
    rw [h1, h2]
  have hmi_nn := P.MI_nonneg (fun ω (u : {u : V // u ∉ S}) => X u.1 ω) E
  have hcmi_nn := P.CMI_nonneg (fun ω (u : {u : V // u ∈ S}) => X u.1 ω)
    (fun ω => g (fun u => X u.1 ω) (E ω)) (fun ω (u : {u : V // u ∉ S}) => X u.1 ω)
  linarith

/-- Helper: restrict a full state `X` to a subset `A : Finset V`. -/
def restrictState {V : Type*} {α : V → Type*} (X : ∀ v : V, Ω → α v) (A : Finset V) (ω : Ω) :
    ∀ u : {u : V // u ∈ A}, α u.1 :=
  fun u => X u.1 ω

/-- Helper: state outside `v` (`X_{-v}`). -/
def minusState {V : Type*} {α : V → Type*} (X : ∀ v : V, Ω → α v) (i : V) (ω : Ω) :
    ∀ u : {u : V // u ≠ i}, α u.1 :=
  fun u => X u.1 ω

/-- **Theorem 1a (Universal Arbitrary-Correlated-Noise Acyclic CMI Bound):**
For ANY finite probability space `P`, ANY (possibly correlated!) inputs `X`, ANY (possibly arbitrarily
correlated or shared-noise!) outputs `Z`, and ANY injective ordered list `v : Fin m → V` satisfying
the causal non-retroactivity condition `I(X_{<a}; Z_{v a} | X_{V \ <a}) = 0` for every `a : Fin m`:
`∑ a : Fin m, I(X_{v a}; Z_{v a} | X_{-v a}) ≤ I(X; Z)`. -/
theorem correlated_noise_acyclic_cmi_le_global_mi {V : Type*} [Fintype V] [DecidableEq V]
    {α γ : V → Type*} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    [∀ v, Fintype (γ v)] [∀ v, DecidableEq (γ v)]
    (P : FinDist Ω) (X : ∀ v : V, Ω → α v) (Z : ∀ v : V, Ω → γ v)
    {m : ℕ} (v : Fin m → V) (hv : Function.Injective v)
    (hCausal : ∀ a : Fin m,
      P.CMI
        (restrictState X (Finset.univ.filter (fun u => ∃ b : Fin m, b < a ∧ v b = u)))
        (Z (v a))
        (restrictState X (Finset.univ \ Finset.univ.filter (fun u => ∃ b : Fin m, b < a ∧ v b = u))) = 0) :
    ∑ a : Fin m, P.CMI (X (v a)) (Z (v a)) (minusState X (v a)) ≤
      P.MI (fun ω u => X u ω) (fun ω u => Z u ω) := by
  classical
  let pref : ℕ → Finset V := fun r => Finset.univ.filter (fun u => ∃ b : Fin m, b.val < r ∧ v b = u)
  let rest : ℕ → Finset V := fun r => Finset.univ \ pref r
  let Zall : Ω → (∀ u : V, γ u) := fun ω u => Z u ω
  -- Step 1: For each a : Fin m, prove I(X_{v a}; Z_{v a} | X_{-v a}) ≤ H(Z | X_{rest (a+1)}) - H(Z | X_{rest a})!
  have hstep : ∀ a : Fin m,
      P.CMI (X (v a)) (Z (v a)) (minusState X (v a)) ≤
        P.H_cond Zall (restrictState X (rest (a.val + 1))) -
        P.H_cond Zall (restrictState X (rest a.val)) := by
    intro a
    let S_lt : Finset V := pref a.val
    let R_le : Finset V := rest (a.val + 1)
    have hva_not_lt : v a ∉ S_lt := by
      simp only [S_lt, pref, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
      intro b hlt heq
      have hba : b = a := hv heq
      subst hba
      exact Nat.lt_irrefl _ hlt
    have hva_not_Rle : v a ∉ R_le := by
      simp only [R_le, rest, pref, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_not]
      exact ⟨a, Nat.lt_succ_self _, rfl⟩
    have hdisj_SR : Disjoint S_lt R_le := by
      rw [Finset.disjoint_left]
      intro u huS huR
      simp only [S_lt, pref, Finset.mem_filter, Finset.mem_univ, true_and] at huS
      simp only [R_le, rest, pref, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at huR
      obtain ⟨b, hlt, rfl⟩ := huS
      exact huR ⟨b, Nat.lt_succ_of_lt hlt, rfl⟩
    have hcov_minus : ∀ u : V, u ≠ v a → (u ∈ S_lt ↔ u ∉ R_le) := by
      intro u hne
      simp only [S_lt, R_le, rest, pref, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
        true_and, not_not]
      constructor
      · rintro ⟨b, hlt, rfl⟩; exact ⟨b, Nat.lt_succ_of_lt hlt, rfl⟩
      · rintro ⟨b, hlt, rfl⟩
        refine ⟨b, ?_, rfl⟩
        have hba : b.val ≠ a.val := fun h => hne (congrArg v (Fin.ext h))
        omega
    -- Equivalence between minusState X (v a) and (restrictState X S_lt, restrictState X R_le)
    let eMinus : (∀ u : {u : V // u ≠ v a}, α u.1) ≃
        (∀ u : {u : V // u ∈ S_lt}, α u.1) × (∀ u : {u : V // u ∈ R_le}, α u.1) :=
      { toFun := fun f =>
          (fun u => f ⟨u.1, fun h => hva_not_lt (h ▸ u.2)⟩,
           fun u => f ⟨u.1, fun h => hva_not_Rle (h ▸ u.2)⟩)
        invFun := fun ⟨fS, fR⟩ u =>
          if h : u.1 ∈ S_lt then fS ⟨u.1, h⟩
          else fR ⟨u.1, by have := (hcov_minus u.1 u.2).not.mp h; push Not at this; exact this⟩
        left_inv := fun f => by
          funext ⟨u, hu⟩; by_cases h : u ∈ S_lt <;> simp [h]
        right_inv := fun ⟨fS, fR⟩ => by
          apply Prod.ext
          · funext ⟨u, hu⟩; simp [hu]
          · funext ⟨u, hu⟩
            have hnot : u ∉ S_lt := Finset.disjoint_right.mp hdisj_SR hu
            simp [hnot] }
    -- Equivalence between (X (v a), restrictState X R_le) and restrictState X (rest a.val)
    let eRest : (α (v a) × (∀ u : {u : V // u ∈ R_le}, α u.1)) ≃
        (∀ u : {u : V // u ∈ rest a.val}, α u.1) :=
      { toFun := fun ⟨xva, fR⟩ u =>
          if h : u.1 = v a then h ▸ xva
          else fR ⟨u.1, by
            have huNotS : u.1 ∉ S_lt := (Finset.mem_sdiff.mp u.2).2
            have := (hcov_minus u.1 h).not.mp huNotS
            push Not at this; exact this⟩
        invFun := fun f =>
          (f ⟨v a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hva_not_lt⟩⟩,
           fun u => f ⟨u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hdisj_SR u.2⟩⟩)
        left_inv := fun ⟨xva, fR⟩ => by
          apply Prod.ext
          · simp
          · funext ⟨u, hu⟩
            have hne : u ≠ v a := fun h => hva_not_Rle (h ▸ hu)
            simp [hne]
        right_inv := fun f => by
          funext ⟨u, hu⟩
          by_cases h : u = v a
          · subst h; simp
          · simp [h] }
    have hCMI_eq1 : P.CMI (X (v a)) (Z (v a)) (minusState X (v a)) =
        P.CMI (X (v a)) (Z (v a)) (fun ω => (restrictState X S_lt ω, restrictState X R_le ω)) := by
      have h := cmi_congr_equiv P (X (v a)) (Z (v a)) (minusState X (v a))
        (Equiv.refl _) (Equiv.refl _) eMinus
      exact h.symm
    have h2' : eRest ∘ (fun ω => (X (v a) ω, restrictState X R_le ω)) =
        restrictState X (rest a.val) := by
      funext ω ⟨u, hu⟩
      dsimp [eRest, restrictState]
      by_cases h : u = v a
      · subst h; simp
      · simp [h]
    have hCausal_a : P.CMI (restrictState X S_lt) (Z (v a))
        (fun ω => (X (v a) ω, restrictState X R_le ω)) = 0 := by
      have h := cmi_congr_equiv P (restrictState X S_lt) (Z (v a))
        (fun ω => (X (v a) ω, restrictState X R_le ω))
        (Equiv.refl _) (Equiv.refl _) eRest
      rw [← h, h2']
      exact hCausal a
    have hdrop : P.CMI (X (v a)) (Z (v a)) (fun ω => (restrictState X S_lt ω, restrictState X R_le ω)) ≤
        P.CMI (X (v a)) (Z (v a)) (restrictState X R_le) :=
      cmi_le_of_cond_indep P (X (v a)) (restrictState X S_lt) (restrictState X R_le) (Z (v a)) hCausal_a
    have hdp : P.CMI (X (v a)) (Z (v a)) (restrictState X R_le) ≤
        P.CMI (X (v a)) Zall (restrictState X R_le) := by
      have hproj : Z (v a) = (fun z : ∀ u : V, γ u => z (v a)) ∘ Zall := rfl
      rw [hproj]
      exact cmi_comp_right_le P (X (v a)) Zall (restrictState X R_le) (fun z => z (v a))
    have htele : P.CMI (X (v a)) Zall (restrictState X R_le) =
        P.H_cond Zall (restrictState X (rest (a.val + 1))) -
        P.H_cond Zall (restrictState X (rest a.val)) := by
      rw [P.CMI_symm]
      simp only [FinDist.CMI]
      have hH2 : P.H_cond Zall (fun ω => (X (v a) ω, restrictState X R_le ω)) =
          P.H_cond Zall (restrictState X (rest a.val)) := by
        simp only [FinDist.H_cond]
        have ha1 := P.H_comp_injective (fun ω => (Zall ω, (X (v a) ω, restrictState X R_le ω)))
          (Equiv.prodCongr (Equiv.refl _) eRest) (Equiv.prodCongr (Equiv.refl _) eRest).injective
        have ha2 := P.H_comp_injective (fun ω => (X (v a) ω, restrictState X R_le ω)) eRest eRest.injective
        have h1' : (Equiv.prodCongr (Equiv.refl _) eRest) ∘
            (fun ω => (Zall ω, (X (v a) ω, restrictState X R_le ω))) =
            (fun ω => (Zall ω, restrictState X (rest a.val) ω)) := by
          funext ω
          exact Prod.ext rfl (congrFun h2' ω)
        rw [h1'] at ha1; rw [h2'] at ha2
        rw [ha1, ha2]
      rw [hH2]
    linarith
  -- Step 2: Telescope ∑_{a : Fin m} (H(Z | X_{rest (a+1)}) - H(Z | X_{rest a})) = H(Z | X_{rest m}) - H(Z | X_{rest 0}) ≤ I(X; Z)!
  have hsum_le : ∑ a : Fin m, P.CMI (X (v a)) (Z (v a)) (minusState X (v a)) ≤
      P.H_cond Zall (restrictState X (rest m)) - P.H_cond Zall (restrictState X (rest 0)) := by
    calc ∑ a : Fin m, P.CMI (X (v a)) (Z (v a)) (minusState X (v a))
        ≤ ∑ a : Fin m, (P.H_cond Zall (restrictState X (rest (a.val + 1))) -
            P.H_cond Zall (restrictState X (rest a.val))) :=
          Finset.sum_le_sum fun a _ => hstep a
      _ = ∑ r ∈ Finset.range m, (P.H_cond Zall (restrictState X (rest (r + 1))) -
            P.H_cond Zall (restrictState X (rest r))) := by
          rw [Fin.sum_univ_eq_sum_range (fun r =>
            P.H_cond Zall (restrictState X (rest (r + 1))) - P.H_cond Zall (restrictState X (rest r)))]
      _ = P.H_cond Zall (restrictState X (rest m)) - P.H_cond Zall (restrictState X (rest 0)) :=
          Finset.sum_range_sub (fun r => P.H_cond Zall (restrictState X (rest r))) m
  have hrest0 : P.H_cond Zall (restrictState X (rest 0)) = P.H_cond Zall (fun ω u => X u ω) := by
    have hr0 : rest 0 = Finset.univ := by
      ext u; simp [rest, pref]
    let e0 : (∀ u : {u : V // u ∈ rest 0}, α u.1) ≃ (∀ u : V, α u) :=
      { toFun := fun f u => f ⟨u, hr0.symm ▸ Finset.mem_univ u⟩
        invFun := fun f u => f u.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simp only [FinDist.H_cond]
    have ha1 := P.H_comp_injective (fun ω => (Zall ω, restrictState X (rest 0) ω))
      (Equiv.prodCongr (Equiv.refl _) e0) (Equiv.prodCongr (Equiv.refl _) e0).injective
    have ha2 := P.H_comp_injective (restrictState X (rest 0)) e0 e0.injective
    simpa [Function.comp_def, e0, restrictState] using congrArg₂ (· - ·) ha1.symm ha2.symm
  have hle_H : P.H_cond Zall (restrictState X (rest m)) ≤ P.H Zall :=
    P.H_cond_le_H Zall (restrictState X (rest m))
  have hmi_eq : P.MI (fun ω u => X u ω) Zall = P.H Zall - P.H_cond Zall (fun ω u => X u ω) := by
    rw [P.MI_symm]
    simp only [FinDist.MI, FinDist.H_cond]
    ring
  linarith

/-- **Theorem 1b (Correlated-Noise Fractional Chromatic Bound):**
If every independent set `I` of a conflict graph `H` on `V` satisfies the order-independent
correlated-noise causal `CMI = 0` condition (`I(X_S; Z_i | X_{V \ S}) = 0` for every `i ∈ I` and
every `S ⊆ I \ {i}`), then for EVERY fractional coloring `(w_k, I_k)` of `H`,
`∑ i : V, I(X_i; Z_i | X_{-i}) ≤ (∑ k, w_k) · I(X; Z)`. -/
theorem correlated_noise_fractional_chromatic_bound {V : Type*} [Fintype V] [DecidableEq V]
    {α γ : V → Type*} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    [∀ v, Fintype (γ v)] [∀ v, DecidableEq (γ v)]
    (P : FinDist Ω) (X : ∀ v : V, Ω → α v) (Z : ∀ v : V, Ω → γ v)
    (H : SimpleGraph V)
    (hIndepCausal : ∀ (I : Finset V), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) →
      ∀ (i : V), i ∈ I →
        ∀ (S : Finset V), S ⊆ I.erase i →
          P.CMI (restrictState X S) (Z i) (restrictState X (Finset.univ \ S)) = 0)
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (I : ι → Finset V)
    (hw : ∀ k, 0 ≤ w k)
    (hI : ∀ k, ∀ u ∈ I k, ∀ v ∈ I k, ¬ H.Adj u v)
    (hcov : ∀ v : V, 1 ≤ ∑ k : ι, if v ∈ I k then w k else 0) :
    ∑ v : V, P.CMI (X v) (Z v) (minusState X v) ≤
      (∑ k : ι, w k) * P.MI (fun ω u => X u ω) (fun ω u => Z u ω) := by
  classical
  have hset_le : ∀ k : ι, ∑ v ∈ I k, P.CMI (X v) (Z v) (minusState X v) ≤
      P.MI (fun ω u => X u ω) (fun ω u => Z u ω) := by
    intro k
    let m := (I k).card
    let e : Fin m ≃ {u : V // u ∈ I k} := (Fintype.equivFinOfCardEq (Fintype.card_coe (I k))).symm
    let seq : Fin m → V := fun a => (e a).1
    have hseq_inj : Function.Injective seq := fun a b h => e.injective (Subtype.ext h)
    have hbound := correlated_noise_acyclic_cmi_le_global_mi P X Z seq hseq_inj (fun a => by
      have hsub : Finset.univ.filter (fun u => ∃ b : Fin m, b < a ∧ seq b = u) ⊆ (I k).erase (seq a) := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        obtain ⟨b, hba, rfl⟩ := hu
        exact Finset.mem_erase.mpr ⟨fun h => (ne_of_lt hba) (hseq_inj h), (e b).2⟩
      exact hIndepCausal (I k) (hI k) (seq a) (e a).2 _ hsub)
    have hsum_eq : ∑ a : Fin m, P.CMI (X (seq a)) (Z (seq a)) (minusState X (seq a)) =
        ∑ v ∈ I k, P.CMI (X v) (Z v) (minusState X v) := by
      rw [← Finset.sum_coe_sort (I k)]
      exact Fintype.sum_equiv e (fun a => P.CMI (X (seq a)) (Z (seq a)) (minusState X (seq a)))
        (fun u => P.CMI (X u.1) (Z u.1) (minusState X u.1)) (fun _ => rfl)
    linarith
  calc ∑ v : V, P.CMI (X v) (Z v) (minusState X v)
      ≤ ∑ v : V, (∑ k : ι, if v ∈ I k then w k else 0) * P.CMI (X v) (Z v) (minusState X v) := by
        refine Finset.sum_le_sum fun v _ => ?_
        have hnn := P.CMI_nonneg (X v) (Z v) (minusState X v)
        calc P.CMI (X v) (Z v) (minusState X v) = 1 * P.CMI (X v) (Z v) (minusState X v) := (one_mul _).symm
          _ ≤ (∑ k : ι, if v ∈ I k then w k else 0) * P.CMI (X v) (Z v) (minusState X v) :=
            mul_le_mul_of_nonneg_right (hcov v) hnn
    _ = ∑ k : ι, w k * ∑ v ∈ I k, P.CMI (X v) (Z v) (minusState X v) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hite : ∀ v : V, (if v ∈ I k then w k else 0) * P.CMI (X v) (Z v) (minusState X v) =
            if v ∈ I k then w k * P.CMI (X v) (Z v) (minusState X v) else 0 := fun v => by
          by_cases hv : v ∈ I k <;> simp [hv]
        simp_rw [hite, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext v; simp) fun _ _ => rfl
    _ ≤ ∑ k : ι, w k * P.MI (fun ω u => X u ω) (fun ω u => Z u ω) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hset_le k) (hw k)
    _ = (∑ k : ι, w k) * P.MI (fun ω u => X u ω) (fun ω u => Z u ω) := (Finset.sum_mul _ _ _).symm

/-- **Corollary 1b' (Correlated-Noise Coloring Bound):**
Any `c`-coloring of the conflict graph `H` gives `∑ v, I(X_v; Z_v | X_{-v}) ≤ c · I(X; Z)`
even under arbitrary correlated inputs and arbitrary correlated noise. -/
theorem correlated_noise_coloring_bound {V : Type*} [Fintype V] [DecidableEq V]
    {α γ : V → Type*} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    [∀ v, Fintype (γ v)] [∀ v, DecidableEq (γ v)]
    (P : FinDist Ω) (X : ∀ v : V, Ω → α v) (Z : ∀ v : V, Ω → γ v)
    (H : SimpleGraph V) {c : ℕ} (hcol : H.Colorable c)
    (hIndepCausal : ∀ (I : Finset V), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) →
      ∀ (i : V), i ∈ I →
        ∀ (S : Finset V), S ⊆ I.erase i →
          P.CMI (restrictState X S) (Z i) (restrictState X (Finset.univ \ S)) = 0) :
    ∑ v : V, P.CMI (X v) (Z v) (minusState X v) ≤
      (c : ℝ) * P.MI (fun ω u => X u ω) (fun ω u => Z u ω) := by
  classical
  obtain ⟨col⟩ := hcol
  let I : Fin c → Finset V := fun k => Finset.univ.filter (fun v => col v = k)
  have hbound := correlated_noise_fractional_chromatic_bound P X Z H hIndepCausal
    (fun _ : Fin c => (1 : ℝ)) I (fun _ => zero_le_one)
    (fun k u hu v hv hadj => by
      have hcu : col u = k := (Finset.mem_filter.mp hu).2
      have hcv : col v = k := (Finset.mem_filter.mp hv).2
      exact col.valid hadj (hcu.trans hcv.symm))
    (fun v => by
      have hmem : v ∈ I (col v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hsum : ∑ k : Fin c, (if v ∈ I k then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single (col v)]
        · simp [hmem]
        · intro k _ hk; simp [I, Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      linarith)
  simpa [Finset.sum_const, nsmul_eq_mul] using hbound

/-- Directed `t`-step in-reach count `r⁻_t(i) = |{u ≠ i : ReachT D t u i}|`. -/
def rMinus {V : Type} [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D]
    (t : ℕ) (i : V) : ℕ :=
  (Finset.univ.filter (fun u : V => u ≠ i ∧ ReachT D t u i)).card

private lemma reachT_succ_right {V : Type} (D : V → V → Prop) :
    ∀ (t : ℕ) (u j : V), ReachT D (t + 1) u j → ∃ w : V, ReachT D t u w ∧ D w j := by
  intro t
  induction t with
  | zero =>
    intro u j ⟨w, huw, hwr⟩
    have hwj : w = j := hwr
    subst hwj
    exact ⟨u, rfl, huw⟩
  | succ t ih =>
    intro u j ⟨x, hux, hxr⟩
    obtain ⟨w, hxw, hwj⟩ := ih x j hxr
    exact ⟨w, ⟨x, hux, hxw⟩, hwj⟩

lemma card_inReachT_le_pow {V : Type} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] {k : ℕ}
    (hindeg : ∀ v : V, (Finset.univ.filter (fun u : V => D u v)).card ≤ k)
    (t : ℕ) (j : V) :
    (Finset.univ.filter (fun u : V => ReachT D t u j)).card ≤ k ^ t := by
  induction t generalizing j with
  | zero =>
    have heq : Finset.univ.filter (fun u : V => ReachT D 0 u j) = {j} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; rfl
    rw [heq, Finset.card_singleton, pow_zero]
  | succ t ih =>
    have hsub : Finset.univ.filter (fun u : V => ReachT D (t + 1) u j) ⊆
        (Finset.univ.filter (fun w : V => D w j)).biUnion
          (fun w => Finset.univ.filter (fun u : V => ReachT D t u w)) := by
      intro u hu
      obtain ⟨w, huw, hwj⟩ := reachT_succ_right D t u j (Finset.mem_filter.mp hu).2
      exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩⟩
    calc (Finset.univ.filter (fun u : V => ReachT D (t + 1) u j)).card
        ≤ ((Finset.univ.filter (fun w : V => D w j)).biUnion
            (fun w => Finset.univ.filter (fun u : V => ReachT D t u w))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ w ∈ Finset.univ.filter (fun w : V => D w j),
            (Finset.univ.filter (fun u : V => ReachT D t u w)).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ Finset.univ.filter (fun w : V => D w j), k ^ t :=
          Finset.sum_le_sum fun w _ => ih w
      _ = (Finset.univ.filter (fun w : V => D w j)).card * k ^ t := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ k * k ^ t := Nat.mul_le_mul_right _ (hindeg j)
      _ = k ^ (t + 1) := (pow_succ' k t).symm

lemma rMinus_le_pow {V : Type} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] {k : ℕ}
    (hindeg : ∀ v : V, (Finset.univ.filter (fun u : V => D u v)).card ≤ k)
    (t : ℕ) (i : V) :
    rMinus D t i ≤ k ^ t := by
  have hsub : Finset.univ.filter (fun u : V => u ≠ i ∧ ReachT D t u i) ⊆
      Finset.univ.filter (fun u : V => ReachT D t u i) :=
    fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.2⟩
  exact (Finset.card_le_card hsub).trans (card_inReachT_le_pow D hindeg t i)

/-- **Theorem 1c (Universal Arbitrary-Correlated-Noise Directed `t`-Step Bound — Solving `CAND-2806` Open Q #3):**
For ANY finite directed graph `D` on `V`, ANY horizon `t : ℕ`, ANY finite probability distribution `P`
(with arbitrarily correlated inputs `X` and arbitrarily correlated/shared noise across outputs `Z`)
satisfying causal non-influence outside `{u : u = j ∨ ReachT D t u j}`:
`∑ i : V, I(X_i; Z_i | X_{-i}) / (1 + r⁻_t(i)) ≤ I(X; Z)`. -/
theorem correlated_noise_directed_random_perm_bound {V : Type} [Fintype V] [DecidableEq V]
    {α γ : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    [∀ v, Fintype (γ v)] [∀ v, DecidableEq (γ v)]
    (P : FinDist Ω) (D : V → V → Prop) [DecidableRel D] (t : ℕ)
    (X : ∀ v : V, Ω → α v) (Z : ∀ v : V, Ω → γ v)
    (hCausal : ∀ (j : V) (S : Finset V),
      (∀ u ∈ S, u ≠ j ∧ ¬ ReachT D t u j) →
      P.CMI (restrictState X S) (Z j) (restrictState X (Finset.univ \ S)) = 0) :
    ∑ i : V, P.CMI (X i) (Z i) (minusState X i) / (1 + (rMinus D t i : ℝ)) ≤
      P.MI (fun ω v => X v ω) (fun ω v => Z v ω) := by
  classical
  let n : ℕ := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let Si (i : V) : Finset V :=
    insert i (Finset.univ.filter (fun u : V => u ≠ i ∧ ReachT D t u i))
  let Good (i : V) (π : Equiv.Perm V) : Prop := ∀ u ∈ Si i, e (π i) ≤ e (π u)
  -- Step 1: For EVERY permutation π, the set `Gπ = {i : Good i π}` ordered by `e (π ·)` satisfies
  -- the acyclic CMI bound `∑_{i ∈ Gπ} I(X_i; Z_i | X_{-i}) ≤ I(X; Z)`!
  have hperm_bound : ∀ π : Equiv.Perm V,
      ∑ i : V, (if Good i π then P.CMI (X i) (Z i) (minusState X i) else 0) ≤
        P.MI (fun ω v => X v ω) (fun ω v => Z v ω) := by
    intro π
    let Gset : Finset V := Finset.univ.filter (fun i => Good i π)
    let m := Gset.card
    -- Order Gset strictly increasingly by `fun i => e (π i)`!
    let imgSet : Finset (Fin n) := Gset.image (fun i => e (π i))
    have himg_card : imgSet.card = m :=
      Finset.card_image_of_injective Gset (e.injective.comp π.injective)
    let ordFin : Fin m ≃o ↥imgSet := Finset.orderIsoOfFin imgSet himg_card
    let seq : Fin m → V := fun a => π.symm (e.symm (ordFin a).1)
    have hseq_inj : Function.Injective seq := fun a b h => by
      apply ordFin.injective
      apply Subtype.ext
      exact e.symm.injective (π.symm.injective h)
    have hseq_mem : ∀ a : Fin m, seq a ∈ Gset := by
      intro a
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (ordFin a).2
      have : seq a = i := by simp [seq, ← heq]
      rwa [this]
    have hseq_ord : ∀ a b : Fin m, b < a → e (π (seq b)) < e (π (seq a)) := by
      intro a b hba
      have hlt := ordFin.strictMono hba
      simpa [seq] using hlt
    have hbound := correlated_noise_acyclic_cmi_le_global_mi P X Z seq hseq_inj (fun a => by
      apply hCausal (seq a)
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨b, hba, rfl⟩ := hu
      refine ⟨fun h => (ne_of_lt hba) (hseq_inj h), ?_⟩
      intro hreach
      have hga : Good (seq a) π := (Finset.mem_filter.mp (hseq_mem a)).2
      have hne : seq b ≠ seq a := fun h => (ne_of_lt hba) (hseq_inj h)
      have hmemSi : seq b ∈ Si (seq a) :=
        Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hreach⟩)
      have hle := hga (seq b) hmemSi
      exact not_lt_of_ge hle (hseq_ord a b hba))
    have hsum_eq : ∑ a : Fin m, P.CMI (X (seq a)) (Z (seq a)) (minusState X (seq a)) =
        ∑ i : V, (if Good i π then P.CMI (X i) (Z i) (minusState X i) else 0) := by
      rw [← Finset.sum_filter]
      change ∑ a : Fin m, P.CMI (X (seq a)) (Z (seq a)) (minusState X (seq a)) =
        ∑ i ∈ Gset, P.CMI (X i) (Z i) (minusState X i)
      refine Finset.sum_bij (fun a _ => seq a) (fun a _ => hseq_mem a)
        (fun a _ b _ h => hseq_inj h) ?_ (fun _ _ => rfl)
      intro i hi
      have hmem : e (π i) ∈ imgSet := Finset.mem_image.mpr ⟨i, hi, rfl⟩
      refine ⟨ordFin.symm ⟨e (π i), hmem⟩, Finset.mem_univ _, ?_⟩
      simp [seq]
    linarith
  -- Step 2: Exact swap bijection counting `Good i π` across `Equiv.Perm V`!
  have hSi_card : ∀ i : V, (Si i).card = 1 + rMinus D t i := by
    intro i
    have hnot : i ∉ Finset.univ.filter (fun u : V => u ≠ i ∧ ReachT D t u i) := by simp
    rw [Finset.card_insert_of_notMem hnot, rMinus, Nat.add_comm]
  have hGood_count : ∀ i : V,
      (Finset.univ.filter (fun π : Equiv.Perm V => Good i π)).card * (1 + rMinus D t i) =
        Fintype.card (Equiv.Perm V) := by
    intro i
    rw [← hSi_card i, ← Fintype.card_coe (Si i)]
    have hcard_flt : (Finset.univ.filter (fun π : Equiv.Perm V => Good i π)).card =
        Fintype.card {π : Equiv.Perm V // Good i π} := (Fintype.card_subtype _).symm
    rw [hcard_flt, ← Fintype.card_prod]
    have hiSi : i ∈ Si i := Finset.mem_insert_self i _
    have hswap_mem : ∀ j ∈ Si i, ∀ u ∈ Si i, Equiv.swap i j u ∈ Si i := by
      intro j hj u hu
      by_cases hui : u = i
      · subst hui; simpa using hj
      · by_cases huj : u = j
        · subst huj; simpa using hiSi
        · rwa [Equiv.swap_apply_of_ne_of_ne hui huj]
    let minVal (σ : Equiv.Perm V) : Fin n :=
      ((Si i).image (fun u => e (σ u))).min' (Finset.Nonempty.image ⟨i, hiSi⟩ _)
    have hmin_le : ∀ (σ : Equiv.Perm V) (u : V), u ∈ Si i → minVal σ ≤ e (σ u) :=
      fun σ u hu => Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu)
    have hmin_mem : ∀ σ : Equiv.Perm V, σ.symm (e.symm (minVal σ)) ∈ Si i := by
      intro σ
      have hm := Finset.min'_mem ((Si i).image (fun u => e (σ u)))
        (Finset.Nonempty.image ⟨i, hiSi⟩ _)
      rcases Finset.mem_image.mp hm with ⟨u, hu, heq⟩
      have : σ.symm (e.symm (minVal σ)) = u := by dsimp only [minVal]; rw [← heq]; simp
      rwa [this]
    let bij : {π : Equiv.Perm V // Good i π} × ↥(Si i) ≃ Equiv.Perm V :=
      { toFun := fun ⟨⟨π, _⟩, ⟨j, _⟩⟩ => π * Equiv.swap i j
        invFun := fun σ =>
          let j := σ.symm (e.symm (minVal σ))
          (⟨σ * Equiv.swap i j, fun u hu => by
            have h1 : (σ * Equiv.swap i j) i = σ j := by simp [Equiv.Perm.mul_apply]
            have h2 : e (σ j) = minVal σ := by simp [j]
            rw [h1, h2]
            exact hmin_le σ (Equiv.swap i j u) (hswap_mem j (hmin_mem σ) u hu)⟩,
           ⟨j, hmin_mem σ⟩)
        left_inv := fun ⟨⟨π, hgood⟩, ⟨j, hj⟩⟩ => by
          have hj_eq : (π * Equiv.swap i j).symm (e.symm (minVal (π * Equiv.swap i j))) = j := by
            have hmin_eq : minVal (π * Equiv.swap i j) = e (π i) := by
              apply le_antisymm
              · have := hmin_le (π * Equiv.swap i j) j hj
                simpa [Equiv.Perm.mul_apply] using this
              · have hm := Finset.min'_mem ((Si i).image (fun u => e ((π * Equiv.swap i j) u)))
                  (Finset.Nonempty.image ⟨i, hiSi⟩ _)
                rcases Finset.mem_image.mp hm with ⟨u, hu, heq⟩
                dsimp only [minVal]
                rw [← heq]
                exact hgood (Equiv.swap i j u) (hswap_mem j hj u hu)
            rw [hmin_eq]
            simp only [Equiv.symm_apply_apply]
            rw [Equiv.symm_apply_eq]
            simp [Equiv.Perm.mul_apply]
          apply Prod.ext
          · apply Subtype.ext
            dsimp
            rw [hj_eq, mul_assoc, Equiv.swap_mul_self, mul_one]
          · exact Subtype.ext hj_eq
        right_inv := fun σ => by
          dsimp
          rw [mul_assoc, Equiv.swap_mul_self, mul_one] }
    exact Fintype.card_congr bij
  -- Step 3: Average `hperm_bound` over all `π ∈ Equiv.Perm V`!
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm V) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm V)
  have hsum_all :
      (Fintype.card (Equiv.Perm V) : ℝ) *
        (∑ i : V, P.CMI (X i) (Z i) (minusState X i) / (1 + (rMinus D t i : ℝ))) ≤
      (Fintype.card (Equiv.Perm V) : ℝ) * P.MI (fun ω v => X v ω) (fun ω v => Z v ω) := by
    have hlhs :
        (Fintype.card (Equiv.Perm V) : ℝ) *
          (∑ i : V, P.CMI (X i) (Z i) (minusState X i) / (1 + (rMinus D t i : ℝ))) =
        ∑ π : Equiv.Perm V,
          ∑ i : V, (if Good i π then P.CMI (X i) (Z i) (minusState X i) else 0) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcnt : ((Finset.univ.filter (fun π : Equiv.Perm V => Good i π)).card : ℝ) *
          (1 + (rMinus D t i : ℝ)) = (Fintype.card (Equiv.Perm V) : ℝ) := by
        exact_mod_cast hGood_count i
      have hden_pos : (0 : ℝ) < 1 + (rMinus D t i : ℝ) := by positivity
      have hsum_i : ∑ π : Equiv.Perm V, (if Good i π then P.CMI (X i) (Z i) (minusState X i) else 0) =
          ((Finset.univ.filter (fun π : Equiv.Perm V => Good i π)).card : ℝ) *
            P.CMI (X i) (Z i) (minusState X i) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_i, ← hcnt]
      field_simp [ne_of_gt hden_pos]
    rw [hlhs]
    calc ∑ π : Equiv.Perm V, ∑ i : V, (if Good i π then P.CMI (X i) (Z i) (minusState X i) else 0)
        ≤ ∑ _π : Equiv.Perm V, P.MI (fun ω v => X v ω) (fun ω v => Z v ω) :=
          Finset.sum_le_sum fun π _ => hperm_bound π
      _ = (Fintype.card (Equiv.Perm V) : ℝ) * P.MI (fun ω v => X v ω) (fun ω v => Z v ω) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_mul_le_mul_left hsum_all hperm_pos

/-- **Theorem 1d (Correlated-Noise Directed Max-Indegree `t`-Step Bound):**
Under max in-degree `≤ k`, `∑ i, I(X_i; Z_i | X_{-i}) ≤ (1 + k^t) · I(X; Z)` for arbitrary correlated noise! -/
theorem correlated_noise_directed_max_indeg_bound {V : Type} [Fintype V] [DecidableEq V]
    {α γ : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    [∀ v, Fintype (γ v)] [∀ v, DecidableEq (γ v)]
    (P : FinDist Ω) (D : V → V → Prop) [DecidableRel D] {k : ℕ}
    (hindeg : ∀ v : V, (Finset.univ.filter (fun u : V => D u v)).card ≤ k)
    (t : ℕ) (X : ∀ v : V, Ω → α v) (Z : ∀ v : V, Ω → γ v)
    (hCausal : ∀ (j : V) (S : Finset V),
      (∀ u ∈ S, u ≠ j ∧ ¬ ReachT D t u j) →
      P.CMI (restrictState X S) (Z j) (restrictState X (Finset.univ \ S)) = 0) :
    ∑ i : V, P.CMI (X i) (Z i) (minusState X i) ≤
      (1 + (k : ℝ) ^ t) * P.MI (fun ω v => X v ω) (fun ω v => Z v ω) := by
  have hbase := correlated_noise_directed_random_perm_bound P D t X Z hCausal
  have hden_pos : (0 : ℝ) < 1 + (k : ℝ) ^ t := by positivity
  have hle : ∑ i : V, P.CMI (X i) (Z i) (minusState X i) / (1 + (k : ℝ) ^ t) ≤
      ∑ i : V, P.CMI (X i) (Z i) (minusState X i) / (1 + (rMinus D t i : ℝ)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hnn := P.CMI_nonneg (X i) (Z i) (minusState X i)
    have hr : (rMinus D t i : ℝ) ≤ (k : ℝ) ^ t := by exact_mod_cast rMinus_le_pow D hindeg t i
    exact div_le_div_of_nonneg_left hnn (by positivity) (by linarith)
  have hcomb : (∑ i : V, P.CMI (X i) (Z i) (minusState X i)) / (1 + (k : ℝ) ^ t) ≤
      P.MI (fun ω v => X v ω) (fun ω v => Z v ω) := by
    rw [Finset.sum_div]; exact le_trans hle hbase
  exact (div_le_iff₀ hden_pos).mp hcomb |> fun h => by linarith

end CorrelatedNoiseLaws

/-! ## Section 2: 4-Tick Feit–Higman Generalized Pentagon Obstruction (`Δ = 5q²`) -/

section FeitHigmanPentagonObstruction

open scoped Matrix

private lemma not_sq_eq_five_mul_sq : ∀ (b a : ℕ), b ≠ 0 → a ^ 2 ≠ 5 * b ^ 2 := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro a hb heq
    have hp5 : Nat.Prime 5 := by decide
    have h5a : 5 ∣ a := hp5.dvd_of_dvd_pow ⟨b ^ 2, heq⟩
    obtain ⟨a', rfl⟩ := h5a
    have hb5 : 5 ∣ b ^ 2 := ⟨a' ^ 2, by nlinarith⟩
    have h5b : 5 ∣ b := hp5.dvd_of_dvd_pow hb5
    obtain ⟨b', rfl⟩ := h5b
    have hb'pos : 0 < b' := by omega
    exact ih b' (by omega) a' (by omega) (by nlinarith)

/-- **Theorem 2a (Feit–Higman Generalized Pentagon Spectral Obstruction, `Δ = 5q²`):**
For EVERY `q ≥ 2`, there is NO simple graph `G` on `1 + q + q² + q³ + q⁴` vertices whose
adjacency matrix `A` satisfies the generalized-pentagon collinearity equation
`A² = (q² + q - 1)I + (q - 2)A + J` (equivalently: `q(q + 1)`-regular, adjacent pairs have
`q - 1` common neighbors, non-adjacent pairs have `1` common neighbor). -/
theorem no_thick_generalized_pentagon {P : Type} [Fintype P] [DecidableEq P]
    (G : SimpleGraph P) [DecidableRel G.Adj] {q : ℕ} (hq : 2 ≤ q)
    (hcard : Fintype.card P = 1 + q + q ^ 2 + q ^ 3 + q ^ 4)
    (hreg : ∀ u : P, G.degree u = q * (q + 1))
    (hadj_cn : ∀ u v : P, G.Adj u v →
      (Finset.univ.filter (fun w : P => G.Adj u w ∧ G.Adj v w)).card = q - 1)
    (hnonadj_cn : ∀ u v : P, u ≠ v → ¬ G.Adj u v →
      (Finset.univ.filter (fun w : P => G.Adj u w ∧ G.Adj v w)).card = 1) :
    False := by
  classical
  let A : Matrix P P ℝ := Matrix.of (fun u v => if G.Adj u v then (1 : ℝ) else 0)
  let J : Matrix P P ℝ := Matrix.of (fun _ _ => (1 : ℝ))
  have hA_symm : ∀ u v : P, A v u = A u v := fun u v => by
    simp only [A, Matrix.of_apply]
    by_cases h : G.Adj u v
    · simp [h, h.symm]
    · have h' : ¬ G.Adj v u := fun h1 => h h1.symm
      simp [h, h']
  have hA_herm : A.IsHermitian := by
    ext u v; simp only [Matrix.conjTranspose_apply, star_trivial]; exact hA_symm u v
  have htrace_A : A.trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, A, Matrix.of_apply]
    exact Finset.sum_eq_zero fun v _ => by simp
  have hA2 : A * A = ((q : ℝ) ^ 2 + (q : ℝ) - 1) • (1 : Matrix P P ℝ) +
      ((q : ℝ) - 2) • A + J := by
    ext u v
    simp only [Matrix.mul_apply, A, J, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul]
    have hsum : (∑ w : P, (if G.Adj u w then (1 : ℝ) else 0) * (if G.Adj w v then 1 else 0)) =
        ((Finset.univ.filter (fun w : P => G.Adj u w ∧ G.Adj v w)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj v w
      · simp [h1, h2, h2.symm]
      · have : ¬ G.Adj w v := fun h => h2 h.symm
        simp [h1, h2, this]
      · simp [h1]
      · simp [h1]
    rw [hsum]
    by_cases huv : u = v
    · subst huv
      have hf : Finset.univ.filter (fun w : P => G.Adj u w ∧ G.Adj u w) = G.neighborFinset u := by
        ext w; simp [G.mem_neighborFinset]
      rw [hf, ← SimpleGraph.degree, hreg u]
      simp only [↓reduceIte, SimpleGraph.irrefl, mul_one, mul_zero, add_zero]
      push_cast; ring
    · by_cases hadj : G.Adj u v
      · rw [hadj_cn u v hadj]
        simp only [huv, ↓reduceIte, hadj, mul_zero, zero_add, mul_one]
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; ring
      · rw [hnonadj_cn u v huv hadj]
        simp [huv, hadj]
  let ones : P → ℝ := fun _ => 1
  have hAones : A *ᵥ ones = ((q : ℝ) * ((q : ℝ) + 1)) • ones := by
    ext u
    simp only [Matrix.mulVec, dotProduct, A, ones, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    have : (∑ w : P, if G.Adj u w then (1 : ℝ) else 0) = ((G.neighborFinset u).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => by simp
      ext w; simp [G.mem_neighborFinset]
    rw [this, ← SimpleGraph.degree, hreg u]; push_cast; ring
  let lam : P → ℝ := hA_herm.eigenvalues
  let vec : P → (P → ℝ) := fun i => ⇑(hA_herm.eigenvectorBasis i)
  let s : P → ℝ := fun i => ∑ u : P, vec i u
  have hvec_eig : ∀ i : P, A *ᵥ vec i = (lam i) • vec i := fun i => by
    simpa [lam, vec] using hA_herm.mulVec_eigenvectorBasis i
  have hvec_ne : ∀ i : P, vec i ≠ 0 := fun i h => by
    have hnorm := hA_herm.eigenvectorBasis.orthonormal.1 i
    have hzero : hA_herm.eigenvectorBasis i = 0 := by ext u; exact congrFun h u
    rw [hzero, norm_zero] at hnorm; norm_num at hnorm
  have hks : ∀ i : P, ((q : ℝ) * ((q : ℝ) + 1)) * s i = lam i * s i := fun i => by
    have h1 : dotProduct (A *ᵥ ones) (vec i) = ((q : ℝ) * ((q : ℝ) + 1)) * s i := by
      rw [hAones]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, ones, mul_one, s, Finset.mul_sum]
    have h2 : dotProduct (A *ᵥ ones) (vec i) = dotProduct ones (A *ᵥ vec i) := by
      simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        rw [hA_symm]; ring
    have h3 : dotProduct ones (A *ᵥ vec i) = lam i * s i := by
      rw [hvec_eig i]
      simp only [dotProduct, ones, Pi.smul_apply, smul_eq_mul, one_mul, s, Finset.mul_sum]
    linarith
  have hA2vec : ∀ i : P, (lam i ^ 2) • vec i =
      ((q : ℝ) ^ 2 + (q : ℝ) - 1) • vec i + ((q : ℝ) - 2) • ((lam i) • vec i) + (s i) • ones := fun i => by
    have hL : (A * A) *ᵥ vec i = (lam i ^ 2) • vec i := by
      rw [← Matrix.mulVec_mulVec, hvec_eig i, Matrix.mulVec_smul, hvec_eig i, smul_smul, sq]
    have hR : (((q : ℝ) ^ 2 + (q : ℝ) - 1) • (1 : Matrix P P ℝ) + ((q : ℝ) - 2) • A + J) *ᵥ vec i =
        ((q : ℝ) ^ 2 + (q : ℝ) - 1) • vec i + ((q : ℝ) - 2) • ((lam i) • vec i) + (s i) • ones := by
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.smul_mulVec, hvec_eig i]
      congr 1
      ext u
      simp only [Matrix.mulVec, dotProduct, J, Matrix.of_apply, one_mul, Pi.smul_apply, smul_eq_mul,
        ones, mul_one, s]
    rw [← hL, hA2, hR]
  -- Every eigenvector with `s i = 0` obeys `(2 * lam i - (q - 2))^2 = 5 * q^2`!
  have hquad_zero : ∀ i : P, s i = 0 → (2 * lam i - ((q : ℝ) - 2)) ^ 2 = 5 * (q : ℝ) ^ 2 := by
    intro i hsi
    have h := hA2vec i
    rw [hsi, zero_smul, add_zero] at h
    have hex : ∃ u : P, vec i u ≠ 0 := by
      by_contra hall; push Not at hall; exact hvec_ne i (funext hall)
    obtain ⟨u, hu⟩ := hex
    have hval := congrFun h u
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hval
    have hpoly : lam i ^ 2 = (q : ℝ) ^ 2 + (q : ℝ) - 1 + ((q : ℝ) - 2) * lam i := by
      apply mul_right_cancel₀ hu
      linarith
    nlinarith
  -- At most ONE eigenvector i can have s i ≠ 0 (since s i ≠ 0 ⇒ lam i = q*(q+1) and then vec i ∥ ones)!
  -- Even better: directly show there is a UNIQUE i₀ with s i₀ ≠ 0 (via ∑ (s i)^2 = |P| and collinearity with ones)!
  have hperron_collin : ∀ i : P, s i ≠ 0 →
      lam i = (q : ℝ) * ((q : ℝ) + 1) ∧
      ∃ c : ℝ, c ≠ 0 ∧ vec i = c • ones := by
    intro i hsi
    have hlam : lam i = (q : ℝ) * ((q : ℝ) + 1) := by
      have := hks i
      have hmul : (lam i - (q : ℝ) * ((q : ℝ) + 1)) * s i = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h1 | h2
      · linarith
      · exact absurd h2 hsi
    refine ⟨hlam, ?_⟩
    have h := hA2vec i
    rw [hlam] at h
    -- Note ((q*(q+1))^2 - (q^2 + q - 1) - (q - 2)*(q*(q+1))) = q^4 + q^3 + q^2 + q + 1 = |P| > 0!
    have hcoeff : ((q : ℝ) * ((q : ℝ) + 1)) ^ 2 - ((q : ℝ) ^ 2 + (q : ℝ) - 1) -
        ((q : ℝ) - 2) * ((q : ℝ) * ((q : ℝ) + 1)) = (Fintype.card P : ℝ) := by
      rw [hcard]; push_cast; ring
    have hNpos : (0 : ℝ) < (Fintype.card P : ℝ) := by rw [hcard]; positivity
    refine ⟨s i / (Fintype.card P : ℝ), div_ne_zero hsi (ne_of_gt hNpos), ?_⟩
    ext u
    have hu := congrFun h u
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one] at hu ⊢
    have heq : (Fintype.card P : ℝ) * vec i u = s i := by
      rw [← hcoeff]; linarith
    exact (eq_div_iff (ne_of_gt hNpos)).mpr (by linarith)
  -- Since the eigenvectorBasis is orthonormal, at most ONE i can be a nonzero scalar multiple of `ones`!
  have huniq_s : ∃! i₀ : P, s i₀ ≠ 0 := by
    have hex : ∃ i₀ : P, s i₀ ≠ 0 := by
      by_contra hall; push Not at hall
      -- Express ones in the orthonormal basis; every inner product ⟨vec i, ones⟩ = s i = 0 ⇒ ones = 0!
      have hones_zero : (WithLp.toLp 2 ones : EuclideanSpace ℝ P) = 0 := by
        have hrepr := hA_herm.eigenvectorBasis.sum_repr' (WithLp.toLp 2 ones)
        rw [← hrepr]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hip : inner ℝ (hA_herm.eigenvectorBasis i) (WithLp.toLp 2 ones) = s i := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, ones, one_mul]
          rfl
        rw [hip, hall i, zero_smul]
      have hPne : Nonempty P := Fintype.card_pos_iff.mp (by rw [hcard]; positivity)
      obtain ⟨u₀⟩ := hPne
      have := congrArg (fun v : EuclideanSpace ℝ P => v u₀) hones_zero
      simp [ones] at this
    obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨i₀, hi₀, fun i hi => ?_⟩
    by_contra hne
    obtain ⟨_, c₀, hc₀, hvec₀⟩ := hperron_collin i₀ hi₀
    obtain ⟨_, c, hc, hvec⟩ := hperron_collin i hi
    have horth : inner ℝ (hA_herm.eigenvectorBasis i) (hA_herm.eigenvectorBasis i₀) = 0 :=
      hA_herm.eigenvectorBasis.orthonormal.2 hne
    have hip : inner ℝ (hA_herm.eigenvectorBasis i) (hA_herm.eigenvectorBasis i₀) =
        c * c₀ * (Fintype.card P : ℝ) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
      have hcongr : ∑ u : P, (hA_herm.eigenvectorBasis i₀ u) * (hA_herm.eigenvectorBasis i u) =
          ∑ _u : P, (c * c₀) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have h1 : hA_herm.eigenvectorBasis i₀ u = c₀ := by simpa [vec, ones] using congrFun hvec₀ u
        have h2 : hA_herm.eigenvectorBasis i u = c := by simpa [vec, ones] using congrFun hvec u
        rw [h1, h2]; ring
      rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hNpos : (0 : ℝ) < (Fintype.card P : ℝ) := by rw [hcard]; positivity
    have hprod_ne : c * c₀ * (Fintype.card P : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hc hc₀) (ne_of_gt hNpos)
    exact hprod_ne (hip.symm.trans horth)
  obtain ⟨i₀, hi₀, hi₀_uniq⟩ := huniq_s
  have hlam_i₀ : lam i₀ = (q : ℝ) * ((q : ℝ) + 1) := (hperron_collin i₀ hi₀).1
  -- Partition `Finset.univ.erase i₀` into `+q√5` and `-q√5` eigenvalues of `2 * lam i - (q - 2)`!
  let posSet : Finset P := (Finset.univ.erase i₀).filter (fun i => 0 ≤ 2 * lam i - ((q : ℝ) - 2))
  let negSet : Finset P := (Finset.univ.erase i₀).filter (fun i => ¬ 0 ≤ 2 * lam i - ((q : ℝ) - 2))
  have hpos_val : ∀ i ∈ posSet, 2 * lam i - ((q : ℝ) - 2) = (q : ℝ) * Real.sqrt 5 := by
    intro i hi
    have hne : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1
    have hsi : s i = 0 := by by_contra h; exact hne (hi₀_uniq i h)
    have hsq := hquad_zero i hsi
    have hnn : 0 ≤ 2 * lam i - ((q : ℝ) - 2) := (Finset.mem_filter.mp hi).2
    have hsq2 : ((q : ℝ) * Real.sqrt 5) ^ 2 = 5 * (q : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
    nlinarith [show 0 ≤ (q : ℝ) * Real.sqrt 5 by positivity]
  have hneg_val : ∀ i ∈ negSet, 2 * lam i - ((q : ℝ) - 2) = -((q : ℝ) * Real.sqrt 5) := by
    intro i hi
    have hne : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1
    have hsi : s i = 0 := by by_contra h; exact hne (hi₀_uniq i h)
    have hsq := hquad_zero i hsi
    have hlt : 2 * lam i - ((q : ℝ) - 2) < 0 := not_le.mp (Finset.mem_filter.mp hi).2
    have hsq2 : ((q : ℝ) * Real.sqrt 5) ^ 2 = 5 * (q : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
    nlinarith [show 0 ≤ (q : ℝ) * Real.sqrt 5 by positivity]
  -- Trace identity: ∑ i : P, lam i = A.trace = 0!
  have hsum_lam : ∑ i : P, lam i = 0 := by
    have ht := hA_herm.trace_eq_sum_eigenvalues
    rw [htrace_A] at ht
    simpa [lam] using ht.symm
  -- Compute ∑_{i ≠ i₀} (2 * lam i - (q - 2)) BOTH ways!
  have hsum_part : ∑ i ∈ Finset.univ.erase i₀, (2 * lam i - ((q : ℝ) - 2)) =
      (((posSet.card : ℤ) - (negSet.card : ℤ) : ℤ) : ℝ) * ((q : ℝ) * Real.sqrt 5) := by
    have hunion : Finset.univ.erase i₀ = posSet ∪ negSet := by
      ext i; simp only [posSet, negSet, Finset.mem_union, Finset.mem_filter]
      by_cases h : 0 ≤ 2 * lam i - ((q : ℝ) - 2) <;> simp [h]
    have hdisj : Disjoint posSet negSet := by
      rw [Finset.disjoint_left]
      intro i hp hn
      exact (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hp).2
    rw [hunion, Finset.sum_union hdisj,
        Finset.sum_congr rfl hpos_val, Finset.sum_congr rfl hneg_val,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    push_cast; ring
  have hsum_trace : ∑ i ∈ Finset.univ.erase i₀, (2 * lam i - ((q : ℝ) - 2)) =
      -((2 * ((q : ℝ) * ((q : ℝ) + 1)) + ((q : ℝ) - 2) * ((q : ℝ) + (q : ℝ) ^ 2 + (q : ℝ) ^ 3 + (q : ℝ) ^ 4))) := by
    have hlam_rest : ∑ i ∈ Finset.univ.erase i₀, lam i = -((q : ℝ) * ((q : ℝ) + 1)) := by
      have hsplit := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ i₀)
      rw [hsum_lam, hlam_i₀] at hsplit; linarith
    have hcard_er : (Finset.univ.erase i₀).card = q + q ^ 2 + q ^ 3 + q ^ 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]; omega
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hlam_rest, Finset.sum_const, hcard_er, nsmul_eq_mul]
    push_cast; ring
  let S_nat : ℕ := 2 * q * (q + 1) + (q - 2) * (q + q ^ 2 + q ^ 3 + q ^ 4)
  have hS_pos : 0 < S_nat := by dsimp [S_nat]; positivity
  let diff_nat : ℕ := ((posSet.card : ℤ) - (negSet.card : ℤ)).natAbs
  have hS_cast : (S_nat : ℝ) =
      2 * ((q : ℝ) * ((q : ℝ) + 1)) + ((q : ℝ) - 2) * ((q : ℝ) + (q : ℝ) ^ 2 + (q : ℝ) ^ 3 + (q : ℝ) ^ 4) := by
    simp only [S_nat, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 2 ≤ q),
      Nat.cast_ofNat]
    ring
  have hsq_real : (S_nat : ℝ) ^ 2 = 5 * ((diff_nat * q : ℕ) : ℝ) ^ 2 := by
    have heq : -((S_nat : ℝ)) =
        (((posSet.card : ℤ) - (negSet.card : ℤ) : ℤ) : ℝ) * ((q : ℝ) * Real.sqrt 5) := by
      rw [hS_cast]; linarith [hsum_trace, hsum_part]
    have hsq1 : (S_nat : ℝ) ^ 2 =
        ((((posSet.card : ℤ) - (negSet.card : ℤ) : ℤ) : ℝ) ^ 2) * ((q : ℝ) ^ 2 * 5) := by
      have := congrArg (fun x : ℝ => x ^ 2) heq
      simp only [neg_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at this
      linarith
    have hdiff_sq : ((((posSet.card : ℤ) - (negSet.card : ℤ) : ℤ) : ℝ) ^ 2) = (diff_nat : ℝ) ^ 2 := by
      dsimp [diff_nat]
      have hz : ((posSet.card : ℤ) - (negSet.card : ℤ)) ^ 2 =
          (((posSet.card : ℤ) - (negSet.card : ℤ)).natAbs : ℤ) ^ 2 := (Int.natAbs_sq _).symm
      have hcast := congrArg (fun z : ℤ => (z : ℝ)) hz
      rw [Int.cast_pow, Int.cast_pow, Int.cast_natCast] at hcast
      exact hcast
    rw [hsq1, hdiff_sq]; push_cast; ring
  have hsq_nat : S_nat ^ 2 = 5 * (diff_nat * q) ^ 2 := by exact_mod_cast hsq_real
  have hdnz : diff_nat * q ≠ 0 := by
    intro h0; rw [h0] at hsq_nat; simp at hsq_nat; omega
  exact not_sq_eq_five_mul_sq (diff_nat * q) S_nat hdnz hsq_nat

/-- 4-tick bipartite conflict graph on the point set `P` of a bipartite incidence graph `Inc : P → L → Prop`:
two distinct points `u ≠ v` conflict if they are at bipartite distance `2` or `4` (i.e. share a line,
or are connected by a 2-line chain `u - ℓ₁ - w - ℓ₂ - v`). -/
def fourTickConflict {P L : Type*} (Inc : P → L → Prop) : SimpleGraph P where
  Adj u v := u ≠ v ∧
    ((∃ ℓ : L, Inc u ℓ ∧ Inc v ℓ) ∨
     (∃ ℓ₁ ℓ₂ : L, ∃ w : P, Inc u ℓ₁ ∧ Inc w ℓ₁ ∧ Inc w ℓ₂ ∧ Inc v ℓ₂))
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hne, ⟨ℓ, hu, hv⟩ | ⟨ℓ₁, ℓ₂, w, h1, h2, h3, h4⟩⟩
    · exact ⟨hne.symm, Or.inl ⟨ℓ, hv, hu⟩⟩
    · exact ⟨hne.symm, Or.inr ⟨ℓ₂, ℓ₁, w, h4, h3, h2, h1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Theorem 2b (4-Tick Reciprocal Feit–Higman Obstruction & Strict Tree-Ceiling Deficit):**
For EVERY bipartite incidence structure `(P, L, Inc)` where every point has degree `≤ q + 1`
and every line has degree `≤ q + 1` (`q ≥ 2`):
1. The 4-tick conflict graph `fourTickConflict Inc` has max degree `≤ d₄ := q + q² + q³ + q⁴`;
2. `fourTickConflict Inc` contains NO `(d₄ + 1)`-clique (any `(d₄ + 1)`-clique forces a thick
   generalized pentagon, refuted by `no_thick_generalized_pentagon`!);
3. By Brooks' theorem (`d₄ ≥ 30 ≥ 3`), `fourTickConflict Inc` is `d₄`-colorable;
4. Therefore EVERY correlated-noise 4-tick reciprocal network on `(P, L, Inc)` strictly fails
   the 4-tick tree ceiling `1 + q + q² + q³ + q⁴`:
   `∑ p : P, I(X_p; Z_p | X_{-p}) ≤ (q + q² + q³ + q⁴) · I(X; Z)`. -/
theorem four_tick_reciprocal_feit_higman_obstruction {P L : Type}
    [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
    (Inc : P → L → Prop) [DecidableRel Inc] {q : ℕ} (hq : 2 ≤ q)
    (hpdeg : ∀ p : P, (Finset.univ.filter (fun ℓ : L => Inc p ℓ)).card ≤ q + 1)
    (hldeg : ∀ ℓ : L, (Finset.univ.filter (fun p : P => Inc p ℓ)).card ≤ q + 1) :
    (fourTickConflict Inc).Colorable (q + q ^ 2 + q ^ 3 + q ^ 4) := by
  classical
  let H := fourTickConflict Inc
  let d4 : ℕ := q + q ^ 2 + q ^ 3 + q ^ 4
  have hd4_ge3 : 3 ≤ d4 := by dsimp [d4]; nlinarith
  -- Step 1: Bound `H.degree u ≤ d4` via explicit non-backtracking 2-step & 4-step neighborhood cover!
  let L_of (u : P) : Finset L := Finset.univ.filter (fun ℓ => Inc u ℓ)
  let P_of (ℓ : L) : Finset P := Finset.univ.filter (fun p => Inc p ℓ)
  let N2 (u : P) : Finset P := (L_of u).biUnion (fun ℓ => (P_of ℓ).erase u)
  let N4 (u : P) : Finset P :=
    (L_of u).biUnion (fun ℓ₁ =>
      ((P_of ℓ₁).erase u).biUnion (fun w =>
        ((L_of w).erase ℓ₁).biUnion (fun ℓ₂ =>
          ((P_of ℓ₂).erase w).erase u)))
  have hN2_card : ∀ u : P, (N2 u).card ≤ q * (q + 1) := by
    intro u
    calc (N2 u).card ≤ ∑ ℓ ∈ L_of u, ((P_of ℓ).erase u).card := Finset.card_biUnion_le
      _ ≤ ∑ _ℓ ∈ L_of u, q := Finset.sum_le_sum fun ℓ hℓ => by
          have hu : u ∈ P_of ℓ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hℓ).2⟩
          have hP : (P_of ℓ).card ≤ q + 1 := hldeg ℓ
          rw [Finset.card_erase_of_mem hu]; omega
      _ = (L_of u).card * q := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (q + 1) * q := Nat.mul_le_mul_right q (hpdeg u)
      _ = q * (q + 1) := mul_comm _ _
  have hN4_card : ∀ u : P, (N4 u).card ≤ (q + 1) * q ^ 3 := by
    intro u
    calc (N4 u).card
        ≤ ∑ ℓ₁ ∈ L_of u, (((P_of ℓ₁).erase u).biUnion (fun w =>
            ((L_of w).erase ℓ₁).biUnion (fun ℓ₂ => ((P_of ℓ₂).erase w).erase u))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ ℓ₁ ∈ L_of u, ∑ w ∈ (P_of ℓ₁).erase u,
            (((L_of w).erase ℓ₁).biUnion (fun ℓ₂ => ((P_of ℓ₂).erase w).erase u)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ ℓ₁ ∈ L_of u, ∑ w ∈ (P_of ℓ₁).erase u, ∑ ℓ₂ ∈ (L_of w).erase ℓ₁,
            (((P_of ℓ₂).erase w).erase u).card :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ ℓ₁ ∈ L_of u, ∑ w ∈ (P_of ℓ₁).erase u, ∑ _ℓ₂ ∈ (L_of w).erase ℓ₁, q := by
          refine Finset.sum_le_sum fun ℓ₁ _ => Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun ℓ₂ hℓ₂ => ?_
          have hw : w ∈ P_of ℓ₂ := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_erase.mp hℓ₂).2).2⟩
          have hP : (P_of ℓ₂).card ≤ q + 1 := hldeg ℓ₂
          calc (((P_of ℓ₂).erase w).erase u).card ≤ ((P_of ℓ₂).erase w).card := Finset.card_erase_le
            _ ≤ q := by rw [Finset.card_erase_of_mem hw]; omega
      _ ≤ ∑ ℓ₁ ∈ L_of u, ∑ _w ∈ (P_of ℓ₁).erase u, q * q := by
          refine Finset.sum_le_sum fun ℓ₁ _ => Finset.sum_le_sum fun w hw => ?_
          rw [Finset.sum_const, smul_eq_mul]
          have hℓ₁ : ℓ₁ ∈ L_of w := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2⟩
          have hL : (L_of w).card ≤ q + 1 := hpdeg w
          have hle : ((L_of w).erase ℓ₁).card ≤ q := by rw [Finset.card_erase_of_mem hℓ₁]; omega
          exact Nat.mul_le_mul_right q hle
      _ ≤ ∑ _ℓ₁ ∈ L_of u, q * (q * q) := by
          refine Finset.sum_le_sum fun ℓ₁ hℓ₁ => ?_
          rw [Finset.sum_const, smul_eq_mul]
          have hu : u ∈ P_of ℓ₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hℓ₁).2⟩
          have hP : (P_of ℓ₁).card ≤ q + 1 := hldeg ℓ₁
          have hle : ((P_of ℓ₁).erase u).card ≤ q := by rw [Finset.card_erase_of_mem hu]; omega
          exact Nat.mul_le_mul_right (q * q) hle
      _ = (L_of u).card * (q * (q * q)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (q + 1) * q ^ 3 := by
          have : q * (q * q) = q ^ 3 := by ring
          rw [this]; exact Nat.mul_le_mul_right _ (hpdeg u)
  have hnbhd_eq : ∀ u : P, H.neighborFinset u ⊆ N2 u ∪ N4 u := by
    intro u v hv
    rcases (H.mem_neighborFinset u v).mp hv with ⟨hne, ⟨ℓ, hu, hv'⟩ | ⟨ℓ₁, ℓ₂, w, h1, h2, h3, h4⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
         Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'⟩⟩⟩)
    · by_cases hw1 : w = u
      · subst hw1
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨ℓ₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩,
           Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩⟩⟩)
      · by_cases hw2 : w = v
        · subst hw2
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨ℓ₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
             Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩⟩)
        · by_cases hℓ : ℓ₂ = ℓ₁
          · subst hℓ
            exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨ℓ₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
               Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩⟩⟩)
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨ℓ₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
               Finset.mem_biUnion.mpr ⟨w, Finset.mem_erase.mpr ⟨hw1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩,
                 Finset.mem_biUnion.mpr ⟨ℓ₂, Finset.mem_erase.mpr ⟨hℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩⟩,
                   Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_erase.mpr ⟨Ne.symm hw2,
                     Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩⟩⟩⟩⟩⟩)
  have hdeg_le : ∀ u : P, H.degree u ≤ d4 := fun u => by
    have hsum : q * (q + 1) + (q + 1) * q ^ 3 = d4 := by dsimp [d4]; ring
    calc H.degree u = (H.neighborFinset u).card := rfl
      _ ≤ (N2 u ∪ N4 u).card := Finset.card_le_card (hnbhd_eq u)
      _ ≤ (N2 u).card + (N4 u).card := Finset.card_union_le _ _
      _ ≤ q * (q + 1) + (q + 1) * q ^ 3 := Nat.add_le_add (hN2_card u) (hN4_card u)
      _ = d4 := hsum
  -- Step 2: Apply Brooks' theorem by proving H contains NO (d4 + 1)-clique!
  apply brooks_theorem H hd4_ge3 hdeg_le
  rintro ⟨S, hScard, hSclique⟩
  -- Every u ∈ S has `S.erase u ⊆ H.neighborFinset u ⊆ N2 u ∪ N4 u` with `(S.erase u).card = d4`!
  -- Hence EVERY inequality in the tree-counting chain for EVERY u ∈ S is an EXACT EQUALITY!
  have htight : ∀ u ∈ S,
      H.neighborFinset u = S.erase u ∧
      N2 u ∪ N4 u = S.erase u ∧
      Disjoint (N2 u) (N4 u) ∧
      (N2 u).card = q * (q + 1) ∧
      (N4 u).card = (q + 1) * q ^ 3 := by
    intro u hu
    have hsub1 : S.erase u ⊆ H.neighborFinset u := fun v hv =>
      (H.mem_neighborFinset u v).mpr (hSclique u hu v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1.symm)
    have hsub2 : H.neighborFinset u ⊆ N2 u ∪ N4 u := hnbhd_eq u
    have hc1 : (S.erase u).card = d4 := by rw [Finset.card_erase_of_mem hu, hScard]; omega
    have hsum : q * (q + 1) + (q + 1) * q ^ 3 = d4 := by dsimp [d4]; ring
    have hc_u : (N2 u ∪ N4 u).card ≤ d4 := by
      calc (N2 u ∪ N4 u).card ≤ (N2 u).card + (N4 u).card := Finset.card_union_le _ _
        _ ≤ q * (q + 1) + (q + 1) * q ^ 3 := Nat.add_le_add (hN2_card u) (hN4_card u)
        _ = d4 := hsum
    have heq2 : H.neighborFinset u = S.erase u :=
      (Finset.eq_of_subset_of_card_le hsub1 (by rw [hc1]; exact hdeg_le u)).symm
    have heq3 : N2 u ∪ N4 u = S.erase u :=
      (Finset.eq_of_subset_of_card_le (hsub1.trans hsub2) (by rw [hc1]; exact hc_u)).symm
    have hN2_le := hN2_card u
    have hN4_le := hN4_card u
    have hcard_un : (N2 u ∪ N4 u).card = d4 := by rw [heq3, hc1]
    have hcard_add : (N2 u).card + (N4 u).card = d4 := by
      have := Finset.card_union_le (N2 u) (N4 u); omega
    have hdisj : Disjoint (N2 u) (N4 u) := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
      have := Finset.card_union_add_card_inter (N2 u) (N4 u)
      omega
    exact ⟨heq2, heq3, hdisj, by omega, by omega⟩
  -- From `(N2 u).card = q * (q + 1)` and `(N4 u).card = (q + 1) * q^3`, extract the exact local tree structure for u ∈ S!
  have hline_disj : ∀ u ∈ S,
      (L_of u).card = q + 1 ∧
      (∀ ℓ ∈ L_of u, (P_of ℓ).card = q + 1) ∧
      (∀ ℓ₁ ∈ L_of u, ∀ ℓ₂ ∈ L_of u, ℓ₁ ≠ ℓ₂ → Disjoint ((P_of ℓ₁).erase u) ((P_of ℓ₂).erase u)) := by
    intro u hu
    have hN2eq : (N2 u).card = q * (q + 1) := (htight u hu).2.2.2.1
    have hstep1 : (N2 u).card ≤ ∑ ℓ ∈ L_of u, ((P_of ℓ).erase u).card := Finset.card_biUnion_le
    have hstep2 : ∑ ℓ ∈ L_of u, ((P_of ℓ).erase u).card ≤ ∑ _ℓ ∈ L_of u, q :=
      Finset.sum_le_sum fun ℓ hℓ => by
        have hmem : u ∈ P_of ℓ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hℓ).2⟩
        have hP : (P_of ℓ).card ≤ q + 1 := hldeg ℓ
        rw [Finset.card_erase_of_mem hmem]; omega
    have hstep3 : ∑ _ℓ ∈ L_of u, q = (L_of u).card * q := by rw [Finset.sum_const, smul_eq_mul]
    have hstep4 : (L_of u).card * q ≤ (q + 1) * q := Nat.mul_le_mul_right q (hpdeg u)
    have hLcard : (L_of u).card = q + 1 := by
      have hmul_eq : (L_of u).card * q = (q + 1) * q := by linarith
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) hmul_eq
    have hsum_eq : ∑ ℓ ∈ L_of u, ((P_of ℓ).erase u).card = ∑ _ℓ ∈ L_of u, q := by linarith
    have hPcard : ∀ ℓ ∈ L_of u, (P_of ℓ).card = q + 1 := by
      intro ℓ hℓ
      have hterm : ((P_of ℓ).erase u).card = q := by
        by_contra hne
        have hmem : u ∈ P_of ℓ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hℓ).2⟩
        have hP : (P_of ℓ).card ≤ q + 1 := hldeg ℓ
        have hlt : ((P_of ℓ).erase u).card < q := by rw [Finset.card_erase_of_mem hmem] at hne ⊢; omega
        have hsum_lt : ∑ ℓ' ∈ L_of u, ((P_of ℓ').erase u).card < ∑ _ℓ' ∈ L_of u, q :=
          Finset.sum_lt_sum
            (fun ℓ' hℓ' => by
              have hm' : u ∈ P_of ℓ' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hℓ').2⟩
              have hP' : (P_of ℓ').card ≤ q + 1 := hldeg ℓ'
              rw [Finset.card_erase_of_mem hm']; omega)
            ⟨ℓ, hℓ, hlt⟩
        omega
      have hmem : u ∈ P_of ℓ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hℓ).2⟩
      have hpos : 1 ≤ (P_of ℓ).card := Finset.card_pos.mpr ⟨u, hmem⟩
      rw [Finset.card_erase_of_mem hmem] at hterm; omega
    have hdisj : ∀ ℓ₁ ∈ L_of u, ∀ ℓ₂ ∈ L_of u, ℓ₁ ≠ ℓ₂ →
        Disjoint ((P_of ℓ₁).erase u) ((P_of ℓ₂).erase u) := by
      intro ℓ₁ h1 ℓ₂ h2 hne
      by_contra hnd
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨w, hw1, hw2⟩ := hnd
      have hsub : N2 u ⊆ ((L_of u).erase ℓ₂).biUnion (fun ℓ => (P_of ℓ).erase u) ∪
          (((P_of ℓ₂).erase u).erase w) := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨ℓ, hℓ, hxℓ⟩
        by_cases hℓ2 : ℓ = ℓ₂
        · subst hℓ2
          by_cases hxw : x = w
          · subst hxw
            exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨ℓ₁, Finset.mem_erase.mpr ⟨hne, h1⟩, hw1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxw, hxℓ⟩)
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_erase.mpr ⟨hℓ2, hℓ⟩, hxℓ⟩)
      have hlt : (N2 u).card < ∑ ℓ ∈ L_of u, ((P_of ℓ).erase u).card := by
        calc (N2 u).card
            ≤ (((L_of u).erase ℓ₂).biUnion (fun ℓ => (P_of ℓ).erase u)).card +
                (((P_of ℓ₂).erase u).erase w).card :=
              (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          _ ≤ (∑ ℓ ∈ (L_of u).erase ℓ₂, ((P_of ℓ).erase u).card) +
                (((P_of ℓ₂).erase u).erase w).card :=
              Nat.add_le_add_right Finset.card_biUnion_le _
          _ < (∑ ℓ ∈ (L_of u).erase ℓ₂, ((P_of ℓ).erase u).card) + ((P_of ℓ₂).erase u).card :=
              Nat.add_lt_add_left (Finset.card_erase_lt_of_mem hw2) _
          _ = ∑ ℓ ∈ L_of u, ((P_of ℓ).erase u).card := Finset.sum_erase_add _ _ h2
      linarith
    exact ⟨hLcard, hPcard, hdisj⟩
  -- Similarly, from `(N4 u).card = (q + 1) * q^3`, NO two distinct length-4 walks from `u ∈ S` reach the same endpoint!
  have hN4_unique : ∀ u ∈ S, ∀ ℓ₁ ∈ L_of u, ∀ ℓ₁' ∈ L_of u, ∀ w ∈ (P_of ℓ₁).erase u, ∀ w' ∈ (P_of ℓ₁').erase u,
      ∀ ℓ₂ ∈ (L_of w).erase ℓ₁, ∀ ℓ₂' ∈ (L_of w').erase ℓ₁',
      ∀ v ∈ ((P_of ℓ₂).erase w).erase u, v ∈ ((P_of ℓ₂').erase w').erase u → w = w' := by
    intro u hu ℓ₁ hℓ₁ ℓ₁' hℓ₁' w hw w' hw' ℓ₂ hℓ₂ ℓ₂' hℓ₂' v hv hv'
    by_contra hne_w
    -- Count total distinct triples `(ℓ₁, w, ℓ₂)` over the tree: at most `(q+1) * q * q`, each contributing ≤ q elements,
    -- and `(ℓ₁, w, ℓ₂) ≠ (ℓ₁', w', ℓ₂')` share `v`, forcing `(N4 u).card < (q + 1) * q^3`!
    let Triples : Finset (L × P × L) :=
      Finset.univ.filter (fun t =>
        t.1 ∈ L_of u ∧ t.2.1 ∈ (P_of t.1).erase u ∧ t.2.2 ∈ (L_of t.2.1).erase t.1)
    let t1 : L × P × L := (ℓ₁, w, ℓ₂)
    let t2 : L × P × L := (ℓ₁', w', ℓ₂')
    have ht1 : t1 ∈ Triples := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ₁, hw, hℓ₂⟩
    have ht2 : t2 ∈ Triples := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ₁', hw', hℓ₂'⟩
    have htne : t1 ≠ t2 := fun h => hne_w (congrArg (fun x : L × P × L => x.2.1) h)
    let fiber (t : L × P × L) : Finset P := ((P_of t.2.2).erase t.2.1).erase u
    have hN4_sub : N4 u ⊆ Triples.biUnion fiber := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨a1, ha1, hx1⟩
      rcases Finset.mem_biUnion.mp hx1 with ⟨b, hb, hx2⟩
      rcases Finset.mem_biUnion.mp hx2 with ⟨a2, ha2, hx3⟩
      exact Finset.mem_biUnion.mpr ⟨(a1, b, a2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1, hb, ha2⟩, hx3⟩
    have hN4_sub2 : N4 u ⊆ (Triples.erase t2).biUnion fiber ∪ ((fiber t2).erase v) := by
      intro x hx
      rcases Finset.mem_biUnion.mp (hN4_sub hx) with ⟨t, ht, hxt⟩
      by_cases hteq : t = t2
      · subst hteq
        by_cases hxv : x = v
        · subst hxv
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t1, Finset.mem_erase.mpr ⟨htne, ht1⟩, hv⟩)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxv, hxt⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_erase.mpr ⟨hteq, ht⟩, hxt⟩)
    have hTriples_card : Triples.card ≤ (q + 1) * q ^ 2 := by
      have hbi : Triples ⊆ (L_of u).biUnion (fun a1 =>
          ((P_of a1).erase u).biUnion (fun b =>
            ((L_of b).erase a1).image (fun a2 => (a1, b, a2)))) := by
        intro ⟨a1, b, a2⟩ ht
        rcases (Finset.mem_filter.mp ht).2 with ⟨h1, h2, h3⟩
        exact Finset.mem_biUnion.mpr ⟨a1, h1, Finset.mem_biUnion.mpr ⟨b, h2,
          Finset.mem_image.mpr ⟨a2, h3, rfl⟩⟩⟩
      calc Triples.card
          ≤ ∑ a1 ∈ L_of u, (((P_of a1).erase u).biUnion (fun b =>
              ((L_of b).erase a1).image (fun a2 => (a1, b, a2)))).card :=
            (Finset.card_le_card hbi).trans Finset.card_biUnion_le
        _ ≤ ∑ a1 ∈ L_of u, ∑ b ∈ (P_of a1).erase u, (((L_of b).erase a1).image (fun a2 => (a1, b, a2))).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ a1 ∈ L_of u, ∑ b ∈ (P_of a1).erase u, ((L_of b).erase a1).card :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ ≤ ∑ a1 ∈ L_of u, ∑ _b ∈ (P_of a1).erase u, q :=
            Finset.sum_le_sum fun a1 _ => Finset.sum_le_sum fun b hb => by
              have hmem : a1 ∈ L_of b := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2⟩
              have hL : (L_of b).card ≤ q + 1 := hpdeg b
              rw [Finset.card_erase_of_mem hmem]; omega
        _ ≤ ∑ _a1 ∈ L_of u, q * q :=
            Finset.sum_le_sum fun a1 ha1 => by
              rw [Finset.sum_const, smul_eq_mul]
              have hmem : u ∈ P_of a1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha1).2⟩
              have hP : (P_of a1).card ≤ q + 1 := hldeg a1
              have : ((P_of a1).erase u).card ≤ q := by rw [Finset.card_erase_of_mem hmem]; omega
              exact Nat.mul_le_mul_right q this
        _ = (L_of u).card * (q * q) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (q + 1) * q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (hpdeg u)
    have hfib_le : ∀ t ∈ Triples, (fiber t).card ≤ q := by
      intro ⟨a1, b, a2⟩ ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨_, _, h3⟩
      have hb : b ∈ P_of a2 := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_erase.mp h3).2).2⟩
      have hP : (P_of a2).card ≤ q + 1 := hldeg a2
      calc (fiber (a1, b, a2)).card ≤ ((P_of a2).erase b).card := Finset.card_erase_le
        _ ≤ q := by rw [Finset.card_erase_of_mem hb]; omega
    have hN4_lt : (N4 u).card < (q + 1) * q ^ 3 := by
      calc (N4 u).card
          ≤ ((Triples.erase t2).biUnion fiber).card + ((fiber t2).erase v).card :=
            (Finset.card_le_card hN4_sub2).trans (Finset.card_union_le _ _)
        _ ≤ (∑ t ∈ Triples.erase t2, (fiber t).card) + ((fiber t2).erase v).card :=
            Nat.add_le_add_right Finset.card_biUnion_le _
        _ < (∑ t ∈ Triples.erase t2, (fiber t).card) + (fiber t2).card :=
            Nat.add_lt_add_left (Finset.card_erase_lt_of_mem hv') _
        _ = ∑ t ∈ Triples, (fiber t).card := Finset.sum_erase_add _ _ ht2
        _ ≤ ∑ _t ∈ Triples, q := Finset.sum_le_sum hfib_le
        _ = Triples.card * q := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (q + 1) * q ^ 2 * q := Nat.mul_le_mul_right q hTriples_card
        _ = (q + 1) * q ^ 3 := by ring
    have hN4_eq := (htight u hu).2.2.2.2
    omega
  -- Step 3: Build the collinearity graph `Gcol` on `↥S` and verify ALL generalized pentagon hypotheses!
  let Gcol : SimpleGraph ↥S :=
    { Adj := fun u v => u ≠ v ∧ ∃ ℓ : L, Inc u.1 ℓ ∧ Inc v.1 ℓ
      symm := ⟨fun _ _ ⟨hne, ℓ, h1, h2⟩ => ⟨hne.symm, ℓ, h2, h1⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hS_card_coe : Fintype.card ↥S = 1 + q + q ^ 2 + q ^ 3 + q ^ 4 := by
    rw [Fintype.card_coe, hScard]; dsimp [d4]; ring
  -- Every `u ∈ S` has `N2 u ⊆ S`, so `Gcol.degree u = (N2 u).card = q * (q + 1)`!
  have hN2_sub_S : ∀ u ∈ S, N2 u ⊆ S := by
    intro u hu x hx
    have hmem : x ∈ S.erase u := by
      rw [← (htight u hu).2.1]; exact Finset.mem_union_left _ hx
    exact (Finset.mem_erase.mp hmem).2
  have hGcol_deg : ∀ u : ↥S, Gcol.degree u = q * (q + 1) := by
    intro ⟨u, hu⟩
    have hbij : (Gcol.neighborFinset ⟨u, hu⟩).card = (N2 u).card := by
      refine Finset.card_bij (fun v _ => v.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro ⟨v, hv⟩ hmem
        rcases (Gcol.mem_neighborFinset ⟨u, hu⟩ ⟨v, hv⟩).mp hmem with ⟨hne, ℓ, h1, h2⟩
        exact Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
          Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩⟩
      · intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨ℓ, hℓ, hvℓ⟩
        have hvS : v ∈ S := hN2_sub_S u hu hv
        refine ⟨⟨v, hvS⟩, (Gcol.mem_neighborFinset ⟨u, hu⟩ ⟨v, hvS⟩).mpr ?_, rfl⟩
        exact ⟨fun h => (Finset.mem_erase.mp hvℓ).1 (congrArg Subtype.val h.symm),
          ℓ, (Finset.mem_filter.mp hℓ).2, (Finset.mem_filter.mp (Finset.mem_erase.mp hvℓ).2).2⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hbij, (htight u hu).2.2.2.1]
  -- Adjacent pairs in `Gcol` have EXACTLY `q - 1` common neighbors (the other `q - 1` points on their unique line)!
  have hGcol_adj_cn : ∀ u v : ↥S, Gcol.Adj u v →
      (Finset.univ.filter (fun w : ↥S => Gcol.Adj u w ∧ Gcol.Adj v w)).card = q - 1 := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ ⟨hne, ℓ, h1, h2⟩
    have hne_val : u ≠ v := fun h => hne (Subtype.ext h)
    have hℓ_u : ℓ ∈ L_of u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    have hbij : (Finset.univ.filter (fun w : ↥S => Gcol.Adj ⟨u, hu⟩ w ∧ Gcol.Adj ⟨v, hv⟩ w)).card =
        (((P_of ℓ).erase u).erase v).card := by
      refine Finset.card_bij (fun w _ => w.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro ⟨w, hw⟩ hmem
        rcases (Finset.mem_filter.mp hmem).2 with ⟨⟨huw, ℓ₁, hu1, hw1⟩, ⟨hvw, ℓ₂, hv2, hw2⟩⟩
        have hwu : w ≠ u := fun h => huw (Subtype.ext h.symm)
        have hwv : w ≠ v := fun h => hvw (Subtype.ext h.symm)
        -- Must have `ℓ₁ = ℓ` (else if `ℓ₁ ≠ ℓ` then `ℓ₂ ≠ ℓ₁` since `v ∈ P_of ℓ ∩ P_of ℓ₁` contradicts `hline_disj`,
        -- giving a length-4 walk `u - ℓ₁ - w - ℓ₂ - v` so `v ∈ N4 u ∩ N2 u`, contradicting `Disjoint (N2 u) (N4 u)`!)
        have hℓ₁_eq : ℓ₁ = ℓ := by
          by_contra hne_ℓ₁
          have hℓ₂_ne : ℓ₂ ≠ ℓ₁ := by
            intro heq; subst heq
            have hd := (hline_disj u hu).2.2 ℓ hℓ_u ℓ₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩) (Ne.symm hne_ℓ₁)
            exact Finset.disjoint_left.mp hd
              (Finset.mem_erase.mpr ⟨hne_val.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩)
              (Finset.mem_erase.mpr ⟨hne_val.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩⟩)
          have hvN2 : v ∈ N2 u := Finset.mem_biUnion.mpr ⟨ℓ, hℓ_u,
            Finset.mem_erase.mpr ⟨hne_val.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩⟩
          have hvN4 : v ∈ N4 u := Finset.mem_biUnion.mpr
            ⟨ℓ₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩,
             Finset.mem_biUnion.mpr ⟨w, Finset.mem_erase.mpr ⟨hwu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩⟩,
               Finset.mem_biUnion.mpr ⟨ℓ₂, Finset.mem_erase.mpr ⟨hℓ₂_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2⟩⟩,
                 Finset.mem_erase.mpr ⟨hne_val.symm, Finset.mem_erase.mpr ⟨hwv.symm,
                   Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩⟩⟩⟩⟩⟩
          exact Finset.disjoint_left.mp (htight u hu).2.2.1 hvN2 hvN4
        subst hℓ₁_eq
        exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩⟩⟩
      · intro w hw
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        have hw1 := Finset.mem_erase.mp (Finset.mem_erase.mp hw).2
        have hwu : w ≠ u := hw1.1
        have hwInc : Inc w ℓ := (Finset.mem_filter.mp hw1.2).2
        have hwN2 : w ∈ N2 u := Finset.mem_biUnion.mpr ⟨ℓ, hℓ_u, Finset.mem_erase.mpr ⟨hwu, hw1.2⟩⟩
        have hwS : w ∈ S := hN2_sub_S u hu hwN2
        refine ⟨⟨w, hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨fun h => hwu (congrArg Subtype.val h.symm), ℓ, h1, hwInc⟩,
          ⟨fun h => hwv (congrArg Subtype.val h.symm), ℓ, h2, hwInc⟩⟩, rfl⟩
    rw [hbij]
    have huP : u ∈ P_of ℓ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    have hvP : v ∈ (P_of ℓ).erase u := Finset.mem_erase.mpr ⟨hne_val.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
    rw [Finset.card_erase_of_mem hvP, Finset.card_erase_of_mem huP, (hline_disj u hu).2.1 ℓ hℓ_u]
    omega
  -- Non-adjacent distinct pairs in `Gcol` have a UNIQUE common neighbor (since `v ∈ N4 u` and `hN4_unique`)!
  have hGcol_nonadj_cn : ∀ u v : ↥S, u ≠ v → ¬ Gcol.Adj u v →
      (Finset.univ.filter (fun w : ↥S => Gcol.Adj u w ∧ Gcol.Adj v w)).card = 1 := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ hne hnonadj
    have hne_val : u ≠ v := fun h => hne (Subtype.ext h)
    have hv_not_N2 : v ∉ N2 u := by
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨ℓ, hℓ, hvℓ⟩
      exact hnonadj ⟨hne, ℓ, (Finset.mem_filter.mp hℓ).2, (Finset.mem_filter.mp (Finset.mem_erase.mp hvℓ).2).2⟩
    have hv_in_N4 : v ∈ N4 u := by
      have hmem : v ∈ N2 u ∪ N4 u := by
        rw [(htight u hu).2.1]; exact Finset.mem_erase.mpr ⟨hne_val.symm, hv⟩
      exact (Finset.mem_union.mp hmem).resolve_left hv_not_N2
    rcases Finset.mem_biUnion.mp hv_in_N4 with ⟨ℓ₁, hℓ₁, hv1⟩
    rcases Finset.mem_biUnion.mp hv1 with ⟨w₀, hw₀, hv2⟩
    rcases Finset.mem_biUnion.mp hv2 with ⟨ℓ₂, hℓ₂, hv3⟩
    have hw₀S : w₀ ∈ S := hN2_sub_S u hu (Finset.mem_biUnion.mpr ⟨ℓ₁, hℓ₁, hw₀⟩)
    have hw₀_cn : Gcol.Adj ⟨u, hu⟩ ⟨w₀, hw₀S⟩ ∧ Gcol.Adj ⟨v, hv⟩ ⟨w₀, hw₀S⟩ := by
      refine ⟨⟨fun h => (Finset.mem_erase.mp hw₀).1 (congrArg Subtype.val h.symm), ℓ₁,
          (Finset.mem_filter.mp hℓ₁).2, (Finset.mem_filter.mp (Finset.mem_erase.mp hw₀).2).2⟩,
        ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hv3).2).1 (congrArg Subtype.val h), ℓ₂,
          (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv3).2).2).2,
          (Finset.mem_filter.mp (Finset.mem_erase.mp hℓ₂).2).2⟩⟩
    have hsing : Finset.univ.filter (fun w : ↥S => Gcol.Adj ⟨u, hu⟩ w ∧ Gcol.Adj ⟨v, hv⟩ w) = {⟨w₀, hw₀S⟩} := by
      ext ⟨w, hw⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨huw, m₁, hu1, hw1⟩, ⟨hvw, m₂, hv2', hw2⟩⟩
        have hwu : w ≠ u := fun h => huw (Subtype.ext h.symm)
        have hwv : w ≠ v := fun h => hvw (Subtype.ext h.symm)
        have hm_ne : m₂ ≠ m₁ := by
          intro heq; subst heq; exact hnonadj ⟨hne, m₂, hu1, hv2'⟩
        have hw_eq : w = w₀ := hN4_unique u hu m₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩)
          ℓ₁ hℓ₁ w (Finset.mem_erase.mpr ⟨hwu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩⟩)
          w₀ hw₀ m₂ (Finset.mem_erase.mpr ⟨hm_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2⟩⟩)
          ℓ₂ hℓ₂ v
          (Finset.mem_erase.mpr ⟨hne_val.symm, Finset.mem_erase.mpr ⟨hwv.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2'⟩⟩⟩)
          hv3
        exact Subtype.ext hw_eq
      · intro heq; rw [heq]; exact hw₀_cn
    rw [hsing, Finset.card_singleton]
  exact no_thick_generalized_pentagon Gcol hq hS_card_coe hGcol_deg hGcol_adj_cn hGcol_nonadj_cn

/-- **Corollary 2c (Strict Tree-Ceiling Deficit for Correlated-Noise 4-Tick Reciprocal Networks):**
For ANY bipartite incidence graph `(P, L, Inc)` of max point/line degree `≤ q + 1` (`q ≥ 2`) and ANY
correlated-noise 4-tick causal protocol on `P`,
`∑ p : P, I(X_p; Z_p | X_{-p}) ≤ (q + q² + q³ + q⁴) · I(X; Z)`. -/
theorem four_tick_correlated_noise_ceiling_deficit {Ω P L : Type}
    [Fintype Ω] [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
    (Inc : P → L → Prop) [DecidableRel Inc] {q : ℕ} (hq : 2 ≤ q)
    (hpdeg : ∀ p : P, (Finset.univ.filter (fun ℓ : L => Inc p ℓ)).card ≤ q + 1)
    (hldeg : ∀ ℓ : L, (Finset.univ.filter (fun p : P => Inc p ℓ)).card ≤ q + 1)
    {α γ : P → Type} [∀ p, Fintype (α p)] [∀ p, DecidableEq (α p)]
    [∀ p, Fintype (γ p)] [∀ p, DecidableEq (γ p)]
    (Pdist : FinDist Ω) (X : ∀ p : P, Ω → α p) (Z : ∀ p : P, Ω → γ p)
    (hIndepCausal : ∀ (I : Finset P), (∀ u ∈ I, ∀ v ∈ I, ¬ (fourTickConflict Inc).Adj u v) →
      ∀ (i : P), i ∈ I →
        ∀ (S : Finset P), S ⊆ I.erase i →
          Pdist.CMI (restrictState X S) (Z i) (restrictState X (Finset.univ \ S)) = 0) :
    ∑ p : P, Pdist.CMI (X p) (Z p) (minusState X p) ≤
      ((q + q ^ 2 + q ^ 3 + q ^ 4 : ℕ) : ℝ) *
        Pdist.MI (fun ω u => X u ω) (fun ω u => Z u ω) :=
  correlated_noise_coloring_bound Pdist X Z (fourTickConflict Inc)
    (four_tick_reciprocal_feit_higman_obstruction Inc hq hpdeg hldeg) hIndepCausal

end FeitHigmanPentagonObstruction

/-! ## Section 3: Generalized Polygon Polynomials, Arithmetic Resonance & Symplectic `W(2)` Witness -/

section GeneralizedPolygonResonance

open scoped Matrix

/-- **Theorem 3a (Generalized Quadrangle `GQ(q, q)` Polynomial & Exact Modulus Resonance):**
1. For any generalized quadrangle collinearity matrix `A` satisfying
   `A² = (q² - 1)I - 2A + (q + 1)J`, the point-incidence operator `M = (q + 1)I + A` satisfies
   `M² = 2q M + (q + 1) J` (equivalently `M² = 2q(q + 1)I + 2q A + (q + 1)J`);
2. Exact arithmetic resonance law: for ALL `q ≥ 1` and ALL `m ≥ 1`,
   `(m ∣ 2 * q ∧ Nat.Coprime (q + 1) m) ↔ m ∣ q * Nat.gcd 2 q`!
   (Doubling the admissible modulus for every even `q`, e.g., `ZMod 4` at `q = 2`!) -/
theorem generalized_quadrangle_polynomial_and_resonance {P : Type*} [Fintype P] [DecidableEq P]
    {q : ℕ} (A : Matrix P P ℤ)
    (hA2 : A * A = ((q : ℤ) ^ 2 - 1) • (1 : Matrix P P ℤ) - (2 : ℤ) • A +
        ((q : ℤ) + 1) • Matrix.of (fun _ _ => (1 : ℤ))) :
    let J : Matrix P P ℤ := Matrix.of (fun _ _ => (1 : ℤ))
    let M : Matrix P P ℤ := ((q : ℤ) + 1) • (1 : Matrix P P ℤ) + A
    M * M = (2 * (q : ℤ)) • M + ((q : ℤ) + 1) • J ∧
    (∀ m : ℕ, (m ∣ 2 * q ∧ Nat.Coprime (q + 1) m) ↔ m ∣ q * Nat.gcd 2 q) := by
  dsimp only
  constructor
  · ext u v
    have h2 := congrFun (congrFun hA2 u) v
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul] at h2 ⊢
    linarith
  · intro m
    have hcop_q1 : Nat.Coprime (q + 1) q := by simp
    rcases Nat.even_or_odd q with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · -- q = 2r (even): gcd(2, 2r) = 2, so q * gcd(2, q) = 2 * q, and q + 1 = 2r + 1 is odd!
      have hgcd : Nat.gcd 2 (r + r) = 2 := by
        rw [← two_mul]; exact Nat.gcd_eq_left ⟨r, rfl⟩
      rw [hgcd, mul_comm (r + r) 2]
      constructor
      · exact And.left
      · intro hdiv
        refine ⟨hdiv, ?_⟩
        have hcop2 : Nat.Coprime (r + r + 1) 2 := by
          rw [Nat.coprime_two_right, ← two_mul]; exact Nat.odd_iff.mpr (by omega)
        have hcop_prod : Nat.Coprime (r + r + 1) (2 * (r + r)) := hcop2.mul_right hcop_q1
        exact hcop_prod.coprime_dvd_right hdiv
    · -- q = 2r + 1 (odd): gcd(2, 2r+1) = 1, so q * gcd(2, q) = q, and 2 ∣ q + 1!
      have hgcd : Nat.gcd 2 (2 * r + 1) = 1 := by
        rw [Nat.gcd_comm]; exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
      rw [hgcd, mul_one]
      constructor
      · rintro ⟨hdiv, hcop⟩
        have hcop2m : Nat.Coprime 2 m :=
          (hcop.coprime_dvd_left ⟨r + 1, by ring⟩)
        exact (hcop2m.symm.dvd_of_dvd_mul_left hdiv)
      · intro hdiv
        exact ⟨dvd_mul_of_dvd_right hdiv 2, hcop_q1.coprime_dvd_right hdiv⟩

/-- **Theorem 3b (Generalized Hexagon `GH(q, q)` Cubic Identity & Exact Modulus Resonance):**
1. For any generalized hexagon collinearity distance matrices `(A₁, A₂, A₃)` obeying
   `I + A₁ + A₂ + A₃ = J`, `A₁² = q(q + 1)I + (q - 1)A₁ + A₂`, and
   `A₁ A₂ = q² A₁ + (q - 1)A₂ + (q + 1)A₃`, the point-incidence operator `M = (q + 1)I + A₁` satisfies
   - `M³ = (q + 1)J + q(q + 1)(5q + 4)I + q(9q + 4)A₁ + 4q A₂`, and
   - `M³ - 4q M² + 3q² M = (q + 1) J`;
2. Exact arithmetic resonance law: for ALL `q ≥ 1` and ALL `m ≥ 1`,
   `(m ∣ 4 * q ∧ m ∣ q * (9 * q + 4) ∧ m ∣ q * (q + 1) * (5 * q + 4) ∧ Nat.Coprime (q + 1) m) ↔ m ∣ q * Nat.gcd 4 q`!
   (Doubles for `q ≡ 2 (mod 4)` and QUADRUPLES for `4 ∣ q`!) -/
theorem generalized_hexagon_polynomial_and_resonance {P : Type*} [Fintype P] [DecidableEq P]
    {q : ℕ} (A₁ A₂ A₃ : Matrix P P ℤ)
    (hpart : (1 : Matrix P P ℤ) + A₁ + A₂ + A₃ = Matrix.of (fun _ _ => (1 : ℤ)))
    (hA1sq : A₁ * A₁ = ((q : ℤ) * ((q : ℤ) + 1)) • (1 : Matrix P P ℤ) + ((q : ℤ) - 1) • A₁ + A₂)
    (hA1A2 : A₁ * A₂ = ((q : ℤ) ^ 2) • A₁ + ((q : ℤ) - 1) • A₂ + ((q : ℤ) + 1) • A₃) :
    let J : Matrix P P ℤ := Matrix.of (fun _ _ => (1 : ℤ))
    let M : Matrix P P ℤ := ((q : ℤ) + 1) • (1 : Matrix P P ℤ) + A₁
    M * M * M = ((q : ℤ) + 1) • J +
        ((q : ℤ) * ((q : ℤ) + 1) * (5 * (q : ℤ) + 4)) • (1 : Matrix P P ℤ) +
        ((q : ℤ) * (9 * (q : ℤ) + 4)) • A₁ + (4 * (q : ℤ)) • A₂ ∧
    M * M * M - (4 * (q : ℤ)) • (M * M) + (3 * (q : ℤ) ^ 2) • M = ((q : ℤ) + 1) • J ∧
    (∀ m : ℕ,
      (m ∣ 4 * q ∧ m ∣ q * (9 * q + 4) ∧ m ∣ q * (q + 1) * (5 * q + 4) ∧ Nat.Coprime (q + 1) m) ↔
      m ∣ q * Nat.gcd 4 q) := by
  dsimp only
  let J : Matrix P P ℤ := Matrix.of (fun _ _ => (1 : ℤ))
  let M : Matrix P P ℤ := ((q : ℤ) + 1) • (1 : Matrix P P ℤ) + A₁
  have hM2 : M * M = (2 * (q : ℤ) ^ 2 + 3 * (q : ℤ) + 1) • (1 : Matrix P P ℤ) +
      (3 * (q : ℤ) + 1) • A₁ + A₂ := by
    ext u v
    have h1 := congrFun (congrFun hA1sq u) v
    simp only [M, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at h1 ⊢
    linarith
  have hM3 : M * M * M = ((q : ℤ) + 1) • J +
      ((q : ℤ) * ((q : ℤ) + 1) * (5 * (q : ℤ) + 4)) • (1 : Matrix P P ℤ) +
      ((q : ℤ) * (9 * (q : ℤ) + 4)) • A₁ + (4 * (q : ℤ)) • A₂ := by
    have hA2A1 : A₂ * A₁ = ((q : ℤ) ^ 2) • A₁ + ((q : ℤ) - 1) • A₂ + ((q : ℤ) + 1) • A₃ := by
      --Wait: A₂ = A₁^2 - q(q+1)I - (q-1)A₁ commutes with A₁!
      have hcomm : A₂ * A₁ = A₁ * A₂ := by
        have hA2eq : A₂ = A₁ * A₁ - ((q : ℤ) * ((q : ℤ) + 1)) • (1 : Matrix P P ℤ) - ((q : ℤ) - 1) • A₁ := by
          ext u v; have h1 := congrFun (congrFun hA1sq u) v
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h1 ⊢
          linarith
        rw [hA2eq]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      rw [hcomm, hA1A2]
    rw [hM2]
    calc ((2 * (q : ℤ) ^ 2 + 3 * (q : ℤ) + 1) • (1 : Matrix P P ℤ) + (3 * (q : ℤ) + 1) • A₁ + A₂) *
            (((q : ℤ) + 1) • (1 : Matrix P P ℤ) + A₁)
        = ((2 * (q : ℤ) ^ 2 + 3 * (q : ℤ) + 1) * ((q : ℤ) + 1)) • (1 : Matrix P P ℤ) +
          ((3 * (q : ℤ) + 1) * ((q : ℤ) + 1) + (2 * (q : ℤ) ^ 2 + 3 * (q : ℤ) + 1)) • A₁ +
          ((q : ℤ) + 1) • A₂ + (3 * (q : ℤ) + 1) • (A₁ * A₁) + A₂ * A₁ := by
            ext u v
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
              smul_eq_mul]
            ring
      _ = ((q : ℤ) + 1) • J + ((q : ℤ) * ((q : ℤ) + 1) * (5 * (q : ℤ) + 4)) • (1 : Matrix P P ℤ) +
          ((q : ℤ) * (9 * (q : ℤ) + 4)) • A₁ + (4 * (q : ℤ)) • A₂ := by
            rw [hA1sq, hA2A1]
            ext u v
            have hp := congrFun (congrFun hpart u) v
            simp only [J, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
              smul_eq_mul] at hp ⊢
            nlinarith
  have hcubic : M * M * M - (4 * (q : ℤ)) • (M * M) + (3 * (q : ℤ) ^ 2) • M = ((q : ℤ) + 1) • J := by
    rw [hM3, hM2]
    ext u v
    simp only [M, J, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul]
    ring
  refine ⟨hM3, hcubic, fun m => ?_⟩
  have hcop_q1 : Nat.Coprime (q + 1) q := by simp
  -- Split by `q % 4 ∈ {0, 1, 2, 3}`!
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · -- q = 4r: gcd(4, q) = 4, q + 1 is odd!
    obtain ⟨r, rfl⟩ : ∃ r, q = 4 * r := ⟨q / 4, by omega⟩
    have hgcd : Nat.gcd 4 (4 * r) = 4 := Nat.gcd_eq_left ⟨r, rfl⟩
    rw [hgcd, mul_comm (4 * r) 4]
    constructor
    · exact fun h => h.1
    · intro hdiv
      have hcop4 : Nat.Coprime (4 * r + 1) 4 := by
        have h2 : Nat.Coprime (4 * r + 1) 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
        rw [show (4 : ℕ) = 2 * 2 by norm_num]; exact h2.mul_right h2
      have hcop_all : Nat.Coprime (4 * r + 1) (4 * (4 * r)) := hcop4.mul_right hcop_q1
      refine ⟨hdiv, dvd_trans hdiv ⟨9 * r + 1, by ring⟩,
        dvd_trans hdiv ⟨(4 * r + 1) * (5 * r + 1), by ring⟩,
        hcop_all.coprime_dvd_right hdiv⟩
  · -- q = 4r + 1 (odd): gcd(4, q) = 1, 2 ∣ q + 1!
    obtain ⟨r, rfl⟩ : ∃ r, q = 4 * r + 1 := ⟨q / 4, by omega⟩
    have hgcd : Nat.gcd 4 (4 * r + 1) = 1 := by
      have h2 : Nat.Coprime 2 (4 * r + 1) := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
      change Nat.Coprime 4 (4 * r + 1)
      rw [show (4 : ℕ) = 2 * 2 by norm_num]; exact h2.mul_left h2
    rw [hgcd, mul_one]
    constructor
    · rintro ⟨hdiv, _, _, hcop⟩
      have h2m : Nat.Coprime 2 m := hcop.coprime_dvd_left ⟨2 * r + 1, by ring⟩
      have h4m : Nat.Coprime 4 m := by rw [show (4 : ℕ) = 2 * 2 by norm_num]; exact h2m.mul_left h2m
      exact h4m.symm.dvd_of_dvd_mul_left hdiv
    · intro hdiv
      exact ⟨dvd_mul_of_dvd_right hdiv 4, dvd_mul_of_dvd_left hdiv _,
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv _) _,
        hcop_q1.coprime_dvd_right hdiv⟩
  · -- q = 4r + 2: gcd(4, q) = 2, so q * gcd(4, q) = 2 * q!
    obtain ⟨r, rfl⟩ : ∃ r, q = 4 * r + 2 := ⟨q / 4, by omega⟩
    have hgcd : Nat.gcd 4 (4 * r + 2) = 2 := by
      rw [show 4 * r + 2 = 2 * (2 * r + 1) by ring, show (4 : ℕ) = 2 * 2 by norm_num,
          Nat.gcd_mul_left]
      have h1 : Nat.gcd 2 (2 * r + 1) = 1 := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
      rw [h1, mul_one]
    rw [hgcd]
    constructor
    · rintro ⟨hdiv4, hdiv9, _, _⟩
      have hg : Nat.gcd (4 * (4 * r + 2)) ((4 * r + 2) * (9 * (4 * r + 2) + 4)) = (4 * r + 2) * 2 := by
        rw [mul_comm 4 (4 * r + 2), Nat.gcd_mul_left]
        congr 1
        rw [show 9 * (4 * r + 2) + 4 = 2 * (18 * r + 11) by ring, show (4 : ℕ) = 2 * 2 by norm_num,
            Nat.gcd_mul_left]
        have h1 : Nat.gcd 2 (18 * r + 11) = 1 := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
        rw [h1, mul_one]
      rw [← hg]; exact Nat.dvd_gcd hdiv4 hdiv9
    · intro hdiv
      have hcop2 : Nat.Coprime (4 * r + 2 + 1) 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
      have hcop_all : Nat.Coprime (4 * r + 2 + 1) ((4 * r + 2) * 2) := hcop_q1.mul_right hcop2
      refine ⟨dvd_trans hdiv ⟨2, by ring⟩, dvd_trans hdiv ⟨18 * r + 11, by ring⟩,
        dvd_trans hdiv ⟨(4 * r + 2 + 1) * (10 * r + 7), by ring⟩,
        hcop_all.coprime_dvd_right hdiv⟩
  · -- q = 4r + 3 (odd): gcd(4, q) = 1, 2 ∣ q + 1!
    obtain ⟨r, rfl⟩ : ∃ r, q = 4 * r + 3 := ⟨q / 4, by omega⟩
    have hgcd : Nat.gcd 4 (4 * r + 3) = 1 := by
      have h2 : Nat.Coprime 2 (4 * r + 3) := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
      change Nat.Coprime 4 (4 * r + 3)
      rw [show (4 : ℕ) = 2 * 2 by norm_num]; exact h2.mul_left h2
    rw [hgcd, mul_one]
    constructor
    · rintro ⟨hdiv, _, _, hcop⟩
      have h2m : Nat.Coprime 2 m := hcop.coprime_dvd_left ⟨2 * r + 2, by ring⟩
      have h4m : Nat.Coprime 4 m := by rw [show (4 : ℕ) = 2 * 2 by norm_num]; exact h2m.mul_left h2m
      exact h4m.symm.dvd_of_dvd_mul_left hdiv
    · intro hdiv
      exact ⟨dvd_mul_of_dvd_right hdiv 4, dvd_mul_of_dvd_left hdiv _,
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv _) _,
        hcop_q1.coprime_dvd_right hdiv⟩

/-! ### Exact Finite Abelian Group Passive-Readout Characterization for `GQ(q, q)` and `GH(q, q)` -/

/-- For any finite abelian group `G`, `n • x = 0` for all `x : G` iff `AddMonoid.exponent G ∣ n`. -/
private lemma nsmul_eq_zero_iff_exponent_dvd {G : Type*} [AddCommGroup G] [Fintype G] (n : ℕ) :
    (∀ x : G, n • x = 0) ↔ AddMonoid.exponent G ∣ n := by
  rw [AddMonoid.exponent_dvd]
  exact forall_congr' fun x => addOrderOf_dvd_iff_nsmul_eq_zero.symm

/-- For any finite abelian group `G`, multiplication by `k : ℕ` is bijective on `G` iff
`Nat.Coprime k (AddMonoid.exponent G)`. -/
private lemma bijective_nsmul_iff_coprime_exponent {G : Type*} [AddCommGroup G] [Fintype G] (k : ℕ) :
    Function.Bijective (fun x : G => k • x) ↔ Nat.Coprime k (AddMonoid.exponent G) := by
  constructor
  · intro hbij
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpk : p ∣ k := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
    have hpexp : p ∣ AddMonoid.exponent G := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
    have hexp_card : AddMonoid.exponent G ∣ Fintype.card G := AddGroup.exponent_dvd_card
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p (dvd_trans hpexp hexp_card)
    have hkx : k • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (hx ▸ hpk)
    have hx0 : x = 0 := hbij.1 (by dsimp only; rw [hkx, smul_zero])
    rw [hx0, addOrderOf_zero] at hx
    exact hp.ne_one hx.symm
  · intro hcop
    rw [← Finite.injective_iff_bijective]
    intro x y hxy
    dsimp only at hxy
    have hsub : k • (x - y) = 0 := by rw [smul_sub, hxy, sub_self]
    have hd1 : addOrderOf (x - y) ∣ k := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hsub
    have hd2 : addOrderOf (x - y) ∣ AddMonoid.exponent G :=
      (AddMonoid.exponent_dvd.mp dvd_rfl) (x - y)
    have hd : addOrderOf (x - y) ∣ 1 := by
      rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hd1 hd2
    have h1 : (1 : ℕ) • (x - y) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hd
    rw [one_nsmul] at h1
    exact sub_eq_zero.mp h1

/-- **Theorem 3a' (Generalized Quadrangle `GQ(q, q)` Abelian-Group Passive-Readout Law):**
Let `A` be a collinearity matrix obeying `A² = (q² - 1)I - 2A + (q + 1)J` with at least one
collinear pair `(p₁, r₁)` (`p₁ ≠ r₁, A p₁ r₁ = 1`) and one non-collinear pair `(p₀, r₀)`
(`p₀ ≠ r₀, A p₀ r₀ = 0`), and `M = (q + 1)I + A`. Then for EVERY finite abelian group `G`,
passive 4-tick readout `(M² X)_p = ∑ r, (M²) p r • X r` recovers `c • ∑ r, X r` for some scalar
automorphism `x ↦ c • x` of `G` IF AND ONLY IF `AddMonoid.exponent G ∣ q * Nat.gcd 2 q`! -/
theorem generalized_quadrangle_abelian_readout_iff {P G : Type*} [Fintype P] [DecidableEq P]
    [AddCommGroup G] [Fintype G] {q : ℕ} (A : Matrix P P ℤ)
    (hA2 : A * A = ((q : ℤ) ^ 2 - 1) • (1 : Matrix P P ℤ) - (2 : ℤ) • A +
        ((q : ℤ) + 1) • Matrix.of (fun _ _ => (1 : ℤ)))
    (p₁ r₁ : P) (hne₁ : p₁ ≠ r₁) (hA₁ : A p₁ r₁ = 1)
    (p₀ r₀ : P) (hne₀ : p₀ ≠ r₀) (hA₀ : A p₀ r₀ = 0) :
    let M : Matrix P P ℤ := ((q : ℤ) + 1) • (1 : Matrix P P ℤ) + A
    (∃ c : ℤ, Function.Bijective (fun x : G => c • x) ∧
      ∀ (X : P → G) (p : P), (∑ r : P, (M * M) p r • X r) = c • (∑ r : P, X r)) ↔
    AddMonoid.exponent G ∣ q * Nat.gcd 2 q := by
  dsimp only
  let J : Matrix P P ℤ := Matrix.of (fun _ _ => (1 : ℤ))
  let M : Matrix P P ℤ := ((q : ℤ) + 1) • (1 : Matrix P P ℤ) + A
  obtain ⟨hM2, hres⟩ := generalized_quadrangle_polynomial_and_resonance A hA2
  have hM2_entry : ∀ u v : P, (M * M) u v = (2 * (q : ℤ)) * M u v + ((q : ℤ) + 1) := by
    intro u v
    have h := congrFun (congrFun hM2 u) v
    change (M * M) u v = ((2 * (q : ℤ)) • M + ((q : ℤ) + 1) • J) u v at h
    simpa only [J, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one] using h
  constructor
  · rintro ⟨c, hcbij, hread⟩
    have hentry : ∀ (p r : P) (x : G), (M * M) p r • x = c • x := by
      intro p r x
      have h := hread (fun u => if u = r then x else 0) p
      have hlhs : (∑ u : P, (M * M) p u • (if u = r then x else 0)) = (M * M) p r • x := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro u _ hur; simp [hur]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      have hrhs : (∑ u : P, if u = r then x else 0) = x := by simp
      rw [hlhs, hrhs] at h; exact h
    have hM0 : M p₀ r₀ = 0 := by
      dsimp only [M]
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ite_eq_right_iff.mpr (fun h => absurd h hne₀),
        smul_zero, zero_add, hA₀]
    have hM1 : M p₁ r₁ = 1 := by
      dsimp only [M]
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ite_eq_right_iff.mpr (fun h => absurd h hne₁),
        smul_zero, zero_add, hA₁]
    have hc_eq : ∀ x : G, ((q + 1 : ℕ) : ℤ) • x = c • x := by
      intro x
      have h := hentry p₀ r₀ x
      rw [hM2_entry p₀ r₀, hM0, mul_zero, zero_add] at h
      simpa [Nat.cast_add] using h
    have hcop : Nat.Coprime (q + 1) (AddMonoid.exponent G) := by
      rw [← bijective_nsmul_iff_coprime_exponent]
      have hfun : (fun x : G => (q + 1) • x) = (fun x : G => c • x) := by
        funext x; rw [← natCast_zsmul, hc_eq x]
      rw [hfun]; exact hcbij
    have h2q : AddMonoid.exponent G ∣ 2 * q := by
      rw [← nsmul_eq_zero_iff_exponent_dvd]
      intro x
      have h := hentry p₁ r₁ x
      rw [hM2_entry p₁ r₁, hM1, mul_one, add_zsmul, ← hc_eq x] at h
      have hcast : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 := by push_cast; ring
      rw [hcast] at h
      have hz : (2 * (q : ℤ)) • x = 0 := by
        have h' := congrArg (fun y => y - ((q : ℤ) + 1) • x) h
        simpa using h'
      have h2cast : (2 * (q : ℤ)) = ((2 * q : ℕ) : ℤ) := by push_cast; ring
      rw [h2cast, natCast_zsmul] at hz
      exact hz
    exact (hres (AddMonoid.exponent G)).mp ⟨h2q, hcop⟩
  · intro hexp
    obtain ⟨h2q, hcop⟩ := (hres (AddMonoid.exponent G)).mpr hexp
    have h2q_zero : ∀ x : G, (2 * q) • x = 0 := (nsmul_eq_zero_iff_exponent_dvd (2 * q)).mpr h2q
    refine ⟨(q : ℤ) + 1, ?_, fun X p => ?_⟩
    · have hfun : (fun x : G => ((q : ℤ) + 1) • x) = (fun x : G => (q + 1) • x) := by
        funext x
        rw [show (q : ℤ) + 1 = ((q + 1 : ℕ) : ℤ) by push_cast; ring, natCast_zsmul]
      rw [hfun]
      exact (bijective_nsmul_iff_coprime_exponent (q + 1)).mpr hcop
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hM2_entry p r, add_zsmul, mul_comm (2 * (q : ℤ)) (M p r), mul_zsmul]
      have hz : (2 * (q : ℤ)) • X r = 0 := by
        rw [show (2 * (q : ℤ)) = ((2 * q : ℕ) : ℤ) by push_cast; ring, natCast_zsmul]
        exact h2q_zero (X r)
      rw [hz, smul_zero, zero_add]

/-- **Theorem 3b' (Generalized Hexagon `GH(q, q)` Abelian-Group Passive-Readout Law):**
Let `(A₁, A₂, A₃)` be generalized hexagon distance matrices obeying `I + A₁ + A₂ + A₃ = J`,
`A₁² = q(q + 1)I + (q - 1)A₁ + A₂`, and `A₁ A₂ = q² A₁ + (q - 1)A₂ + (q + 1)A₃`, with witnesses at
distances `0, 1, 2, 3`, and `M = (q + 1)I + A₁`. Then for EVERY finite abelian group `G`,
passive 6-tick readout `(M³ X)_p = ∑ r, (M³) p r • X r` recovers `c • ∑ r, X r` for some scalar
automorphism `x ↦ c • x` of `G` IF AND ONLY IF `AddMonoid.exponent G ∣ q * Nat.gcd 4 q`! -/
theorem generalized_hexagon_abelian_readout_iff {P G : Type*} [Fintype P] [DecidableEq P]
    [AddCommGroup G] [Fintype G] {q : ℕ} (A₁ A₂ A₃ : Matrix P P ℤ)
    (hpart : (1 : Matrix P P ℤ) + A₁ + A₂ + A₃ = Matrix.of (fun _ _ => (1 : ℤ)))
    (hA1sq : A₁ * A₁ = ((q : ℤ) * ((q : ℤ) + 1)) • (1 : Matrix P P ℤ) + ((q : ℤ) - 1) • A₁ + A₂)
    (hA1A2 : A₁ * A₂ = ((q : ℤ) ^ 2) • A₁ + ((q : ℤ) - 1) • A₂ + ((q : ℤ) + 1) • A₃)
    (p₀ : P) (h0_1 : A₁ p₀ p₀ = 0) (h0_2 : A₂ p₀ p₀ = 0)
    (p₁ r₁ : P) (hne₁ : p₁ ≠ r₁) (h1_1 : A₁ p₁ r₁ = 1) (h1_2 : A₂ p₁ r₁ = 0)
    (p₂ r₂ : P) (hne₂ : p₂ ≠ r₂) (h2_1 : A₁ p₂ r₂ = 0) (h2_2 : A₂ p₂ r₂ = 1)
    (p₃ r₃ : P) (hne₃ : p₃ ≠ r₃) (h3_1 : A₁ p₃ r₃ = 0) (h3_2 : A₂ p₃ r₃ = 0) :
    let M : Matrix P P ℤ := ((q : ℤ) + 1) • (1 : Matrix P P ℤ) + A₁
    (∃ c : ℤ, Function.Bijective (fun x : G => c • x) ∧
      ∀ (X : P → G) (p : P), (∑ r : P, (M * M * M) p r • X r) = c • (∑ r : P, X r)) ↔
    AddMonoid.exponent G ∣ q * Nat.gcd 4 q := by
  dsimp only
  let J : Matrix P P ℤ := Matrix.of (fun _ _ => (1 : ℤ))
  let M : Matrix P P ℤ := ((q : ℤ) + 1) • (1 : Matrix P P ℤ) + A₁
  obtain ⟨hM3, _, hres⟩ := generalized_hexagon_polynomial_and_resonance A₁ A₂ A₃ hpart hA1sq hA1A2
  have hM3_entry : ∀ u v : P,
      (M * M * M) u v = ((q : ℤ) + 1) +
        ((q : ℤ) * ((q : ℤ) + 1) * (5 * (q : ℤ) + 4)) * (1 : Matrix P P ℤ) u v +
        ((q : ℤ) * (9 * (q : ℤ) + 4)) * A₁ u v + (4 * (q : ℤ)) * A₂ u v := by
    intro u v
    have h := congrFun (congrFun hM3 u) v
    change (M * M * M) u v = (((q : ℤ) + 1) • J +
      ((q : ℤ) * ((q : ℤ) + 1) * (5 * (q : ℤ) + 4)) • (1 : Matrix P P ℤ) +
      ((q : ℤ) * (9 * (q : ℤ) + 4)) • A₁ + (4 * (q : ℤ)) • A₂) u v at h
    simpa only [J, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one] using h
  constructor
  · rintro ⟨c, hcbij, hread⟩
    have hentry : ∀ (p r : P) (x : G), (M * M * M) p r • x = c • x := by
      intro p r x
      have h := hread (fun u => if u = r then x else 0) p
      have hlhs : (∑ u : P, (M * M * M) p u • (if u = r then x else 0)) = (M * M * M) p r • x := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro u _ hur; simp [hur]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      have hrhs : (∑ u : P, if u = r then x else 0) = x := by simp
      rw [hlhs, hrhs] at h; exact h
    have hc_eq : ∀ x : G, ((q : ℤ) + 1) • x = c • x := by
      intro x
      have h := hentry p₃ r₃ x
      rw [hM3_entry p₃ r₃] at h
      simp only [Matrix.one_apply, hne₃, ↓reduceIte, h3_1, h3_2, mul_zero, add_zero] at h
      exact h
    have hcop : Nat.Coprime (q + 1) (AddMonoid.exponent G) := by
      rw [← bijective_nsmul_iff_coprime_exponent]
      have hfun : (fun x : G => (q + 1) • x) = (fun x : G => c • x) := by
        funext x
        rw [← natCast_zsmul, show ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 by push_cast; ring, hc_eq x]
      rw [hfun]; exact hcbij
    have h4q : AddMonoid.exponent G ∣ 4 * q := by
      rw [← nsmul_eq_zero_iff_exponent_dvd]
      intro x
      have h := hentry p₂ r₂ x
      rw [hM3_entry p₂ r₂] at h
      simp only [Matrix.one_apply, hne₂, ↓reduceIte, h2_1, h2_2, mul_zero, mul_one, add_zero] at h
      rw [add_zsmul, ← hc_eq x] at h
      have hz : (4 * (q : ℤ)) • x = 0 := by
        have h' := congrArg (fun y => y - ((q : ℤ) + 1) • x) h
        simpa [add_comm] using h'
      rw [show (4 * (q : ℤ)) = ((4 * q : ℕ) : ℤ) by push_cast; ring, natCast_zsmul] at hz
      exact hz
    have h9q : AddMonoid.exponent G ∣ q * (9 * q + 4) := by
      rw [← nsmul_eq_zero_iff_exponent_dvd]
      intro x
      have h := hentry p₁ r₁ x
      rw [hM3_entry p₁ r₁] at h
      simp only [Matrix.one_apply, hne₁, ↓reduceIte, h1_1, h1_2, mul_zero, mul_one, add_zero] at h
      rw [add_zsmul, ← hc_eq x] at h
      have hz : ((q : ℤ) * (9 * (q : ℤ) + 4)) • x = 0 := by
        have h' := congrArg (fun y => y - ((q : ℤ) + 1) • x) h
        simpa [add_comm] using h'
      rw [show ((q : ℤ) * (9 * (q : ℤ) + 4)) = ((q * (9 * q + 4) : ℕ) : ℤ) by push_cast; ring,
        natCast_zsmul] at hz
      exact hz
    have h5q : AddMonoid.exponent G ∣ q * (q + 1) * (5 * q + 4) := by
      rw [← nsmul_eq_zero_iff_exponent_dvd]
      intro x
      have h := hentry p₀ p₀ x
      rw [hM3_entry p₀ p₀] at h
      simp only [Matrix.one_apply, ↓reduceIte, h0_1, h0_2, mul_zero, mul_one, add_zero] at h
      rw [add_zsmul, ← hc_eq x] at h
      have hz : ((q : ℤ) * ((q : ℤ) + 1) * (5 * (q : ℤ) + 4)) • x = 0 := by
        have h' := congrArg (fun y => y - ((q : ℤ) + 1) • x) h
        simpa [add_comm] using h'
      rw [show ((q : ℤ) * ((q : ℤ) + 1) * (5 * (q : ℤ) + 4)) =
        ((q * (q + 1) * (5 * q + 4) : ℕ) : ℤ) by push_cast; ring, natCast_zsmul] at hz
      exact hz
    exact (hres (AddMonoid.exponent G)).mp ⟨h4q, h9q, h5q, hcop⟩
  · intro hexp
    obtain ⟨h4q, h9q, h5q, hcop⟩ := (hres (AddMonoid.exponent G)).mpr hexp
    have h4z : ∀ x : G, (4 * q) • x = 0 := (nsmul_eq_zero_iff_exponent_dvd _).mpr h4q
    have h9z : ∀ x : G, (q * (9 * q + 4)) • x = 0 := (nsmul_eq_zero_iff_exponent_dvd _).mpr h9q
    have h5z : ∀ x : G, (q * (q + 1) * (5 * q + 4)) • x = 0 := (nsmul_eq_zero_iff_exponent_dvd _).mpr h5q
    refine ⟨(q : ℤ) + 1, ?_, fun X p => ?_⟩
    · have hfun : (fun x : G => ((q : ℤ) + 1) • x) = (fun x : G => (q + 1) • x) := by
        funext x
        rw [show (q : ℤ) + 1 = ((q + 1 : ℕ) : ℤ) by push_cast; ring, natCast_zsmul]
      rw [hfun]
      exact (bijective_nsmul_iff_coprime_exponent (q + 1)).mpr hcop
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hM3_entry p r, add_zsmul, add_zsmul, add_zsmul]
      have ht1 : (((q : ℤ) * ((q : ℤ) + 1) * (5 * (q : ℤ) + 4)) * (1 : Matrix P P ℤ) p r) • X r = 0 := by
        rw [mul_comm, mul_zsmul,
          show ((q : ℤ) * ((q : ℤ) + 1) * (5 * (q : ℤ) + 4)) =
            ((q * (q + 1) * (5 * q + 4) : ℕ) : ℤ) by push_cast; ring,
          natCast_zsmul, h5z, smul_zero]
      have ht2 : (((q : ℤ) * (9 * (q : ℤ) + 4)) * A₁ p r) • X r = 0 := by
        rw [mul_comm, mul_zsmul,
          show ((q : ℤ) * (9 * (q : ℤ) + 4)) = ((q * (9 * q + 4) : ℕ) : ℤ) by push_cast; ring,
          natCast_zsmul, h9z, smul_zero]
      have ht3 : ((4 * (q : ℤ)) * A₂ p r) • X r = 0 := by
        rw [mul_comm, mul_zsmul,
          show (4 * (q : ℤ)) = ((4 * q : ℕ) : ℤ) by push_cast; ring,
          natCast_zsmul, h4z, smul_zero]
      rw [ht1, ht2, ht3, add_zero, add_zero, add_zero]

/-! ### Explicit 15×15 Symplectic Generalized Quadrangle `W(2) = GQ(2, 2)` Witness -/

/-- The 15 points of `W(2)` encoded as nonzero 4-bit vectors `v ∈ F_2^4 \ {0}` (`1..15`). -/
def w2Bit (p : Fin 15) (b : Fin 4) : Bool :=
  Nat.testBit (p.val + 1) b.val

/-- Non-degenerate symplectic form `ω(u, v) = u₀v₁ + u₁v₀ + u₂v₃ + u₃v₂` over `F_2`. -/
def w2Symp (u v : Fin 15) : Bool :=
  xor (xor (w2Bit u 0 && w2Bit v 1) (w2Bit u 1 && w2Bit v 0))
      (xor (w2Bit u 2 && w2Bit v 3) (w2Bit u 3 && w2Bit v 2))

/-- The 15 totally isotropic lines of the symplectic generalized quadrangle `W(2) = GQ(2, 2)`
on `F_2^4 \ {0}` (each a 3-point subspace `{a, b, a ⊕ b}` with `ω(a, b) = 0`). -/
def w2Lines : Fin 15 → Fin 15 × Fin 15 × Fin 15
  | 0  => (0, 3, 4)
  | 1  => (0, 7, 8)
  | 2  => (0, 11, 12)
  | 3  => (1, 3, 5)
  | 4  => (1, 7, 9)
  | 5  => (1, 11, 13)
  | 6  => (2, 3, 6)
  | 7  => (2, 7, 10)
  | 8  => (2, 11, 14)
  | 9  => (4, 9, 14)
  | 10 => (4, 10, 13)
  | 11 => (5, 8, 14)
  | 12 => (5, 10, 12)
  | 13 => (6, 8, 13)
  | 14 => (6, 9, 12)

/-- Incidence relation `p ∈ ℓ` of the symplectic generalized quadrangle `W(2)`. -/
def w2Inc (p ℓ : Fin 15) : Bool :=
  let t := w2Lines ℓ
  (p == t.1) || (p == t.2.1) || (p == t.2.2)

/-- Point-incidence matrix `M = N N^T` of `W(2)` (`M p q = |{ℓ : w2Inc p ℓ ∧ w2Inc q ℓ}|`). -/
def w2Mat (p q : Fin 15) : ℕ :=
  (Finset.univ.filter (fun ℓ : Fin 15 => w2Inc p ℓ && w2Inc q ℓ)).card

/-- **Theorem 3c (Concrete Symplectic `W(2) = GQ(2, 2)` Witness & Exact `ZMod 4` 4-Tick Resonance):**
For the explicit 15-point / 15-line symplectic incidence geometry `W(2)`:
0. Every line `ℓ` is totally isotropic under the non-degenerate symplectic form `w2Symp`;
1. Every point lies on `3` lines and every line contains `3` points;
2. Every two distinct points lie on at most `1` line;
3. **GQ axiom:** for every non-incident `(p, ℓ)`, there is a UNIQUE point `p'` on `ℓ` collinear with `p`;
4. **Exact quadratic polynomial:** `∑ r, M p r * M r q = 4 * M p q + 3` for ALL `p, q : Fin 15`;
5. **Exact `ZMod 4` 4-tick global-sum echo resonance:** for ALL `p, q : Fin 15`,
   `((∑ r, M p r * M r q : ℕ) : ZMod 4) = 3` (a unit in `ZMod 4`, since `3 * 3 = 1` in `ZMod 4`!),
   so the 4-tick linear sum protocol over `ZMod 4` recovers `-∑_q X_q` at EVERY site `p`,
   achieving exact 4-tick echo ratio `15` over `ZMod 4` (doubling the `q = 2` 2-tick projective-plane
   modulus ceiling `2` to `2 * gcd(2, 2) = 4`!). -/
theorem symplectic_W2_quadrangle_witness :
    (∀ ℓ p q : Fin 15, w2Inc p ℓ = true → w2Inc q ℓ = true → w2Symp p q = false) ∧
    (∀ p : Fin 15, (Finset.univ.filter (fun ℓ : Fin 15 => w2Inc p ℓ = true)).card = 3) ∧
    (∀ ℓ : Fin 15, (Finset.univ.filter (fun p : Fin 15 => w2Inc p ℓ = true)).card = 3) ∧
    (∀ p q : Fin 15, p ≠ q →
      (Finset.univ.filter (fun ℓ : Fin 15 => w2Inc p ℓ = true ∧ w2Inc q ℓ = true)).card ≤ 1) ∧
    (∀ p ℓ : Fin 15, w2Inc p ℓ = false →
      (Finset.univ.filter (fun p' : Fin 15 =>
        w2Inc p' ℓ = true ∧ ∃ m : Fin 15, w2Inc p m = true ∧ w2Inc p' m = true)).card = 1) ∧
    (∀ p q : Fin 15, (∑ r : Fin 15, w2Mat p r * w2Mat r q) = 4 * w2Mat p q + 3) ∧
    (∀ p q : Fin 15, ((∑ r : Fin 15, w2Mat p r * w2Mat r q : ℕ) : ZMod 4) = 3) ∧
    (∀ X : Fin 15 → ZMod 4, ∀ p : Fin 15,
      (3 : ZMod 4) * (∑ r : Fin 15, (w2Mat p r : ZMod 4) *
        (∑ q : Fin 15, (w2Mat r q : ZMod 4) * X q)) = ∑ q : Fin 15, X q) := by
  have h0 : ∀ ℓ p q : Fin 15, w2Inc p ℓ = true → w2Inc q ℓ = true → w2Symp p q = false := by decide
  have h1 : ∀ p : Fin 15, (Finset.univ.filter (fun ℓ : Fin 15 => w2Inc p ℓ = true)).card = 3 := by decide
  have h2 : ∀ ℓ : Fin 15, (Finset.univ.filter (fun p : Fin 15 => w2Inc p ℓ = true)).card = 3 := by decide
  have h3 : ∀ p q : Fin 15, p ≠ q →
      (Finset.univ.filter (fun ℓ : Fin 15 => w2Inc p ℓ = true ∧ w2Inc q ℓ = true)).card ≤ 1 := by decide
  have h4 : ∀ p ℓ : Fin 15, w2Inc p ℓ = false →
      (Finset.univ.filter (fun p' : Fin 15 =>
        w2Inc p' ℓ = true ∧ ∃ m : Fin 15, w2Inc p m = true ∧ w2Inc p' m = true)).card = 1 := by decide
  have h5 : ∀ p q : Fin 15, (∑ r : Fin 15, w2Mat p r * w2Mat r q) = 4 * w2Mat p q + 3 := by decide
  have h6 : ∀ p q : Fin 15, ((∑ r : Fin 15, w2Mat p r * w2Mat r q : ℕ) : ZMod 4) = 3 := by
    intro p q
    rw [h5 p q]
    push_cast
    have h4zero : (4 : ZMod 4) = 0 := by decide
    rw [h4zero, zero_mul, zero_add]
  refine ⟨h0, h1, h2, h3, h4, h5, h6, fun X p => ?_⟩
  have hswap : ∑ r : Fin 15, (w2Mat p r : ZMod 4) * (∑ q : Fin 15, (w2Mat r q : ZMod 4) * X q) =
      ∑ q : Fin 15, ((∑ r : Fin 15, w2Mat p r * w2Mat r q : ℕ) : ZMod 4) * X q := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by push_cast; ring
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [h6 p q]
  have h9 : (3 : ZMod 4) * 3 = 1 := by decide
  rw [← mul_assoc, h9, one_mul]

/-- Uniform i.i.d. product distribution on `P → G` for any finite types `P, G` with `Nonempty G`. -/
noncomputable def uniformProdDist (P G : Type) [Fintype P] [DecidableEq P] [Fintype G] [Nonempty G] :
    FinDist (P → G) where
  p _ := (Fintype.card (P → G) : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (Fintype.card (P → G) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := P → G)
    exact mul_inv_cancel₀ (ne_of_gt hpos)

/-- Helper: if every fiber of `f : (P → G) → β` has the same cardinality `k` with
`k * |β| = |P → G|`, then under `uniformProdDist P G`, `H(f) = Real.log |β|`. -/
private lemma uniformProdDist_H_of_uniform_fibers {P G β : Type}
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
  have hprob : ∀ b : β, (uniformProdDist P G).prob f b = (Fintype.card β : ℝ)⁻¹ := by
    intro b
    simp only [FinDist.prob, FinDist.map, uniformProdDist]
    rw [← Finset.sum_filter, Finset.sum_const, hfiber b, nsmul_eq_mul]
    have hprodR : (k : ℝ) * (Fintype.card β : ℝ) = (Fintype.card (P → G) : ℝ) := by
      exact_mod_cast hprod
    rw [← hprodR]
    field_simp [ne_of_gt hβ_pos, ne_of_gt hcard_pos]
    have hk_ne : (k : ℝ) ≠ 0 := by
      intro hk0; rw [hk0, zero_mul] at hprodR; linarith
    field_simp [hk_ne]
  simp only [FinDist.H, FinDist.ent]
  have hcongr : ∑ b : β, Real.negMulLog (((uniformProdDist P G).map f).p b) =
      ∑ _b : β, Real.negMulLog ((Fintype.card β : ℝ)⁻¹) :=
    Finset.sum_congr rfl fun b _ => by rw [show ((uniformProdDist P G).map f).p b =
      (uniformProdDist P G).prob f b from rfl, hprob b]
  rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
  field_simp [ne_of_gt hβ_pos]

/-- **Theorem 3d (Exact Shannon Echo Ratio `E = |P|` for Bijective Global-Sum Passive Channels):**
For EVERY nonempty finite site set `P`, EVERY finite abelian group `G`, and EVERY deterministic
passive channel `Z : (P → G) → (P → G)` recovering `Z X p = c • ∑ r, X r` with `x ↦ c • x`
bijective on `G`, under uniform i.i.d. inputs `uniformProdDist P G`:
1. `I(X; Z) = Real.log |G|`;
2. `∀ p : P, I(X_p; Z_p | X_{-p}) = Real.log |G|`;
3. `∑ p : P, I(X_p; Z_p | X_{-p}) = |P| · I(X; Z)` (exact echo ratio `|P|`, with `I(X; Z) > 0`
   whenever `2 ≤ |G|`). -/
theorem bijective_global_sum_echo_ratio {P G : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Z : (P → G) → (P → G)) (c : ℤ) (hc : Function.Bijective (fun x : G => c • x))
    (hZ : ∀ (X : P → G) (p : P), Z X p = c • ∑ r : P, X r) :
    let Pdist := uniformProdDist P G
    Pdist.MI (fun X => X) Z = Real.log (Fintype.card G) ∧
    (∀ p : P, Pdist.CMI (fun X => X p) (fun X => Z X p)
      (minusState (fun u (X : P → G) => X u) p) = Real.log (Fintype.card G)) ∧
    (∑ p : P, Pdist.CMI (fun X => X p) (fun X => Z X p)
      (minusState (fun u (X : P → G) => X u) p) =
      (Fintype.card P : ℝ) * Pdist.MI (fun X => X) Z) ∧
    (2 ≤ Fintype.card G → 0 < Pdist.MI (fun X => X) Z) := by
  dsimp only
  let Pdist := uniformProdDist P G
  let e : G ≃ G := Equiv.ofBijective (fun x : G => c • x) hc
  -- Helper equivalence splitting `P → G` at any coordinate `p : P`.
  let splitEquiv (p : P) : (P → G) ≃ G × ({u : P // u ≠ p} → G) :=
    { toFun := fun X => (X p, fun u => X u.1)
      invFun := fun ⟨xp, xr⟩ u => if h : u = p then xp else xr ⟨u, h⟩
      left_inv := fun X => by
        funext u; by_cases h : u = p
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨xp, xr⟩ => by
        apply Prod.ext
        · simp
        · funext ⟨u, hu⟩; simp [hu] }
  have hcard_split : ∀ p : P,
      Fintype.card (P → G) = Fintype.card G * Fintype.card ({u : P // u ≠ p} → G) := fun p => by
    rw [Fintype.card_congr (splitEquiv p), Fintype.card_prod]
  -- 1. `H(id) = Real.log |P → G|`
  have hH_id : Pdist.H (fun X : P → G => X) = Real.log (Fintype.card (P → G)) :=
    uniformProdDist_H_of_uniform_fibers (fun X : P → G => X) 1
      (fun b => by
        have : Finset.univ.filter (fun X : P → G => X = b) = {b} := by
          ext X; simp
        rw [this, Finset.card_singleton])
      (one_mul _)
  -- 2. `H(Z) = Real.log |G|` via `S X = c • ∑ r, X r`
  let S : (P → G) → G := fun X => c • ∑ r : P, X r
  have hH_S : Pdist.H S = Real.log (Fintype.card G) := by
    let p₀ : P := Classical.arbitrary P
    refine uniformProdDist_H_of_uniform_fibers S (Fintype.card ({u : P // u ≠ p₀} → G)) (fun a => ?_) ?_
    · -- Bijection between fiber `{X | S X = a}` and `{u : P // u ≠ p₀} → G`
      let eFib : {X : P → G // S X = a} ≃ ({u : P // u ≠ p₀} → G) :=
        { toFun := fun X u => X.1 u.1
          invFun := fun y =>
            ⟨fun u => if h : u = p₀ then e.symm a - ∑ v : {v : P // v ≠ p₀}, y v else y ⟨u, h⟩, by
              change e (∑ r : P, _) = a
              have hsum : (∑ r : P, if h : r = p₀ then e.symm a - ∑ v : {v : P // v ≠ p₀}, y v
                  else y ⟨r, h⟩) = e.symm a := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
                have hrest : (∑ r ∈ Finset.univ.erase p₀,
                    if h : r = p₀ then e.symm a - ∑ v : {v : P // v ≠ p₀}, y v else y ⟨r, h⟩) =
                    ∑ v : {v : P // v ≠ p₀}, y v := by
                  symm
                  refine Finset.sum_bij (fun (v : {v : P // v ≠ p₀}) _ => v.1)
                    (fun v _ => Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
                    (fun _ _ _ _ h => Subtype.ext h)
                    (fun r hr => ⟨⟨r, (Finset.mem_erase.mp hr).1⟩, Finset.mem_univ _, rfl⟩)
                    (fun v _ => by simp [v.2])
                simp only [↓reduceDIte, hrest, sub_add_cancel]
              rw [hsum, Equiv.apply_symm_apply]⟩
          left_inv := fun ⟨X, hX⟩ => by
            apply Subtype.ext; funext u
            by_cases hu : u = p₀
            · subst hu
              simp only [↓reduceDIte]
              have hsumX : X p₀ + ∑ v : {v : P // v ≠ p₀}, X v.1 = ∑ r : P, X r := by
                have hrest : ∑ v : {v : P // v ≠ p₀}, X v.1 = ∑ r ∈ Finset.univ.erase p₀, X r :=
                  Finset.sum_bij (fun (v : {v : P // v ≠ p₀}) _ => v.1)
                    (fun v _ => Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
                    (fun _ _ _ _ h => Subtype.ext h)
                    (fun r hr => ⟨⟨r, (Finset.mem_erase.mp hr).1⟩, Finset.mem_univ _, rfl⟩)
                    (fun _ _ => rfl)
                rw [hrest, Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
              have hSX : ∑ r : P, X r = e.symm a := by
                apply e.injective; rw [Equiv.apply_symm_apply]; exact hX
              rw [← hSX, ← hsumX]; abel
            · simp [hu]
          right_inv := fun y => by
            funext ⟨u, hu⟩; simp [hu] }
      have hcard_f := Fintype.card_congr eFib
      simpa [Fintype.card_subtype] using hcard_f
    · rw [mul_comm, ← hcard_split p₀]
  have hH_Z : Pdist.H Z = Real.log (Fintype.card G) := by
    have hZcomp : Z = (fun s (_ : P) => s) ∘ S := by
      funext X p; exact hZ X p
    rw [hZcomp, Pdist.H_comp_injective S (fun s _ => s) (fun s₁ s₂ h => congrFun h (Classical.arbitrary P)), hH_S]
  have hH_idZ : Pdist.H (fun X => (X, Z X)) = Pdist.H (fun X : P → G => X) :=
    Pdist.H_comp_injective (fun X : P → G => X) (fun X => (X, Z X)) (fun _ _ h => (Prod.mk.inj h).1)
  have hMI : Pdist.MI (fun X => X) Z = Real.log (Fintype.card G) := by
    simp only [FinDist.MI, hH_Z, hH_idZ]; ring
  -- 3. Per-site `CMI (X p) (Z X p) (minusState X p) = Real.log |G|`
  have hCMI : ∀ p : P, Pdist.CMI (fun X => X p) (fun X => Z X p)
      (minusState (fun u (X : P → G) => X u) p) = Real.log (Fintype.card G) := by
    intro p
    let Xp : (P → G) → G := fun X => X p
    let Zp : (P → G) → G := fun X => Z X p
    let Xm : (P → G) → ({u : P // u ≠ p} → G) := minusState (fun u (X : P → G) => X u) p
    have hH_Xm : Pdist.H Xm = Real.log (Fintype.card ({u : P // u ≠ p} → G)) := by
      refine uniformProdDist_H_of_uniform_fibers Xm (Fintype.card G) (fun y => ?_) ?_
      · let eFib : {X : P → G // Xm X = y} ≃ G :=
          { toFun := fun X => X.1 p
            invFun := fun g => ⟨(splitEquiv p).symm (g, y), by
              funext ⟨u, hu⟩; simp [Xm, minusState, splitEquiv, hu]⟩
            left_inv := fun ⟨X, hX⟩ => by
              apply Subtype.ext; funext u
              by_cases hu : u = p
              · subst hu; simp [splitEquiv]
              · simp only [splitEquiv, Equiv.coe_fn_symm_mk, hu, ↓reduceDIte]
                exact (congrFun hX ⟨u, hu⟩).symm
            right_inv := fun g => by simp [splitEquiv] }
        simpa [Fintype.card_subtype] using Fintype.card_congr eFib
      · rw [← hcard_split p]
    have hinj1 : Function.Injective (fun X : P → G => (Xp X, Xm X)) :=
      (splitEquiv p).injective
    have hinj2 : Function.Injective (fun X : P → G => (Zp X, Xm X)) := by
      intro X₁ X₂ h
      have hZeq : Z X₁ p = Z X₂ p := (Prod.mk.inj h).1
      have hmeq : Xm X₁ = Xm X₂ := (Prod.mk.inj h).2
      have hS_eq : ∑ r : P, X₁ r = ∑ r : P, X₂ r := by
        apply e.injective
        change c • ∑ r : P, X₁ r = c • ∑ r : P, X₂ r
        rw [← hZ X₁ p, ← hZ X₂ p, hZeq]
      funext u
      by_cases hu : u = p
      · subst hu
        have h1 : X₁ u + ∑ r ∈ Finset.univ.erase u, X₁ r = ∑ r : P, X₁ r :=
          Finset.add_sum_erase _ _ (Finset.mem_univ u)
        have h2 : X₂ u + ∑ r ∈ Finset.univ.erase u, X₂ r = ∑ r : P, X₂ r :=
          Finset.add_sum_erase _ _ (Finset.mem_univ u)
        have herase : ∑ r ∈ Finset.univ.erase u, X₁ r = ∑ r ∈ Finset.univ.erase u, X₂ r :=
          Finset.sum_congr rfl fun r hr => congrFun hmeq ⟨r, (Finset.mem_erase.mp hr).1⟩
        have heq_add : X₁ u + ∑ r ∈ Finset.univ.erase u, X₂ r = X₂ u + ∑ r ∈ Finset.univ.erase u, X₂ r := by
          rw [← herase, h1, hS_eq, ← h2, herase]
        exact add_right_cancel heq_add
      · exact congrFun hmeq ⟨u, hu⟩
    have hinj3 : Function.Injective (fun X : P → G => (Xp X, (Zp X, Xm X))) := fun X₁ X₂ h =>
      hinj1 (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2)
    have hH1 : Pdist.H (fun X => (Xp X, Xm X)) = Pdist.H (fun X : P → G => X) :=
      Pdist.H_comp_injective (fun X : P → G => X) (fun X => (Xp X, Xm X)) hinj1
    have hH2 : Pdist.H (fun X => (Zp X, Xm X)) = Pdist.H (fun X : P → G => X) :=
      Pdist.H_comp_injective (fun X : P → G => X) (fun X => (Zp X, Xm X)) hinj2
    have hH3 : Pdist.H (fun X => (Xp X, (Zp X, Xm X))) = Pdist.H (fun X : P → G => X) :=
      Pdist.H_comp_injective (fun X : P → G => X) (fun X => (Xp X, (Zp X, Xm X))) hinj3
    have hlog_split : Real.log (Fintype.card (P → G)) =
        Real.log (Fintype.card G) + Real.log (Fintype.card ({u : P // u ≠ p} → G)) := by
      have hG_ne : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := G)).ne'
      have hm_ne : (Fintype.card ({u : P // u ≠ p} → G) : ℝ) ≠ 0 := by
        exact_mod_cast (Fintype.card_pos (α := {u : P // u ≠ p} → G)).ne'
      rw [hcard_split p, Nat.cast_mul, Real.log_mul hG_ne hm_ne]
    simp only [FinDist.CMI, FinDist.H_cond]
    rw [hH1, hH2, hH3, hH_id, hH_Xm, hlog_split]
    ring
  refine ⟨hMI, hCMI, ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun p _ => hCMI p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hMI]
  · intro h2
    rw [hMI]
    exact Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) h2))

/-- **Theorem 3e (Concrete Symplectic `W(2)` 4-Tick Shannon Echo Ratio `E_4 = 15` over `ZMod 4`):**
Under uniform i.i.d. `ZMod 4` inputs on the 15 points of `W(2) = GQ(2, 2)`, the 4-tick matrix
operator `Z_p(X) = (M² X)_p` achieves exact global-sum Shannon echo ratio `15` with strictly positive
global mutual information `I(X; Z) = log 4 > 0`. -/
theorem symplectic_W2_shannon_echo_15 :
    let Pdist := uniformProdDist (Fin 15) (ZMod 4)
    let Z : (Fin 15 → ZMod 4) → (Fin 15 → ZMod 4) := fun X p =>
      ∑ r : Fin 15, (w2Mat p r : ZMod 4) * (∑ q : Fin 15, (w2Mat r q : ZMod 4) * X q)
    ∑ p : Fin 15, Pdist.CMI (fun X => X p) (fun X => Z X p)
        (minusState (fun u (X : Fin 15 → ZMod 4) => X u) p) =
      15 * Pdist.MI (fun X => X) Z ∧
    Pdist.MI (fun X => X) Z = Real.log 4 ∧
    0 < Pdist.MI (fun X => X) Z := by
  dsimp only
  let Z : (Fin 15 → ZMod 4) → (Fin 15 → ZMod 4) := fun X p =>
    ∑ r : Fin 15, (w2Mat p r : ZMod 4) * (∑ q : Fin 15, (w2Mat r q : ZMod 4) * X q)
  have hZ : ∀ (X : Fin 15 → ZMod 4) (p : Fin 15), Z X p = (3 : ℤ) • ∑ r : Fin 15, X r := by
    intro X p
    have hw := symplectic_W2_quadrangle_witness.2.2.2.2.2.2.2 X p
    have hmul := congrArg (fun t : ZMod 4 => (3 : ZMod 4) * t) hw
    have h9 : (3 : ZMod 4) * 3 = 1 := by decide
    rw [← mul_assoc, h9, one_mul] at hmul
    change Z X p = (3 : ZMod 4) * ∑ r : Fin 15, X r at hmul
    rw [hmul, show (3 : ℤ) • (∑ r : Fin 15, X r) = (3 : ZMod 4) * ∑ r : Fin 15, X r by
      simp [zsmul_eq_mul]]
  have hbij : Function.Bijective (fun x : ZMod 4 => (3 : ℤ) • x) := by
    rw [← Finite.injective_iff_bijective]
    intro x y hxy
    have h1 : (3 : ZMod 4) * x = (3 : ZMod 4) * y := by simpa [zsmul_eq_mul] using hxy
    have h2 := congrArg (fun t : ZMod 4 => (3 : ZMod 4) * t) h1
    have h9 : (3 : ZMod 4) * 3 = 1 := by decide
    simpa [← mul_assoc, h9] using h2
  obtain ⟨hMI, _, hEcho, _⟩ := bijective_global_sum_echo_ratio Z 3 hbij hZ
  have hcard15 : (Fintype.card (Fin 15) : ℝ) = 15 := by norm_num
  have hcard4 : (Fintype.card (ZMod 4) : ℝ) = 4 := by exact_mod_cast ZMod.card 4
  refine ⟨by rw [hEcho, hcard15], by rw [hMI, hcard4], ?_⟩
  rw [hMI, hcard4]
  exact Real.log_pos (by norm_num)

end GeneralizedPolygonResonance

/-! ## Section 4: Pure-Axiom Discrete Pinsker's Inequality & Quantitative Stability Near Equality -/

section QuantitativeStability

open FinDist

/-- Rewrite `klTerm p q` as `p * Real.log p - p * Real.log q` whenever `0 ≤ p` and `0 < q`. -/
private lemma klTerm_eq_mul_log_sub {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    klTerm p q = p * Real.log p - p * Real.log q := by
  by_cases hp0 : p ≤ 0
  · have hz : p = 0 := le_antisymm hp0 hp
    simp [klTerm, hz]
  · push Not at hp0
    simp only [klTerm, not_le.mpr hp0, ↓reduceIte]
    rw [Real.log_div (ne_of_gt hp0) (ne_of_gt hq), mul_sub]

/-- **Theorem 4a (Pure-Axiom Binary Pinsker Inequality):**
For ALL `p, q ∈ [0, 1]` with `0 < p → 0 < q` and `0 < 1 - p → 0 < 1 - q`:
`2 * (p - q)² ≤ klTerm p q + klTerm (1 - p) (1 - q)`. -/
theorem binary_pinsker {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (habs0 : 0 < p → 0 < q) (habs1 : 0 < 1 - p → 0 < 1 - q) :
    2 * (p - q) ^ 2 ≤ klTerm p q + klTerm (1 - p) (1 - q) := by
  by_cases hq_zero : q = 0
  · subst hq_zero
    have hpz : p = 0 := by
      by_contra hne
      have := habs0 (lt_of_le_of_ne hp0 (Ne.symm hne))
      linarith
    subst hpz; simp [klTerm]
  by_cases hq_one : q = 1
  · subst hq_one
    have hp1' : p = 1 := by
      by_contra hne
      have := habs1 (sub_pos.mpr (lt_of_le_of_ne hp1 hne))
      linarith
    subst hp1'; simp [klTerm]
  have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr (lt_of_le_of_ne hq1 hq_one)
  -- Define smooth function f(x) = x log x - x log q + (1 - x) log (1 - x) - (1 - x) log (1 - q) - 2(x - q)² on [0, 1]!
  let f : ℝ → ℝ := fun x =>
    x * Real.log x - x * Real.log q + (1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - q) -
      2 * (x - q) ^ 2
  let g : ℝ → ℝ := fun x =>
    Real.log x - Real.log q - Real.log (1 - x) + Real.log (1 - q) - 4 * (x - q)
  have hf_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      f x = klTerm x q + klTerm (1 - x) (1 - q) - 2 * (x - q) ^ 2 := by
    intro x hx
    rw [klTerm_eq_mul_log_sub hx.1 hq_pos, klTerm_eq_mul_log_sub (sub_nonneg.mpr hx.2) h1q_pos]
    dsimp [f]; ring
  have hf_cont : Continuous f := by
    dsimp [f]
    have hc1 : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
    have hc2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    exact ((((hc1.sub (continuous_id.mul continuous_const)).add hc2).sub
      ((continuous_const.sub continuous_id).mul continuous_const)).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)))
  have hf_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (g x) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    have h1x0 : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx.2)
    have h1 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x :=
      ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)).congr_deriv (by simp only [id_eq]; field_simp [hx0])
    have h2 : HasDerivAt (fun t : ℝ => t * Real.log q) (Real.log q) x :=
      ((hasDerivAt_id x).mul_const (Real.log q)).congr_deriv (by ring)
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - x) + 1)) x := by
      have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-(1 - x)⁻¹) x :=
        ((Real.hasDerivAt_log h1x0).comp x hsub).congr_deriv (by ring)
      exact (hsub.mul hlog).congr_deriv (by field_simp [h1x0]; ring)
    have h4 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - q)) (-Real.log (1 - q)) x :=
      (hsub.mul_const (Real.log (1 - q))).congr_deriv (by ring)
    have h5 : HasDerivAt (fun t : ℝ => 2 * (t - q) ^ 2) (4 * (x - q)) x := by
      have hsq : HasDerivAt (fun t : ℝ => (t - q) ^ 2) (2 * (x - q)) x :=
        (((hasDerivAt_id x).sub_const q).pow 2).congr_deriv (by simp only [id_eq]; ring)
      exact (hsq.const_mul 2).congr_deriv (by ring)
    exact ((((h1.sub h2).add h3).sub h4).sub h5).congr_deriv (by dsimp [g]; ring)
  have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (x⁻¹ + (1 - x)⁻¹ - 4) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    have h1x0 : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx.2)
    have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
    have h2 : HasDerivAt (fun _ : ℝ => Real.log q) 0 x := hasDerivAt_const x _
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-(1 - x)⁻¹) x :=
      ((Real.hasDerivAt_log h1x0).comp x hsub).congr_deriv (by ring)
    have h4 : HasDerivAt (fun _ : ℝ => Real.log (1 - q)) 0 x := hasDerivAt_const x _
    have h5 : HasDerivAt (fun t : ℝ => 4 * (t - q)) 4 x :=
      (((hasDerivAt_id x).sub_const q).const_mul 4).congr_deriv (by ring)
    exact ((((h1.sub h2).sub h3).add h4).sub h5).congr_deriv (by ring)
  have hg_mono : MonotoneOn g (Set.Ioo 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := interior_subset hx
      rw [(hg_deriv x hx').deriv]
      have hx_pos : 0 < x := hx'.1
      have h1x_pos : 0 < 1 - x := sub_pos.mpr hx'.2
      have hnum : x⁻¹ + (1 - x)⁻¹ - 4 = (1 - 2 * x) ^ 2 / (x * (1 - x)) := by
        field_simp [ne_of_gt hx_pos, ne_of_gt h1x_pos]; ring
      rw [hnum]; positivity
  have hg_q : g q = 0 := by dsimp [g]; ring
  have hf_q : f q = 0 := by dsimp [f]; ring
  have hfq_ge : 0 ≤ f p := by
    rcases le_total q p with hqp | hpq
    · have hmono_r : MonotoneOn f (Set.Icc q 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc q 1) hf_cont.continuousOn
        · intro x hx
          have hx' : x ∈ Set.Ioo 0 1 := by
            rw [interior_Icc] at hx; exact ⟨lt_trans hq_pos hx.1, hx.2⟩
          exact (hf_deriv x hx').differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx' : x ∈ Set.Ioo 0 1 := ⟨lt_trans hq_pos hx.1, hx.2⟩
          rw [(hf_deriv x hx').deriv, ← hg_q]
          exact hg_mono ⟨hq_pos, sub_pos.mp h1q_pos⟩ hx' (le_of_lt hx.1)
      have := hmono_r ⟨le_rfl, hq1⟩ ⟨hqp, hp1⟩ hqp
      linarith
    · have hanti_l : AntitoneOn f (Set.Icc 0 q) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 q) hf_cont.continuousOn
        · intro x hx
          have hx' : x ∈ Set.Ioo 0 1 := by
            rw [interior_Icc] at hx; exact ⟨hx.1, lt_trans hx.2 (sub_pos.mp h1q_pos)⟩
          exact (hf_deriv x hx').differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx' : x ∈ Set.Ioo 0 1 := ⟨hx.1, lt_trans hx.2 (sub_pos.mp h1q_pos)⟩
          rw [(hf_deriv x hx').deriv, ← hg_q]
          exact hg_mono hx' ⟨hq_pos, sub_pos.mp h1q_pos⟩ (le_of_lt hx.2)
      have := hanti_l ⟨hp0, hpq⟩ ⟨hq0, le_rfl⟩ hpq
      linarith
  rw [hf_eq p ⟨hp0, hp1⟩] at hfq_ge
  linarith

/-- **Log-Sum Inequality** (10-line consequence of `klTerm_ge_sub`):
`klTerm (∑_{i ∈ S} p_i) (∑_{i ∈ S} q_i) ≤ ∑_{i ∈ S} klTerm (p_i) (q_i)`. -/
theorem kl_sum_le_sum_kl {ι : Type*} (S : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hq : ∀ i ∈ S, 0 ≤ q i)
    (habs : ∀ i ∈ S, 0 < p i → 0 < q i) :
    klTerm (∑ i ∈ S, p i) (∑ i ∈ S, q i) ≤ ∑ i ∈ S, klTerm (p i) (q i) := by
  set P_S := ∑ i ∈ S, p i
  set Q_S := ∑ i ∈ S, q i
  have hP_nn : 0 ≤ P_S := Finset.sum_nonneg hp
  have hQ_nn : 0 ≤ Q_S := Finset.sum_nonneg hq
  by_cases hP0 : P_S ≤ 0
  · have hPz : P_S = 0 := le_antisymm hP0 hP_nn
    have hall0 : ∀ i ∈ S, p i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hp).mp hPz
    have hsum0 : ∑ i ∈ S, klTerm (p i) (q i) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [klTerm, hall0 i hi]
    rw [hsum0, hPz]; simp [klTerm]
  · push Not at hP0
    have hex_pos : ∃ i ∈ S, 0 < p i := by
      by_contra hall; push Not at hall
      have hPz : P_S = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hp i hi)
      linarith
    obtain ⟨i₀, hi₀S, hpi₀⟩ := hex_pos
    have hQ_pos : 0 < Q_S :=
      lt_of_lt_of_le (habs i₀ hi₀S hpi₀) (Finset.single_le_sum hq hi₀S)
    have hstep : ∀ i ∈ S, p i - (P_S / Q_S) * q i ≤ klTerm (p i) ((P_S / Q_S) * q i) :=
      fun i hi => klTerm_ge_sub (hp i hi) (mul_nonneg (div_nonneg hP_nn hQ_nn) (hq i hi))
        (fun hpi => mul_pos (div_pos hP0 hQ_pos) (habs i hi hpi))
    have hterm_eq : ∀ i ∈ S, klTerm (p i) ((P_S / Q_S) * q i) =
        klTerm (p i) (q i) - p i * Real.log (P_S / Q_S) := by
      intro i hi
      by_cases hpi : p i ≤ 0
      · have hz : p i = 0 := le_antisymm hpi (hp i hi)
        simp [klTerm, hz]
      · push Not at hpi
        have hqi : 0 < q i := habs i hi hpi
        simp only [klTerm, not_le.mpr hpi, ↓reduceIte]
        rw [div_mul_eq_div_div_swap, Real.log_div (ne_of_gt (div_pos hpi hqi)) (ne_of_gt (div_pos hP0 hQ_pos)),
            mul_sub]
    have hsum_sub : ∑ i ∈ S, (p i - (P_S / Q_S) * q i) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      change P_S - (P_S / Q_S) * Q_S = 0
      field_simp [ne_of_gt hQ_pos]; ring
    have hsum_kl : 0 ≤ ∑ i ∈ S, (klTerm (p i) (q i) - p i * Real.log (P_S / Q_S)) := by
      calc (0 : ℝ) = ∑ i ∈ S, (p i - (P_S / Q_S) * q i) := hsum_sub.symm
        _ ≤ ∑ i ∈ S, klTerm (p i) ((P_S / Q_S) * q i) := Finset.sum_le_sum hstep
        _ = ∑ i ∈ S, (klTerm (p i) (q i) - p i * Real.log (P_S / Q_S)) := Finset.sum_congr rfl hterm_eq
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum_kl
    have hlhs : klTerm P_S Q_S = P_S * Real.log (P_S / Q_S) := by
      simp [klTerm, not_le.mpr hP0]
    rw [hlhs]
    linarith

/-- **Theorem 4b (Pure-Axiom Discrete Pinsker's Inequality):**
For ANY finite type `ι` and ANY two probability distributions `p, q : ι → ℝ` (`p ≪ q`):
`(1 / 2) * (∑ i : ι, |p i - q i|)² ≤ ∑ i : ι, klTerm (p i) (q i)`. -/
theorem pinsker_inequality {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hsp : ∑ i : ι, p i = 1) (hsq : ∑ i : ι, q i = 1)
    (habs : ∀ i, 0 < p i → 0 < q i) :
    (1 : ℝ) / 2 * (∑ i : ι, |p i - q i|) ^ 2 ≤ ∑ i : ι, klTerm (p i) (q i) := by
  classical
  let S : Finset ι := Finset.univ.filter (fun i => q i ≤ p i)
  let T : Finset ι := Finset.univ \ S
  set a : ℝ := ∑ i ∈ S, p i
  set b : ℝ := ∑ i ∈ S, q i
  have hST_disj : Disjoint S T := Finset.disjoint_sdiff
  have hST_un : S ∪ T = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
  have hpT : ∑ i ∈ T, p i = 1 - a := by
    have h := Finset.sum_union hST_disj (f := p)
    rw [hST_un] at h; linarith
  have hqT : ∑ i ∈ T, q i = 1 - b := by
    have h := Finset.sum_union hST_disj (f := q)
    rw [hST_un] at h; linarith
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun i _ => hp i
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun i _ => hq i
  have ha1 : a ≤ 1 := by
    have : 0 ≤ ∑ i ∈ T, p i := Finset.sum_nonneg fun i _ => hp i
    linarith
  have hb1 : b ≤ 1 := by
    have : 0 ≤ ∑ i ∈ T, q i := Finset.sum_nonneg fun i _ => hq i
    linarith
  have habs_a : 0 < a → 0 < b := by
    intro ha_pos
    have hex : ∃ i ∈ S, 0 < p i := by
      by_contra hall; push Not at hall
      have : a = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hp i)
      linarith
    obtain ⟨i, hiS, hpi⟩ := hex
    exact lt_of_lt_of_le (habs i hpi) (Finset.single_le_sum (fun j _ => hq j) hiS)
  have habs_1a : 0 < 1 - a → 0 < 1 - b := by
    intro h1a_pos
    rw [← hpT] at h1a_pos
    have hex : ∃ i ∈ T, 0 < p i := by
      by_contra hall; push Not at hall
      have : ∑ i ∈ T, p i = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hp i)
      linarith
    obtain ⟨i, hiT, hpi⟩ := hex
    rw [← hqT]
    exact lt_of_lt_of_le (habs i hpi) (Finset.single_le_sum (fun j _ => hq j) hiT)
  have htv : ∑ i : ι, |p i - q i| = 2 * (a - b) := by
    rw [← hST_un, Finset.sum_union hST_disj]
    have hS : ∑ i ∈ S, |p i - q i| = a - b := by
      rw [Finset.sum_congr rfl fun i hi => abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hi).2),
          Finset.sum_sub_distrib]
    have hT : ∑ i ∈ T, |p i - q i| = (1 - b) - (1 - a) := by
      have hcongr : ∑ i ∈ T, |p i - q i| = ∑ i ∈ T, (q i - p i) :=
        Finset.sum_congr rfl fun i hi => by
          have hnot : ¬ q i ≤ p i := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hnot)), neg_sub]
      rw [hcongr, Finset.sum_sub_distrib, hpT, hqT]
    rw [hS, hT]; ring
  have hbin := binary_pinsker ha0 ha1 hb0 hb1 habs_a habs_1a
  have hls1 := kl_sum_le_sum_kl S p q (fun i _ => hp i) (fun i _ => hq i) (fun i _ => habs i)
  have hls2 := kl_sum_le_sum_kl T p q (fun i _ => hp i) (fun i _ => hq i) (fun i _ => habs i)
  rw [hpT, hqT] at hls2
  have hkl_sum : ∑ i : ι, klTerm (p i) (q i) =
      (∑ i ∈ S, klTerm (p i) (q i)) + (∑ i ∈ T, klTerm (p i) (q i)) := by
    rw [← hST_un, Finset.sum_union hST_disj]
  rw [htv, hkl_sum]
  nlinarith

/-- **Corollary 4b' (L1 Mutual Information Pinsker Bound):**
`(1/2) * (∑_{a, b} |P(f=a, g=b) - P(f=a)P(g=b)|)² ≤ I(f ; g)`. -/
theorem mi_pinsker_l1 {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (P : FinDist Ω) (f : Ω → α) (g : Ω → β) :
    (1 : ℝ) / 2 * (∑ x : α × β,
      |P.prob (fun ω => (f ω, g ω)) x - P.prob f x.1 * P.prob g x.2|) ^ 2 ≤ P.MI f g := by
  rw [P.MI_eq_kl f g]
  apply pinsker_inequality
  · intro x; exact P.prob_nonneg _ x
  · intro x; exact mul_nonneg (P.prob_nonneg f x.1) (P.prob_nonneg g x.2)
  · exact P.sum_prob (fun ω => (f ω, g ω))
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, P.sum_prob g, mul_one]
    exact P.sum_prob f
  · intro x hx
    exact mul_pos (P.prob_pos_fst_of_pair f g hx) (P.prob_pos_snd_of_pair f g hx)

/-- **Corollary 4b'' (L1 Conditional Mutual Information Pinsker Bound):**
`(1/2) * (∑_{a, b, c} |P(f=a, g=b, h=c) - P(f=a, h=c)P(g=b, h=c) / P(h=c)|)² ≤ I(f ; g | h)`. -/
theorem cmi_pinsker_l1 {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : FinDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    (1 : ℝ) / 2 * (∑ c : γ, ∑ a : α, ∑ b : β,
      |P.prob (fun ω => (f ω, (g ω, h ω))) (a, (b, c)) -
        if P.prob h c = 0 then 0 else
          P.prob (fun ω => (f ω, h ω)) (a, c) * P.prob (fun ω => (g ω, h ω)) (b, c) / P.prob h c|) ^ 2 ≤
      P.CMI f g h := by
  classical
  -- For each c with P(h=c) > 0, apply `pinsker_inequality` to conditional distributions on α × β,
  -- then apply Cauchy-Schwarz across `c : γ`!
  let tv (c : γ) : ℝ := ∑ a : α, ∑ b : β,
    |P.prob (fun ω => (f ω, (g ω, h ω))) (a, (b, c)) -
      if P.prob h c = 0 then 0 else
        P.prob (fun ω => (f ω, h ω)) (a, c) * P.prob (fun ω => (g ω, h ω)) (b, c) / P.prob h c|
  let klc (c : γ) : ℝ := ∑ x : α × β,
    klTerm (P.prob (fun ω => (f ω, (g ω, h ω))) (x.1, (x.2, c)))
      (if P.prob h c = 0 then 0 else
        P.prob (fun ω => (f ω, h ω)) (x.1, c) * P.prob (fun ω => (g ω, h ω)) (x.2, c) / P.prob h c)
  have hcmi_eq : P.CMI f g h = ∑ c : γ, klc c := by
    rw [P.CMI_eq_kl f g h]
    -- Reindex `(α × β × γ)` as `c : γ` outside `x : α × β`!
    rw [Fintype.sum_prod_type]
    have hsw : ∑ a : α, ∑ bc : β × γ,
        klTerm (P.prob (fun ω => (f ω, (g ω, h ω))) (a, bc))
          (if P.prob h bc.2 = 0 then 0 else
            P.prob (fun ω => (f ω, h ω)) (a, bc.2) * P.prob (fun ω => (g ω, h ω)) bc / P.prob h bc.2) =
      ∑ c : γ, klc c := by
      simp_rw [Fintype.sum_prod_type]
      trans ∑ a : α, ∑ c : γ, ∑ b : β,
          klTerm (P.prob (fun ω => (f ω, (g ω, h ω))) (a, (b, c)))
            (if P.prob h c = 0 then 0 else
              P.prob (fun ω => (f ω, h ω)) (a, c) * P.prob (fun ω => (g ω, h ω)) (b, c) / P.prob h c)
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        dsimp [klc]; rw [Fintype.sum_prod_type]
    exact hsw
  -- For each c : γ, show `(1/2) * (tv c)^2 ≤ P(h=c) * klc c`!
  have hper_c : ∀ c : γ, (1 : ℝ) / 2 * (tv c) ^ 2 ≤ P.prob h c * klc c := by
    intro c
    by_cases hcz : P.prob h c = 0
    · have htv0 : tv c = 0 := by
        dsimp [tv]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        have hp3 : P.prob (fun ω => (f ω, (g ω, h ω))) (a, (b, c)) = 0 := by
          have := P.prob_pair_eq_zero_of_snd (fun ω => (f ω, g ω)) h hcz (a, b)
          have heq : P.prob (fun ω => (f ω, (g ω, h ω))) (a, (b, c)) =
              P.prob (fun ω => ((f ω, g ω), h ω)) ((a, b), c) := by
            simp only [FinDist.prob, FinDist.map]
            refine Finset.sum_congr rfl fun ω _ => by simp [Prod.mk.injEq, and_assoc]
          rw [heq, this]
        simp [hcz, hp3]
      simp [hcz, htv0]
    · have hc_pos : 0 < P.prob h c := lt_of_le_of_ne (P.prob_nonneg h c) (Ne.symm hcz)
      let pc : α × β → ℝ := fun x => P.prob (fun ω => (f ω, (g ω, h ω))) (x.1, (x.2, c)) / P.prob h c
      let qc : α × β → ℝ := fun x =>
        (P.prob (fun ω => (f ω, h ω)) (x.1, c) / P.prob h c) *
        (P.prob (fun ω => (g ω, h ω)) (x.2, c) / P.prob h c)
      have hpc_nn : ∀ x, 0 ≤ pc x := fun x => div_nonneg (P.prob_nonneg _ _) (le_of_lt hc_pos)
      have hqc_nn : ∀ x, 0 ≤ qc x := fun x =>
        mul_nonneg (div_nonneg (P.prob_nonneg _ _) (le_of_lt hc_pos))
          (div_nonneg (P.prob_nonneg _ _) (le_of_lt hc_pos))
      have hpc_sum : ∑ x : α × β, pc x = 1 := by
        dsimp [pc]; rw [← Finset.sum_div]
        have htot : ∑ x : α × β, P.prob (fun ω => (f ω, (g ω, h ω))) (x.1, (x.2, c)) = P.prob h c := by
          have := P.prob_pair_sum_fst (fun ω => (f ω, g ω)) h c
          rw [← this]
          refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
          simp only [FinDist.prob, FinDist.map]
          refine Finset.sum_congr rfl fun ω _ => by simp [Prod.mk.injEq, and_assoc]
        rw [htot, div_self (ne_of_gt hc_pos)]
      have hqc_sum : ∑ x : α × β, qc x = 1 := by
        dsimp [qc]; rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, ← Finset.sum_div, P.prob_pair_sum_fst g h c,
          div_self (ne_of_gt hc_pos), mul_one, ← Finset.sum_div, P.prob_pair_sum_fst f h c,
          div_self (ne_of_gt hc_pos)]
      have habs : ∀ x, 0 < pc x → 0 < qc x := by
        intro ⟨a, b⟩ hx
        have h3 : 0 < P.prob (fun ω => (f ω, (g ω, h ω))) (a, (b, c)) := (div_pos_iff_of_pos_right hc_pos).mp hx
        rcases (P.prob_pos_iff _ (a, (b, c))).mp h3 with ⟨ω, hω, hpω⟩
        have hfa : f ω = a := (Prod.mk.inj hω).1
        have hgb : g ω = b := (Prod.mk.inj (Prod.mk.inj hω).2).1
        have hhc : h ω = c := (Prod.mk.inj (Prod.mk.inj hω).2).2
        have hfh : 0 < P.prob (fun ω => (f ω, h ω)) (a, c) :=
          (P.prob_pos_iff _ (a, c)).mpr ⟨ω, Prod.ext hfa hhc, hpω⟩
        have hgh : 0 < P.prob (fun ω => (g ω, h ω)) (b, c) :=
          (P.prob_pos_iff _ (b, c)).mpr ⟨ω, Prod.ext hgb hhc, hpω⟩
        exact mul_pos (div_pos hfh hc_pos) (div_pos hgh hc_pos)
      have hpin := pinsker_inequality pc qc hpc_nn hqc_nn hpc_sum hqc_sum habs
      have htv_eq : tv c = P.prob h c * ∑ x : α × β, |pc x - qc x| := by
        dsimp [tv, pc, qc]
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [hcz, ↓reduceIte]
        calc |P.prob (fun ω => (f ω, (g ω, h ω))) (a, (b, c)) -
                P.prob (fun ω => (f ω, h ω)) (a, c) * P.prob (fun ω => (g ω, h ω)) (b, c) / P.prob h c|
            = |P.prob h c * (P.prob (fun ω => (f ω, (g ω, h ω))) (a, (b, c)) / P.prob h c -
                P.prob (fun ω => (f ω, h ω)) (a, c) / P.prob h c *
                  (P.prob (fun ω => (g ω, h ω)) (b, c) / P.prob h c))| := by
              congr 1; field_simp [hcz]
          _ = P.prob h c * |P.prob (fun ω => (f ω, (g ω, h ω))) (a, (b, c)) / P.prob h c -
                P.prob (fun ω => (f ω, h ω)) (a, c) / P.prob h c *
                  (P.prob (fun ω => (g ω, h ω)) (b, c) / P.prob h c)| := by
              rw [abs_mul, abs_of_pos hc_pos]
      have hkl_eq : klc c = P.prob h c * ∑ x : α × β, klTerm (pc x) (qc x) := by
        dsimp [klc, pc, qc]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [hcz, ↓reduceIte]
        by_cases hpx : P.prob (fun ω => (f ω, (g ω, h ω))) (x.1, (x.2, c)) ≤ 0
        · have hz : P.prob (fun ω => (f ω, (g ω, h ω))) (x.1, (x.2, c)) = 0 :=
            le_antisymm hpx (P.prob_nonneg _ _)
          simp [klTerm, hz]
        · push Not at hpx
          have hdiv_pos : 0 < P.prob (fun ω => (f ω, (g ω, h ω))) (x.1, (x.2, c)) / P.prob h c :=
            div_pos hpx hc_pos
          simp only [klTerm, not_le.mpr hpx, not_le.mpr hdiv_pos, ↓reduceIte]
          have hrat : (P.prob (fun ω => (f ω, (g ω, h ω))) (x.1, (x.2, c)) / P.prob h c) /
              (P.prob (fun ω => (f ω, h ω)) (x.1, c) / P.prob h c *
                (P.prob (fun ω => (g ω, h ω)) (x.2, c) / P.prob h c)) =
              P.prob (fun ω => (f ω, (g ω, h ω))) (x.1, (x.2, c)) /
                (P.prob (fun ω => (f ω, h ω)) (x.1, c) * P.prob (fun ω => (g ω, h ω)) (x.2, c) / P.prob h c) := by
            field_simp [hcz]
          rw [hrat]; field_simp [hcz]
      rw [htv_eq, hkl_eq]
      have hmul := mul_le_mul_of_nonneg_left hpin (sq_nonneg (P.prob h c))
      nlinarith
  -- Apply Cauchy-Schwarz: `(∑_c tv c)² ≤ (∑_c P(h=c)) * (∑_c (tv c)² / P(h=c))` (done cleanly without dividing by 0!)
  have hcs : (∑ c : γ, tv c) ^ 2 ≤ 2 * ∑ c : γ, klc c := by
    have hklc_nn : ∀ c : γ, 0 ≤ klc c := fun c => by
      by_cases hcz : P.prob h c = 0
      · dsimp [klc]
        have h0 : ∀ x : α × β, P.prob (fun ω => (f ω, (g ω, h ω))) (x.1, (x.2, c)) = 0 := by
          rintro ⟨a, b⟩
          have := P.prob_pair_eq_zero_of_snd (fun ω => (f ω, g ω)) h hcz (a, b)
          have heq : P.prob (fun ω => (f ω, (g ω, h ω))) (a, (b, c)) =
              P.prob (fun ω => ((f ω, g ω), h ω)) ((a, b), c) := by
            simp only [FinDist.prob, FinDist.map]
            refine Finset.sum_congr rfl fun ω _ => by simp [Prod.mk.injEq, and_assoc]
          rw [heq, this]
        exact le_of_eq (Finset.sum_eq_zero fun x _ => by simp [klTerm, h0 x]).symm
      · have hc_pos : 0 < P.prob h c := lt_of_le_of_ne (P.prob_nonneg h c) (Ne.symm hcz)
        have h1 := hper_c c
        have hnn : 0 ≤ (1 : ℝ) / 2 * (tv c) ^ 2 := by positivity
        nlinarith
    have hle_sqrt : ∀ c : γ, tv c ≤ Real.sqrt (P.prob h c) * Real.sqrt (2 * klc c) := by
      intro c
      have htv_nn : 0 ≤ tv c := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hsq : (tv c) ^ 2 ≤ P.prob h c * (2 * klc c) := by linarith [hper_c c]
      calc tv c = Real.sqrt ((tv c) ^ 2) := (Real.sqrt_sq htv_nn).symm
        _ ≤ Real.sqrt (P.prob h c * (2 * klc c)) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (P.prob h c) * Real.sqrt (2 * klc c) := Real.sqrt_mul (P.prob_nonneg h c) _
    have hsum_le : ∑ c : γ, tv c ≤ ∑ c : γ, Real.sqrt (P.prob h c) * Real.sqrt (2 * klc c) :=
      Finset.sum_le_sum fun c _ => hle_sqrt c
    have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset γ)
      (fun c => Real.sqrt (P.prob h c)) (fun c => Real.sqrt (2 * klc c))
    have hsq1 : ∑ c : γ, (Real.sqrt (P.prob h c)) ^ 2 = 1 := by
      rw [Finset.sum_congr rfl fun c _ => Real.sq_sqrt (P.prob_nonneg h c), P.sum_prob h]
    have hsq2 : ∑ c : γ, (Real.sqrt (2 * klc c)) ^ 2 = 2 * ∑ c : γ, klc c := by
      rw [Finset.sum_congr rfl fun c _ => Real.sq_sqrt (by linarith [hklc_nn c]), ← Finset.mul_sum]
    rw [hsq1, hsq2, one_mul] at hcs_sq
    have htv_sum_nn : 0 ≤ ∑ c : γ, tv c :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact le_trans (pow_le_pow_left₀ htv_sum_nn hsum_le 2) hcs_sq
  rw [hcmi_eq]; linarith

/-- **Theorem 4c (Exact Shannon Deficit Identity):**
For ANY joint distribution `P`, ANY sites `V`, ANY inputs `X` and outputs `Z`:
1. Per-site exact identity:
   `I(X; Z) - I(X_p; Z_p | X_{-p}) = I(X; Z_{-p} | Z_p) + I(X_{-p}; Z_p)`;
2. Global summed identity:
   `|V| · I(X; Z) - ∑ p : V, I(X_p; Z_p | X_{-p}) = ∑ p : V, (I(X; Z_{-p} | Z_p) + I(X_{-p}; Z_p))`. -/
theorem exact_shannon_deficit_identity {Ω V : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]
    {α γ : V → Type*} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    [∀ v, Fintype (γ v)] [∀ v, DecidableEq (γ v)]
    (P : FinDist Ω) (X : ∀ v : V, Ω → α v) (Z : ∀ v : V, Ω → γ v) :
    (∀ p : V,
      P.MI (fun ω u => X u ω) (fun ω u => Z u ω) - P.CMI (X p) (Z p) (minusState X p) =
        P.CMI (fun ω u => X u ω) (minusState Z p) (Z p) + P.MI (minusState X p) (Z p)) ∧
    ((Fintype.card V : ℝ) * P.MI (fun ω u => X u ω) (fun ω u => Z u ω) -
        ∑ p : V, P.CMI (X p) (Z p) (minusState X p) =
      ∑ p : V, (P.CMI (fun ω u => X u ω) (minusState Z p) (Z p) + P.MI (minusState X p) (Z p))) := by
  have hper : ∀ p : V,
      P.MI (fun ω u => X u ω) (fun ω u => Z u ω) - P.CMI (X p) (Z p) (minusState X p) =
        P.CMI (fun ω u => X u ω) (minusState Z p) (Z p) + P.MI (minusState X p) (Z p) := by
    intro p
    let Xall : Ω → (∀ u : V, α u) := fun ω u => X u ω
    let Zall : Ω → (∀ u : V, γ u) := fun ω u => Z u ω
    let eX : (∀ u : V, α u) ≃ (α p × (∀ u : {u : V // u ≠ p}, α u.1)) :=
      { toFun := fun x => (x p, fun u => x u.1)
        invFun := fun ⟨xp, xr⟩ u => if h : u = p then h ▸ xp else xr ⟨u, h⟩
        left_inv := fun x => by
          funext u
          by_cases h : u = p
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨xp, xr⟩ => by
          apply Prod.ext
          · simp
          · funext ⟨u, hu⟩; simp [hu] }
    let eZ : (∀ u : V, γ u) ≃ (γ p × (∀ u : {u : V // u ≠ p}, γ u.1)) :=
      { toFun := fun z => (z p, fun u => z u.1)
        invFun := fun ⟨zp, zr⟩ u => if h : u = p then h ▸ zp else zr ⟨u, h⟩
        left_inv := fun z => by
          funext u
          by_cases h : u = p
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨zp, zr⟩ => by
          apply Prod.ext
          · simp
          · funext ⟨u, hu⟩; simp [hu] }
    -- Chain rule 1: I(X; Z) = I(X; Z_p) + I(X; Z_{-p} | Z_p)
    have hZchain : P.MI Xall Zall = P.MI Xall (Z p) + P.CMI Xall (minusState Z p) (Z p) := by
      have h1 : P.MI Xall Zall = P.MI Xall (fun ω => (Z p ω, minusState Z p ω)) := by
        simp only [FinDist.MI]
        have ha : P.H (fun ω => (Z p ω, minusState Z p ω)) = P.H Zall :=
          P.H_comp_injective Zall eZ eZ.injective
        have hb : P.H (fun ω => (Xall ω, (Z p ω, minusState Z p ω))) = P.H (fun ω => (Xall ω, Zall ω)) :=
          P.H_comp_injective (fun ω => (Xall ω, Zall ω))
            (Equiv.prodCongr (Equiv.refl _) eZ) (Equiv.prodCongr (Equiv.refl _) eZ).injective
        rw [ha, hb]
      rw [h1, P.MI_pair_eq_add_CMI Xall (Z p) (minusState Z p)]
    -- Chain rule 2: I(X; Z_p) = I(X_{-p}; Z_p) + I(X_p; Z_p | X_{-p})
    have hXchain : P.MI Xall (Z p) = P.MI (minusState X p) (Z p) + P.CMI (X p) (Z p) (minusState X p) := by
      rw [P.MI_symm Xall (Z p), P.MI_symm (minusState X p) (Z p), P.CMI_symm (X p) (Z p) (minusState X p)]
      have h1 : P.MI (Z p) Xall = P.MI (Z p) (fun ω => (minusState X p ω, X p ω)) := by
        let eX' : (∀ u : V, α u) ≃ ((∀ u : {u : V // u ≠ p}, α u.1) × α p) := eX.trans (Equiv.prodComm _ _)
        simp only [FinDist.MI]
        have ha : P.H (fun ω => (minusState X p ω, X p ω)) = P.H Xall :=
          P.H_comp_injective Xall eX' eX'.injective
        have hb : P.H (fun ω => (Z p ω, (minusState X p ω, X p ω))) = P.H (fun ω => (Z p ω, Xall ω)) :=
          P.H_comp_injective (fun ω => (Z p ω, Xall ω))
            (Equiv.prodCongr (Equiv.refl _) eX') (Equiv.prodCongr (Equiv.refl _) eX').injective
        rw [ha, hb]
      rw [h1, P.MI_pair_eq_add_CMI (Z p) (minusState X p) (X p)]
    linarith
  refine ⟨hper, ?_⟩
  have hsum := Finset.sum_congr rfl fun p (_ : p ∈ Finset.univ) => hper p
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact hsum

/-- **Theorem 4d (Quantitative Self-Free Stability Near Equality):**
Let `Δ_tot := |V| · I(X; Z) - ∑ p, I(X_p; Z_p | X_{-p})` be the global Shannon deficit.
Then the sum of squared expected L1 total-variation distances between `(X_{-p}, Z_p)` and the
self-free product `P_{X_{-p}} × P_{Z_p}` is bounded by `2 · Δ_tot`:
`∑ p : V, (∑_{x_{-p}, z_p} |P(X_{-p}=x_{-p}, Z_p=z_p) - P(X_{-p}=x_{-p}) P(Z_p=z_p)|)² ≤ 2 · Δ_tot`! -/
theorem quantitative_self_free_stability {Ω V : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]
    {α γ : V → Type*} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    [∀ v, Fintype (γ v)] [∀ v, DecidableEq (γ v)]
    (P : FinDist Ω) (X : ∀ v : V, Ω → α v) (Z : ∀ v : V, Ω → γ v) :
    ∑ p : V, (∑ xz : (∀ u : {u : V // u ≠ p}, α u.1) × γ p,
      |P.prob (fun ω => (minusState X p ω, Z p ω)) xz -
        P.prob (minusState X p) xz.1 * P.prob (Z p) xz.2|) ^ 2 ≤
      2 * ((Fintype.card V : ℝ) * P.MI (fun ω u => X u ω) (fun ω u => Z u ω) -
        ∑ p : V, P.CMI (X p) (Z p) (minusState X p)) := by
  have hid := (exact_shannon_deficit_identity P X Z).2
  rw [hid, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have hpin := mi_pinsker_l1 P (minusState X p) (Z p)
  have hcmi_nn := P.CMI_nonneg (fun ω u => X u ω) (minusState Z p) (Z p)
  linarith

/-- Conditional posterior probability `P(f = a | g = b)` (0 if `P(g = b) = 0`). -/
noncomputable def condProb {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (P : FinDist Ω) (f : Ω → α) (g : Ω → β) (a : α) (b : β) : ℝ :=
  if P.prob g b = 0 then 0 else P.prob (fun ω => (f ω, g ω)) (a, b) / P.prob g b

private lemma cmi_pinsker_half {Ω α β₁ β₂ : Type*}
    [Fintype Ω] [Fintype α] [Fintype β₁] [Fintype β₂]
    [DecidableEq α] [DecidableEq β₁] [DecidableEq β₂]
    (P : FinDist Ω) (X : Ω → α) (U : Ω → β₁) (W : Ω → β₂) :
    ∑ u : β₁, ∑ w : β₂, ∑ x : α,
      |P.prob (fun ω => (X ω, (W ω, U ω))) (x, (w, u)) -
        P.prob (fun ω => (U ω, W ω)) (u, w) * condProb P X U x u| ≤
      Real.sqrt (2 * P.CMI X W U) := by
  have hpin := cmi_pinsker_l1 P X W U
  have hterm_eq : ∀ (u : β₁) (w : β₂) (x : α),
      P.prob (fun ω => (U ω, W ω)) (u, w) * condProb P X U x u =
        if P.prob U u = 0 then 0 else
          P.prob (fun ω => (X ω, U ω)) (x, u) * P.prob (fun ω => (W ω, U ω)) (w, u) / P.prob U u := by
    intro u w x
    dsimp [condProb]
    by_cases huz : P.prob U u = 0
    · simp [huz]
    · simp only [huz, ↓reduceIte]
      have hsw : P.prob (fun ω => (U ω, W ω)) (u, w) = P.prob (fun ω => (W ω, U ω)) (w, u) := by
        simp only [FinDist.prob, FinDist.map]
        refine Finset.sum_congr rfl fun ω _ => by simp [Prod.mk.injEq, and_comm]
      rw [hsw]; ring
  have hsum_eq :
      ∑ u : β₁, ∑ w : β₂, ∑ x : α,
        |P.prob (fun ω => (X ω, (W ω, U ω))) (x, (w, u)) -
          P.prob (fun ω => (U ω, W ω)) (u, w) * condProb P X U x u| =
      ∑ u : β₁, ∑ x : α, ∑ w : β₂,
        |P.prob (fun ω => (X ω, (W ω, U ω))) (x, (w, u)) -
          if P.prob U u = 0 then 0 else
            P.prob (fun ω => (X ω, U ω)) (x, u) * P.prob (fun ω => (W ω, U ω)) (w, u) / P.prob U u| := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => by rw [hterm_eq u w x]
  rw [hsum_eq]
  have hnn : 0 ≤ ∑ u : β₁, ∑ x : α, ∑ w : β₂,
      |P.prob (fun ω => (X ω, (W ω, U ω))) (x, (w, u)) -
        if P.prob U u = 0 then 0 else
          P.prob (fun ω => (X ω, U ω)) (x, u) * P.prob (fun ω => (W ω, U ω)) (w, u) / P.prob U u| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc _ = Real.sqrt ((_) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (2 * P.CMI X W U) := Real.sqrt_le_sqrt (by linarith)

/-- **Theorem 4e (Quantitative `O(√Δ)` Pairwise Posterior Agreement & Emergent Determinism):**
Let `X : Ω → α`, `Zp : Ω → γ₁`, `Zr : Ω → γ₂` with deficits
`δ_p := I(X; Zr | Zp)` and `δ_r := I(X; Zp | Zr)` (note for distinct sites `p ≠ r`, `δ_p ≤ Δ_p`
and `δ_r ≤ Δ_r` by data processing from `I(X; Z_{-p} | Z_p)`!).
1. **Unconditional Pairwise Posterior Concentration (ANY noise — even correlated!):**
   `∑_{z_p, z_r} P(Z_p=z_p, Z_r=z_r) · ∑_x |P(X=x | Z_p=z_p) - P(X=x | Z_r=z_r)| ≤ √(2 δ_p) + √(2 δ_r)`;
2. **Quantitative Emergent Determinism (when `Z_p ⊥ Z_r | X`, i.e., `I(Z_p; Z_r | X) = 0`):**
   Defining the deterministic posterior-expectation map `F_r(x, x') := ∑_{z_r} P(Z_r=z_r | X=x) · P(X=x' | Z_r=z_r)`,
   `∑_{x, z_p} P(X=x, Z_p=z_p) · ∑_{x'} |P(X=x' | Z_p=z_p) - F_r(x, x')| ≤ √(2 δ_p) + √(2 δ_r)`!
   (Directly upgrading `CAND-2806`'s exact zero-noise determinism theorem to `O(√Δ)` stability!) -/
theorem quantitative_posterior_concentration {Ω α γ₁ γ₂ : Type*}
    [Fintype Ω] [Fintype α] [Fintype γ₁] [Fintype γ₂]
    [DecidableEq α] [DecidableEq γ₁] [DecidableEq γ₂]
    (P : FinDist Ω) (X : Ω → α) (Zp : Ω → γ₁) (Zr : Ω → γ₂) :
    let δp := P.CMI X Zr Zp
    let δr := P.CMI X Zp Zr
    (∑ zp : γ₁, ∑ zr : γ₂, P.prob (fun ω => (Zp ω, Zr ω)) (zp, zr) *
      ∑ x : α, |condProb P X Zp x zp - condProb P X Zr x zr|) ≤
      Real.sqrt (2 * δp) + Real.sqrt (2 * δr) ∧
    (P.CMI Zp Zr X = 0 →
      (∑ x : α, ∑ zp : γ₁, P.prob (fun ω => (X ω, Zp ω)) (x, zp) *
        ∑ x' : α, |condProb P X Zp x' zp -
          ∑ zr : γ₂, condProb P Zr X zr x * condProb P X Zr x' zr|) ≤
        Real.sqrt (2 * δp) + Real.sqrt (2 * δr)) := by
  dsimp only
  have h1 := cmi_pinsker_half P X Zp Zr
  have h2 := cmi_pinsker_half P X Zr Zp
  -- Part 1: Triangle inequality between `P(X, Zp, Zr) - P(Zp, Zr) P(X|Zp)` and `P(X, Zr, Zp) - P(Zr, Zp) P(X|Zr)`!
  have hpart1 :
      (∑ zp : γ₁, ∑ zr : γ₂, P.prob (fun ω => (Zp ω, Zr ω)) (zp, zr) *
        ∑ x : α, |condProb P X Zp x zp - condProb P X Zr x zr|) ≤
        Real.sqrt (2 * P.CMI X Zr Zp) + Real.sqrt (2 * P.CMI X Zp Zr) := by
    have hrew :
        (∑ zp : γ₁, ∑ zr : γ₂, P.prob (fun ω => (Zp ω, Zr ω)) (zp, zr) *
          ∑ x : α, |condProb P X Zp x zp - condProb P X Zr x zr|) =
        ∑ zp : γ₁, ∑ zr : γ₂, ∑ x : α,
          |P.prob (fun ω => (Zp ω, Zr ω)) (zp, zr) * condProb P X Zp x zp -
            P.prob (fun ω => (Zr ω, Zp ω)) (zr, zp) * condProb P X Zr x zr| := by
      refine Finset.sum_congr rfl fun zp _ => Finset.sum_congr rfl fun zr _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsw : P.prob (fun ω => (Zp ω, Zr ω)) (zp, zr) = P.prob (fun ω => (Zr ω, Zp ω)) (zr, zp) := by
        simp only [FinDist.prob, FinDist.map]
        refine Finset.sum_congr rfl fun ω _ => by simp [Prod.mk.injEq, and_comm]
      calc P.prob (fun ω => (Zp ω, Zr ω)) (zp, zr) * |condProb P X Zp x zp - condProb P X Zr x zr|
          = |P.prob (fun ω => (Zp ω, Zr ω)) (zp, zr) * (condProb P X Zp x zp - condProb P X Zr x zr)| := by
            rw [abs_mul, abs_of_nonneg (P.prob_nonneg _ (zp, zr))]
        _ = |P.prob (fun ω => (Zp ω, Zr ω)) (zp, zr) * condProb P X Zp x zp -
              P.prob (fun ω => (Zr ω, Zp ω)) (zr, zp) * condProb P X Zr x zr| := by
            rw [mul_sub, hsw]
    rw [hrew]
    have htri :
        ∑ zp : γ₁, ∑ zr : γ₂, ∑ x : α,
          |P.prob (fun ω => (Zp ω, Zr ω)) (zp, zr) * condProb P X Zp x zp -
            P.prob (fun ω => (Zr ω, Zp ω)) (zr, zp) * condProb P X Zr x zr| ≤
        (∑ zp : γ₁, ∑ zr : γ₂, ∑ x : α,
          |P.prob (fun ω => (X ω, (Zr ω, Zp ω))) (x, (zr, zp)) -
            P.prob (fun ω => (Zp ω, Zr ω)) (zp, zr) * condProb P X Zp x zp|) +
        (∑ zr : γ₂, ∑ zp : γ₁, ∑ x : α,
          |P.prob (fun ω => (X ω, (Zp ω, Zr ω))) (x, (zp, zr)) -
            P.prob (fun ω => (Zr ω, Zp ω)) (zr, zp) * condProb P X Zr x zr|) := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset γ₂))]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun zp _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun zr _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have h3eq : P.prob (fun ω => (X ω, (Zr ω, Zp ω))) (x, (zr, zp)) =
          P.prob (fun ω => (X ω, (Zp ω, Zr ω))) (x, (zp, zr)) := by
        simp only [FinDist.prob, FinDist.map]
        refine Finset.sum_congr rfl fun ω _ => by simp [Prod.mk.injEq, and_comm]
      rw [h3eq]
      have hab := abs_sub_le
        (P.prob (fun ω => (Zp ω, Zr ω)) (zp, zr) * condProb P X Zp x zp)
        (P.prob (fun ω => (X ω, (Zp ω, Zr ω))) (x, (zp, zr)))
        (P.prob (fun ω => (Zr ω, Zp ω)) (zr, zp) * condProb P X Zr x zr)
      have hcomm :
          |P.prob (fun ω => (Zp ω, Zr ω)) (zp, zr) * condProb P X Zp x zp -
            P.prob (fun ω => (X ω, (Zp ω, Zr ω))) (x, (zp, zr))| =
          |P.prob (fun ω => (X ω, (Zp ω, Zr ω))) (x, (zp, zr)) -
            P.prob (fun ω => (Zp ω, Zr ω)) (zp, zr) * condProb P X Zp x zp| := abs_sub_comm _ _
      linarith
    linarith
  refine ⟨hpart1, fun hind => ?_⟩
  -- Part 2: Under `P.CMI Zp Zr X = 0`, `P(Zp=zp, Zr=zr, X=x) = P(X=x, Zp=zp) * P(Zr=zr | X=x)`,
  -- so pushing the sum over `zr` inside `|·|` bounds the determinism residual by Part 1!
  have hci := (P.CMI_eq_zero_iff Zp Zr X).mp hind
  have hfact : ∀ (x : α) (zp : γ₁) (zr : γ₂),
      P.prob (fun ω => (Zp ω, (Zr ω, X ω))) (zp, (zr, x)) =
        P.prob (fun ω => (X ω, Zp ω)) (x, zp) * condProb P Zr X zr x := by
    intro x zp zr
    have hci' := hci zp zr x
    dsimp [condProb]
    by_cases hxz : P.prob X x = 0
    · simp only [hxz, ↓reduceIte, mul_zero]
      have hpxz : P.prob (fun ω => (Zp ω, (Zr ω, X ω))) (zp, (zr, x)) = 0 := by
        have := P.prob_pair_eq_zero_of_snd (fun ω => (Zp ω, Zr ω)) X hxz (zp, zr)
        have heq : P.prob (fun ω => (Zp ω, (Zr ω, X ω))) (zp, (zr, x)) =
            P.prob (fun ω => ((Zp ω, Zr ω), X ω)) ((zp, zr), x) := by
          simp only [FinDist.prob, FinDist.map]
          refine Finset.sum_congr rfl fun ω _ => by simp [Prod.mk.injEq, and_assoc]
        rw [heq, this]
      exact hpxz
    · simp only [hxz, ↓reduceIte]
      have hsw : P.prob (fun ω => (Zp ω, X ω)) (zp, x) = P.prob (fun ω => (X ω, Zp ω)) (x, zp) := by
        simp only [FinDist.prob, FinDist.map]
        refine Finset.sum_congr rfl fun ω _ => by simp [Prod.mk.injEq, and_comm]
      calc P.prob (fun ω => (Zp ω, (Zr ω, X ω))) (zp, (zr, x))
          = (P.prob (fun ω => (Zp ω, (Zr ω, X ω))) (zp, (zr, x)) * P.prob X x) / P.prob X x :=
            (mul_div_cancel_right₀ _ hxz).symm
        _ = (P.prob (fun ω => (Zp ω, X ω)) (zp, x) * P.prob (fun ω => (Zr ω, X ω)) (zr, x)) / P.prob X x := by
            rw [hci']
        _ = P.prob (fun ω => (X ω, Zp ω)) (x, zp) * (P.prob (fun ω => (Zr ω, X ω)) (zr, x) / P.prob X x) := by
            rw [hsw]; ring
  have hsum_zr_one : ∀ x : α, P.prob X x ≠ 0 → ∑ zr : γ₂, condProb P Zr X zr x = 1 := by
    intro x hxz
    dsimp [condProb]
    simp only [hxz, ↓reduceIte]
    rw [← Finset.sum_div, P.prob_pair_sum_fst Zr X x, div_self hxz]
  have hbound2 :
      (∑ x : α, ∑ zp : γ₁, P.prob (fun ω => (X ω, Zp ω)) (x, zp) *
        ∑ x' : α, |condProb P X Zp x' zp -
          ∑ zr : γ₂, condProb P Zr X zr x * condProb P X Zr x' zr|) ≤
      ∑ zp : γ₁, ∑ zr : γ₂, P.prob (fun ω => (Zp ω, Zr ω)) (zp, zr) *
        ∑ x' : α, |condProb P X Zp x' zp - condProb P X Zr x' zr| := by
    have hstep1 : ∀ (x : α) (zp : γ₁),
        P.prob (fun ω => (X ω, Zp ω)) (x, zp) *
          ∑ x' : α, |condProb P X Zp x' zp -
            ∑ zr : γ₂, condProb P Zr X zr x * condProb P X Zr x' zr| ≤
        ∑ zr : γ₂, P.prob (fun ω => (Zp ω, (Zr ω, X ω))) (zp, (zr, x)) *
          ∑ x' : α, |condProb P X Zp x' zp - condProb P X Zr x' zr| := by
      intro x zp
      by_cases hxz : P.prob X x = 0
      · have h0 : P.prob (fun ω => (X ω, Zp ω)) (x, zp) = 0 := P.prob_pair_eq_zero_of_fst X Zp hxz zp
        rw [h0, zero_mul]
        exact Finset.sum_nonneg fun _ _ => mul_nonneg (P.prob_nonneg _ _)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      · rw [Finset.mul_sum]
        have hrew_rhs :
            ∑ zr : γ₂, P.prob (fun ω => (Zp ω, (Zr ω, X ω))) (zp, (zr, x)) *
              ∑ x' : α, |condProb P X Zp x' zp - condProb P X Zr x' zr| =
            ∑ x' : α, P.prob (fun ω => (X ω, Zp ω)) (x, zp) *
              ∑ zr : γ₂, condProb P Zr X zr x * |condProb P X Zp x' zp - condProb P X Zr x' zr| := by
          simp_rw [hfact x zp, mul_assoc, Finset.mul_sum]
          rw [Finset.sum_comm]
        rw [hrew_rhs]
        refine Finset.sum_le_sum fun x' _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (P.prob_nonneg _ _)
        have h1 : condProb P X Zp x' zp - ∑ zr : γ₂, condProb P Zr X zr x * condProb P X Zr x' zr =
            ∑ zr : γ₂, condProb P Zr X zr x * (condProb P X Zp x' zp - condProb P X Zr x' zr) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_zr_one x hxz, one_mul]
        rw [h1]
        calc |∑ zr : γ₂, condProb P Zr X zr x * (condProb P X Zp x' zp - condProb P X Zr x' zr)|
            ≤ ∑ zr : γ₂, |condProb P Zr X zr x * (condProb P X Zp x' zp - condProb P X Zr x' zr)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ zr : γ₂, condProb P Zr X zr x * |condProb P X Zp x' zp - condProb P X Zr x' zr| := by
              refine Finset.sum_congr rfl fun zr _ => ?_
              have hnn : 0 ≤ condProb P Zr X zr x := by
                simp only [condProb, hxz, ↓reduceIte]
                exact div_nonneg (P.prob_nonneg _ _) (P.prob_nonneg _ _)
              rw [abs_mul, abs_of_nonneg hnn]
    calc (∑ x : α, ∑ zp : γ₁, P.prob (fun ω => (X ω, Zp ω)) (x, zp) *
            ∑ x' : α, |condProb P X Zp x' zp -
              ∑ zr : γ₂, condProb P Zr X zr x * condProb P X Zr x' zr|)
        ≤ ∑ x : α, ∑ zp : γ₁, ∑ zr : γ₂, P.prob (fun ω => (Zp ω, (Zr ω, X ω))) (zp, (zr, x)) *
            ∑ x' : α, |condProb P X Zp x' zp - condProb P X Zr x' zr| :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun zp _ => hstep1 x zp
      _ = ∑ zp : γ₁, ∑ zr : γ₂, (∑ x : α, P.prob (fun ω => (Zp ω, (Zr ω, X ω))) (zp, (zr, x))) *
            ∑ x' : α, |condProb P X Zp x' zp - condProb P X Zr x' zr| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun zp _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun zr _ => by rw [Finset.sum_mul]
      _ = ∑ zp : γ₁, ∑ zr : γ₂, P.prob (fun ω => (Zp ω, Zr ω)) (zp, zr) *
            ∑ x' : α, |condProb P X Zp x' zp - condProb P X Zr x' zr| := by
          refine Finset.sum_congr rfl fun zp _ => Finset.sum_congr rfl fun zr _ => ?_
          congr 1
          have hmarg := P.prob_pair_sum_snd (fun ω => (Zp ω, Zr ω)) X (zp, zr)
          rw [← hmarg]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [FinDist.prob, FinDist.map]
          refine Finset.sum_congr rfl fun ω _ => by simp [Prod.mk.injEq, and_assoc]
  exact le_trans hbound2 hpart1

/-- **Theorem 4f (Site-Deficit Bridge to Quantitative Posterior Concentration & Emergent Determinism):**
Directly connects the per-site deficits `Δ_p := I(X; Z_{-p} | Z_p)` and `Δ_r := I(X; Z_{-r} | Z_r)`
appearing in `exact_shannon_deficit_identity` to `quantitative_posterior_concentration` for EVERY
pair of distinct sites `p ≠ r : V` (via data processing `I(X; Z_r | Z_p) ≤ I(X; Z_{-p} | Z_p)`):
1. **Unconditional (arbitrary correlated noise):**
   `E[‖P_{X | Z_p} - P_{X | Z_r}‖₁] ≤ √(2 · Δ_p) + √(2 · Δ_r)`;
2. **Conditional independence (`Z_p ⊥ Z_r | X`):**
   `E[‖P_{X | Z_p} - F_r(X)‖₁] ≤ √(2 · Δ_p) + √(2 · Δ_r)`. -/
theorem site_deficit_posterior_concentration {Ω V α : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]
    [Fintype α] [DecidableEq α]
    {γ : V → Type*} [∀ v, Fintype (γ v)] [∀ v, DecidableEq (γ v)]
    (P : FinDist Ω) (X : Ω → α) (Z : ∀ v : V, Ω → γ v) {p r : V} (hpr : p ≠ r) :
    let Δp := P.CMI X (minusState Z p) (Z p)
    let Δr := P.CMI X (minusState Z r) (Z r)
    ((∑ zp : γ p, ∑ zr : γ r, P.prob (fun ω => (Z p ω, Z r ω)) (zp, zr) *
        ∑ x : α, |condProb P X (Z p) x zp - condProb P X (Z r) x zr|) ≤
      Real.sqrt (2 * Δp) + Real.sqrt (2 * Δr)) ∧
    (P.CMI (Z p) (Z r) X = 0 →
      (∑ x : α, ∑ zp : γ p, P.prob (fun ω => (X ω, Z p ω)) (x, zp) *
        ∑ x' : α, |condProb P X (Z p) x' zp -
          ∑ zr : γ r, condProb P (Z r) X zr x * condProb P X (Z r) x' zr|) ≤
        Real.sqrt (2 * Δp) + Real.sqrt (2 * Δr)) := by
  dsimp only
  have hle_p : P.CMI X (Z r) (Z p) ≤ P.CMI X (minusState Z p) (Z p) :=
    cmi_comp_right_le P X (minusState Z p) (Z p) (fun f => f ⟨r, hpr.symm⟩)
  have hle_r : P.CMI X (Z p) (Z r) ≤ P.CMI X (minusState Z r) (Z r) :=
    cmi_comp_right_le P X (minusState Z r) (Z r) (fun f => f ⟨p, hpr⟩)
  have hsqrt : Real.sqrt (2 * P.CMI X (Z r) (Z p)) + Real.sqrt (2 * P.CMI X (Z p) (Z r)) ≤
      Real.sqrt (2 * P.CMI X (minusState Z p) (Z p)) + Real.sqrt (2 * P.CMI X (minusState Z r) (Z r)) :=
    add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
  obtain ⟨h1, h2⟩ := quantitative_posterior_concentration P X (Z p) (Z r)
  exact ⟨le_trans h1 hsqrt, fun hci => le_trans (h2 hci) hsqrt⟩

end QuantitativeStability

end MathDiscovery.EmergentGeometryStability
