import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.Configuration
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Emergent Projective Geometry, Determinism, and Directed Capacity from Noisy Two-Step Information

This module develops a universal noisy-channel, arbitrary-alphabet theory of two-step passive
information sharing on finite local networks (`CAND-2806`).
-/

namespace MathDiscovery.InformationGeometryCore

open Finset BigOperators

/-! ## Section 1: Finite Probability & Exact Shannon Information Theory -/

/-- A finite probability distribution on a finite type `Ω`. -/
structure FinDist (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  sum_one : ∑ ω : Ω, p ω = 1

namespace FinDist

variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

lemma le_one (P : FinDist Ω) (ω : Ω) : P.p ω ≤ 1 := by
  have h1 : P.p ω ≤ ∑ ω' : Ω, P.p ω' :=
    Finset.single_le_sum (fun x _ => P.nonneg x) (Finset.mem_univ ω)
  linarith [P.sum_one]

/-- Pushforward distribution of `P` along `f : Ω → α`. -/
noncomputable def map (P : FinDist Ω) (f : Ω → α) [DecidableEq α] : FinDist α where
  p a := ∑ ω : Ω, if f ω = a then P.p ω else 0
  nonneg a := Finset.sum_nonneg fun ω _ => by split_ifs; exact P.nonneg ω; exact le_rfl
  sum_one := by
    rw [Finset.sum_comm]
    calc
      ∑ ω : Ω, ∑ a : α, (if f ω = a then P.p ω else 0)
          = ∑ ω : Ω, P.p ω := Finset.sum_congr rfl fun ω _ => by simp
      _ = 1 := P.sum_one

/-- Product distribution of two independent finite distributions. -/
noncomputable def prod (P : FinDist α) (Q : FinDist β) : FinDist (α × β) where
  p ab := P.p ab.1 * Q.p ab.2
  nonneg ab := mul_nonneg (P.nonneg ab.1) (Q.nonneg ab.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun a _ => by rw [Q.sum_one, mul_one]), P.sum_one]

/-- Finite product distribution of independent distributions across an index type `ι`. -/
noncomputable def pi {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → Type*} [∀ i, Fintype (τ i)]
    (Q : ∀ i, FinDist (τ i)) : FinDist (∀ i, τ i) where
  p x := ∏ i : ι, (Q i).p (x i)
  nonneg x := Finset.prod_nonneg fun i _ => (Q i).nonneg (x i)
  sum_one := by
    classical
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (Q i).sum_one

/-- Pushforward probability mass of event `f = a`. -/
noncomputable def prob (P : FinDist Ω) (f : Ω → α) [DecidableEq α] (a : α) : ℝ :=
  (P.map f).p a

lemma prob_nonneg (P : FinDist Ω) (f : Ω → α) [DecidableEq α] (a : α) : 0 ≤ P.prob f a :=
  (P.map f).nonneg a

lemma sum_prob (P : FinDist Ω) (f : Ω → α) [DecidableEq α] : ∑ a : α, P.prob f a = 1 :=
  (P.map f).sum_one

lemma prob_pair_sum_snd (P : FinDist Ω) (f : Ω → α) (g : Ω → β) [DecidableEq α] [DecidableEq β]
    (a : α) : ∑ b : β, P.prob (fun ω => (f ω, g ω)) (a, b) = P.prob f a := by
  simp only [prob, map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hf : f ω = a <;> simp [hf]

lemma prob_pair_sum_fst (P : FinDist Ω) (f : Ω → α) (g : Ω → β) [DecidableEq α] [DecidableEq β]
    (b : β) : ∑ a : α, P.prob (fun ω => (f ω, g ω)) (a, b) = P.prob g b := by
  simp only [prob, map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hg : g ω = b <;> simp [hg]

lemma prob_pair_eq_zero_of_fst (P : FinDist Ω) (f : Ω → α) (g : Ω → β)
    [DecidableEq α] [DecidableEq β] {a : α} (ha : P.prob f a = 0) (b : β) :
    P.prob (fun ω => (f ω, g ω)) (a, b) = 0 := by
  have hsum := P.prob_pair_sum_snd f g a
  rw [ha] at hsum
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ => P.prob_nonneg _ (a, b'))).mp hsum b
    (Finset.mem_univ b)

lemma prob_pair_eq_zero_of_snd (P : FinDist Ω) (f : Ω → α) (g : Ω → β)
    [DecidableEq α] [DecidableEq β] {b : β} (hb : P.prob g b = 0) (a : α) :
    P.prob (fun ω => (f ω, g ω)) (a, b) = 0 := by
  have hsum := P.prob_pair_sum_fst f g b
  rw [hb] at hsum
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => P.prob_nonneg _ (a', b))).mp hsum a
    (Finset.mem_univ a)

lemma prob_eq_zero_iff (P : FinDist Ω) (f : Ω → α) [DecidableEq α] (a : α) :
    P.prob f a = 0 ↔ ∀ ω, f ω = a → P.p ω = 0 := by
  simp only [prob, map]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => by split_ifs; exact P.nonneg ω; exact le_rfl)]
  constructor
  · intro h ω hω
    have := h ω (Finset.mem_univ ω)
    simpa [hω] using this
  · intro h ω _
    split_ifs with hω
    · exact h ω hω
    · rfl

lemma prob_pos_iff (P : FinDist Ω) (f : Ω → α) [DecidableEq α] (a : α) :
    0 < P.prob f a ↔ ∃ ω, f ω = a ∧ 0 < P.p ω := by
  constructor
  · intro hpos
    by_contra h
    push Not at h
    have hz : P.prob f a = 0 := (P.prob_eq_zero_iff f a).mpr fun ω hω =>
      le_antisymm (h ω hω) (P.nonneg ω)
    linarith
  · rintro ⟨ω, hω, hpos⟩
    have hle : P.p ω ≤ P.prob f a := by
      simp only [prob, map]
      have := Finset.single_le_sum (f := fun ω' => if f ω' = a then P.p ω' else 0)
        (fun ω' _ => by split_ifs; exact P.nonneg ω'; exact le_rfl) (Finset.mem_univ ω)
      simpa [hω] using this
    linarith

lemma prob_pos_fst_of_pair (P : FinDist Ω) (f : Ω → α) (g : Ω → β)
    [DecidableEq α] [DecidableEq β] {a : α} {b : β}
    (h : 0 < P.prob (fun ω => (f ω, g ω)) (a, b)) : 0 < P.prob f a := by
  rcases (P.prob_pos_iff _ (a, b)).mp h with ⟨ω, hω, hp⟩
  exact (P.prob_pos_iff f a).mpr ⟨ω, (Prod.mk.inj hω).1, hp⟩

lemma prob_pos_snd_of_pair (P : FinDist Ω) (f : Ω → α) (g : Ω → β)
    [DecidableEq α] [DecidableEq β] {a : α} {b : β}
    (h : 0 < P.prob (fun ω => (f ω, g ω)) (a, b)) : 0 < P.prob g b := by
  rcases (P.prob_pos_iff _ (a, b)).mp h with ⟨ω, hω, hp⟩
  exact (P.prob_pos_iff g b).mpr ⟨ω, (Prod.mk.inj hω).2, hp⟩

lemma prob_comp_eq_sum (P : FinDist Ω) (f : Ω → α) (φ : α → β)
    [DecidableEq α] [DecidableEq β] (b : β) :
    P.prob (φ ∘ f) b = ∑ a : α, if φ a = b then P.prob f a else 0 := by
  simp only [prob, map, Function.comp_apply]
  trans ∑ a : α, ∑ ω : Ω, if φ a = b then (if f ω = a then P.p ω else 0) else 0
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hφ : φ (f ω) = b
    · simp only [hφ, ↓reduceIte]
      rw [Finset.sum_eq_single (f ω)]
      · simp [hφ]
      · intro a _ ha; simp [ha.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hφ, ↓reduceIte]
      refine (Finset.sum_eq_zero fun a _ => ?_).symm
      by_cases ha : f ω = a
      · subst ha; simp [hφ]
      · simp [ha]
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hφ : φ a = b <;> simp [hφ]

/-- Shannon entropy (in nats, using `Real.negMulLog x = -x * Real.log x`). -/
noncomputable def ent (P : FinDist Ω) : ℝ :=
  ∑ ω : Ω, Real.negMulLog (P.p ω)

/-- Entropy of a random variable `f : Ω → α` under `P`. -/
noncomputable def H (P : FinDist Ω) (f : Ω → α) [DecidableEq α] : ℝ :=
  (P.map f).ent

/-- Conditional entropy `H(f | g) = H(f, g) - H(g)`. -/
noncomputable def H_cond (P : FinDist Ω) (f : Ω → α) (g : Ω → β)
    [DecidableEq α] [DecidableEq β] : ℝ :=
  P.H (fun ω => (f ω, g ω)) - P.H g

/-- Mutual information `I(f ; g) = H(f) + H(g) - H(f, g)`. -/
noncomputable def MI (P : FinDist Ω) (f : Ω → α) (g : Ω → β)
    [DecidableEq α] [DecidableEq β] : ℝ :=
  P.H f + P.H g - P.H (fun ω => (f ω, g ω))

/-- Conditional mutual information `I(f ; g | h) = H(f | h) - H(f | g, h)`. -/
noncomputable def CMI (P : FinDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ)
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] : ℝ :=
  P.H_cond f h - P.H_cond f (fun ω => (g ω, h ω))

lemma ent_nonneg (P : FinDist Ω) : 0 ≤ P.ent :=
  Finset.sum_nonneg fun ω _ => Real.negMulLog_nonneg (P.nonneg ω) (P.le_one ω)

lemma H_nonneg (P : FinDist Ω) (f : Ω → α) [DecidableEq α] : 0 ≤ P.H f :=
  (P.map f).ent_nonneg

/-- Entropy invariance under composing with an injective map. -/
lemma H_comp_injective (P : FinDist Ω) (f : Ω → α) (e : α → β) (he : Function.Injective e)
    [DecidableEq α] [DecidableEq β] :
    P.H (e ∘ f) = P.H f := by
  simp only [H, ent]
  have h1 : ∀ a : α, (P.map (e ∘ f)).p (e a) = (P.map f).p a := fun a => by
    simp only [map, Function.comp_apply]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp [he.eq_iff]
  have h0 : ∀ b : β, b ∉ Finset.univ.image e → (P.map (e ∘ f)).p b = 0 := by
    intro b hb
    simp only [map, Function.comp_apply]
    refine Finset.sum_eq_zero fun ω _ => ?_
    have hne : e (f ω) ≠ b := fun h => hb (Finset.mem_image.mpr ⟨f ω, Finset.mem_univ _, h⟩)
    simp [hne]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
  · rw [Finset.sum_image (fun a _ a' _ h => he h)]
    exact Finset.sum_congr rfl fun a _ => by rw [h1 a]
  · intro b _ hb
    rw [h0 b hb, Real.negMulLog_zero]

lemma H_pair_swap (P : FinDist Ω) (f : Ω → α) (g : Ω → β) [DecidableEq α] [DecidableEq β] :
    P.H (fun ω => (f ω, g ω)) = P.H (fun ω => (g ω, f ω)) := by
  have h := P.H_comp_injective (fun ω => (g ω, f ω)) Prod.swap Prod.swap_injective
  simpa [Function.comp_def] using h

lemma H_pair_assoc (P : FinDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ)
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] :
    P.H (fun ω => ((f ω, g ω), h ω)) = P.H (fun ω => (f ω, (g ω, h ω))) := by
  have he := P.H_comp_injective (fun ω => (f ω, (g ω, h ω)))
    (Equiv.prodAssoc α β γ).symm (Equiv.prodAssoc α β γ).symm.injective
  simpa [Function.comp_def] using he

lemma H_pair_self (P : FinDist Ω) (f : Ω → α) [DecidableEq α] :
    P.H (fun ω => (f ω, f ω)) = P.H f := by
  have h := P.H_comp_injective f (fun a => (a, a)) (fun _ _ h => (Prod.mk.inj h).1)
  simpa [Function.comp_def] using h

lemma H_pair_comp_right (P : FinDist Ω) (f : Ω → α) (φ : α → β)
    [DecidableEq α] [DecidableEq β] :
    P.H (fun ω => (f ω, φ (f ω))) = P.H f := by
  have h := P.H_comp_injective f (fun a => (a, φ a)) (fun _ _ h => (Prod.mk.inj h).1)
  simpa [Function.comp_def] using h

lemma H_pair_comp_left (P : FinDist Ω) (f : Ω → α) (φ : α → β)
    [DecidableEq α] [DecidableEq β] :
    P.H (fun ω => (φ (f ω), f ω)) = P.H f := by
  rw [H_pair_swap, H_pair_comp_right]

lemma MI_symm (P : FinDist Ω) (f : Ω → α) (g : Ω → β) [DecidableEq α] [DecidableEq β] :
    P.MI f g = P.MI g f := by
  simp only [MI]; rw [H_pair_swap]; ring

lemma CMI_symm (P : FinDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ)
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] :
    P.CMI f g h = P.CMI g f h := by
  simp only [CMI, H_cond]
  have h1 : P.H (fun ω => (f ω, (g ω, h ω))) = P.H (fun ω => (g ω, (f ω, h ω))) := by
    let e : α × (β × γ) ≃ β × (α × γ) :=
      { toFun := fun x => (x.2.1, (x.1, x.2.2))
        invFun := fun y => (y.2.1, (y.1, y.2.2))
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have := P.H_comp_injective (fun ω => (f ω, (g ω, h ω))) e e.injective
    simpa [Function.comp_def, e] using this.symm
  rw [h1]; ring

/-- Master Kullback-Leibler divergence term `p * log (p / q)` (0 when `p = 0`). -/
noncomputable def klTerm (p q : ℝ) : ℝ :=
  if p ≤ 0 then 0 else p * Real.log (p / q)

lemma klTerm_ge_sub {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (habs : 0 < p → 0 < q) :
    p - q ≤ klTerm p q := by
  by_cases hp0 : p ≤ 0
  · have hpz : p = 0 := le_antisymm hp0 hp
    simp [klTerm, hpz, hq]
  · push Not at hp0
    have hq0 : 0 < q := habs hp0
    have hdiv : 0 < q / p := div_pos hq0 hp0
    have hlog := Real.log_le_sub_one_of_pos hdiv
    simp only [klTerm, not_le.mpr hp0, ↓reduceIte]
    have hinv : Real.log (p / q) = -Real.log (q / p) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv]
    have hmul : p * Real.log (q / p) ≤ p * (q / p - 1) :=
      mul_le_mul_of_nonneg_left hlog hp0.le
    have hsimp : p * (q / p - 1) = q - p := by field_simp [hp0.ne']
    linarith

lemma klTerm_eq_sub_iff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (habs : 0 < p → 0 < q) :
    klTerm p q = p - q ↔ p = q := by
  constructor
  · intro heq
    by_cases hp0 : p ≤ 0
    · have hpz : p = 0 := le_antisymm hp0 hp
      simp [klTerm, hpz] at heq
      linarith
    · push Not at hp0
      have hq0 : 0 < q := habs hp0
      by_contra hne
      have hdiv_ne : q / p ≠ 1 := by
        intro h1
        apply hne
        have := (div_eq_one_iff_eq hp0.ne').mp h1
        exact this.symm
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hq0 hp0) hdiv_ne
      simp only [klTerm, not_le.mpr hp0, ↓reduceIte] at heq
      have hinv : Real.log (p / q) = -Real.log (q / p) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv] at heq
      have hmul : p * Real.log (q / p) < p * (q / p - 1) :=
        mul_lt_mul_of_pos_left hlt hp0
      have hsimp : p * (q / p - 1) = q - p := by field_simp [hp0.ne']
      linarith
  · intro heq
    subst heq
    by_cases hp0 : p ≤ 0
    · have hpz : p = 0 := le_antisymm hp0 hp
      simp [klTerm, hpz]
    · push Not at hp0
      simp [klTerm, not_le.mpr hp0, div_self hp0.ne']

/-- Master Gibbs / KL inequality with exact equality characterization. -/
theorem kl_nonneg_and_eq_zero_iff {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hsum : ∑ i : ι, p i = ∑ i : ι, q i)
    (habs : ∀ i, 0 < p i → 0 < q i) :
    0 ≤ (∑ i : ι, klTerm (p i) (q i)) ∧
      ((∑ i : ι, klTerm (p i) (q i)) = 0 ↔ ∀ i, p i = q i) := by
  have hge : ∀ i, p i - q i ≤ klTerm (p i) (q i) :=
    fun i => klTerm_ge_sub (hp i) (hq i) (habs i)
  have hsub_sum : ∑ i : ι, (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hnonneg : 0 ≤ ∑ i : ι, klTerm (p i) (q i) := by
    calc 0 = ∑ i : ι, (p i - q i) := hsub_sum.symm
      _ ≤ ∑ i : ι, klTerm (p i) (q i) := Finset.sum_le_sum fun i _ => hge i
  refine ⟨hnonneg, ?_⟩
  constructor
  · intro hzero i
    have hdiff_nonneg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ klTerm (p j) (q j) - (p j - q j) :=
      fun j _ => sub_nonneg.mpr (hge j)
    have hdiff_sum : ∑ j : ι, (klTerm (p j) (q j) - (p j - q j)) = 0 := by
      rw [Finset.sum_sub_distrib, hzero, hsub_sum, sub_self]
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hdiff_sum i (Finset.mem_univ i)
    exact (klTerm_eq_sub_iff (hp i) (hq i) (habs i)).mp (sub_eq_zero.mp hi)
  · intro heq
    calc ∑ i : ι, klTerm (p i) (q i)
        = ∑ i : ι, (p i - q i) := Finset.sum_congr rfl fun i _ =>
            (klTerm_eq_sub_iff (hp i) (hq i) (habs i)).mpr (heq i)
      _ = 0 := hsub_sum

/-- Mutual information equals the KL divergence between the joint law and the product of marginals. -/
lemma MI_eq_kl (P : FinDist Ω) (f : Ω → α) (g : Ω → β) [DecidableEq α] [DecidableEq β] :
    P.MI f g = ∑ x : α × β, klTerm (P.prob (fun ω => (f ω, g ω)) x) (P.prob f x.1 * P.prob g x.2) := by
  have hjoint : ∀ x : α × β,
      klTerm (P.prob (fun ω => (f ω, g ω)) x) (P.prob f x.1 * P.prob g x.2) =
        -Real.negMulLog (P.prob (fun ω => (f ω, g ω)) x) -
          P.prob (fun ω => (f ω, g ω)) x * Real.log (P.prob f x.1) -
          P.prob (fun ω => (f ω, g ω)) x * Real.log (P.prob g x.2) := by
    intro ⟨a, b⟩
    by_cases hp : P.prob (fun ω => (f ω, g ω)) (a, b) ≤ 0
    · have hpz : P.prob (fun ω => (f ω, g ω)) (a, b) = 0 :=
        le_antisymm hp (P.prob_nonneg _ (a, b))
      simp [klTerm, hpz]
    · push Not at hp
      have ha : 0 < P.prob f a := P.prob_pos_fst_of_pair f g hp
      have hb : 0 < P.prob g b := P.prob_pos_snd_of_pair f g hp
      simp only [klTerm, not_le.mpr hp, ↓reduceIte, Real.negMulLog]
      rw [Real.log_div hp.ne' (mul_pos ha hb).ne', Real.log_mul ha.ne' hb.ne']
      ring
  have hrhs : ∑ x : α × β, klTerm (P.prob (fun ω => (f ω, g ω)) x) (P.prob f x.1 * P.prob g x.2) =
      -(∑ x : α × β, Real.negMulLog (P.prob (fun ω => (f ω, g ω)) x))
      - (∑ x : α × β, P.prob (fun ω => (f ω, g ω)) x * Real.log (P.prob f x.1))
      - (∑ x : α × β, P.prob (fun ω => (f ω, g ω)) x * Real.log (P.prob g x.2)) := by
    simp_rw [hjoint, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hrhs]
  have h1 : ∑ x : α × β, P.prob (fun ω => (f ω, g ω)) x * Real.log (P.prob f x.1) =
      -∑ a : α, Real.negMulLog (P.prob f a) := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_mul, P.prob_pair_sum_snd f g, Real.negMulLog]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have h2 : ∑ x : α × β, P.prob (fun ω => (f ω, g ω)) x * Real.log (P.prob g x.2) =
      -∑ b : β, Real.negMulLog (P.prob g b) := by
    rw [Fintype.sum_prod_type_right]
    simp_rw [← Finset.sum_mul, P.prob_pair_sum_fst f g, Real.negMulLog]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [h1, h2]
  simp only [MI, H, ent, prob]
  ring

theorem MI_nonneg (P : FinDist Ω) (f : Ω → α) (g : Ω → β) [DecidableEq α] [DecidableEq β] :
    0 ≤ P.MI f g := by
  rw [P.MI_eq_kl f g]
  refine (kl_nonneg_and_eq_zero_iff
    (fun x : α × β => P.prob (fun ω => (f ω, g ω)) x)
    (fun x : α × β => P.prob f x.1 * P.prob g x.2)
    (fun x => P.prob_nonneg _ x)
    (fun x => mul_nonneg (P.prob_nonneg f x.1) (P.prob_nonneg g x.2))
    ?_ ?_).1
  · rw [P.sum_prob, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, P.sum_prob, mul_one, P.sum_prob]
  · intro x hx
    exact mul_pos (P.prob_pos_fst_of_pair f g hx) (P.prob_pos_snd_of_pair f g hx)

theorem MI_eq_zero_iff (P : FinDist Ω) (f : Ω → α) (g : Ω → β) [DecidableEq α] [DecidableEq β] :
    P.MI f g = 0 ↔ ∀ a b, P.prob (fun ω => (f ω, g ω)) (a, b) = P.prob f a * P.prob g b := by
  rw [P.MI_eq_kl f g]
  have h := (kl_nonneg_and_eq_zero_iff
    (fun x : α × β => P.prob (fun ω => (f ω, g ω)) x)
    (fun x : α × β => P.prob f x.1 * P.prob g x.2)
    (fun x => P.prob_nonneg _ x)
    (fun x => mul_nonneg (P.prob_nonneg f x.1) (P.prob_nonneg g x.2))
    (by rw [P.sum_prob, Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, P.sum_prob, mul_one, P.sum_prob])
    (fun x hx => mul_pos (P.prob_pos_fst_of_pair f g hx) (P.prob_pos_snd_of_pair f g hx))).2
  rw [h, Prod.forall]

/-- Conditional mutual information as a KL divergence. -/
lemma CMI_eq_kl (P : FinDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ)
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] :
    P.CMI f g h = ∑ x : α × β × γ,
      klTerm (P.prob (fun ω => (f ω, (g ω, h ω))) x)
        (if P.prob h x.2.2 = 0 then 0
         else P.prob (fun ω => (f ω, h ω)) (x.1, x.2.2) *
              P.prob (fun ω => (g ω, h ω)) (x.2.1, x.2.2) / P.prob h x.2.2) := by
  set q : α × β × γ → ℝ := fun x =>
    if P.prob h x.2.2 = 0 then 0
    else P.prob (fun ω => (f ω, h ω)) (x.1, x.2.2) *
         P.prob (fun ω => (g ω, h ω)) (x.2.1, x.2.2) / P.prob h x.2.2
  set p3 : α × β × γ → ℝ := fun x => P.prob (fun ω => (f ω, (g ω, h ω))) x
  have hterm : ∀ x : α × β × γ,
      klTerm (p3 x) (q x) =
        -Real.negMulLog (p3 x)
        - p3 x * Real.log (P.prob (fun ω => (f ω, h ω)) (x.1, x.2.2))
        - p3 x * Real.log (P.prob (fun ω => (g ω, h ω)) (x.2.1, x.2.2))
        + p3 x * Real.log (P.prob h x.2.2) := by
    intro ⟨a, b, c⟩
    by_cases hp : p3 (a, b, c) ≤ 0
    · have hpz : p3 (a, b, c) = 0 := le_antisymm hp (P.prob_nonneg _ (a, b, c))
      simp [klTerm, hpz]
    · push Not at hp
      rcases (P.prob_pos_iff _ (a, b, c)).mp hp with ⟨ω, hω, hωp⟩
      have ha : f ω = a := (Prod.mk.inj hω).1
      have hb : g ω = b := (Prod.mk.inj (Prod.mk.inj hω).2).1
      have hc : h ω = c := (Prod.mk.inj (Prod.mk.inj hω).2).2
      have hfh : 0 < P.prob (fun ω => (f ω, h ω)) (a, c) :=
        (P.prob_pos_iff _ (a, c)).mpr ⟨ω, Prod.ext ha hc, hωp⟩
      have hgh : 0 < P.prob (fun ω => (g ω, h ω)) (b, c) :=
        (P.prob_pos_iff _ (b, c)).mpr ⟨ω, Prod.ext hb hc, hωp⟩
      have hh : 0 < P.prob h c := (P.prob_pos_iff h c).mpr ⟨ω, hc, hωp⟩
      have hq_eq : q (a, b, c) =
          P.prob (fun ω => (f ω, h ω)) (a, c) * P.prob (fun ω => (g ω, h ω)) (b, c) / P.prob h c := by
        simp [q, hh.ne']
      have hq_pos : 0 < q (a, b, c) := by
        rw [hq_eq]; exact div_pos (mul_pos hfh hgh) hh
      simp only [klTerm, not_le.mpr hp, ↓reduceIte, Real.negMulLog]
      rw [hq_eq, Real.log_div hp.ne' (div_pos (mul_pos hfh hgh) hh).ne',
          Real.log_div (mul_pos hfh hgh).ne' hh.ne', Real.log_mul hfh.ne' hgh.ne']
      ring
  have hsum_all : ∑ x : α × β × γ, klTerm (p3 x) (q x) =
      -(∑ x : α × β × γ, Real.negMulLog (p3 x))
      - (∑ x : α × β × γ, p3 x * Real.log (P.prob (fun ω => (f ω, h ω)) (x.1, x.2.2)))
      - (∑ x : α × β × γ, p3 x * Real.log (P.prob (fun ω => (g ω, h ω)) (x.2.1, x.2.2)))
      + (∑ x : α × β × γ, p3 x * Real.log (P.prob h x.2.2)) := by
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hsum_all]
  have hm1 : ∀ a c, ∑ b : β, p3 (a, b, c) = P.prob (fun ω => (f ω, h ω)) (a, c) := by
    intro a c
    simp only [p3, prob, map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h1 : f ω = a ∧ h ω = c
    · rcases h1 with ⟨ha, hc⟩
      simp [ha, hc]
    · have hne : ∀ b : β, ¬(f ω = a ∧ g ω = b ∧ h ω = c) := fun b ⟨ha, _, hc⟩ => h1 ⟨ha, hc⟩
      simp [hne, h1]
  have hm2 : ∀ b c, ∑ a : α, p3 (a, b, c) = P.prob (fun ω => (g ω, h ω)) (b, c) := by
    intro b c
    exact P.prob_pair_sum_fst f (fun ω => (g ω, h ω)) (b, c)
  have hm3 : ∀ c, ∑ a : α, ∑ b : β, p3 (a, b, c) = P.prob h c := by
    intro c
    simp_rw [hm1]
    exact P.prob_pair_sum_fst f h c
  have hs1 : ∑ x : α × β × γ, p3 x * Real.log (P.prob (fun ω => (f ω, h ω)) (x.1, x.2.2)) =
      -P.H (fun ω => (f ω, h ω)) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type_right]
    simp_rw [← Finset.sum_mul, hm1]
    simp only [H, ent, prob, Real.negMulLog, Fintype.sum_prod_type]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  have hs2 : ∑ x : α × β × γ, p3 x * Real.log (P.prob (fun ω => (g ω, h ω)) (x.2.1, x.2.2)) =
      -P.H (fun ω => (g ω, h ω)) := by
    rw [Fintype.sum_prod_type_right]
    simp_rw [← Finset.sum_mul]
    have hEq : ∀ bc : β × γ, ∑ a : α, p3 (a, bc) = P.prob (fun ω => (g ω, h ω)) bc :=
      fun ⟨b, c⟩ => hm2 b c
    simp_rw [hEq, H, ent, prob, Real.negMulLog]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun bc _ => by ring
  have hs3 : ∑ x : α × β × γ, p3 x * Real.log (P.prob h x.2.2) = -P.H h := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type_right]
    rw [Finset.sum_comm]
    have hinner : ∀ c : γ, ∑ a : α, ∑ b : β, p3 (a, b, c) * Real.log (P.prob h c) =
        P.prob h c * Real.log (P.prob h c) := fun c => by
      simp_rw [← Finset.sum_mul, hm3 c]
    simp_rw [hinner, H, ent, prob, Real.negMulLog]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [hs1, hs2, hs3]
  simp only [CMI, H_cond, H, ent, p3, prob]
  ring

theorem CMI_nonneg (P : FinDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ)
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] :
    0 ≤ P.CMI f g h := by
  rw [P.CMI_eq_kl f g h]
  set q : α × β × γ → ℝ := fun x =>
    if P.prob h x.2.2 = 0 then 0
    else P.prob (fun ω => (f ω, h ω)) (x.1, x.2.2) *
         P.prob (fun ω => (g ω, h ω)) (x.2.1, x.2.2) / P.prob h x.2.2
  have hq_nonneg : ∀ x, 0 ≤ q x := by
    intro ⟨a, b, c⟩
    simp only [q]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (P.prob_nonneg _ (a, c)) (P.prob_nonneg _ (b, c)))
        (P.prob_nonneg h c)
  have hq_sum : ∑ x : α × β × γ, q x = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type_right]
    rw [Finset.sum_comm]
    calc
      ∑ c : γ, ∑ a : α, ∑ b : β, q (a, b, c)
          = ∑ c : γ, P.prob h c := by
            refine Finset.sum_congr rfl fun c _ => ?_
            by_cases hc : P.prob h c = 0
            · simp [q, hc]
            · simp only [q, hc, ↓reduceIte]
              simp_rw [← Finset.sum_div, ← Finset.mul_sum, P.prob_pair_sum_fst g h c,
                       ← Finset.sum_mul, P.prob_pair_sum_fst f h c]
              field_simp [hc]
      _ = 1 := P.sum_prob h
  refine (kl_nonneg_and_eq_zero_iff _ q (fun x => P.prob_nonneg _ x) hq_nonneg
    (by rw [P.sum_prob, hq_sum]) ?_).1
  intro ⟨a, b, c⟩ hp
  rcases (P.prob_pos_iff _ (a, b, c)).mp hp with ⟨ω, hω, hωp⟩
  have ha : f ω = a := (Prod.mk.inj hω).1
  have hb : g ω = b := (Prod.mk.inj (Prod.mk.inj hω).2).1
  have hc : h ω = c := (Prod.mk.inj (Prod.mk.inj hω).2).2
  have hfh : 0 < P.prob (fun ω => (f ω, h ω)) (a, c) :=
    (P.prob_pos_iff _ (a, c)).mpr ⟨ω, Prod.ext ha hc, hωp⟩
  have hgh : 0 < P.prob (fun ω => (g ω, h ω)) (b, c) :=
    (P.prob_pos_iff _ (b, c)).mpr ⟨ω, Prod.ext hb hc, hωp⟩
  have hh : 0 < P.prob h c := (P.prob_pos_iff h c).mpr ⟨ω, hc, hωp⟩
  simp only [q, hh.ne', ↓reduceIte]
  exact div_pos (mul_pos hfh hgh) hh

theorem CMI_eq_zero_iff (P : FinDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ)
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] :
    P.CMI f g h = 0 ↔ ∀ a b c,
      P.prob (fun ω => (f ω, (g ω, h ω))) (a, b, c) * P.prob h c =
        P.prob (fun ω => (f ω, h ω)) (a, c) * P.prob (fun ω => (g ω, h ω)) (b, c) := by
  rw [P.CMI_eq_kl f g h]
  set q : α × β × γ → ℝ := fun x =>
    if P.prob h x.2.2 = 0 then 0
    else P.prob (fun ω => (f ω, h ω)) (x.1, x.2.2) *
         P.prob (fun ω => (g ω, h ω)) (x.2.1, x.2.2) / P.prob h x.2.2
  have hq_nonneg : ∀ x, 0 ≤ q x := by
    intro ⟨a, b, c⟩; simp only [q]; split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (P.prob_nonneg _ (a, c)) (P.prob_nonneg _ (b, c)))
        (P.prob_nonneg h c)
  have hq_sum : ∑ x : α × β × γ, q x = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type_right]
    rw [Finset.sum_comm]
    calc
      ∑ c : γ, ∑ a : α, ∑ b : β, q (a, b, c)
          = ∑ c : γ, P.prob h c := by
            refine Finset.sum_congr rfl fun c _ => ?_
            by_cases hc : P.prob h c = 0
            · simp [q, hc]
            · simp only [q, hc, ↓reduceIte]
              simp_rw [← Finset.sum_div, ← Finset.mul_sum, P.prob_pair_sum_fst g h c,
                       ← Finset.sum_mul, P.prob_pair_sum_fst f h c]
              field_simp [hc]
      _ = 1 := P.sum_prob h
  have hkl := (kl_nonneg_and_eq_zero_iff
    (fun x : α × β × γ => P.prob (fun ω => (f ω, (g ω, h ω))) x) q
    (fun x => P.prob_nonneg _ x) hq_nonneg
    (by rw [P.sum_prob, hq_sum]) (by
      intro ⟨a, b, c⟩ hp
      rcases (P.prob_pos_iff _ (a, b, c)).mp hp with ⟨ω, hω, hωp⟩
      have ha : f ω = a := (Prod.mk.inj hω).1
      have hb : g ω = b := (Prod.mk.inj (Prod.mk.inj hω).2).1
      have hc : h ω = c := (Prod.mk.inj (Prod.mk.inj hω).2).2
      have hfh : 0 < P.prob (fun ω => (f ω, h ω)) (a, c) :=
        (P.prob_pos_iff _ (a, c)).mpr ⟨ω, Prod.ext ha hc, hωp⟩
      have hgh : 0 < P.prob (fun ω => (g ω, h ω)) (b, c) :=
        (P.prob_pos_iff _ (b, c)).mpr ⟨ω, Prod.ext hb hc, hωp⟩
      have hh : 0 < P.prob h c := (P.prob_pos_iff h c).mpr ⟨ω, hc, hωp⟩
      simp only [q, hh.ne', ↓reduceIte]
      exact div_pos (mul_pos hfh hgh) hh)).2
  rw [hkl]
  constructor
  · intro heq a b c
    have h1 := heq (a, b, c)
    by_cases hc : P.prob h c = 0
    · rw [hc, mul_zero, P.prob_pair_eq_zero_of_snd f h hc a, zero_mul]
    · simp only [q, hc, ↓reduceIte] at h1
      rw [h1, div_mul_cancel₀ _ hc]
  · intro heq ⟨a, b, c⟩
    by_cases hc : P.prob h c = 0
    · simp only [q, hc, ↓reduceIte]
      have hgh : P.prob (fun ω => (g ω, h ω)) (b, c) = 0 := P.prob_pair_eq_zero_of_snd g h hc b
      exact P.prob_pair_eq_zero_of_snd f (fun ω => (g ω, h ω)) hgh a
    · simp only [q, hc, ↓reduceIte]
      exact (eq_div_iff hc).mpr (heq a b c)

/-- Conditioning reduces entropy: `H(f | g, h) ≤ H(f | h)`. -/
lemma H_cond_le_of_pair (P : FinDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ)
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] :
    P.H_cond f (fun ω => (g ω, h ω)) ≤ P.H_cond f h := by
  have := P.CMI_nonneg f g h
  simp only [CMI] at this
  linarith

/-- Conditioning on a function of `h` gives at least as much entropy as conditioning on `h`. -/
lemma H_cond_le_of_comp (P : FinDist Ω) (f : Ω → α) (h : Ω → γ) (φ : γ → β)
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] :
    P.H_cond f h ≤ P.H_cond f (φ ∘ h) := by
  have h1 := P.H_cond_le_of_pair f h (φ ∘ h)
  have h2 : P.H_cond f (fun ω => (h ω, φ (h ω))) = P.H_cond f h := by
    simp only [H_cond]
    rw [P.H_pair_comp_right h φ]
    have h3 : P.H (fun ω => (f ω, (h ω, φ (h ω)))) = P.H (fun ω => (f ω, h ω)) := by
      let e : α × γ → α × (γ × β) := fun x => (x.1, (x.2, φ x.2))
      have he : Function.Injective e := fun ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h => by
        simp [e] at h; exact Prod.ext h.1 h.2.1
      simpa [e, Function.comp_def] using P.H_comp_injective (fun ω => (f ω, h ω)) e he
    rw [h3]
  simpa [Function.comp_def, h2] using h1

lemma H_cond_le_H (P : FinDist Ω) (f : Ω → α) (g : Ω → β) [DecidableEq α] [DecidableEq β] :
    P.H_cond f g ≤ P.H f := by
  have := P.MI_nonneg f g
  simp only [MI, H_cond] at *
  linarith

lemma H_cond_nonneg (P : FinDist Ω) (f : Ω → α) (g : Ω → β) [DecidableEq α] [DecidableEq β] :
    0 ≤ P.H_cond f g := by
  have h0 : P.H_cond f (fun ω => (f ω, g ω)) = 0 := by
    simp only [H_cond]
    have he : P.H (fun ω => (f ω, (f ω, g ω))) = P.H (fun ω => (f ω, g ω)) := by
      let e : α × β → α × (α × β) := fun x => (x.1, (x.1, x.2))
      have hinj : Function.Injective e := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
        simp [e] at h; exact Prod.ext h.1 h.2
      simpa [e, Function.comp_def] using P.H_comp_injective (fun ω => (f ω, g ω)) e hinj
    rw [he, sub_self]
  linarith [P.H_cond_le_of_pair f f g]

/-- Data processing inequality for mutual information: `I(X ; φ(Z)) ≤ I(X ; Z)`. -/
lemma MI_comp_le (P : FinDist Ω) (X : Ω → α) (Z : Ω → β) (φ : β → γ)
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] :
    P.MI X (φ ∘ Z) ≤ P.MI X Z := by
  have h := P.H_cond_le_of_comp X Z φ
  have h1 : P.MI X Z = P.H X - P.H_cond X Z := by simp [MI, H_cond]; ring
  have h2 : P.MI X (φ ∘ Z) = P.H X - P.H_cond X (φ ∘ Z) := by simp [MI, H_cond]; ring
  linarith

/-- Chain rule for mutual information: `I(X ; (Y, Z)) = I(X ; Y) + I(X ; Z | Y)`. -/
lemma MI_pair_eq_add_CMI (P : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] :
    P.MI X (fun ω => (Y ω, Z ω)) = P.MI X Y + P.CMI X Z Y := by
  simp only [MI, CMI, H_cond]
  have hswap : P.H (fun ω => (X ω, (Z ω, Y ω))) = P.H (fun ω => (X ω, (Y ω, Z ω))) := by
    let e : α × (β × γ) → α × (γ × β) := fun x => (x.1, (x.2.2, x.2.1))
    have he : Function.Injective e := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
      simp [e] at h; exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)
    simpa [e, Function.comp_def] using P.H_comp_injective (fun ω => (X ω, (Y ω, Z ω))) e he
  rw [hswap, P.H_pair_swap Z Y]
  ring

/-- Dropping an independent variable from conditioning does not change conditional entropy. -/
lemma H_cond_drop_indep (P : FinDist Ω) (f : Ω → α) (E : Ω → β) (h : Ω → γ)
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (hind : ∀ b a c, P.prob (fun ω => ((f ω, h ω), E ω)) ((a, c), b) =
      P.prob (fun ω => (f ω, h ω)) (a, c) * P.prob E b) :
    P.H_cond f (fun ω => (E ω, h ω)) = P.H_cond f h := by
  have hcmi : P.CMI f E h = 0 := by
    rw [P.CMI_eq_zero_iff]
    intro a b c
    have h3 : P.prob (fun ω => (f ω, (E ω, h ω))) (a, b, c) =
        P.prob (fun ω => ((f ω, h ω), E ω)) ((a, c), b) := by
      simp only [prob, map]
      refine Finset.sum_congr rfl fun ω _ => by
        by_cases h1 : f ω = a ∧ E ω = b ∧ h ω = c
        · rcases h1 with ⟨ha, hb, hc⟩; simp [ha, hb, hc]
        · have h2 : ¬((f ω = a ∧ h ω = c) ∧ E ω = b) := fun ⟨⟨ha, hc⟩, hb⟩ => h1 ⟨ha, hb, hc⟩
          simp [h1, h2]
    have hgh : P.prob (fun ω => (E ω, h ω)) (b, c) = P.prob E b * P.prob h c := by
      have hsum : ∑ a' : α, P.prob (fun ω => ((f ω, h ω), E ω)) ((a', c), b) =
          P.prob (fun ω => (E ω, h ω)) (b, c) := by
        simp only [prob, map]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h1 : E ω = b ∧ h ω = c
        · rcases h1 with ⟨hb, hc⟩; simp [hb, hc]
        · have h2 : ∀ a' : α, ¬((f ω = a' ∧ h ω = c) ∧ E ω = b) :=
            fun a' ⟨⟨_, hc⟩, hb⟩ => h1 ⟨hb, hc⟩
          simp [h1, h2]
      rw [← hsum]
      simp_rw [hind, ← Finset.sum_mul, P.prob_pair_sum_fst f h c]
      ring
    rw [h3, hind, hgh]; ring
  simp only [CMI] at hcmi
  linarith

/-- Conditional entropy of a pair splits as a sum when conditionally independent given `X`. -/
lemma H_cond_pair_of_cond_indep (P : FinDist Ω) (f : Ω → α) (g : Ω → β) (X : Ω → γ)
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (hci : ∀ a b x, P.prob (fun ω => (f ω, (g ω, X ω))) (a, b, x) * P.prob X x =
      P.prob (fun ω => (f ω, X ω)) (a, x) * P.prob (fun ω => (g ω, X ω)) (b, x)) :
    P.H_cond (fun ω => (f ω, g ω)) X = P.H_cond f X + P.H_cond g X := by
  have hcmi : P.CMI f g X = 0 := (P.CMI_eq_zero_iff f g X).mpr hci
  simp only [CMI, H_cond] at hcmi ⊢
  rw [P.H_pair_assoc f g X]
  linarith

/-- Chain rule for conditional entropy over a `Finset`:
    if for every `i ∈ I`, `Z_i` has `H(Z_i | X_{-i}) ≤ H(Z_i | Z_J)` for any `J ⊆ I \ {i}`,
    and `{Z_i : i ∈ I}` are mutually conditionally independent given `X`, then
    `∑ i ∈ I, I(X_i ; Z_i | X_{-i}) ≤ I(X ; Z_I)`. -/
lemma sum_cmi_le_mi_of_indep_family {ι : Type*} [DecidableEq ι]
    {Zτ : ι → Type*} [∀ i, Fintype (Zτ i)] [∀ i, DecidableEq (Zτ i)]
    (P : FinDist Ω)
    (X : Ω → α) [DecidableEq α]
    (Z : ∀ i, Ω → Zτ i)
    (Xmi : ∀ _i, Ω → β) [DecidableEq β]
    (I : Finset ι)
    (hstep : ∀ i ∈ I, ∀ (J : Finset ι), J ⊆ I → i ∉ J →
      P.H_cond (Z i) (Xmi i) ≤ P.H_cond (Z i) (fun ω => fun j : J => Z j.1 ω))
    (hcond : ∀ i ∈ I, ∀ (J : Finset ι), J ⊆ I → i ∉ J →
      P.H_cond (fun ω => (Z i ω, fun j : J => Z j.1 ω)) X =
        P.H_cond (Z i) X + P.H_cond (fun ω => fun j : J => Z j.1 ω) X) :
    ∑ i ∈ I, (P.H_cond (Z i) (Xmi i) - P.H_cond (Z i) X) ≤
      P.MI X (fun ω => fun j : I => Z j.1 ω) := by
  -- Prove by induction on `I` that
  -- `∑ i ∈ I, H(Z_i | Xmi_i) ≤ H(Z_I)` AND `H(Z_I | X) = ∑ i ∈ I, H(Z_i | X)`!
  have hmain : ∀ S : Finset ι, S ⊆ I →
      (∑ i ∈ S, P.H_cond (Z i) (Xmi i) ≤ P.H (fun ω => fun j : S => Z j.1 ω)) ∧
      (P.H_cond (fun ω => fun j : S => Z j.1 ω) X = ∑ i ∈ S, P.H_cond (Z i) X) := by
    intro S hSI
    induction S using Finset.induction_on with
    | empty =>
      constructor
      · simp [H_nonneg]
      · simp only [Finset.sum_empty, H_cond]
        have htriv : P.H (fun ω => (fun j : (∅ : Finset ι) => Z j.1 ω, X ω)) = P.H X := by
          let e : α → ((j : (∅ : Finset ι)) → Zτ j.1) × α :=
            fun a => (fun j => False.elim (Finset.notMem_empty j.1 j.2), a)
          have he : Function.Injective e := fun _ _ h => (Prod.mk.inj h).2
          have hfn : (fun ω => (fun j : (∅ : Finset ι) => Z j.1 ω, X ω)) = e ∘ X := by
            funext ω; apply Prod.ext
            · funext j; exact False.elim (Finset.notMem_empty j.1 j.2)
            · rfl
          rw [hfn]; exact P.H_comp_injective X e he
        rw [htriv, sub_self]
    | @insert a s ha ih =>
      have haI : a ∈ I := hSI (Finset.mem_insert_self a s)
      have hsI : s ⊆ I := Finset.Subset.trans (Finset.subset_insert a s) hSI
      rcases ih hsI with ⟨ih_le, ih_eq⟩
      let e : ((j : ↥(insert a s)) → Zτ j.1) ≃ Zτ a × ((j : s) → Zτ j.1) :=
        { toFun := fun f => (f ⟨a, Finset.mem_insert_self a s⟩,
                             fun j => f ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
          invFun := fun ⟨za, zs⟩ j =>
            if hja : j.1 = a then cast (congrArg Zτ hja.symm) za
            else zs ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left hja⟩
          left_inv := fun f => by
            funext ⟨j, hj⟩
            by_cases hja : j = a
            · subst hja; simp
            · simp [hja]
          right_inv := fun ⟨za, zs⟩ => by
            apply Prod.ext
            · simp
            · funext ⟨j, hj⟩
              have hja : j ≠ a := fun h => ha (h ▸ hj)
              simp [hja] }
      have hH_split : P.H (fun ω => fun j : ↥(insert a s) => Z j.1 ω) =
          P.H (fun ω => (Z a ω, fun j : s => Z j.1 ω)) := by
        simpa [e, Function.comp_def] using
          (P.H_comp_injective (fun ω => fun j : ↥(insert a s) => Z j.1 ω) e e.injective).symm
      have hHc_split : P.H_cond (fun ω => fun j : ↥(insert a s) => Z j.1 ω) X =
          P.H_cond (fun ω => (Z a ω, fun j : s => Z j.1 ω)) X := by
        simp only [H_cond]
        congr 1
        let e2 : (((j : ↥(insert a s)) → Zτ j.1) × α) ≃ ((Zτ a × ((j : s) → Zτ j.1)) × α) :=
          Equiv.prodCongr e (Equiv.refl α)
        simpa [e2, e, Function.comp_def] using
          (P.H_comp_injective (fun ω => (fun j : ↥(insert a s) => Z j.1 ω, X ω)) e2 e2.injective).symm
      constructor
      · rw [Finset.sum_insert ha, hH_split]
        have hstep_a : P.H_cond (Z a) (Xmi a) ≤
            P.H (fun ω => (Z a ω, fun j : s => Z j.1 ω)) - P.H (fun ω => fun j : s => Z j.1 ω) :=
          hstep a haI s hsI ha
        linarith
      · rw [Finset.sum_insert ha, hHc_split, hcond a haI s hsI ha, ih_eq]
  rcases hmain I (Finset.Subset.refl I) with ⟨hle, heq⟩
  rw [Finset.sum_sub_distrib]
  have hmi : P.MI X (fun ω => fun j : I => Z j.1 ω) =
      P.H (fun ω => fun j : I => Z j.1 ω) - P.H_cond (fun ω => fun j : I => Z j.1 ω) X := by
    simp only [MI, H_cond]; rw [P.H_pair_swap]; ring
  linarith

end FinDist

/-! ## Section 2: Noisy Two-Step Local Network & Fractional-Chromatic Echo-Sharing Law -/

/-- The 2-step common-neighbor conflict graph `G_2` of a simple graph `G`:
    two distinct vertices `i ≠ j` are adjacent in `conflictGraph G` iff they share a common
    neighbor in `G` (so `Z_i` and `Z_j` can share either a Tick-1 intermediary noise or a
    2-step signal influence). -/
def conflictGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ ∃ w, G.Adj i w ∧ G.Adj j w
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨w, hi, hj⟩ := h.2; ⟨w, hj, hi⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance conflictGraph_decidableRel {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (conflictGraph G).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ ∃ w, G.Adj i w ∧ G.Adj j w))

/-- A general stochastic (noisy) two-step local network on a finite simple graph `G`.
    Each site `v` holds an initial symbol in an arbitrary finite alphabet `α v`, receives
    independent private Tick-1 noise `ε1 v` and Tick-2 noise `ε2 v`, transmits a Tick-1
    message `β v` depending only on its neighbors' initial values and `ε1 v`, and outputs
    a Tick-2 report `γ v` depending only on its own initial value, its neighbors' Tick-1
    messages, and `ε2 v`. -/
structure NoisyTwoStepNet {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] where
  α : V → Type
  β : V → Type
  γ : V → Type
  ε1 : V → Type
  ε2 : V → Type
  [fintype_α : ∀ v, Fintype (α v)]
  [decEq_α : ∀ v, DecidableEq (α v)]
  [fintype_β : ∀ v, Fintype (β v)]
  [decEq_β : ∀ v, DecidableEq (β v)]
  [fintype_γ : ∀ v, Fintype (γ v)]
  [decEq_γ : ∀ v, DecidableEq (γ v)]
  [fintype_ε1 : ∀ v, Fintype (ε1 v)]
  [decEq_ε1 : ∀ v, DecidableEq (ε1 v)]
  [fintype_ε2 : ∀ v, Fintype (ε2 v)]
  [decEq_ε2 : ∀ v, DecidableEq (ε2 v)]
  PX : FinDist (∀ v, α v)
  PE1 : ∀ v, FinDist (ε1 v)
  PE2 : ∀ v, FinDist (ε2 v)
  f1 : ∀ v, (∀ w, G.Adj v w → α w) → ε1 v → β v
  f2 : ∀ i, α i → (∀ w, G.Adj i w → β w) → ε2 i → γ i

attribute [instance] NoisyTwoStepNet.fintype_α NoisyTwoStepNet.decEq_α
  NoisyTwoStepNet.fintype_β NoisyTwoStepNet.decEq_β
  NoisyTwoStepNet.fintype_γ NoisyTwoStepNet.decEq_γ
  NoisyTwoStepNet.fintype_ε1 NoisyTwoStepNet.decEq_ε1
  NoisyTwoStepNet.fintype_ε2 NoisyTwoStepNet.decEq_ε2

namespace NoisyTwoStepNet

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The total finite probability space `(X, E1, E2)` of initial states and independent local noises. -/
abbrev Space (N : NoisyTwoStepNet G) : Type :=
  (∀ v, N.α v) × (∀ v, N.ε1 v) × (∀ v, N.ε2 v)

/-- The product distribution `PX ⊗ (∏ PE1) ⊗ (∏ PE2)` on `N.Space`. -/
noncomputable def dist (N : NoisyTwoStepNet G) : FinDist N.Space :=
  FinDist.prod N.PX (FinDist.prod (FinDist.pi N.PE1) (FinDist.pi N.PE2))

/-- Global initial state `X`. -/
def X (N : NoisyTwoStepNet G) (ω : N.Space) : ∀ v, N.α v := ω.1

/-- Site `i`'s initial symbol `X_i`. -/
def Xi (N : NoisyTwoStepNet G) (i : V) (ω : N.Space) : N.α i := ω.1 i

/-- All initial symbols except site `i`, `X_{-i}`. -/
def Xminus (N : NoisyTwoStepNet G) (i : V) (ω : N.Space) : ∀ v : {v : V // v ≠ i}, N.α v.1 :=
  fun v => ω.1 v.1

/-- Tick-1 message `U_v` emitted by site `v`. -/
def U (N : NoisyTwoStepNet G) (v : V) (ω : N.Space) : N.β v :=
  N.f1 v (fun w _ => ω.1 w) (ω.2.1 v)

/-- Tick-2 report `Z_i` emitted by site `i`. -/
def Zi (N : NoisyTwoStepNet G) (i : V) (ω : N.Space) : N.γ i :=
  N.f2 i (ω.1 i) (fun w _ => N.U w ω) (ω.2.2 i)

/-- Global Tick-2 report vector `Z`. -/
def Z (N : NoisyTwoStepNet G) (ω : N.Space) : ∀ i, N.γ i := fun i => N.Zi i ω

/-- Local echo conditional mutual information `I(X_i ; Z_i | X_{-i})`. -/
noncomputable def localEcho (N : NoisyTwoStepNet G) (i : V) : ℝ :=
  N.dist.CMI (N.Xi i) (N.Zi i) (N.Xminus i)

/-- Global mutual information `I(X ; Z)`. -/
noncomputable def globalMI (N : NoisyTwoStepNet G) : ℝ :=
  N.dist.MI N.X N.Z

/-- Equivalent form: `I(X_i ; Z_i | X_{-i}) = H(Z_i | X_{-i}) - H(Z_i | X)`. -/
lemma localEcho_eq_sub (N : NoisyTwoStepNet G) (i : V) :
    N.localEcho i = N.dist.H_cond (N.Zi i) (N.Xminus i) - N.dist.H_cond (N.Zi i) N.X := by
  rw [localEcho, FinDist.CMI_symm]
  simp only [FinDist.CMI, FinDist.H_cond]
  -- `(X_i, X_{-i})` is in bijection with `X`!
  let e : N.α i × (∀ v : {v : V // v ≠ i}, N.α v.1) ≃ (∀ v : V, N.α v) :=
    { toFun := fun p v => if hv : v = i then hv ▸ p.1 else p.2 ⟨v, hv⟩
      invFun := fun x => (x i, fun v => x v.1)
      left_inv := fun ⟨a, r⟩ => by
        apply Prod.ext
        · simp
        · funext ⟨v, hv⟩; simp [hv]
      right_inv := fun x => by
        funext v
        by_cases hv : v = i
        · subst hv; simp
        · simp [hv] }
  have h1 : N.dist.H (fun ω => (N.Xi i ω, N.Xminus i ω)) = N.dist.H N.X := by
    have := N.dist.H_comp_injective (fun ω => (N.Xi i ω, N.Xminus i ω)) e e.injective
    have hfn : e ∘ (fun ω => (N.Xi i ω, N.Xminus i ω)) = N.X := by
      funext ω; exact e.right_inv (N.X ω)
    rw [hfn] at this
    exact this.symm
  have h2 : N.dist.H (fun ω => (N.Zi i ω, (N.Xi i ω, N.Xminus i ω))) =
      N.dist.H (fun ω => (N.Zi i ω, N.X ω)) := by
    let e2 := Equiv.prodCongr (Equiv.refl (N.γ i)) e
    have := N.dist.H_comp_injective (fun ω => (N.Zi i ω, (N.Xi i ω, N.Xminus i ω))) e2 e2.injective
    have hfn : e2 ∘ (fun ω => (N.Zi i ω, (N.Xi i ω, N.Xminus i ω))) = fun ω => (N.Zi i ω, N.X ω) := by
      funext ω; exact Prod.ext rfl (e.right_inv (N.X ω))
    rw [hfn] at this
    exact this.symm
  rw [h1, h2]

/-- On any `Finset` `S` with `i ∉ S` and no common neighbor between `i` and any `j ∈ S`,
    the vector `(Z_j)_{j ∈ S}` depends only on `X_{-i}` and noises disjoint from `(ε1_{N(i)}, ε2_i)`. -/
private lemma prob_split_disjoint_noise (N : NoisyTwoStepNet G)
    (A B : Finset V) (C D : Finset V)
    (hAB : Disjoint A B) (hCD : Disjoint C D)
    {τ₁ τ₂ : Type*} [Fintype τ₁] [DecidableEq τ₁] [Fintype τ₂] [DecidableEq τ₂]
    (g₁ : (∀ v, N.α v) → (∀ v : A, N.ε1 v.1) → (∀ v : C, N.ε2 v.1) → τ₁)
    (g₂ : (∀ v, N.α v) → (∀ v : B, N.ε1 v.1) → (∀ v : D, N.ε2 v.1) → τ₂)
    (x : ∀ v, N.α v) (t₁ : τ₁) (t₂ : τ₂) :
    N.dist.prob (fun ω =>
      (g₁ ω.1 (fun v => ω.2.1 v.1) (fun v => ω.2.2 v.1),
       (g₂ ω.1 (fun v => ω.2.1 v.1) (fun v => ω.2.2 v.1), ω.1))) (t₁, t₂, x) *
      N.dist.prob N.X x =
    N.dist.prob (fun ω => (g₁ ω.1 (fun v => ω.2.1 v.1) (fun v => ω.2.2 v.1), ω.1)) (t₁, x) *
      N.dist.prob (fun ω => (g₂ ω.1 (fun v => ω.2.1 v.1) (fun v => ω.2.2 v.1), ω.1)) (t₂, x) := by
  -- Evaluate the exact marginal over `(E1, E2)` at fixed `X = x`:
  -- Because `N.dist = PX ⊗ (∏ PE1) ⊗ (∏ PE2)`, at fixed `X = x` the probability factors cleanly
  -- across disjoint coordinate subsets `A ⊥ B` (for `E1`) and `C ⊥ D` (for `E2`)!
  have hprobX : N.dist.prob N.X x = N.PX.p x := by
    simp only [FinDist.prob, FinDist.map, dist, FinDist.prod, X]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, ← Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, (FinDist.pi N.PE2).sum_one, mul_one]
      rw [(FinDist.pi N.PE1).sum_one, mul_one]
    · intro x' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ x) h
  -- Helper: sum of `∏ PE` over a restricted function splits across disjoint sets `S, T`
  have hpi_factor : ∀ {τ : V → Type} [∀ v, Fintype (τ v)] (Q : ∀ v, FinDist (τ v))
      (S T : Finset V) (hST : Disjoint S T)
      (φ : (∀ v : S, τ v.1) → ℝ) (ψ : (∀ v : T, τ v.1) → ℝ),
      (∑ e : ∀ v, τ v, (FinDist.pi Q).p e * φ (fun v => e v.1) * ψ (fun v => e v.1)) =
        (∑ e : ∀ v, τ v, (FinDist.pi Q).p e * φ (fun v => e v.1)) *
        (∑ e : ∀ v, τ v, (FinDist.pi Q).p e * ψ (fun v => e v.1)) := by
    intro τ _ Q S T hST φ ψ
    -- Decompose `∀ v, τ v` into `(∀ v : S, τ v.1) × (∀ v : T, τ v.1) × (∀ v : (S ∪ T)ᶜ, τ v.1)`
    let R : Finset V := (S ∪ T)ᶜ
    have hdisjST : ∀ v, ¬(v ∈ S ∧ v ∈ T) := fun v ⟨h1, h2⟩ => Finset.disjoint_left.mp hST h1 h2
    let eSplit : (∀ v, τ v) ≃ (∀ v : S, τ v.1) × (∀ v : T, τ v.1) × (∀ v : R, τ v.1) :=
      { toFun := fun f => (fun v => f v.1, fun v => f v.1, fun v => f v.1)
        invFun := fun ⟨fS, fT, fR⟩ v =>
          if hS : v ∈ S then fS ⟨v, hS⟩
          else if hT : v ∈ T then fT ⟨v, hT⟩
          else fR ⟨v, Finset.mem_compl.mpr (by simp [hS, hT])⟩
        left_inv := fun f => by
          funext v
          by_cases hS : v ∈ S
          · simp [hS]
          · by_cases hT : v ∈ T <;> simp [hS, hT]
        right_inv := fun ⟨fS, fT, fR⟩ => by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · funext ⟨v, hv⟩; simp [hv]
          · funext ⟨v, hv⟩
            have hS : v ∉ S := fun h => hdisjST v ⟨h, hv⟩
            simp [hS, hv]
          · funext ⟨v, hv⟩
            have hnot : v ∉ S ∪ T := Finset.mem_compl.mp hv
            have hS : v ∉ S := fun h => hnot (Finset.mem_union_left T h)
            have hT : v ∉ T := fun h => hnot (Finset.mem_union_right S h)
            simp [hS, hT] }
    have hprod_split : ∀ f : ∀ v, τ v, (FinDist.pi Q).p f =
        (∏ v : S, (Q v.1).p (f v.1)) * (∏ v : T, (Q v.1).p (f v.1)) * (∏ v : R, (Q v.1).p (f v.1)) := by
      intro f
      simp only [FinDist.pi]
      have hunion : S ∪ T ∪ R = Finset.univ := by ext v; simp [R]; tauto
      have hdisjR : Disjoint (S ∪ T) R := disjoint_compl_right
      rw [← hunion, Finset.prod_union hdisjR, Finset.prod_union hST]
      rw [← Finset.prod_coe_sort S, ← Finset.prod_coe_sort T, ← Finset.prod_coe_sort R]
    have hsum_R : ∑ fR : (∀ v : R, τ v.1), ∏ v : R, (Q v.1).p (fR v) = 1 := by
      rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun v _ => (Q v.1).sum_one
    have hsum_S : ∑ fS : (∀ v : S, τ v.1), ∏ v : S, (Q v.1).p (fS v) = 1 := by
      rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun v _ => (Q v.1).sum_one
    have hsum_T : ∑ fT : (∀ v : T, τ v.1), ∏ v : T, (Q v.1).p (fT v) = 1 := by
      rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun v _ => (Q v.1).sum_one
    have hL : (∑ f : ∀ v, τ v, (FinDist.pi Q).p f * φ (fun v => f v.1) * ψ (fun v => f v.1)) =
        (∑ fS : (∀ v : S, τ v.1), (∏ v : S, (Q v.1).p (fS v)) * φ fS) *
        (∑ fT : (∀ v : T, τ v.1), (∏ v : T, (Q v.1).p (fT v)) * ψ fT) := by
      rw [← Equiv.sum_comp eSplit.symm]
      simp_rw [hprod_split]
      have hbody : ∀ y : (∀ v : S, τ v.1) × (∀ v : T, τ v.1) × (∀ v : R, τ v.1),
          ((∏ v : S, (Q v.1).p ((eSplit.symm y) v.1)) *
            (∏ v : T, (Q v.1).p ((eSplit.symm y) v.1)) *
            (∏ v : R, (Q v.1).p ((eSplit.symm y) v.1))) *
            φ (fun v => (eSplit.symm y) v.1) * ψ (fun v => (eSplit.symm y) v.1) =
          ((∏ v : S, (Q v.1).p (y.1 v)) * φ y.1) *
          (((∏ v : T, (Q v.1).p (y.2.1 v)) * ψ y.2.1) * (∏ v : R, (Q v.1).p (y.2.2 v))) := by
        intro ⟨fS, fT, fR⟩
        have h1 : (fun v : S => (eSplit.symm (fS, fT, fR)) v.1) = fS := by
          funext ⟨v, hv⟩; simp [eSplit, hv]
        have h2 : (fun v : T => (eSplit.symm (fS, fT, fR)) v.1) = fT := by
          funext ⟨v, hv⟩; have hS : v ∉ S := fun h => hdisjST v ⟨h, hv⟩; simp [eSplit, hS, hv]
        have h3 : (fun v : R => (eSplit.symm (fS, fT, fR)) v.1) = fR := by
          funext ⟨v, hv⟩
          have hnot : v ∉ S ∪ T := Finset.mem_compl.mp hv
          have hS : v ∉ S := fun h => hnot (Finset.mem_union_left T h)
          have hT : v ∉ T := fun h => hnot (Finset.mem_union_right S h)
          simp [eSplit, hS, hT]
        have hp1 : (∏ v : S, (Q v.1).p ((eSplit.symm (fS, fT, fR)) v.1)) = ∏ v : S, (Q v.1).p (fS v) :=
          Finset.prod_congr rfl fun v _ => by rw [congrFun h1 v]
        have hp2 : (∏ v : T, (Q v.1).p ((eSplit.symm (fS, fT, fR)) v.1)) = ∏ v : T, (Q v.1).p (fT v) :=
          Finset.prod_congr rfl fun v _ => by rw [congrFun h2 v]
        have hp3 : (∏ v : R, (Q v.1).p ((eSplit.symm (fS, fT, fR)) v.1)) = ∏ v : R, (Q v.1).p (fR v) :=
          Finset.prod_congr rfl fun v _ => by rw [congrFun h3 v]
        rw [h1, h2, hp1, hp2, hp3]; ring
      simp_rw [hbody, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hsum_R, mul_one]
      rw [← Finset.sum_mul]
    have hR1 : (∑ f : ∀ v, τ v, (FinDist.pi Q).p f * φ (fun v => f v.1)) =
        ∑ fS : (∀ v : S, τ v.1), (∏ v : S, (Q v.1).p (fS v)) * φ fS := by
      have := hL
      -- Reuse `eSplit.symm` with `ψ = 1`!
      rw [← Equiv.sum_comp eSplit.symm]
      simp_rw [hprod_split]
      have hbody : ∀ y : (∀ v : S, τ v.1) × (∀ v : T, τ v.1) × (∀ v : R, τ v.1),
          ((∏ v : S, (Q v.1).p ((eSplit.symm y) v.1)) *
            (∏ v : T, (Q v.1).p ((eSplit.symm y) v.1)) *
            (∏ v : R, (Q v.1).p ((eSplit.symm y) v.1))) *
            φ (fun v => (eSplit.symm y) v.1) =
          ((∏ v : S, (Q v.1).p (y.1 v)) * φ y.1) *
          ((∏ v : T, (Q v.1).p (y.2.1 v)) * (∏ v : R, (Q v.1).p (y.2.2 v))) := by
        intro ⟨fS, fT, fR⟩
        have h1 : (fun v : S => (eSplit.symm (fS, fT, fR)) v.1) = fS := by
          funext ⟨v, hv⟩; simp [eSplit, hv]
        have h2 : (fun v : T => (eSplit.symm (fS, fT, fR)) v.1) = fT := by
          funext ⟨v, hv⟩; have hS : v ∉ S := fun h => hdisjST v ⟨h, hv⟩; simp [eSplit, hS, hv]
        have h3 : (fun v : R => (eSplit.symm (fS, fT, fR)) v.1) = fR := by
          funext ⟨v, hv⟩
          have hnot : v ∉ S ∪ T := Finset.mem_compl.mp hv
          have hS : v ∉ S := fun h => hnot (Finset.mem_union_left T h)
          have hT : v ∉ T := fun h => hnot (Finset.mem_union_right S h)
          simp [eSplit, hS, hT]
        have hp1 : (∏ v : S, (Q v.1).p ((eSplit.symm (fS, fT, fR)) v.1)) = ∏ v : S, (Q v.1).p (fS v) :=
          Finset.prod_congr rfl fun v _ => by rw [congrFun h1 v]
        have hp2 : (∏ v : T, (Q v.1).p ((eSplit.symm (fS, fT, fR)) v.1)) = ∏ v : T, (Q v.1).p (fT v) :=
          Finset.prod_congr rfl fun v _ => by rw [congrFun h2 v]
        have hp3 : (∏ v : R, (Q v.1).p ((eSplit.symm (fS, fT, fR)) v.1)) = ∏ v : R, (Q v.1).p (fR v) :=
          Finset.prod_congr rfl fun v _ => by rw [congrFun h3 v]
        rw [h1, hp1, hp2, hp3]; ring
      simp_rw [hbody, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hsum_R, mul_one, hsum_T, mul_one]
    have hR2 : (∑ f : ∀ v, τ v, (FinDist.pi Q).p f * ψ (fun v => f v.1)) =
        ∑ fT : (∀ v : T, τ v.1), (∏ v : T, (Q v.1).p (fT v)) * ψ fT := by
      rw [← Equiv.sum_comp eSplit.symm]
      simp_rw [hprod_split]
      have hbody : ∀ y : (∀ v : S, τ v.1) × (∀ v : T, τ v.1) × (∀ v : R, τ v.1),
          ((∏ v : S, (Q v.1).p ((eSplit.symm y) v.1)) *
            (∏ v : T, (Q v.1).p ((eSplit.symm y) v.1)) *
            (∏ v : R, (Q v.1).p ((eSplit.symm y) v.1))) *
            ψ (fun v => (eSplit.symm y) v.1) =
          (∏ v : S, (Q v.1).p (y.1 v)) *
          (((∏ v : T, (Q v.1).p (y.2.1 v)) * ψ y.2.1) * (∏ v : R, (Q v.1).p (y.2.2 v))) := by
        intro ⟨fS, fT, fR⟩
        have h1 : (fun v : S => (eSplit.symm (fS, fT, fR)) v.1) = fS := by
          funext ⟨v, hv⟩; simp [eSplit, hv]
        have h2 : (fun v : T => (eSplit.symm (fS, fT, fR)) v.1) = fT := by
          funext ⟨v, hv⟩; have hS : v ∉ S := fun h => hdisjST v ⟨h, hv⟩; simp [eSplit, hS, hv]
        have h3 : (fun v : R => (eSplit.symm (fS, fT, fR)) v.1) = fR := by
          funext ⟨v, hv⟩
          have hnot : v ∉ S ∪ T := Finset.mem_compl.mp hv
          have hS : v ∉ S := fun h => hnot (Finset.mem_union_left T h)
          have hT : v ∉ T := fun h => hnot (Finset.mem_union_right S h)
          simp [eSplit, hS, hT]
        have hp1 : (∏ v : S, (Q v.1).p ((eSplit.symm (fS, fT, fR)) v.1)) = ∏ v : S, (Q v.1).p (fS v) :=
          Finset.prod_congr rfl fun v _ => by rw [congrFun h1 v]
        have hp2 : (∏ v : T, (Q v.1).p ((eSplit.symm (fS, fT, fR)) v.1)) = ∏ v : T, (Q v.1).p (fT v) :=
          Finset.prod_congr rfl fun v _ => by rw [congrFun h2 v]
        have hp3 : (∏ v : R, (Q v.1).p ((eSplit.symm (fS, fT, fR)) v.1)) = ∏ v : R, (Q v.1).p (fR v) :=
          Finset.prod_congr rfl fun v _ => by rw [congrFun h3 v]
        rw [h2, hp1, hp2, hp3]; ring
      simp_rw [hbody, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hsum_R, mul_one, ← Finset.sum_mul, hsum_S, one_mul]
    rw [hL, hR1, hR2]
  -- Now apply `hpi_factor` first to `E2` (disjoint `C, D`) and then to `E1` (disjoint `A, B`)!
  have heval1 : N.dist.prob (fun ω => (g₁ ω.1 (fun v => ω.2.1 v.1) (fun v => ω.2.2 v.1), ω.1)) (t₁, x) =
      N.PX.p x * ∑ e1 : ∀ v, N.ε1 v, (FinDist.pi N.PE1).p e1 *
        (∑ e2 : ∀ v, N.ε2 v, (FinDist.pi N.PE2).p e2 *
          (if g₁ x (fun v => e1 v.1) (fun v => e2 v.1) = t₁ then (1 : ℝ) else 0)) := by
    simp only [FinDist.prob, FinDist.map, dist, FinDist.prod]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp only [Prod.mk.injEq, and_true, Fintype.sum_prod_type]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e1 _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e2 _ => ?_
      by_cases h1 : g₁ x (fun v => e1 v.1) (fun v => e2 v.1) = t₁ <;> simp [h1]
    · intro x' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ x) h
  have heval2 : N.dist.prob (fun ω => (g₂ ω.1 (fun v => ω.2.1 v.1) (fun v => ω.2.2 v.1), ω.1)) (t₂, x) =
      N.PX.p x * ∑ e1 : ∀ v, N.ε1 v, (FinDist.pi N.PE1).p e1 *
        (∑ e2 : ∀ v, N.ε2 v, (FinDist.pi N.PE2).p e2 *
          (if g₂ x (fun v => e1 v.1) (fun v => e2 v.1) = t₂ then (1 : ℝ) else 0)) := by
    simp only [FinDist.prob, FinDist.map, dist, FinDist.prod]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp only [Prod.mk.injEq, and_true, Fintype.sum_prod_type]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e1 _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e2 _ => ?_
      by_cases h2 : g₂ x (fun v => e1 v.1) (fun v => e2 v.1) = t₂ <;> simp [h2]
    · intro x' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ x) h
  have heval12 : N.dist.prob (fun ω =>
      (g₁ ω.1 (fun v => ω.2.1 v.1) (fun v => ω.2.2 v.1),
       (g₂ ω.1 (fun v => ω.2.1 v.1) (fun v => ω.2.2 v.1), ω.1))) (t₁, t₂, x) =
      N.PX.p x * ∑ e1 : ∀ v, N.ε1 v, (FinDist.pi N.PE1).p e1 *
        (∑ e2 : ∀ v, N.ε2 v, (FinDist.pi N.PE2).p e2 *
          (if g₁ x (fun v => e1 v.1) (fun v => e2 v.1) = t₁ then (1 : ℝ) else 0) *
          (if g₂ x (fun v => e1 v.1) (fun v => e2 v.1) = t₂ then (1 : ℝ) else 0)) := by
    simp only [FinDist.prob, FinDist.map, dist, FinDist.prod]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp only [Prod.mk.injEq, and_true, Fintype.sum_prod_type]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e1 _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e2 _ => ?_
      by_cases h1 : g₁ x (fun v => e1 v.1) (fun v => e2 v.1) = t₁ <;>
        by_cases h2 : g₂ x (fun v => e1 v.1) (fun v => e2 v.1) = t₂ <;>
        simp [h1, h2]
    · intro x' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ x) h
  rw [hprobX, heval1, heval2, heval12]
  have hinner : ∀ e1 : ∀ v, N.ε1 v,
      (∑ e2 : ∀ v, N.ε2 v, (FinDist.pi N.PE2).p e2 *
        (if g₁ x (fun v => e1 v.1) (fun v => e2 v.1) = t₁ then (1 : ℝ) else 0) *
        (if g₂ x (fun v => e1 v.1) (fun v => e2 v.1) = t₂ then (1 : ℝ) else 0)) =
      (∑ e2 : ∀ v, N.ε2 v, (FinDist.pi N.PE2).p e2 *
        (if g₁ x (fun v => e1 v.1) (fun v => e2 v.1) = t₁ then (1 : ℝ) else 0)) *
      (∑ e2 : ∀ v, N.ε2 v, (FinDist.pi N.PE2).p e2 *
        (if g₂ x (fun v => e1 v.1) (fun v => e2 v.1) = t₂ then (1 : ℝ) else 0)) := fun e1 =>
    hpi_factor N.PE2 C D hCD
      (fun eC => if g₁ x (fun v => e1 v.1) eC = t₁ then 1 else 0)
      (fun eD => if g₂ x (fun v => e1 v.1) eD = t₂ then 1 else 0)
  simp_rw [hinner, ← mul_assoc]
  have houter := hpi_factor N.PE1 A B hAB
    (fun eA => ∑ e2 : ∀ v, N.ε2 v, (FinDist.pi N.PE2).p e2 *
      (if g₁ x eA (fun v => e2 v.1) = t₁ then (1 : ℝ) else 0))
    (fun eB => ∑ e2 : ∀ v, N.ε2 v, (FinDist.pi N.PE2).p e2 *
      (if g₂ x eB (fun v => e2 v.1) = t₂ then (1 : ℝ) else 0))
  simp_rw [houter]
  ring

/-- **Headline Theorem 1A (Noisy Independent-Set Echo Bound):**
    For EVERY independent set `I` of the 2-step common-neighbor conflict graph `conflictGraph G`,
    the sum of local echo mutual informations over `I` is bounded by the global mutual information:
    `∑ i ∈ I, I(X_i ; Z_i | X_{-i}) ≤ I(X ; Z)`. -/
theorem noisy_indep_echo_le_global_mi (N : NoisyTwoStepNet G) (I : Finset V)
    (hind : ∀ i ∈ I, ∀ j ∈ I, ¬ (conflictGraph G).Adj i j) :
    ∑ i ∈ I, N.localEcho i ≤ N.globalMI := by
  classical
  have hdisj_nbr : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (G.neighborFinset i) (G.neighborFinset j) := by
    intro i hi j hj hne
    rw [Finset.disjoint_left]
    intro w hwi hwj
    exact hind i hi j hj ⟨hne, w, (G.mem_neighborFinset i w).mp hwi, (G.mem_neighborFinset j w).mp hwj⟩
  -- Step 1: apply `sum_cmi_le_mi_of_indep_family` to get `≤ MI(X ; Z_I)`
  have hstep : ∀ i ∈ I, ∀ (J : Finset V), J ⊆ I → i ∉ J →
      N.dist.H_cond (N.Zi i) (N.Xminus i) ≤
        N.dist.H_cond (N.Zi i) (fun ω => fun j : J => N.Zi j.1 ω) := by
    intro i hi J hJI hiJ
    -- Define the disjoint noise bundle `EJ` used by `Z_J`
    let B : Finset V := J.biUnion (fun j => G.neighborFinset j)
    let A : Finset V := G.neighborFinset i
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj_nbr i hi j (hJI hj) (fun h => hiJ (h ▸ hj))
    have hCD : Disjoint ({i} : Finset V) J := Finset.disjoint_singleton_left.mpr hiJ
    -- `Z_J` is a deterministic function of `(X_{-i}, E1_B, E2_J)`!
    let EJ := (∀ v : B, N.ε1 v.1) × (∀ v : J, N.ε2 v.1)
    let ZJ_of : (∀ v : {v : V // v ≠ i}, N.α v.1) × EJ → (∀ j : J, N.γ j.1) := fun ⟨xmi, e1B, e2J⟩ j =>
      have hjne : j.1 ≠ i := fun h => hiJ (h ▸ j.2)
      N.f2 j.1 (xmi ⟨j.1, hjne⟩)
        (fun w hjw =>
          have hwB : w ∈ B := Finset.mem_biUnion.mpr ⟨j.1, j.2, (G.mem_neighborFinset j.1 w).mpr hjw⟩
          N.f1 w (fun u hwu =>
            have hui : u ≠ i := by
              intro h; subst h
              exact Finset.disjoint_left.mp hAB ((G.mem_neighborFinset u w).mpr hwu.symm) hwB
            xmi ⟨u, hui⟩) (e1B ⟨w, hwB⟩))
        (e2J j)
    have hZJ_eq : (fun ω => fun j : J => N.Zi j.1 ω) =
        ZJ_of ∘ (fun ω => (N.Xminus i ω, (fun v : B => ω.2.1 v.1, fun v : J => ω.2.2 v.1))) := by
      funext ω j
      simp [ZJ_of, Zi, U, Xminus]
    rw [hZJ_eq]
    calc
      N.dist.H_cond (N.Zi i) (N.Xminus i)
          = N.dist.H_cond (N.Zi i)
              (fun ω => ((fun v : B => ω.2.1 v.1, fun v : J => ω.2.2 v.1), N.Xminus i ω)) := by
            symm
            apply FinDist.H_cond_drop_indep
            intro ⟨e1B, e2J⟩ zi xmi
            -- Helper: marginal of `FinDist.pi Q` on any coordinate subset `S : Finset V`
            have hpi_sub : ∀ {τ : V → Type} [∀ v, Fintype (τ v)] [∀ v, DecidableEq (τ v)]
                (Q : ∀ v, FinDist (τ v)) (S : Finset V) (eS : ∀ v : S, τ v.1),
                (∑ e : ∀ v, τ v, if (fun v : S => e v.1) = eS then (FinDist.pi Q).p e else 0) =
                  ∏ v : S, (Q v.1).p (eS v) := by
              intro τ _ _ Q S eS
              let C : Finset V := Sᶜ
              let eSplit : (∀ v, τ v) ≃ (∀ v : S, τ v.1) × (∀ v : C, τ v.1) :=
                { toFun := fun f => (fun v => f v.1, fun v => f v.1)
                  invFun := fun ⟨fS, fC⟩ v =>
                    if hS : v ∈ S then fS ⟨v, hS⟩ else fC ⟨v, Finset.mem_compl.mpr hS⟩
                  left_inv := fun f => by funext v; by_cases hS : v ∈ S <;> simp [hS]
                  right_inv := fun ⟨fS, fC⟩ => by
                    apply Prod.ext
                    · funext ⟨v, hv⟩; simp [hv]
                    · funext ⟨v, hv⟩; simp [Finset.mem_compl.mp hv] }
              rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type, Finset.sum_eq_single eS]
              · have h1 : ∀ fC : (∀ v : C, τ v.1), (fun v : S => (eSplit.symm (eS, fC)) v.1) = eS :=
                  fun _ => by funext ⟨v, hv⟩; simp [eSplit, hv]
                have hprod : ∀ fC : (∀ v : C, τ v.1),
                    (FinDist.pi Q).p (eSplit.symm (eS, fC)) =
                      (∏ v : S, (Q v.1).p (eS v)) * (∏ v : C, (Q v.1).p (fC v)) := by
                  intro fC
                  simp only [FinDist.pi]
                  have hunion : S ∪ C = Finset.univ := by ext v; simp [C]
                  rw [← hunion, Finset.prod_union disjoint_compl_right,
                      ← Finset.prod_coe_sort S, ← Finset.prod_coe_sort C]
                  congr 1
                  · refine Finset.prod_congr rfl fun v _ => by simp [eSplit, v.2]
                  · refine Finset.prod_congr rfl fun v _ => by simp [eSplit, Finset.mem_compl.mp v.2]
                have hsimp : ∀ fC : (∀ v : C, τ v.1),
                    (if (fun v : S => (eSplit.symm (eS, fC)) v.1) = eS then (FinDist.pi Q).p (eSplit.symm (eS, fC)) else 0) =
                      (∏ v : S, (Q v.1).p (eS v)) * (∏ v : C, (Q v.1).p (fC v)) := fun fC => by
                  simp only [h1 fC, ↓reduceIte, hprod fC]
                simp_rw [hsimp, ← Finset.mul_sum]
                have hsumC : ∑ fC : (∀ v : C, τ v.1), ∏ v : C, (Q v.1).p (fC v) = 1 := by
                  rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun v _ => (Q v.1).sum_one
                rw [hsumC, mul_one]
              · intro eS' _ hne
                refine Finset.sum_eq_zero fun fC _ => ?_
                have h1 : (fun v : S => (eSplit.symm (eS', fC)) v.1) = eS' := by
                  funext ⟨v, hv⟩; simp [eSplit, hv]
                simp [h1, hne]
              · intro h; exact absurd (Finset.mem_univ eS) h
            have hg2_val : ∀ x : ∀ v, N.α v,
                N.dist.prob (fun ω : N.Space =>
                  ((fun v : B => ω.2.1 v.1, fun v : J => ω.2.2 v.1), ω.1)) ((e1B, e2J), x) =
                N.PX.p x * ((∏ v : B, (N.PE1 v.1).p (e1B v)) * (∏ v : J, (N.PE2 v.1).p (e2J v))) := by
              intro x
              simp only [FinDist.prob, FinDist.map, dist, FinDist.prod]
              rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
              · simp only [Prod.mk.injEq, and_true, Fintype.sum_prod_type]
                rw [← hpi_sub N.PE1 B e1B, ← hpi_sub N.PE2 J e2J]
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun e1 _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun e2 _ => ?_
                by_cases h1 : (fun v : B => e1 v.1) = e1B <;>
                  by_cases h2 : (fun v : J => e2 v.1) = e2J <;>
                  simp [h1, h2]
              · intro x' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ x) h
            have htot : ∀ (x : ∀ v, N.α v),
                N.dist.prob (fun ω => (N.Zi i ω, ((fun v : B => ω.2.1 v.1, fun v : J => ω.2.2 v.1), ω.1)))
                  (zi, (e1B, e2J), x) * N.PX.p x =
                N.dist.prob (fun ω => (N.Zi i ω, ω.1)) (zi, x) *
                  (N.PX.p x * ((∏ v : B, (N.PE1 v.1).p (e1B v)) * (∏ v : J, (N.PE2 v.1).p (e2J v)))) := by
              intro x
              let g1 : (∀ v, N.α v) → (∀ v : A, N.ε1 v.1) → (∀ v : ({i} : Finset V), N.ε2 v.1) → N.γ i :=
                fun x' e1A e2i => N.f2 i (x' i)
                  (fun w hiw => N.f1 w (fun u _ => x' u) (e1A ⟨w, (G.mem_neighborFinset i w).mpr hiw⟩))
                  (e2i ⟨i, Finset.mem_singleton_self i⟩)
              let g2 : (∀ v, N.α v) → (∀ v : B, N.ε1 v.1) → (∀ v : J, N.ε2 v.1) → EJ :=
                fun _ e1B' e2J' => (e1B', e2J')
              have hsp := N.prob_split_disjoint_noise A B {i} J hAB hCD g1 g2 x zi (e1B, e2J)
              have hg1_pt : ∀ ω : N.Space, g1 ω.1 (fun v => ω.2.1 v.1) (fun v => ω.2.2 v.1) = N.Zi i ω :=
                fun _ => rfl
              have hpx : N.dist.prob N.X x = N.PX.p x := by
                simp only [FinDist.prob, FinDist.map, dist, FinDist.prod, X]
                rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
                · simp only [↓reduceIte, ← Finset.mul_sum]
                  rw [Fintype.sum_prod_type]
                  simp_rw [← Finset.mul_sum, (FinDist.pi N.PE2).sum_one, mul_one]
                  rw [(FinDist.pi N.PE1).sum_one, mul_one]
                · intro x' _ hne; simp [hne]
                · intro h; exact absurd (Finset.mem_univ x) h
              simpa [g2, hg1_pt, hpx, hg2_val x] using hsp
            have hprobEJ : N.dist.prob (fun ω : N.Space =>
                (fun v : B => ω.2.1 v.1, fun v : J => ω.2.2 v.1)) (e1B, e2J) =
                (∏ v : B, (N.PE1 v.1).p (e1B v)) * (∏ v : J, (N.PE2 v.1).p (e2J v)) := by
              have h2 := N.dist.prob_pair_sum_snd
                (fun ω : N.Space => (fun v : B => ω.2.1 v.1, fun v : J => ω.2.2 v.1))
                N.X (e1B, e2J)
              rw [← h2]
              simp_rw [X, hg2_val, ← Finset.sum_mul, N.PX.sum_one, one_mul]
            -- Now sum over all `x : ∀ v, N.α v` with `Xminus i x = xmi`!
            have hpoint : ∀ x : ∀ v, N.α v,
                N.dist.prob (fun ω => (N.Zi i ω, ((fun v : B => ω.2.1 v.1, fun v : J => ω.2.2 v.1), ω.1)))
                  (zi, (e1B, e2J), x) =
                N.dist.prob (fun ω => (N.Zi i ω, ω.1)) (zi, x) *
                  ((∏ v : B, (N.PE1 v.1).p (e1B v)) * (∏ v : J, (N.PE2 v.1).p (e2J v))) := by
              intro x
              by_cases hpx0 : N.PX.p x = 0
              · have hx0 : N.dist.prob N.X x = 0 := by
                  simp only [FinDist.prob, FinDist.map, dist, FinDist.prod, X]
                  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
                  · simp [hpx0]
                  · intro x' _ hne; simp [hne]
                  · intro h; exact absurd (Finset.mem_univ x) h
                have h1 : N.dist.prob (fun ω => (N.Zi i ω, ω.1)) (zi, x) = 0 :=
                  N.dist.prob_pair_eq_zero_of_snd (N.Zi i) N.X hx0 zi
                have h2 : N.dist.prob (fun ω =>
                    (N.Zi i ω, ((fun v : B => ω.2.1 v.1, fun v : J => ω.2.2 v.1), ω.1)))
                    (zi, (e1B, e2J), x) = 0 := by
                  have h3 : N.dist.prob (fun ω : N.Space =>
                      ((fun v : B => ω.2.1 v.1, fun v : J => ω.2.2 v.1), ω.1)) ((e1B, e2J), x) = 0 :=
                    N.dist.prob_pair_eq_zero_of_snd
                      (fun ω : N.Space => (fun v : B => ω.2.1 v.1, fun v : J => ω.2.2 v.1)) N.X hx0 (e1B, e2J)
                  exact N.dist.prob_pair_eq_zero_of_snd (N.Zi i) _ h3 zi
                rw [h1, h2, zero_mul]
              · have h := htot x
                have h' : N.dist.prob (fun ω =>
                    (N.Zi i ω, ((fun v : B => ω.2.1 v.1, fun v : J => ω.2.2 v.1), ω.1)))
                    (zi, (e1B, e2J), x) * N.PX.p x =
                    (N.dist.prob (fun ω => (N.Zi i ω, ω.1)) (zi, x) *
                      ((∏ v : B, (N.PE1 v.1).p (e1B v)) * (∏ v : J, (N.PE2 v.1).p (e2J v)))) * N.PX.p x := by
                  linarith
                exact mul_right_cancel₀ hpx0 h'
            -- Sum `hpoint` over `x` with `(fun v : {v // v ≠ i} => x v.1) = xmi`
            have hLHS : N.dist.prob (fun ω => ((N.Zi i ω, N.Xminus i ω),
                (fun v : B => ω.2.1 v.1, fun v : J => ω.2.2 v.1))) ((zi, xmi), (e1B, e2J)) =
                ∑ x : ∀ v, N.α v, if (fun v : {v : V // v ≠ i} => x v.1) = xmi then
                  N.dist.prob (fun ω => (N.Zi i ω, ((fun v : B => ω.2.1 v.1, fun v : J => ω.2.2 v.1), ω.1)))
                    (zi, (e1B, e2J), x) else 0 := by
              simp only [FinDist.prob, FinDist.map]
              have hmv : ∀ x : ∀ v, N.α v,
                  (if (fun v : {v : V // v ≠ i} => x v.1) = xmi then
                    ∑ ω : N.Space, if (N.Zi i ω, (fun v : B => ω.2.1 v.1, fun v : J => ω.2.2 v.1), ω.1) =
                      (zi, (e1B, e2J), x) then N.dist.p ω else 0 else 0) =
                  ∑ ω : N.Space, if (fun v : {v : V // v ≠ i} => x v.1) = xmi then
                    (if (N.Zi i ω, (fun v : B => ω.2.1 v.1, fun v : J => ω.2.2 v.1), ω.1) =
                      (zi, (e1B, e2J), x) then N.dist.p ω else 0) else 0 := fun x => by
                split_ifs <;> simp
              simp_rw [hmv]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [Finset.sum_eq_single ω.1]
              · have hxmi : N.Xminus i ω = (fun v : {v : V // v ≠ i} => ω.1 v.1) := rfl
                by_cases h1 : (fun v : {v : V // v ≠ i} => ω.1 v.1) = xmi <;>
                  by_cases h2 : N.Zi i ω = zi <;>
                  by_cases h3 : (fun v : B => ω.2.1 v.1, fun v : J => ω.2.2 v.1) = (e1B, e2J) <;>
                  simp [hxmi, h1, h2, h3]
              · intro x _ hne
                split_ifs with h1 h2
                · exact absurd (Prod.mk.inj (Prod.mk.inj h2).2).2 hne.symm
                · rfl
                · rfl
              · intro h; exact absurd (Finset.mem_univ ω.1) h
            have hRHS : N.dist.prob (fun ω => (N.Zi i ω, N.Xminus i ω)) (zi, xmi) =
                ∑ x : ∀ v, N.α v, if (fun v : {v : V // v ≠ i} => x v.1) = xmi then
                  N.dist.prob (fun ω => (N.Zi i ω, ω.1)) (zi, x) else 0 := by
              simp only [FinDist.prob, FinDist.map]
              have hmv : ∀ x : ∀ v, N.α v,
                  (if (fun v : {v : V // v ≠ i} => x v.1) = xmi then
                    ∑ ω : N.Space, if (N.Zi i ω, ω.1) = (zi, x) then N.dist.p ω else 0 else 0) =
                  ∑ ω : N.Space, if (fun v : {v : V // v ≠ i} => x v.1) = xmi then
                    (if (N.Zi i ω, ω.1) = (zi, x) then N.dist.p ω else 0) else 0 := fun x => by
                split_ifs <;> simp
              simp_rw [hmv]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [Finset.sum_eq_single ω.1]
              · have hxmi : N.Xminus i ω = (fun v : {v : V // v ≠ i} => ω.1 v.1) := rfl
                by_cases h1 : (fun v : {v : V // v ≠ i} => ω.1 v.1) = xmi <;>
                  by_cases h2 : N.Zi i ω = zi <;>
                  simp [hxmi, h1, h2]
              · intro x _ hne
                split_ifs with h1 h2
                · exact absurd (Prod.mk.inj h2).2 hne.symm
                · rfl
                · rfl
              · intro h; exact absurd (Finset.mem_univ ω.1) h
            rw [hLHS, hRHS, hprobEJ, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs
            · exact hpoint x
            · simp
      _ = N.dist.H_cond (N.Zi i)
            (fun ω => (N.Xminus i ω, (fun v : B => ω.2.1 v.1, fun v : J => ω.2.2 v.1))) := by
          simp only [FinDist.H_cond]
          rw [N.dist.H_pair_swap (fun ω => (fun v : B => ω.2.1 v.1, fun v : J => ω.2.2 v.1)) (N.Xminus i)]
          congr 1
          let e : N.γ i × (EJ × (∀ v : {v : V // v ≠ i}, N.α v.1)) ≃
              N.γ i × ((∀ v : {v : V // v ≠ i}, N.α v.1) × EJ) :=
            Equiv.prodCongr (Equiv.refl (N.γ i))
              (Equiv.prodComm EJ (∀ v : {v : V // v ≠ i}, N.α v.1))
          have hcomp := (N.dist.H_comp_injective
            (fun ω => (N.Zi i ω, ((fun v : B => ω.2.1 v.1, fun v : J => ω.2.2 v.1), N.Xminus i ω)))
            e e.injective).symm
          convert hcomp using 2
          rfl
      _ ≤ N.dist.H_cond (N.Zi i)
            (ZJ_of ∘ (fun ω => (N.Xminus i ω, (fun v : B => ω.2.1 v.1, fun v : J => ω.2.2 v.1)))) :=
          N.dist.H_cond_le_of_comp (N.Zi i) _ ZJ_of
  have hcond : ∀ i ∈ I, ∀ (J : Finset V), J ⊆ I → i ∉ J →
      N.dist.H_cond (fun ω => (N.Zi i ω, fun j : J => N.Zi j.1 ω)) N.X =
        N.dist.H_cond (N.Zi i) N.X + N.dist.H_cond (fun ω => fun j : J => N.Zi j.1 ω) N.X := by
    intro i hi J hJI hiJ
    apply FinDist.H_cond_pair_of_cond_indep
    intro zi zJ x
    let A : Finset V := G.neighborFinset i
    let B : Finset V := J.biUnion (fun j => G.neighborFinset j)
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj_nbr i hi j (hJI hj) (fun h => hiJ (h ▸ hj))
    have hCD : Disjoint ({i} : Finset V) J := Finset.disjoint_singleton_left.mpr hiJ
    let g1 : (∀ v, N.α v) → (∀ v : A, N.ε1 v.1) → (∀ v : ({i} : Finset V), N.ε2 v.1) → N.γ i :=
      fun x' e1A e2i => N.f2 i (x' i)
        (fun w hiw => N.f1 w (fun u _ => x' u) (e1A ⟨w, (G.mem_neighborFinset i w).mpr hiw⟩))
        (e2i ⟨i, Finset.mem_singleton_self i⟩)
    let g2 : (∀ v, N.α v) → (∀ v : B, N.ε1 v.1) → (∀ v : J, N.ε2 v.1) → (∀ j : J, N.γ j.1) :=
      fun x' e1B e2J j => N.f2 j.1 (x' j.1)
        (fun w hjw => N.f1 w (fun u _ => x' u)
          (e1B ⟨w, Finset.mem_biUnion.mpr ⟨j.1, j.2, (G.mem_neighborFinset j.1 w).mpr hjw⟩⟩))
        (e2J j)
    exact N.prob_split_disjoint_noise A B {i} J hAB hCD g1 g2 x zi zJ
  -- Wait: `sum_cmi_le_mi_of_indep_family` took a single `β` for `Xmi`, whereas `N.Xminus i` has type depending on `i`.
  -- Embed `N.Xminus i` injectively into `∀ v : V, Option (N.α v)` (setting `i` to `none` and `v ≠ i` to `some (x v)`),
  -- which preserves `H_cond` identically!
  let XmiU : V → N.Space → (∀ v : V, Option (N.α v)) :=
    fun i ω v => if v = i then none else some (ω.1 v)
  have hXmiU : ∀ i : V, N.dist.H_cond (N.Zi i) (XmiU i) = N.dist.H_cond (N.Zi i) (N.Xminus i) := by
    intro i
    let e : (∀ v : {v : V // v ≠ i}, N.α v.1) → (∀ v : V, Option (N.α v)) :=
      fun r v => if hv : v = i then none else some (r ⟨v, hv⟩)
    have he : Function.Injective e := by
      intro r₁ r₂ h
      funext ⟨v, hv⟩
      have hv' := congrFun h v
      simp [e, hv] at hv'
      exact hv'
    have hfn : XmiU i = e ∘ N.Xminus i := by
      funext ω v; by_cases hv : v = i <;> simp [XmiU, e, Xminus, hv]
    rw [hfn]
    simp only [FinDist.H_cond]
    rw [N.dist.H_comp_injective (N.Xminus i) e he]
    congr 1
    let e2 : N.γ i × (∀ v : {v : V // v ≠ i}, N.α v.1) → N.γ i × (∀ v : V, Option (N.α v)) :=
      fun p => (p.1, e p.2)
    have he2 : Function.Injective e2 := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h =>
      Prod.ext (Prod.mk.inj h).1 (he (Prod.mk.inj h).2)
    simpa [e2, Function.comp_def] using
      N.dist.H_comp_injective (fun ω => (N.Zi i ω, N.Xminus i ω)) e2 he2
  have hle_I := N.dist.sum_cmi_le_mi_of_indep_family N.X N.Zi XmiU I
    (fun i hi J hJI hiJ => by rw [hXmiU i]; exact hstep i hi J hJI hiJ)
    hcond
  calc
    ∑ i ∈ I, N.localEcho i
        = ∑ i ∈ I, (N.dist.H_cond (N.Zi i) (XmiU i) - N.dist.H_cond (N.Zi i) N.X) :=
          Finset.sum_congr rfl fun i _ => by rw [N.localEcho_eq_sub i, hXmiU i]
    _ ≤ N.dist.MI N.X (fun ω => fun j : I => N.Zi j.1 ω) := hle_I
    _ ≤ N.globalMI := by
        let proj : (∀ j : V, N.γ j) → (∀ j : I, N.γ j.1) := fun z j => z j.1
        simpa [globalMI, Z, proj, Function.comp_def] using N.dist.MI_comp_le N.X N.Z proj

/-- **Headline Theorem 1B (Universal Noisy Fractional-Chromatic Echo-Sharing Law):**
    For ANY fractional coloring `(ℐ, w)` of `conflictGraph G` (a weighted collection of
    `conflictGraph G`-independent sets covering every vertex with total weight `≥ 1`),
    `∑ i : V, I(X_i ; Z_i | X_{-i}) ≤ (∑ S ∈ ℐ, w S) * I(X ; Z)`. -/
theorem noisy_fractional_chromatic_echo_bound (N : NoisyTwoStepNet G)
    (ℐ : Finset (Finset V)) (w : Finset V → ℝ)
    (hind : ∀ S ∈ ℐ, ∀ i ∈ S, ∀ j ∈ S, ¬ (conflictGraph G).Adj i j)
    (hw : ∀ S ∈ ℐ, 0 ≤ w S)
    (hcov : ∀ v : V, (1 : ℝ) ≤ ∑ S ∈ ℐ, if v ∈ S then w S else 0) :
    ∑ i : V, N.localEcho i ≤ (∑ S ∈ ℐ, w S) * N.globalMI := by
  have hech_nonneg : ∀ i : V, 0 ≤ N.localEcho i := fun i => N.dist.CMI_nonneg _ _ _
  calc
    ∑ i : V, N.localEcho i
        ≤ ∑ i : V, (∑ S ∈ ℐ, if i ∈ S then w S else 0) * N.localEcho i :=
          Finset.sum_le_sum fun i _ => le_mul_of_one_le_left (hech_nonneg i) (hcov i)
    _ = ∑ S ∈ ℐ, w S * (∑ i ∈ S, N.localEcho i) := by
          simp_rw [Finset.sum_mul, ite_mul, zero_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun i _ => rfl
          ext i; simp
    _ ≤ ∑ S ∈ ℐ, w S * N.globalMI :=
          Finset.sum_le_sum fun S hS =>
            mul_le_mul_of_nonneg_left (N.noisy_indep_echo_le_global_mi S (hind S hS)) (hw S hS)
    _ = (∑ S ∈ ℐ, w S) * N.globalMI := by rw [← Finset.sum_mul]

/-- **Corollary 1C (Coloring Bound):**
    If `conflictGraph G` is `c`-colorable, then `∑ i : V, localEcho i ≤ c * globalMI`. -/
theorem noisy_coloring_echo_bound (N : NoisyTwoStepNet G) {c : ℕ}
    (hc : (conflictGraph G).Colorable c) :
    ∑ i : V, N.localEcho i ≤ (c : ℝ) * N.globalMI := by
  obtain ⟨col⟩ := hc
  have hcls : ∀ a : Fin c,
      ∑ i ∈ Finset.univ.filter (fun v => col v = a), N.localEcho i ≤ N.globalMI := by
    intro a
    apply N.noisy_indep_echo_le_global_mi
    intro i hi j hj hadj
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := (Finset.mem_filter.mp hj).2
    exact col.valid hadj (h1.trans h2.symm)
  calc
    ∑ i : V, N.localEcho i
        = ∑ a : Fin c, ∑ i ∈ Finset.univ.filter (fun v => col v = a), N.localEcho i := by
          rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    _ ≤ ∑ _a : Fin c, N.globalMI := Finset.sum_le_sum fun a _ => hcls a
    _ = (c : ℝ) * N.globalMI := by simp

/-- **Corollary 1D (Universal Max-Degree Bound):**
    For any simple graph `G` with max degree `≤ k`, `conflictGraph G` has max degree `≤ k(k-1)`,
    so `∑ i : V, I(X_i ; Z_i | X_{-i}) ≤ (1 + k * (k - 1)) * I(X ; Z)`. -/
lemma conflictGraph_degree_le (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ k) (v : V) :
    (conflictGraph G).degree v ≤ k * (k - 1) := by
  have hsub : (conflictGraph G).neighborFinset v ⊆
      (G.neighborFinset v).biUnion (fun w => (G.neighborFinset w).erase v) := by
    intro u hu
    rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hu with ⟨hne, w, hvw, huw⟩
    exact Finset.mem_biUnion.mpr ⟨w, (G.mem_neighborFinset v w).mpr hvw,
      Finset.mem_erase.mpr ⟨hne.symm, (G.mem_neighborFinset w u).mpr huw.symm⟩⟩
  calc
    (conflictGraph G).degree v
        = ((conflictGraph G).neighborFinset v).card := rfl
    _ ≤ ((G.neighborFinset v).biUnion (fun w => (G.neighborFinset w).erase v)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ w ∈ G.neighborFinset v, ((G.neighborFinset w).erase v).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ G.neighborFinset v, (k - 1) := by
        refine Finset.sum_le_sum fun w hw => ?_
        have hvw : v ∈ G.neighborFinset w :=
          (G.mem_neighborFinset w v).mpr ((G.mem_neighborFinset v w).mp hw).symm
        rw [Finset.card_erase_of_mem hvw]
        exact Nat.sub_le_sub_right (hdeg w) 1
    _ = (G.neighborFinset v).card * (k - 1) := by simp
    _ ≤ k * (k - 1) := Nat.mul_le_mul_right (k - 1) (hdeg v)

end NoisyTwoStepNet

/-! ## Section 3: Brooks' Theorem, Spectral Obstruction, and Noise-Proof Projective Plane Rigidity -/

section BrooksTheorem

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Induced connectivity of a finite simple graph `H` on a subset `A : Finset W`. -/
def SubConnected (H : SimpleGraph W) (A : Finset W) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, ∃ p : H.Walk u v, ∀ w ∈ p.support, w ∈ A

/-- Induced `d`-colorability of `H` on `A : Finset W`. -/
def SubColorable (H : SimpleGraph W) (A : Finset W) (d : ℕ) : Prop :=
  ∃ c : W → Fin d, ∀ u ∈ A, ∀ v ∈ A, H.Adj u v → c u ≠ c v

/-- `B` is a union of connected components of `H[K \ {c}]` properly separating `K \ {c}`. -/
def IsCutComp (H : SimpleGraph W) (K : Finset W) (c : W) (B : Finset W) : Prop :=
  c ∈ K ∧ B ⊆ K.erase c ∧ B.Nonempty ∧ (K.erase c \ B).Nonempty ∧
    ∀ b ∈ B, ∀ w ∈ K.erase c \ B, ¬ H.Adj b w

omit [Fintype W] in
private lemma walk_stay_in_closed {H : SimpleGraph W} {A B : Finset W}
    (hclosed : ∀ b ∈ B, ∀ w ∈ A \ B, ¬ H.Adj b w)
    {u v : W} (p : H.Walk u v) (hp : ∀ w ∈ p.support, w ∈ A) (hu : u ∈ B) :
    v ∈ B := by
  induction p with
  | nil => exact hu
  | cons hadj p' ih =>
    rename_i x y z
    have hyA : y ∈ A := hp y (by simp)
    have hyB : y ∈ B := by
      by_contra hyB
      exact hclosed x hu y (Finset.mem_sdiff.mpr ⟨hyA, hyB⟩) hadj
    exact ih (fun w hw => hp w (by simp [hw])) hyB

omit [Fintype W] in
private lemma not_subConnected_iff (H : SimpleGraph W) [DecidableRel H.Adj]
    {A : Finset W} (_hA : A.Nonempty) :
    ¬ SubConnected H A ↔
      ∃ B : Finset W, B ⊆ A ∧ B.Nonempty ∧ (A \ B).Nonempty ∧
        ∀ b ∈ B, ∀ w ∈ A \ B, ¬ H.Adj b w := by
  classical
  constructor
  · intro hnc
    unfold SubConnected at hnc
    push Not at hnc
    obtain ⟨u, huA, v, hvA, hno⟩ := hnc
    let B : Finset W := A.filter (fun w => ∃ p : H.Walk u w, ∀ x ∈ p.support, x ∈ A)
    refine ⟨B, Finset.filter_subset _ _, ?_, ?_, ?_⟩
    · exact ⟨u, Finset.mem_filter.mpr ⟨huA, SimpleGraph.Walk.nil, fun x hx => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        exact hx ▸ huA⟩⟩
    · refine ⟨v, Finset.mem_sdiff.mpr ⟨hvA, ?_⟩⟩
      intro hvB
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hvB).2
      obtain ⟨w, hw1, hw2⟩ := hno p
      exact hw2 (hp w hw1)
    · intro b hb w hw hadj
      obtain ⟨hbA, p, hp⟩ := Finset.mem_filter.mp hb
      obtain ⟨hwA, hwB⟩ := Finset.mem_sdiff.mp hw
      apply hwB
      refine Finset.mem_filter.mpr ⟨hwA, p.concat hadj, fun x hx => ?_⟩
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hp x hx
      · exact hwA
  · rintro ⟨B, hBA, ⟨u, huB⟩, ⟨v, hv⟩, hno⟩ hconn
    obtain ⟨hvA, hvB⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨p, hp⟩ := hconn u (hBA huB) v hvA
    exact hvB (walk_stay_in_closed hno p hp huB)

omit [Fintype W] in
private lemma walk_exit_cutComp {H : SimpleGraph W} {K B : Finset W} {c : W}
    (hcut : IsCutComp H K c B) {x v : W}
    (p : H.Walk x v) (hp : ∀ w ∈ p.support, w ∈ K) (hx : x ∈ B) (hv : v ∈ K \ B) :
    ∃ q : H.Walk c v, q.length < p.length ∧ ∀ w ∈ q.support, w ∈ K := by
  induction p with
  | nil => exact absurd hx (Finset.mem_sdiff.mp hv).2
  | cons hadj p' ih =>
    rename_i u y z
    have hyK : y ∈ K := hp y (by simp)
    by_cases hyB : y ∈ B
    · obtain ⟨q, hqlen, hqK⟩ := ih (fun w hw => hp w (by simp [hw])) hyB hv
      exact ⟨q, Nat.lt_succ_of_lt hqlen, hqK⟩
    · have hyc : y = c := by
        by_contra hne
        exact hcut.2.2.2.2 u hx y
          (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, hyK⟩, hyB⟩) hadj
      subst hyc
      exact ⟨p', Nat.lt_succ_self _, fun w hw => hp w (by simp [hw])⟩

omit [Fintype W] in
private lemma walk_avoid_cutComp {H : SimpleGraph W} {K B : Finset W} {c : W}
    (hconn : SubConnected H K) (hcut : IsCutComp H K c B) :
    SubConnected H (K \ B) := by
  have haux : ∀ n : ℕ, ∀ {u v : W} (p : H.Walk u v), p.length ≤ n →
      (∀ w ∈ p.support, w ∈ K) → u ∈ K \ B → v ∈ K \ B →
      ∃ q : H.Walk u v, ∀ w ∈ q.support, w ∈ K \ B := by
    intro n
    induction n with
    | zero =>
      intro u v p hlen _ hu _
      cases p with
      | nil =>
        exact ⟨SimpleGraph.Walk.nil, fun w hw => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
          exact hw ▸ hu⟩
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro u v p hlen hp hu hv
      cases p with
      | nil =>
        exact ⟨SimpleGraph.Walk.nil, fun w hw => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
          exact hw ▸ hu⟩
      | cons hadj p' =>
        rename_i x
        have hxK : x ∈ K := hp x (by simp)
        have hp'K : ∀ w ∈ p'.support, w ∈ K := fun w hw => hp w (by simp [hw])
        have hp'len : p'.length ≤ n := Nat.le_of_succ_le_succ hlen
        by_cases hxB : x ∈ B
        · have huc : u = c := by
            by_contra hne
            exact hcut.2.2.2.2 x hxB u
              (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp hu).1⟩,
                (Finset.mem_sdiff.mp hu).2⟩) hadj.symm
          obtain ⟨q, hqlen, hqK⟩ := walk_exit_cutComp hcut p' hp'K hxB hv
          have hqlen' : q.length ≤ n := Nat.le_of_lt (lt_of_lt_of_le hqlen hp'len)
          subst huc
          exact ih q hqlen' hqK hu hv
        · obtain ⟨q', hq'⟩ := ih p' hp'len hp'K (Finset.mem_sdiff.mpr ⟨hxK, hxB⟩) hv
          exact ⟨SimpleGraph.Walk.cons hadj q', fun w hw => by
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact hu
            · exact hq' w hw⟩
  intro u hu v hv
  obtain ⟨p, hp⟩ := hconn u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1
  exact haux p.length p le_rfl hp hu hv

omit [Fintype W] in
private lemma walk_in_cutComp_to_cut {H : SimpleGraph W} {K B : Finset W} {c y : W}
    (hcut : IsCutComp H K c B) {u : W}
    (p : H.Walk u c) (hp : ∀ w ∈ p.support, w ∈ K.erase y) (hu : u ∈ B.erase y) :
    ∃ q : H.Walk u c, ∀ w ∈ q.support, w ∈ insert c (B.erase y) := by
  have haux : ∀ {u v : W} (q : H.Walk u v), v = c →
      (∀ w ∈ q.support, w ∈ K.erase y) → u ∈ B.erase y →
      ∃ r : H.Walk u c, ∀ w ∈ r.support, w ∈ insert c (B.erase y) := by
    intro u v q
    induction q with
    | nil =>
      intro hvc _ huB
      exact absurd hvc (Finset.mem_erase.mp (hcut.2.1 (Finset.mem_erase.mp huB).2)).1
    | cons hadj q' ih =>
      rename_i a x b
      intro hbc hq haB
      have hxKy : x ∈ K.erase y := hq x (by simp)
      have hxK : x ∈ K := (Finset.mem_erase.mp hxKy).2
      have hxy : x ≠ y := (Finset.mem_erase.mp hxKy).1
      by_cases hxB : x ∈ B
      · obtain ⟨r', hr'⟩ := ih hbc (fun w hw => hq w (by simp [hw])) (Finset.mem_erase.mpr ⟨hxy, hxB⟩)
        exact ⟨SimpleGraph.Walk.cons hadj r', fun w hw => by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact Finset.mem_insert_of_mem haB
          · exact hr' w hw⟩
      · have hxc : x = c := by
          by_contra hne
          exact hcut.2.2.2.2 a (Finset.mem_erase.mp haB).2 x
            (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, hxK⟩, hxB⟩) hadj
        subst hxc
        exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, fun w hw => by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_insert_of_mem haB
          · exact Finset.mem_insert_self _ _⟩
  exact haux p rfl hp hu

/-- Greedy `d`-coloring along a decreasing-distance ordering toward root `r`, initialized with
    color `0` on an independent set `S₀ ⊆ A` (used for both low-degree and cherry steps). -/
private lemma greedy_color_from_indep (H : SimpleGraph W) [DecidableRel H.Adj]
    {A S₀ : Finset W} {r : W} {d : ℕ} (hd : 0 < d)
    (hS₀A : S₀ ⊆ A) (hS₀ind : ∀ u ∈ S₀, ∀ v ∈ S₀, ¬ H.Adj u v)
    (hr : r ∈ A \ S₀) (hconn : SubConnected H (A \ S₀))
    (hdeg : ∀ v ∈ A \ S₀, (H.neighborFinset v ∩ A).card ≤ d)
    (hroot : (H.neighborFinset r ∩ A).card < d ∨ 2 ≤ (H.neighborFinset r ∩ S₀).card) :
    SubColorable H A d := by
  classical
  have hdist_ex : ∀ u ∈ A \ S₀, ∃ n : ℕ, ∃ p : H.Walk u r,
      p.length = n ∧ ∀ w ∈ p.support, w ∈ A \ S₀ := fun u hu => by
    obtain ⟨p, hp⟩ := hconn u hu r hr
    exact ⟨p.length, p, rfl, hp⟩
  let dist : W → ℕ := fun u =>
    if hu : u ∈ A \ S₀ then Nat.find (hdist_ex u hu) else 0
  have hdist_r : dist r = 0 := by
    simp only [dist, hr, ↓reduceDIte]
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (hdist_ex r hr)
      ⟨SimpleGraph.Walk.nil, rfl, fun w hw => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
        exact hw ▸ hr⟩)
  have hdist_step : ∀ u ∈ (A \ S₀).erase r, ∃ w ∈ A \ S₀, H.Adj u w ∧ dist w < dist u := by
    intro u hu
    have hune : u ≠ r := (Finset.mem_erase.mp hu).1
    have huAS : u ∈ A \ S₀ := (Finset.mem_erase.mp hu).2
    have hspec := Nat.find_spec (hdist_ex u huAS)
    obtain ⟨p, hplen, hp⟩ := hspec
    cases p with
    | nil => exact absurd rfl hune
    | cons hadj p' =>
      rename_i w
      have hwAS : w ∈ A \ S₀ := hp w (by simp)
      refine ⟨w, hwAS, hadj, ?_⟩
      simp only [dist, hwAS, huAS, ↓reduceDIte]
      have hle : Nat.find (hdist_ex w hwAS) ≤ p'.length :=
        Nat.find_min' (hdist_ex w hwAS) ⟨p', rfl, fun z hz => hp z (by simp [hz])⟩
      rw [← hplen]
      exact Nat.lt_succ_of_le hle
  -- Extend partial valid coloring greedily from `S₀` through `(A \ S₀).erase r` in decreasing `dist`.
  have hstep : ∀ k ≤ ((A \ S₀).erase r).card,
      ∃ (T : Finset W) (col : W → Fin d),
        S₀ ⊆ T ∧ T ⊆ A.erase r ∧ (T \ S₀).card = k ∧
        (∀ w ∈ S₀, col w = ⟨0, hd⟩) ∧
        (∀ u ∈ T, ∀ v ∈ T, H.Adj u v → col u ≠ col v) ∧
        (∀ u ∈ T \ S₀, ∀ v ∈ A \ T, dist v ≤ dist u) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨S₀, fun _ => ⟨0, hd⟩, subset_rfl, ?_, by simp, fun _ _ => rfl, ?_, by simp⟩
      · intro w hw
        exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hr).2 (h ▸ hw), hS₀A hw⟩
      · intro u hu v hv hadj
        exact absurd hadj (hS₀ind u hu v hv)
    | succ k ih =>
      intro hk
      obtain ⟨T, col, hS₀T, hTA, hcard, hcolS₀, hvalid, hmono⟩ := ih (Nat.le_of_succ_le hk)
      have hrem_nonempty : ((A.erase r) \ T).Nonempty := by
        have hsub : T \ S₀ ⊆ (A \ S₀).erase r := by
          intro x hx
          exact Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp (hTA (Finset.mem_sdiff.mp hx).1)).1,
              Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp (hTA (Finset.mem_sdiff.mp hx).1)).2,
                (Finset.mem_sdiff.mp hx).2⟩⟩
        have hlt : (T \ S₀).card < ((A \ S₀).erase r).card := by omega
        obtain ⟨u, hu1, hu2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hu1).1, (Finset.mem_sdiff.mp (Finset.mem_erase.mp hu1).2).1⟩, ?_⟩⟩
        intro huT
        exact hu2 (Finset.mem_sdiff.mpr ⟨huT, (Finset.mem_sdiff.mp (Finset.mem_erase.mp hu1).2).2⟩)
      obtain ⟨u, huRem, humax⟩ := Finset.exists_max_image ((A.erase r) \ T) dist hrem_nonempty
      have huAr : u ∈ A.erase r := (Finset.mem_sdiff.mp huRem).1
      have huT : u ∉ T := (Finset.mem_sdiff.mp huRem).2
      have hune : u ≠ r := (Finset.mem_erase.mp huAr).1
      have huA : u ∈ A := (Finset.mem_erase.mp huAr).2
      have huS₀ : u ∉ S₀ := fun h => huT (hS₀T h)
      have huAS : u ∈ A \ S₀ := Finset.mem_sdiff.mpr ⟨huA, huS₀⟩
      obtain ⟨w, hwAS, huw, hwlt⟩ := hdist_step u (Finset.mem_erase.mpr ⟨hune, huAS⟩)
      have hwT : w ∉ T := by
        intro hwT
        have hwS₀ : w ∉ S₀ := (Finset.mem_sdiff.mp hwAS).2
        have hle := hmono w (Finset.mem_sdiff.mpr ⟨hwT, hwS₀⟩) u
          (Finset.mem_sdiff.mpr ⟨huA, huT⟩)
        omega
      have hused_lt : ((H.neighborFinset u ∩ T).image col).card < d := by
        have hsub : H.neighborFinset u ∩ T ⊆ (H.neighborFinset u ∩ A).erase w := by
          intro x hx
          have hxT := (Finset.mem_inter.mp hx).2
          exact Finset.mem_erase.mpr ⟨fun h => hwT (h ▸ hxT),
            Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, (Finset.mem_erase.mp (hTA hxT)).2⟩⟩
        have hwmem : w ∈ H.neighborFinset u ∩ A :=
          Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u w).mpr huw, (Finset.mem_sdiff.mp hwAS).1⟩
        calc
          ((H.neighborFinset u ∩ T).image col).card
              ≤ (H.neighborFinset u ∩ T).card := Finset.card_image_le
          _ ≤ ((H.neighborFinset u ∩ A).erase w).card := Finset.card_le_card hsub
          _ = (H.neighborFinset u ∩ A).card - 1 := Finset.card_erase_of_mem hwmem
          _ < d := by have := hdeg u huAS; omega
      have hfree : ∃ c : Fin d, c ∉ (H.neighborFinset u ∩ T).image col := by
        have hlt : ((H.neighborFinset u ∩ T).image col).card < (Finset.univ : Finset (Fin d)).card := by
          simpa using hused_lt
        obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨c, hc⟩
      obtain ⟨cu, hcu⟩ := hfree
      let col' : W → Fin d := fun x => if x = u then cu else col x
      refine ⟨insert u T, col', hS₀T.trans (Finset.subset_insert u T),
        Finset.insert_subset huAr hTA, ?_, ?_, ?_, ?_⟩
      · have : (insert u T) \ S₀ = insert u (T \ S₀) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hT, hS⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hT, hS⟩
          · rintro (rfl | ⟨hT, hS⟩)
            · exact ⟨Or.inl rfl, huS₀⟩
            · exact ⟨Or.inr hT, hS⟩
        rw [this, Finset.card_insert_of_notMem (fun h => huT (Finset.mem_sdiff.mp h).1), hcard]
      · intro x hx
        have hxu : x ≠ u := fun h => huS₀ (h ▸ hx)
        simp [col', hxu, hcolS₀ x hx]
      · intro a ha b hb hadj
        rcases Finset.mem_insert.mp ha with rfl | haT <;>
          rcases Finset.mem_insert.mp hb with rfl | hbT
        · exact absurd hadj (H.loopless.irrefl _)
        · have hba : b ≠ a := hadj.ne.symm
          simp only [col', ↓reduceIte, hba]
          intro heq
          exact hcu (Finset.mem_image.mpr ⟨b,
            Finset.mem_inter.mpr ⟨(H.mem_neighborFinset a b).mpr hadj, hbT⟩, heq.symm⟩)
        · have hab : a ≠ b := hadj.ne
          simp only [col', ↓reduceIte, hab]
          intro heq
          exact hcu (Finset.mem_image.mpr ⟨a,
            Finset.mem_inter.mpr ⟨(H.mem_neighborFinset b a).mpr hadj.symm, haT⟩, heq⟩)
        · have hau : a ≠ u := fun h => huT (h ▸ haT)
          have hbu : b ≠ u := fun h => huT (h ▸ hbT)
          simp only [col', hau, hbu, ↓reduceIte]
          exact hvalid a haT b hbT hadj
      · intro a ha v hv
        have hvA : v ∈ A := (Finset.mem_sdiff.mp hv).1
        have hvT' : v ∉ insert u T := (Finset.mem_sdiff.mp hv).2
        have hvT : v ∉ T := fun h => hvT' (Finset.mem_insert_of_mem h)
        have haS₀ : a ∉ S₀ := (Finset.mem_sdiff.mp ha).2
        rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp ha).1 with rfl | haT
        · by_cases hvr : v = r
          · rw [hvr, hdist_r]; exact Nat.zero_le _
          · exact humax v (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvr, hvA⟩, hvT⟩)
        · exact hmono a (Finset.mem_sdiff.mpr ⟨haT, haS₀⟩) v (Finset.mem_sdiff.mpr ⟨hvA, hvT⟩)
  -- At the final step `k = ((A \ S₀).erase r).card`, `T = A.erase r`.
  obtain ⟨T, col, hS₀T, hTA, hcard, hcolS₀, hvalid, _⟩ := hstep ((A \ S₀).erase r).card le_rfl
  have hTeq : T = A.erase r := by
    apply Finset.eq_of_subset_of_card_le hTA
    have hdisj : Disjoint S₀ (T \ S₀) := Finset.disjoint_sdiff
    have hTunion : T = S₀ ∪ (T \ S₀) := (Finset.union_sdiff_of_subset hS₀T).symm
    have hAunion : A.erase r = S₀ ∪ ((A \ S₀).erase r) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro ⟨hxr, hxA⟩
        by_cases hxS₀ : x ∈ S₀
        · exact Or.inl hxS₀
        · exact Or.inr ⟨hxr, hxA, hxS₀⟩
      · rintro (hxS₀ | ⟨hxr, hxA, _⟩)
        · exact ⟨fun h => (Finset.mem_sdiff.mp hr).2 (h ▸ hxS₀), hS₀A hxS₀⟩
        · exact ⟨hxr, hxA⟩
    have hdisj2 : Disjoint S₀ ((A \ S₀).erase r) :=
      Finset.disjoint_left.mpr fun x hx h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp h).2).2 hx
    rw [hAunion, hTunion, Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdisj2, hcard]
  have hrT : r ∉ T := by rw [hTeq]; exact Finset.notMem_erase r A
  have hused_r : ((H.neighborFinset r ∩ T).image col).card < d := by
    rcases hroot with hlt | htwo
    · calc
        ((H.neighborFinset r ∩ T).image col).card
            ≤ (H.neighborFinset r ∩ T).card := Finset.card_image_le
        _ ≤ (H.neighborFinset r ∩ A).card :=
            Finset.card_le_card (Finset.inter_subset_inter_left (hTA.trans (Finset.erase_subset _ _)))
        _ < d := hlt
    · obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two htwo)
      have hyN : y ∈ H.neighborFinset r := (Finset.mem_inter.mp hy).1
      have hyS₀ : y ∈ S₀ := (Finset.mem_inter.mp hy).2
      have hzN : z ∈ H.neighborFinset r := (Finset.mem_inter.mp hz).1
      have hzS₀ : z ∈ S₀ := (Finset.mem_inter.mp hz).2
      have himg : (H.neighborFinset r ∩ T).image col =
          ((H.neighborFinset r ∩ T).erase z).image col := by
        ext c
        simp only [Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨x, hx, rfl⟩
          by_cases hxz : x = z
          · exact ⟨y, ⟨hyz, Finset.mem_inter.mpr ⟨hyN, hS₀T hyS₀⟩⟩,
              by rw [hxz, hcolS₀ y hyS₀, hcolS₀ z hzS₀]⟩
          · exact ⟨x, ⟨hxz, hx⟩, rfl⟩
        · rintro ⟨x, ⟨_, hx⟩, rfl⟩
          exact ⟨x, hx, rfl⟩
      have hzmem : z ∈ H.neighborFinset r ∩ T := Finset.mem_inter.mpr ⟨hzN, hS₀T hzS₀⟩
      calc
        ((H.neighborFinset r ∩ T).image col).card
            = (((H.neighborFinset r ∩ T).erase z).image col).card := by rw [himg]
        _ ≤ ((H.neighborFinset r ∩ T).erase z).card := Finset.card_image_le
        _ = (H.neighborFinset r ∩ T).card - 1 := Finset.card_erase_of_mem hzmem
        _ ≤ (H.neighborFinset r ∩ A).card - 1 :=
            Nat.sub_le_sub_right (Finset.card_le_card
              (Finset.inter_subset_inter_left (hTA.trans (Finset.erase_subset _ _)))) 1
        _ < d := by have := hdeg r hr; have hpos : 0 < (H.neighborFinset r ∩ A).card :=
            Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hzN, hS₀A hzS₀⟩⟩; omega
  have hfree_r : ∃ c : Fin d, c ∉ (H.neighborFinset r ∩ T).image col := by
    have hlt : ((H.neighborFinset r ∩ T).image col).card < (Finset.univ : Finset (Fin d)).card := by
      simpa using hused_r
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨c, hc⟩
  obtain ⟨cr, hcr⟩ := hfree_r
  refine ⟨fun x => if x = r then cr else col x, fun a ha b hb hadj => ?_⟩
  have hAeq : A = insert r T := by
    rw [hTeq, Finset.insert_erase (Finset.mem_sdiff.mp hr).1]
  rw [hAeq] at ha hb
  rcases Finset.mem_insert.mp ha with rfl | haT <;>
    rcases Finset.mem_insert.mp hb with rfl | hbT
  · exact absurd hadj (H.loopless.irrefl _)
  · have hba : b ≠ a := hadj.ne.symm
    simp only [↓reduceIte, hba]
    intro heq
    exact hcr (Finset.mem_image.mpr ⟨b,
      Finset.mem_inter.mpr ⟨(H.mem_neighborFinset a b).mpr hadj, hbT⟩, heq.symm⟩)
  · have hab : a ≠ b := hadj.ne
    simp only [↓reduceIte, hab]
    intro heq
    exact hcr (Finset.mem_image.mpr ⟨a,
      Finset.mem_inter.mpr ⟨(H.mem_neighborFinset b a).mpr hadj.symm, haT⟩, heq⟩)
  · have har : a ≠ r := fun h => hrT (h ▸ haT)
    have hbr : b ≠ r := fun h => hrT (h ▸ hbT)
    simp only [har, hbr, ↓reduceIte]
    exact hvalid a haT b hbT hadj

/-- **Lovász's Cherry Lemma (1975):** Every 2-connected `d`-regular non-`K_{d+1}` induced subgraph
    (`d ≥ 3`) contains a cherry `(x, y, z)` (`x ~ y`, `x ~ z`, `y ≁ z`, `y ≠ z`) whose leaves
    `{y, z}` can be deleted without disconnecting the remaining graph. -/
private lemma exists_good_cherry (H : SimpleGraph W) [DecidableRel H.Adj]
    {A : Finset W} {d : ℕ} (hd : 3 ≤ d)
    (hA : A.Nonempty) (hconn : SubConnected H A)
    (h2conn : ∀ v ∈ A, SubConnected H (A.erase v))
    (hreg : ∀ v ∈ A, (H.neighborFinset v ∩ A).card = d)
    (hnoK : ¬ ∃ S : Finset W, S ⊆ A ∧ S.card = d + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → H.Adj u v) :
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A,
      y ≠ z ∧ H.Adj x y ∧ H.Adj x z ∧ ¬ H.Adj y z ∧ SubConnected H (A \ {y, z}) := by
  classical
  have hcardA : d + 2 ≤ A.card := by
    obtain ⟨v₀, hv₀⟩ := hA
    have hsub : insert v₀ (H.neighborFinset v₀ ∩ A) ⊆ A :=
      Finset.insert_subset hv₀ Finset.inter_subset_right
    have hv₀not : v₀ ∉ H.neighborFinset v₀ ∩ A := fun h =>
      H.loopless.irrefl v₀ ((H.mem_neighborFinset v₀ v₀).mp (Finset.mem_inter.mp h).1)
    have hge : d + 1 ≤ A.card := by
      calc d + 1 = (H.neighborFinset v₀ ∩ A).card + 1 := by rw [hreg v₀ hv₀]
        _ = (insert v₀ (H.neighborFinset v₀ ∩ A)).card :=
            (Finset.card_insert_of_notMem hv₀not).symm
        _ ≤ A.card := Finset.card_le_card hsub
    by_contra hlt
    have hcard_eq : A.card = d + 1 := by omega
    apply hnoK
    refine ⟨A, subset_rfl, hcard_eq, fun u hu v hv huv => ?_⟩
    have hsubu : H.neighborFinset u ∩ A ⊆ A.erase u := fun w hw =>
      Finset.mem_erase.mpr ⟨((H.mem_neighborFinset u w).mp (Finset.mem_inter.mp hw).1).ne.symm,
        (Finset.mem_inter.mp hw).2⟩
    have hequ : H.neighborFinset u ∩ A = A.erase u :=
      Finset.eq_of_subset_of_card_le hsubu (by
        rw [Finset.card_erase_of_mem hu, hcard_eq, hreg u hu]; omega)
    have hvmem : v ∈ H.neighborFinset u ∩ A := by
      rw [hequ]; exact Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    exact (H.mem_neighborFinset u v).mp (Finset.mem_inter.mp hvmem).1
  -- Case A: some `y ∈ A` has `H[A \ {y}]` 2-connected.
  by_cases h2 : ∃ y ∈ A, ∀ z ∈ A.erase y, SubConnected H ((A.erase y).erase z)
  · obtain ⟨y, hyA, hy2⟩ := h2
    let Ny := insert y (H.neighborFinset y ∩ A)
    have hNy_sub : Ny ⊆ A := Finset.insert_subset hyA Finset.inter_subset_right
    have hyNot : y ∉ H.neighborFinset y ∩ A := fun h =>
      H.loopless.irrefl y ((H.mem_neighborFinset y y).mp (Finset.mem_inter.mp h).1)
    have hNy_card : Ny.card = d + 1 := by
      rw [Finset.card_insert_of_notMem hyNot, hreg y hyA]
    have hrem : (A \ Ny).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : A ⊆ Ny := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      omega
    have hcross : ∃ x ∈ Ny, ∃ z ∈ A \ Ny, H.Adj x z := by
      by_contra hno
      push Not at hno
      have hnc := (not_subConnected_iff H hA).mpr ⟨Ny, hNy_sub, ⟨y, Finset.mem_insert_self _ _⟩,
        hrem, hno⟩
      exact hnc hconn
    obtain ⟨x, hxNy, z, hzRem, hxz⟩ := hcross
    have hzA : z ∈ A := (Finset.mem_sdiff.mp hzRem).1
    have hzNy : z ∉ Ny := (Finset.mem_sdiff.mp hzRem).2
    have hzy : z ≠ y := fun h => hzNy (h ▸ Finset.mem_insert_self _ _)
    have hnyz : ¬ H.Adj y z := fun hadj =>
      hzNy (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(H.mem_neighborFinset y z).mpr hadj, hzA⟩))
    have hxy_ne : x ≠ y := fun h => hnyz (h ▸ hxz)
    have hxN : x ∈ H.neighborFinset y ∩ A := (Finset.mem_insert.mp hxNy).resolve_left hxy_ne
    have hxy : H.Adj x y := ((H.mem_neighborFinset y x).mp (Finset.mem_inter.mp hxN).1).symm
    have hseteq : A \ {y, z} = (A.erase y).erase z := by
      ext w; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
      tauto
    exact ⟨x, (Finset.mem_inter.mp hxN).2, y, hyA, z, hzA, hzy.symm, hxy, hxz, hnyz,
      hseteq.symm ▸ hy2 z (Finset.mem_erase.mpr ⟨hzy, hzA⟩)⟩
  -- Case B: for EVERY `u ∈ A`, `H[A \ {u}]` has a cut-vertex.
  · push Not at h2
    obtain ⟨x, hxA⟩ := hA
    let K : Finset W := A.erase x
    have hKconn : SubConnected H K := h2conn x hxA
    obtain ⟨c₀, hc₀K, hc₀nc⟩ := h2 x hxA
    have hKerase_ne : (K.erase c₀).Nonempty := by
      have hKcard : K.card = A.card - 1 := Finset.card_erase_of_mem hxA
      have hKecard : (K.erase c₀).card = K.card - 1 := Finset.card_erase_of_mem hc₀K
      exact Finset.card_pos.mp (by omega)
    obtain ⟨B₀, hB₀sub, hB₀ne, hB₀rem, hB₀no⟩ := (not_subConnected_iff H hKerase_ne).mp hc₀nc
    -- All valid cut-component pairs `(c, B)` of `K`.
    let ℱ : Finset (W × Finset W) :=
      (K ×ˢ K.powerset).filter (fun p => IsCutComp H K p.1 p.2)
    have hℱne : ℱ.Nonempty := ⟨(c₀, B₀), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hc₀K, Finset.mem_powerset.mpr (hB₀sub.trans (Finset.erase_subset _ _))⟩,
        ⟨hc₀K, hB₀sub, hB₀ne, hB₀rem, hB₀no⟩⟩⟩
    obtain ⟨⟨c₁, B₁⟩, h1mem, h1min⟩ := Finset.exists_min_image ℱ (fun p => p.2.card) hℱne
    have hcut1 : IsCutComp H K c₁ B₁ := (Finset.mem_filter.mp h1mem).2
    -- Minimal cut-component `(c₂, B₂)` contained in `K.erase c₁ \ B₁`.
    let ℱ₂ : Finset (W × Finset W) :=
      ℱ.filter (fun p => p.2 ⊆ K.erase c₁ \ B₁)
    have hℱ₂ne : ℱ₂.Nonempty := by
      refine ⟨(c₁, K.erase c₁ \ B₁), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hcut1.1, Finset.mem_powerset.mpr
          (Finset.sdiff_subset.trans (Finset.erase_subset _ _))⟩, ?_⟩, subset_rfl⟩⟩
      refine ⟨hcut1.1, Finset.sdiff_subset, hcut1.2.2.2.1, ?_, ?_⟩
      · have hss : K.erase c₁ \ (K.erase c₁ \ B₁) = B₁ := Finset.sdiff_sdiff_eq_self hcut1.2.1
        rw [hss]; exact hcut1.2.2.1
      · intro b hb w hw hadj
        have hwB₁ : w ∈ B₁ := by
          have hss : K.erase c₁ \ (K.erase c₁ \ B₁) = B₁ := Finset.sdiff_sdiff_eq_self hcut1.2.1
          rwa [hss] at hw
        exact hcut1.2.2.2.2 w hwB₁ b hb hadj.symm
    obtain ⟨⟨c₂, B₂⟩, h2mem, h2min⟩ := Finset.exists_min_image ℱ₂ (fun p => p.2.card) hℱ₂ne
    have hcut2 : IsCutComp H K c₂ B₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2mem).1).2
    have hB₂sub : B₂ ⊆ K.erase c₁ \ B₁ := (Finset.mem_filter.mp h2mem).2
    have hc₂notB₁ : c₂ ∉ B₁ := by
      intro hc₂B₁
      -- Then `B₂` has no edges to `K \ B₂`, contradicting `hKconn`.
      have hno : ∀ b ∈ B₂, ∀ w ∈ K \ B₂, ¬ H.Adj b w := by
        intro b hb w hw hadj
        have hwK : w ∈ K := (Finset.mem_sdiff.mp hw).1
        have hwB₂ : w ∉ B₂ := (Finset.mem_sdiff.mp hw).2
        by_cases hwc₂ : w = c₂
        · exact hcut1.2.2.2.2 c₂ hc₂B₁ b (hB₂sub hb) (hwc₂ ▸ hadj.symm)
        · exact hcut2.2.2.2.2 b hb w
            (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwc₂, hwK⟩, hwB₂⟩) hadj
      have hKrem : (K \ B₂).Nonempty := ⟨c₂, Finset.mem_sdiff.mpr
        ⟨hcut2.1, fun h => (Finset.mem_erase.mp (hcut2.2.1 h)).1 rfl⟩⟩
      exact (not_subConnected_iff H ⟨c₁, hcut1.1⟩).mpr
        ⟨B₂, hcut2.2.1.trans (Finset.erase_subset _ _), hcut2.2.2.1, hKrem, hno⟩ hKconn
    -- Neither any vertex of `B₁` nor any vertex of `B₂` is a cut-vertex of `K`.
    have hnoCut1 : ∀ y ∈ B₁, SubConnected H (K.erase y) := by
      intro y hyB₁
      by_contra hnc
      have hyK : y ∈ K := (Finset.mem_erase.mp (hcut1.2.1 hyB₁)).2
      have hKye_ne : (K.erase y).Nonempty := ⟨c₁, Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp (hcut1.2.1 hyB₁)).1 h.symm, hcut1.1⟩⟩
      obtain ⟨C, hCsub, hCne, hCrem, hCno⟩ := (not_subConnected_iff H hKye_ne).mp hnc
      have hKB₁_conn : SubConnected H (K \ B₁) := walk_avoid_cutComp hKconn hcut1
      have hKB₁_sub : K \ B₁ ⊆ K.erase y := fun w hw =>
        Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hyB₁),
          (Finset.mem_sdiff.mp hw).1⟩
      have hc₁KB₁ : c₁ ∈ K \ B₁ := Finset.mem_sdiff.mpr
        ⟨hcut1.1, fun h => (Finset.mem_erase.mp (hcut1.2.1 h)).1 rfl⟩
      by_cases hc₁C : c₁ ∈ C
      · have hKB₁_in_C : K \ B₁ ⊆ C := fun w hw => by
          obtain ⟨p, hp⟩ := hKB₁_conn c₁ hc₁KB₁ w hw
          exact walk_stay_in_closed hCno p (fun z hz => hKB₁_sub (hp z hz)) hc₁C
        let D := K.erase y \ C
        have hD_in_ℱ : (y, D) ∈ ℱ := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hyK, Finset.mem_powerset.mpr
            (Finset.sdiff_subset.trans (Finset.erase_subset _ _))⟩,
            ⟨hyK, Finset.sdiff_subset, hCrem, by
              rw [Finset.sdiff_sdiff_eq_self hCsub]; exact hCne,
              fun b hb w hw hadj => by
                rw [Finset.sdiff_sdiff_eq_self hCsub] at hw
                exact hCno w hw b hb hadj.symm⟩⟩
        have hDsub : D ⊆ B₁.erase y := fun w hw => by
          have hwKy := (Finset.mem_sdiff.mp hw).1
          have hwC := (Finset.mem_sdiff.mp hw).2
          have hwB₁ : w ∈ B₁ := by
            by_contra hnot
            exact hwC (hKB₁_in_C (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hwKy).2, hnot⟩))
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwKy).1, hwB₁⟩
        have hlt : D.card < B₁.card :=
          lt_of_le_of_lt (Finset.card_le_card hDsub) (Finset.card_erase_lt_of_mem hyB₁)
        have hge : B₁.card ≤ D.card := h1min (y, D) hD_in_ℱ
        omega
      · have hKB₁_in_D : K \ B₁ ⊆ K.erase y \ C := fun w hw => by
          obtain ⟨p, hp⟩ := hKB₁_conn c₁ hc₁KB₁ w hw
          have hno' : ∀ b ∈ K.erase y \ C, ∀ u ∈ K.erase y \ (K.erase y \ C), ¬ H.Adj b u :=
            fun b hb u hu hadj => by
              rw [Finset.sdiff_sdiff_eq_self hCsub] at hu
              exact hCno u hu b hb hadj.symm
          exact walk_stay_in_closed hno' p (fun z hz => hKB₁_sub (hp z hz))
            (Finset.mem_sdiff.mpr ⟨hKB₁_sub hc₁KB₁, hc₁C⟩)
        have hC_in_ℱ : (y, C) ∈ ℱ := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hyK, Finset.mem_powerset.mpr
            (hCsub.trans (Finset.erase_subset _ _))⟩,
            ⟨hyK, hCsub, hCne, hCrem, hCno⟩⟩
        have hCsub' : C ⊆ B₁.erase y := fun w hw => by
          have hwKy := hCsub hw
          have hwB₁ : w ∈ B₁ := by
            by_contra hnot
            exact (Finset.mem_sdiff.mp (hKB₁_in_D
              (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hwKy).2, hnot⟩))).2 hw
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwKy).1, hwB₁⟩
        have hlt : C.card < B₁.card :=
          lt_of_le_of_lt (Finset.card_le_card hCsub') (Finset.card_erase_lt_of_mem hyB₁)
        have hge : B₁.card ≤ C.card := h1min (y, C) hC_in_ℱ
        omega
    have hnoCut2 : ∀ z ∈ B₂, SubConnected H (K.erase z) := by
      intro z hzB₂
      by_contra hnc
      have hzK : z ∈ K := (Finset.mem_erase.mp (hcut2.2.1 hzB₂)).2
      have hKze_ne : (K.erase z).Nonempty := ⟨c₂, Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp (hcut2.2.1 hzB₂)).1 h.symm, hcut2.1⟩⟩
      obtain ⟨C, hCsub, hCne, hCrem, hCno⟩ := (not_subConnected_iff H hKze_ne).mp hnc
      have hKB₂_conn : SubConnected H (K \ B₂) := walk_avoid_cutComp hKconn hcut2
      have hKB₂_sub : K \ B₂ ⊆ K.erase z := fun w hw =>
        Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hzB₂),
          (Finset.mem_sdiff.mp hw).1⟩
      have hc₂KB₂ : c₂ ∈ K \ B₂ := Finset.mem_sdiff.mpr
        ⟨hcut2.1, fun h => (Finset.mem_erase.mp (hcut2.2.1 h)).1 rfl⟩
      by_cases hc₂C : c₂ ∈ C
      · have hKB₂_in_C : K \ B₂ ⊆ C := fun w hw => by
          obtain ⟨p, hp⟩ := hKB₂_conn c₂ hc₂KB₂ w hw
          exact walk_stay_in_closed hCno p (fun u hu => hKB₂_sub (hp u hu)) hc₂C
        let D := K.erase z \ C
        have hDsub : D ⊆ B₂.erase z := fun w hw => by
          have hwKz := (Finset.mem_sdiff.mp hw).1
          have hwC := (Finset.mem_sdiff.mp hw).2
          have hwB₂ : w ∈ B₂ := by
            by_contra hnot
            exact hwC (hKB₂_in_C (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hwKz).2, hnot⟩))
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwKz).1, hwB₂⟩
        have hD_in_ℱ₂ : (z, D) ∈ ℱ₂ := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hzK, Finset.mem_powerset.mpr
            (Finset.sdiff_subset.trans (Finset.erase_subset _ _))⟩,
            ⟨hzK, Finset.sdiff_subset, hCrem, by
              rw [Finset.sdiff_sdiff_eq_self hCsub]; exact hCne,
              fun b hb w hw hadj => by
                rw [Finset.sdiff_sdiff_eq_self hCsub] at hw
                exact hCno w hw b hb hadj.symm⟩⟩,
          hDsub.trans ((Finset.erase_subset _ _).trans hB₂sub)⟩
        have hlt : D.card < B₂.card :=
          lt_of_le_of_lt (Finset.card_le_card hDsub) (Finset.card_erase_lt_of_mem hzB₂)
        have hge : B₂.card ≤ D.card := h2min (z, D) hD_in_ℱ₂
        omega
      · have hKB₂_in_D : K \ B₂ ⊆ K.erase z \ C := fun w hw => by
          obtain ⟨p, hp⟩ := hKB₂_conn c₂ hc₂KB₂ w hw
          have hno' : ∀ b ∈ K.erase z \ C, ∀ u ∈ K.erase z \ (K.erase z \ C), ¬ H.Adj b u :=
            fun b hb u hu hadj => by
              rw [Finset.sdiff_sdiff_eq_self hCsub] at hu
              exact hCno u hu b hb hadj.symm
          exact walk_stay_in_closed hno' p (fun u hu => hKB₂_sub (hp u hu))
            (Finset.mem_sdiff.mpr ⟨hKB₂_sub hc₂KB₂, hc₂C⟩)
        have hCsub' : C ⊆ B₂.erase z := fun w hw => by
          have hwKz := hCsub hw
          have hwB₂ : w ∈ B₂ := by
            by_contra hnot
            exact (Finset.mem_sdiff.mp (hKB₂_in_D
              (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hwKz).2, hnot⟩))).2 hw
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwKz).1, hwB₂⟩
        have hC_in_ℱ₂ : (z, C) ∈ ℱ₂ := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hzK, Finset.mem_powerset.mpr
            (hCsub.trans (Finset.erase_subset _ _))⟩,
            ⟨hzK, hCsub, hCne, hCrem, hCno⟩⟩,
          hCsub'.trans ((Finset.erase_subset _ _).trans hB₂sub)⟩
        have hlt : C.card < B₂.card :=
          lt_of_le_of_lt (Finset.card_le_card hCsub') (Finset.card_erase_lt_of_mem hzB₂)
        have hge : B₂.card ≤ C.card := h2min (z, C) hC_in_ℱ₂
        omega
    -- `x` must have a neighbor `y ∈ B₁` and a neighbor `z ∈ B₂` (since `H[A]` is 2-connected).
    have hxB₁ : ∃ y ∈ B₁, H.Adj x y := by
      by_contra hno
      push Not at hno
      have hc₁A : c₁ ∈ A := (Finset.mem_erase.mp hcut1.1).2
      have hB₁subA : B₁ ⊆ A.erase c₁ := fun w hw =>
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hcut1.2.1 hw)).1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp (hcut1.2.1 hw)).2).2⟩
      have hx_in_rem : x ∈ A.erase c₁ \ B₁ := Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hcut1.1).1.symm, hxA⟩,
          fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hcut1.2.1 h)).2).1 rfl⟩
      have hsep : ∀ b ∈ B₁, ∀ w ∈ A.erase c₁ \ B₁, ¬ H.Adj b w := by
        intro b hb w hw hadj
        by_cases hwx : w = x
        · exact hno b hb (hwx ▸ hadj.symm)
        · exact hcut1.2.2.2.2 b hb w
            (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1,
                Finset.mem_erase.mpr ⟨hwx, (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2⟩⟩,
              (Finset.mem_sdiff.mp hw).2⟩) hadj
      exact (not_subConnected_iff H ⟨x, (Finset.mem_sdiff.mp hx_in_rem).1⟩).mpr
        ⟨B₁, hB₁subA, hcut1.2.2.1, ⟨x, hx_in_rem⟩, hsep⟩ (h2conn c₁ hc₁A)
    have hxB₂ : ∃ z ∈ B₂, H.Adj x z := by
      by_contra hno
      push Not at hno
      have hc₂A : c₂ ∈ A := (Finset.mem_erase.mp hcut2.1).2
      have hB₂subA : B₂ ⊆ A.erase c₂ := fun w hw =>
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hcut2.2.1 hw)).1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp (hcut2.2.1 hw)).2).2⟩
      have hx_in_rem : x ∈ A.erase c₂ \ B₂ := Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hcut2.1).1.symm, hxA⟩,
          fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hcut2.2.1 h)).2).1 rfl⟩
      have hsep : ∀ b ∈ B₂, ∀ w ∈ A.erase c₂ \ B₂, ¬ H.Adj b w := by
        intro b hb w hw hadj
        by_cases hwx : w = x
        · exact hno b hb (hwx ▸ hadj.symm)
        · exact hcut2.2.2.2.2 b hb w
            (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1,
                Finset.mem_erase.mpr ⟨hwx, (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2⟩⟩,
              (Finset.mem_sdiff.mp hw).2⟩) hadj
      exact (not_subConnected_iff H ⟨x, (Finset.mem_sdiff.mp hx_in_rem).1⟩).mpr
        ⟨B₂, hB₂subA, hcut2.2.2.1, ⟨x, hx_in_rem⟩, hsep⟩ (h2conn c₂ hc₂A)
    obtain ⟨y, hyB₁, hxy⟩ := hxB₁
    obtain ⟨z, hzB₂, hxz⟩ := hxB₂
    have hyK : y ∈ K := (Finset.mem_erase.mp (hcut1.2.1 hyB₁)).2
    have hzK : z ∈ K := (Finset.mem_erase.mp (hcut2.2.1 hzB₂)).2
    have hyA : y ∈ A := (Finset.mem_erase.mp hyK).2
    have hzA : z ∈ A := (Finset.mem_erase.mp hzK).2
    have hyz : y ≠ z := fun h => (Finset.mem_sdiff.mp (hB₂sub hzB₂)).2 (h ▸ hyB₁)
    have hnyz : ¬ H.Adj y z := hcut1.2.2.2.2 y hyB₁ z (hB₂sub hzB₂)
    -- Show `SubConnected H (A \ {y, z})` by connecting every vertex to `c₁` inside `A \ {y, z}`.
    have hdisjB : Disjoint B₁ B₂ := Finset.disjoint_right.mpr fun w hw =>
      (Finset.mem_sdiff.mp (hB₂sub hw)).2
    have hc₁_in_S : c₁ ∈ A \ {y, z} := by
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hcut1.1).2, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => (Finset.mem_erase.mp (hcut1.2.1 (h ▸ hyB₁))).1 rfl,
        fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hB₂sub (h ▸ hzB₂))).1).1 rfl⟩
    have hc₂_in_K1 : c₂ ∈ K \ B₁ := Finset.mem_sdiff.mpr ⟨hcut2.1, hc₂notB₁⟩
    have hK_to_c1 : ∀ u ∈ K \ {y, z},
        ∃ q : H.Walk u c₁, ∀ w ∈ q.support, w ∈ A \ {y, z} := by
      have hmid : SubConnected H ((K \ B₁) \ B₂) := by
        by_cases hemp : ((K \ B₁).erase c₂ \ B₂).Nonempty
        · have hK1conn : SubConnected H (K \ B₁) := walk_avoid_cutComp hKconn hcut1
          have hcut2' : IsCutComp H (K \ B₁) c₂ B₂ := by
            refine ⟨hc₂_in_K1, fun w hw => Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp (hcut2.2.1 hw)).1,
                Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp (hcut2.2.1 hw)).2,
                  Finset.disjoint_right.mp hdisjB hw⟩⟩,
              hcut2.2.2.1, hemp, fun b hb w hw hadj =>
                hcut2.2.2.2.2 b hb w (Finset.mem_sdiff.mpr
                  ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1,
                    (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2).1⟩,
                    (Finset.mem_sdiff.mp hw).2⟩) hadj⟩
          exact walk_avoid_cutComp hK1conn hcut2'
        · rw [Finset.not_nonempty_iff_eq_empty] at hemp
          intro u hu v hv
          have hu_eq : u = c₂ := by
            by_contra hne
            have : u ∈ (K \ B₁).erase c₂ \ B₂ := Finset.mem_sdiff.mpr
              ⟨Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp hu).1⟩, (Finset.mem_sdiff.mp hu).2⟩
            rw [hemp] at this; exact Finset.notMem_empty _ this
          have hv_eq : v = c₂ := by
            by_contra hne
            have : v ∈ (K \ B₁).erase c₂ \ B₂ := Finset.mem_sdiff.mpr
              ⟨Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp hv).1⟩, (Finset.mem_sdiff.mp hv).2⟩
            rw [hemp] at this; exact Finset.notMem_empty _ this
          subst hu_eq; subst hv_eq
          exact ⟨SimpleGraph.Walk.nil, fun w hw => by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
            exact hw ▸ hu⟩
      have hmid_sub : (K \ B₁) \ B₂ ⊆ A \ {y, z} := fun w hw => by
        have hwK := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).1
        have hwB₁ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2
        have hwB₂ := (Finset.mem_sdiff.mp hw).2
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hwK).2, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hwB₁ (h ▸ hyB₁), fun h => hwB₂ (h ▸ hzB₂)⟩
      have hc₁_mid : c₁ ∈ (K \ B₁) \ B₂ := Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hcut1.1, fun h => (Finset.mem_erase.mp (hcut1.2.1 h)).1 rfl⟩,
          fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hB₂sub h)).1).1 rfl⟩
      have hc₂_mid : c₂ ∈ (K \ B₁) \ B₂ := Finset.mem_sdiff.mpr
        ⟨hc₂_in_K1, fun h => (Finset.mem_erase.mp (hcut2.2.1 h)).1 rfl⟩
      intro u hu
      have huK := (Finset.mem_sdiff.mp hu).1
      have huYZ := (Finset.mem_sdiff.mp hu).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huYZ
      by_cases huB₁ : u ∈ B₁
      · obtain ⟨p, hp⟩ := hnoCut1 y hyB₁ u (Finset.mem_erase.mpr ⟨huYZ.1, huK⟩)
          c₁ (Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (hcut1.2.1 (h ▸ hyB₁))).1 rfl, hcut1.1⟩)
        obtain ⟨q, hq⟩ := walk_in_cutComp_to_cut hcut1 p hp (Finset.mem_erase.mpr ⟨huYZ.1, huB₁⟩)
        refine ⟨q, fun w hw => ?_⟩
        rcases Finset.mem_insert.mp (hq w hw) with rfl | hwB₁
        · exact hc₁_in_S
        · refine Finset.mem_sdiff.mpr
            ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (hcut1.2.1 (Finset.mem_erase.mp hwB₁).2)).2).2, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(Finset.mem_erase.mp hwB₁).1,
            fun h => Finset.disjoint_left.mp hdisjB (Finset.mem_erase.mp hwB₁).2 (h ▸ hzB₂)⟩
      · by_cases huB₂ : u ∈ B₂
        · obtain ⟨p, hp⟩ := hnoCut2 z hzB₂ u (Finset.mem_erase.mpr ⟨huYZ.2, huK⟩)
            c₂ (Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (hcut2.2.1 (h ▸ hzB₂))).1 rfl, hcut2.1⟩)
          obtain ⟨q₁, hq₁⟩ := walk_in_cutComp_to_cut hcut2 p hp (Finset.mem_erase.mpr ⟨huYZ.2, huB₂⟩)
          obtain ⟨q₂, hq₂⟩ := hmid c₂ hc₂_mid c₁ hc₁_mid
          refine ⟨q₁.append q₂, fun w hw => ?_⟩
          rw [SimpleGraph.Walk.support_append, List.mem_append] at hw
          rcases hw with hw₁ | hw₂
          · rcases Finset.mem_insert.mp (hq₁ w hw₁) with rfl | hwB₂
            · exact hmid_sub hc₂_mid
            · refine Finset.mem_sdiff.mpr
                ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (hcut2.2.1 (Finset.mem_erase.mp hwB₂).2)).2).2, ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => Finset.disjoint_right.mp hdisjB (Finset.mem_erase.mp hwB₂).2 (h ▸ hyB₁),
                (Finset.mem_erase.mp hwB₂).1⟩
          · exact hmid_sub (hq₂ w (List.mem_of_mem_tail hw₂))
        · obtain ⟨q, hq⟩ := hmid u (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨huK, huB₁⟩, huB₂⟩) c₁ hc₁_mid
          exact ⟨q, fun w hw => hmid_sub (hq w hw)⟩
    -- `x` has degree `d ≥ 3` in `A`, so it has a neighbor `w₀ ∈ K \ {y, z}`.
    have hx_nbr : ∃ w₀ ∈ K \ {y, z}, H.Adj x w₀ := by
      have hcard_lt : ({y, z} : Finset W).card < (H.neighborFinset x ∩ A).card := by
        rw [hreg x hxA, Finset.card_pair hyz]; omega
      obtain ⟨w₀, hw₀N, hw₀YZ⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      have hadj : H.Adj x w₀ := (H.mem_neighborFinset x w₀).mp (Finset.mem_inter.mp hw₀N).1
      have hw₀A : w₀ ∈ A := (Finset.mem_inter.mp hw₀N).2
      exact ⟨w₀, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hadj.ne.symm, hw₀A⟩, hw₀YZ⟩, hadj⟩
    obtain ⟨w₀, hw₀K, hxw₀⟩ := hx_nbr
    have hA_to_c1 : ∀ u ∈ A \ {y, z},
        ∃ q : H.Walk u c₁, ∀ w ∈ q.support, w ∈ A \ {y, z} := by
      intro u hu
      by_cases hux : u = x
      · subst hux
        obtain ⟨q, hq⟩ := hK_to_c1 w₀ hw₀K
        exact ⟨SimpleGraph.Walk.cons hxw₀ q, fun w hw => by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact hu
          · exact hq w hw⟩
      · exact hK_to_c1 u (Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨hux, (Finset.mem_sdiff.mp hu).1⟩, (Finset.mem_sdiff.mp hu).2⟩)
    have hfinal_conn : SubConnected H (A \ {y, z}) := by
      intro u hu v hv
      obtain ⟨q₁, hq₁⟩ := hA_to_c1 u hu
      obtain ⟨q₂, hq₂⟩ := hA_to_c1 v hv
      refine ⟨q₁.append q₂.reverse, fun w hw => ?_⟩
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hw
      rcases hw with hw₁ | hw₂
      · exact hq₁ w hw₁
      · have hw₂' : w ∈ q₂.reverse.support := List.mem_of_mem_tail hw₂
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw₂'
        exact hq₂ w hw₂'
    exact ⟨x, hxA, y, hyA, z, hzA, hyz, hxy, hxz, hnyz, hfinal_conn⟩

private lemma brooks_sub (H : SimpleGraph W) [DecidableRel H.Adj]
    {d : ℕ} (hd : 3 ≤ d) :
    ∀ n : ℕ, ∀ A : Finset W, A.card ≤ n →
      (∀ v ∈ A, (H.neighborFinset v ∩ A).card ≤ d) →
      (¬ ∃ S : Finset W, S ⊆ A ∧ S.card = d + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → H.Adj u v) →
      SubColorable H A d := by
  classical
  intro n
  induction n with
  | zero =>
    intro A hcard _ _
    have hA : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hA
    exact ⟨fun _ => ⟨0, by omega⟩, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | succ n ih =>
    intro A hcard hdeg hnoK
    by_cases hAne : A.Nonempty
    · -- Case 1: `H[A]` is disconnected.
      by_cases hconn : SubConnected H A
      · -- Case 2: `H[A]` has a vertex `r` of degree `< d`.
        by_cases hlow : ∃ r ∈ A, (H.neighborFinset r ∩ A).card < d
        · obtain ⟨r, hrA, hrlt⟩ := hlow
          exact greedy_color_from_indep H (by omega) (Finset.empty_subset A)
            (fun _ h => absurd h (Finset.notMem_empty _))
            (by simpa using hrA) (by simpa using hconn)
            (fun v hv => hdeg v (by simpa using hv)) (Or.inl hrlt)
        · -- All vertices have degree `= d` in `A`.
          push Not at hlow
          have hreg : ∀ v ∈ A, (H.neighborFinset v ∩ A).card = d :=
            fun v hv => le_antisymm (hdeg v hv) (hlow v hv)
          -- Case 3: `H[A]` has a cut-vertex `v`.
          by_cases h2conn : ∀ v ∈ A, SubConnected H (A.erase v)
          · -- Case 4: 2-connected `d`-regular non-`K_{d+1}`: apply Lovász's cherry lemma!
            obtain ⟨x, hxA, y, hyA, z, hzA, hyz, hxy, hxz, hnyz, hsubconn⟩ :=
              exists_good_cherry H hd hAne hconn h2conn hreg hnoK
            have hS₀sub : ({y, z} : Finset W) ⊆ A := by
              intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
              · exact hyA
              · rw [Finset.mem_singleton.mp hw]; exact hzA
            have hS₀ind : ∀ u ∈ ({y, z} : Finset W), ∀ v ∈ ({y, z} : Finset W), ¬ H.Adj u v := by
              intro u hu v hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
              · exact H.loopless.irrefl _
              · exact hnyz
              · exact fun h => hnyz h.symm
              · exact H.loopless.irrefl _
            have hxAS : x ∈ A \ {y, z} := Finset.mem_sdiff.mpr ⟨hxA, by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hxy.ne, hxz.ne⟩⟩
            have htwo : 2 ≤ (H.neighborFinset x ∩ {y, z}).card := by
              have hpair : ({y, z} : Finset W) ⊆ H.neighborFinset x ∩ {y, z} := by
                intro w hw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with hw | hw
                · subst hw
                  exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x w).mpr hxy, Finset.mem_insert_self _ _⟩
                · subst hw
                  exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x w).mpr hxz,
                    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
              calc 2 = ({y, z} : Finset W).card := (Finset.card_pair hyz).symm
                _ ≤ (H.neighborFinset x ∩ {y, z}).card := Finset.card_le_card hpair
            exact greedy_color_from_indep H (by omega) hS₀sub hS₀ind hxAS hsubconn
              (fun v hv => hdeg v (Finset.mem_sdiff.mp hv).1) (Or.inr htwo)
          · push Not at h2conn
            obtain ⟨v, hvA, hvnc⟩ := h2conn
            have hAev_ne : (A.erase v).Nonempty := by
              have : 2 ≤ A.card := by
                have hsub : H.neighborFinset v ∩ A ⊆ A := Finset.inter_subset_right
                have := Finset.card_le_card hsub; rw [hreg v hvA] at this; omega
              have : 1 ≤ (A.erase v).card := by rw [Finset.card_erase_of_mem hvA]; omega
              exact Finset.card_pos.mp (by omega)
            obtain ⟨B, hBsub, hBne, hBrem, hBno⟩ := (not_subConnected_iff H hAev_ne).mp hvnc
            let A₁ := insert v B
            let A₂ := insert v (A.erase v \ B)
            have hA₁sub : A₁ ⊆ A := Finset.insert_subset hvA (hBsub.trans (Finset.erase_subset _ _))
            have hA₂sub : A₂ ⊆ A :=
              Finset.insert_subset hvA (Finset.sdiff_subset.trans (Finset.erase_subset _ _))
            have hA₁lt : A₁.card ≤ n := by
              obtain ⟨w, hw⟩ := hBrem
              have hwA : w ∈ A := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2
              have hwA₁ : w ∉ A₁ := by
                simp only [A₁, Finset.mem_insert, not_or]
                exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1, (Finset.mem_sdiff.mp hw).2⟩
              have hlt : A₁.card < A.card := Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨hA₁sub, fun h => hwA₁ (h ▸ hwA)⟩)
              omega
            have hA₂lt : A₂.card ≤ n := by
              obtain ⟨w, hw⟩ := hBne
              have hwA : w ∈ A := (Finset.mem_erase.mp (hBsub hw)).2
              have hwA₂ : w ∉ A₂ := by
                simp only [A₂, Finset.mem_insert, Finset.mem_sdiff, not_or]
                exact ⟨(Finset.mem_erase.mp (hBsub hw)).1, fun h => h.2 hw⟩
              have hlt : A₂.card < A.card := Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨hA₂sub, fun h => hwA₂ (h ▸ hwA)⟩)
              omega
            obtain ⟨c₁, hc₁⟩ := ih A₁ hA₁lt
              (fun u hu => le_trans (Finset.card_le_card (Finset.inter_subset_inter_left hA₁sub))
                (hdeg u (hA₁sub hu)))
              (fun ⟨S, hSsub, hSc, hScl⟩ => hnoK ⟨S, hSsub.trans hA₁sub, hSc, hScl⟩)
            obtain ⟨c₂, hc₂⟩ := ih A₂ hA₂lt
              (fun u hu => le_trans (Finset.card_le_card (Finset.inter_subset_inter_left hA₂sub))
                (hdeg u (hA₂sub hu)))
              (fun ⟨S, hSsub, hSc, hScl⟩ => hnoK ⟨S, hSsub.trans hA₂sub, hSc, hScl⟩)
            let σ := Equiv.swap (c₂ v) (c₁ v)
            let c : W → Fin d := fun u => if u ∈ A₁ then c₁ u else σ (c₂ u)
            refine ⟨c, fun a ha b hb hadj => ?_⟩
            have hAeq : ∀ u ∈ A, u ∈ A₁ ∨ u ∈ A₂ := fun u hu => by
              by_cases huv : u = v
              · exact Or.inl (huv ▸ Finset.mem_insert_self _ _)
              · by_cases huB : u ∈ B
                · exact Or.inl (Finset.mem_insert_of_mem huB)
                · exact Or.inr (Finset.mem_insert_of_mem
                    (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨huv, hu⟩, huB⟩))
            by_cases ha₁ : a ∈ A₁ <;> by_cases hb₁ : b ∈ A₁
            · simp only [c, ha₁, hb₁, ↓reduceIte]; exact hc₁ a ha₁ b hb₁ hadj
            · have hb₂ : b ∈ A.erase v \ B := by
                have hb' := (hAeq b hb).resolve_left hb₁
                rcases Finset.mem_insert.mp hb' with rfl | hb'
                · exact absurd (Finset.mem_insert_self _ _) hb₁
                · exact hb'
              have hav : a = v := by
                rcases Finset.mem_insert.mp ha₁ with rfl | haB
                · rfl
                · exact absurd hadj (hBno a haB b hb₂)
              subst hav
              simp only [c, ha₁, hb₁, ↓reduceIte]
              have hne := hc₂ a (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb₂) hadj
              have : σ (c₂ a) = c₁ a := Equiv.swap_apply_left (c₂ a) (c₁ a)
              rw [← this]
              exact σ.injective.ne hne
            · have ha₂ : a ∈ A.erase v \ B := by
                have ha' := (hAeq a ha).resolve_left ha₁
                rcases Finset.mem_insert.mp ha' with rfl | ha'
                · exact absurd (Finset.mem_insert_self _ _) ha₁
                · exact ha'
              have hbv : b = v := by
                rcases Finset.mem_insert.mp hb₁ with rfl | hbB
                · rfl
                · exact absurd hadj.symm (hBno b hbB a ha₂)
              subst hbv
              simp only [c, ha₁, hb₁, ↓reduceIte]
              have hne := hc₂ a (Finset.mem_insert_of_mem ha₂) b (Finset.mem_insert_self _ _) hadj
              have : σ (c₂ b) = c₁ b := Equiv.swap_apply_left (c₂ b) (c₁ b)
              rw [← this]
              exact σ.injective.ne hne
            · have ha₂ := (hAeq a ha).resolve_left ha₁
              have hb₂ := (hAeq b hb).resolve_left hb₁
              simp only [c, ha₁, hb₁, ↓reduceIte]
              exact σ.injective.ne (hc₂ a ha₂ b hb₂ hadj)
      · obtain ⟨B, hBsub, hBne, hBrem, hBno⟩ := (not_subConnected_iff H hAne).mp hconn
        have hBlt : B.card ≤ n := by
          obtain ⟨w, hw⟩ := hBrem
          have hlt : B.card < A.card := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hBsub, fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ (Finset.mem_sdiff.mp hw).1)⟩)
          omega
        have hClt : (A \ B).card ≤ n := by
          obtain ⟨w, hw⟩ := hBne
          have hlt : (A \ B).card < A.card := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun h =>
              (Finset.mem_sdiff.mp (h ▸ hBsub hw)).2 hw⟩)
          omega
        obtain ⟨c₁, hc₁⟩ := ih B hBlt
          (fun u hu => le_trans (Finset.card_le_card (Finset.inter_subset_inter_left hBsub))
            (hdeg u (hBsub hu)))
          (fun ⟨S, hSsub, hSc, hScl⟩ => hnoK ⟨S, hSsub.trans hBsub, hSc, hScl⟩)
        obtain ⟨c₂, hc₂⟩ := ih (A \ B) hClt
          (fun u hu => le_trans (Finset.card_le_card (Finset.inter_subset_inter_left Finset.sdiff_subset))
            (hdeg u (Finset.mem_sdiff.mp hu).1))
          (fun ⟨S, hSsub, hSc, hScl⟩ => hnoK ⟨S, hSsub.trans Finset.sdiff_subset, hSc, hScl⟩)
        refine ⟨fun u => if u ∈ B then c₁ u else c₂ u, fun a ha b hb hadj => ?_⟩
        by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B
        · simp only [haB, hbB, ↓reduceIte]; exact hc₁ a haB b hbB hadj
        · exact absurd hadj (hBno a haB b (Finset.mem_sdiff.mpr ⟨hb, hbB⟩))
        · exact absurd hadj.symm (hBno b hbB a (Finset.mem_sdiff.mpr ⟨ha, haB⟩))
        · simp only [haB, hbB, ↓reduceIte]
          exact hc₂ a (Finset.mem_sdiff.mpr ⟨ha, haB⟩) b (Finset.mem_sdiff.mpr ⟨hb, hbB⟩) hadj
    · rw [Finset.not_nonempty_iff_eq_empty] at hAne
      subst hAne
      exact ⟨fun _ => ⟨0, by omega⟩, fun _ h => absurd h (Finset.notMem_empty _)⟩

/-- **Brooks' Theorem (1941) for `d ≥ 3`:**
    Every finite simple graph `H` of maximum degree `≤ d` (`d ≥ 3`) that contains no
    `(d + 1)`-clique is `d`-colorable. -/
theorem brooks_theorem (H : SimpleGraph W) [DecidableRel H.Adj]
    {d : ℕ} (hd : 3 ≤ d)
    (hdeg : ∀ v : W, H.degree v ≤ d)
    (hnoK : ¬ ∃ S : Finset W, S.card = d + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → H.Adj u v) :
    H.Colorable d := by
  have hsub := brooks_sub H hd (Finset.univ : Finset W).card Finset.univ le_rfl
    (fun v _ => by simpa [Finset.inter_univ] using hdeg v)
    (fun ⟨S, _, hSc, hScl⟩ => hnoK ⟨S, hSc, hScl⟩)
  obtain ⟨c, hc⟩ := hsub
  exact ⟨SimpleGraph.Coloring.mk c (fun hadj => hc _ (Finset.mem_univ _) _ (Finset.mem_univ _) hadj)⟩

/-- **Greedy `(d + 1)`-coloring bound** (holds for all `d : ℕ`). -/
theorem greedy_colorable_succ (H : SimpleGraph W) [DecidableRel H.Adj]
    {d : ℕ} (hdeg : ∀ v : W, H.degree v ≤ d) :
    H.Colorable (d + 1) := by
  classical
  have haux : ∀ n : ℕ, ∀ A : Finset W, A.card ≤ n → SubColorable H A (d + 1) := by
    intro n
    induction n with
    | zero =>
      intro A hcard
      have hA : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hA
      exact ⟨fun _ => ⟨0, Nat.succ_pos _⟩, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | succ n ih =>
      intro A hcard
      by_cases hne : A.Nonempty
      · obtain ⟨v, hvA⟩ := hne
        obtain ⟨c, hc⟩ := ih (A.erase v) (by rw [Finset.card_erase_of_mem hvA]; omega)
        have hlt : ((H.neighborFinset v ∩ A.erase v).image c).card < (Finset.univ : Finset (Fin (d + 1))).card := by
          calc ((H.neighborFinset v ∩ A.erase v).image c).card
              ≤ (H.neighborFinset v ∩ A.erase v).card := Finset.card_image_le
            _ ≤ (H.neighborFinset v).card := Finset.card_le_card Finset.inter_subset_left
            _ ≤ d := hdeg v
            _ < d + 1 := Nat.lt_succ_self d
            _ = (Finset.univ : Finset (Fin (d + 1))).card := by simp
        obtain ⟨cv, _, hcv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨fun u => if u = v then cv else c u, fun a ha b hb hadj => ?_⟩
        by_cases hav : a = v <;> by_cases hbv : b = v
        · subst hav; subst hbv; exact absurd hadj (H.loopless.irrefl _)
        · subst hav
          simp only [↓reduceIte, hbv]
          intro heq
          exact hcv (Finset.mem_image.mpr ⟨b, Finset.mem_inter.mpr
            ⟨(H.mem_neighborFinset a b).mpr hadj, Finset.mem_erase.mpr ⟨hbv, hb⟩⟩, heq.symm⟩)
        · subst hbv
          simp only [↓reduceIte, hav]
          intro heq
          exact hcv (Finset.mem_image.mpr ⟨a, Finset.mem_inter.mpr
            ⟨(H.mem_neighborFinset b a).mpr hadj.symm, Finset.mem_erase.mpr ⟨hav, ha⟩⟩, heq⟩)
        · simp only [hav, hbv, ↓reduceIte]
          exact hc a (Finset.mem_erase.mpr ⟨hav, ha⟩) b (Finset.mem_erase.mpr ⟨hbv, hb⟩) hadj
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        exact ⟨fun _ => ⟨0, Nat.succ_pos _⟩, fun _ h => absurd h (Finset.notMem_empty _)⟩
  obtain ⟨c, hc⟩ := haux (Finset.univ : Finset W).card Finset.univ le_rfl
  exact ⟨SimpleGraph.Coloring.mk c (fun hadj => hc _ (Finset.mem_univ _) _ (Finset.mem_univ _) hadj)⟩

end BrooksTheorem

section SpectralAndProjectivePlane

open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Universal Max-Degree Noisy Echo Bound:**
    For any simple graph `G` with maximum degree `≤ k`,
    `∑ i : V, I(X_i ; Z_i | X_{-i}) ≤ (1 + k * (k - 1)) * I(X ; Z)`. -/
theorem noisy_max_degree_echo_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (N : NoisyTwoStepNet G) {k : ℕ} (hdeg : ∀ v : V, G.degree v ≤ k) :
    ∑ i : V, N.localEcho i ≤ (1 + k * (k - 1) : ℝ) * N.globalMI := by
  have hcol : (conflictGraph G).Colorable (k * (k - 1) + 1) :=
    greedy_colorable_succ (conflictGraph G) (NoisyTwoStepNet.conflictGraph_degree_le G hdeg)
  have h := N.noisy_coloring_echo_bound hcol
  have hcast : ((k * (k - 1) + 1 : ℕ) : ℝ) = (1 + (k : ℝ) * ((k : ℝ) - 1)) := by
    cases k with
    | zero => simp
    | succ m => push_cast; ring
  rw [hcast] at h
  exact h

/-- **Friendship Spectral Trace Obstruction:**
    For `k ≥ 3`, there is NO `k`-regular simple graph `G` on `k * (k - 1) + 1` vertices in which
    every pair of distinct vertices has a unique common neighbor (`A² = (k - 1)I + J`).
    Equivalently, a Moore-type `(k(k-1)+1)`-clique in `conflictGraph G` can never overlap its
    own neighbor set `T`, forcing `G` to be bipartite. -/
theorem no_nonbipartite_unique_common_neighbor_of_ge_three
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k)
    (hcard : Fintype.card V = k * (k - 1) + 1)
    (hreg : ∀ v : V, G.degree v = k)
    (huniq : ∀ u v : V, u ≠ v → ∃! w : V, G.Adj u w ∧ G.Adj v w) : False := by
  classical
  let A : Matrix V V ℝ := Matrix.of (fun u v => if G.Adj u v then (1 : ℝ) else 0)
  let J : Matrix V V ℝ := Matrix.of (fun _ _ => (1 : ℝ))
  have hA : A.IsHermitian := by
    ext u v
    simp only [Matrix.conjTranspose_apply, star_trivial, A, Matrix.of_apply]
    by_cases h : G.Adj v u
    · simp [h, h.symm]
    · have h' : ¬ G.Adj u v := fun h1 => h h1.symm
      simp [h, h']
  have htrace : A.trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, A, Matrix.of_apply]
    exact Finset.sum_eq_zero fun v _ => by simp
  have hA2 : A * A = ((k - 1 : ℕ) : ℝ) • (1 : Matrix V V ℝ) + J := by
    ext u v
    simp only [Matrix.mul_apply, A, J, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul]
    have hsum : (∑ w : V, (if G.Adj u w then (1 : ℝ) else 0) * (if G.Adj w v then 1 else 0)) =
        ((Finset.univ.filter (fun w : V => G.Adj u w ∧ G.Adj v w)).card : ℝ) := by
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
      have hf : Finset.univ.filter (fun w : V => G.Adj u w ∧ G.Adj u w) = G.neighborFinset u := by
        ext w; simp [G.mem_neighborFinset]
      rw [hf, ← SimpleGraph.degree, hreg u]
      simp only [↓reduceIte, mul_one]
      have hk1 : (k - 1 : ℕ) + 1 = k := Nat.sub_add_cancel (by omega)
      exact_mod_cast hk1.symm
    · obtain ⟨w₀, hw₀, hw₀uniq⟩ := huniq u v huv
      have hf : Finset.univ.filter (fun w : V => G.Adj u w ∧ G.Adj v w) = {w₀} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => hw₀uniq w h, fun h => h ▸ hw₀⟩
      rw [hf, Finset.card_singleton]
      simp [huv]
  -- Let `ones : V → ℝ := fun _ => 1`. Then `A *ᵥ ones = k • ones`.
  let ones : V → ℝ := fun _ => 1
  have hAones : A *ᵥ ones = (k : ℝ) • ones := by
    ext u
    simp only [Matrix.mulVec, dotProduct, A, ones, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    have : (∑ w : V, if G.Adj u w then (1 : ℝ) else 0) = ((G.neighborFinset u).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => by simp
      ext w; simp [G.mem_neighborFinset]
    rw [this, ← SimpleGraph.degree, hreg u]
  let lam : V → ℝ := hA.eigenvalues
  let vec : V → (V → ℝ) := fun i => ⇑(hA.eigenvectorBasis i)
  let s : V → ℝ := fun i => ∑ u : V, vec i u
  have hvec_eig : ∀ i : V, A *ᵥ vec i = (lam i) • vec i := fun i => by
    simpa [lam, vec] using hA.mulVec_eigenvectorBasis i
  have hvec_ne : ∀ i : V, vec i ≠ 0 := fun i => by
    intro h
    have hnorm := hA.eigenvectorBasis.orthonormal.1 i
    have hzero : hA.eigenvectorBasis i = 0 := by
      ext u; exact congrFun h u
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  have hks : ∀ i : V, (k : ℝ) * s i = lam i * s i := fun i => by
    have h1 : dotProduct (A *ᵥ ones) (vec i) = (k : ℝ) * s i := by
      rw [hAones]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, ones, mul_one, s, Finset.mul_sum]
    have h2 : dotProduct (A *ᵥ ones) (vec i) = dotProduct ones (A *ᵥ vec i) := by
      simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hsym : A v u = A u v := by
        simp only [A, Matrix.of_apply]
        by_cases h : G.Adj u v
        · simp [h, h.symm]
        · have h' : ¬ G.Adj v u := fun h1 => h h1.symm
          simp [h, h']
      rw [hsym]; ring
    have h3 : dotProduct ones (A *ᵥ vec i) = lam i * s i := by
      rw [hvec_eig i]
      simp only [dotProduct, ones, Pi.smul_apply, smul_eq_mul, one_mul, s, Finset.mul_sum]
    linarith
  have hA2vec : ∀ i : V, (lam i ^ 2) • vec i = ((k - 1 : ℕ) : ℝ) • vec i + (s i) • ones := fun i => by
    have hL : (A * A) *ᵥ vec i = (lam i ^ 2) • vec i := by
      rw [← Matrix.mulVec_mulVec, hvec_eig i, Matrix.mulVec_smul, hvec_eig i, smul_smul, sq]
    have hR : (((k - 1 : ℕ) : ℝ) • (1 : Matrix V V ℝ) + J) *ᵥ vec i =
        ((k - 1 : ℕ) : ℝ) • vec i + (s i) • ones := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext u
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one, Matrix.mulVec,
        dotProduct, J, Matrix.of_apply, one_mul, s]
    rw [← hL, hA2, hR]
  -- Every eigenvector with `s i = 0` has `lam i ^ 2 = k - 1`.
  have hlam_sq_of_s_zero : ∀ i : V, s i = 0 → lam i ^ 2 = ((k - 1 : ℕ) : ℝ) := fun i hsi => by
    have h := hA2vec i
    rw [hsi, zero_smul, add_zero] at h
    have hne : vec i ≠ 0 := hvec_ne i
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hne
    have hcu := congrFun h u
    simp only [Pi.smul_apply, smul_eq_mul] at hcu
    exact mul_right_cancel₀ hu hcu
  -- Every eigenvector with `s i ≠ 0` has `lam i = k` and is a nonzero multiple of `ones`.
  have hvec_prop_ones : ∀ i : V, s i ≠ 0 →
      lam i = (k : ℝ) ∧ ∀ u : V, vec i u = (s i / ((k * (k - 1) + 1 : ℕ) : ℝ)) := by
    intro i hsi
    have hlamk : lam i = (k : ℝ) := by
      have := hks i
      have h0 : (lam i - (k : ℝ)) * s i = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h | h
      · linarith
      · exact absurd h hsi
    refine ⟨hlamk, fun u => ?_⟩
    have hcu := congrFun (hA2vec i) u
    rw [hlamk] at hcu
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one] at hcu
    have hcoeff : ((k : ℝ) ^ 2 - ((k - 1 : ℕ) : ℝ)) = ((k * (k - 1) + 1 : ℕ) : ℝ) := by
      have hk1 : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
        have : (k - 1 : ℕ) + 1 = k := Nat.sub_add_cancel (by omega)
        exact_mod_cast this.symm
      have hcast : ((k * (k - 1) + 1 : ℕ) : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast, hk1]; ring
    have hpos : (0 : ℝ) < ((k * (k - 1) + 1 : ℕ) : ℝ) := by positivity
    have hmul : ((k * (k - 1) + 1 : ℕ) : ℝ) * vec i u = s i := by
      rw [← hcoeff]; linarith
    exact (eq_div_iff hpos.ne').mpr (by linarith)
  -- There exists a UNIQUE `i₀ : V` with `s i₀ ≠ 0`.
  have hex_i0 : ∃ i₀ : V, s i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    let onesE : EuclideanSpace ℝ V := WithLp.toLp 2 ones
    have horth : ∀ i : V, @inner ℝ _ _ (hA.eigenvectorBasis i) onesE = 0 := fun i => by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      have honesE : ∀ x : V, onesE.ofLp x = 1 := fun _ => rfl
      simp only [star_trivial, dotProduct, honesE, one_mul]
      exact hall i
    have hrepr := hA.eigenvectorBasis.sum_repr onesE
    have hzero : onesE = 0 := by
      rw [← hrepr]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hA.eigenvectorBasis.repr_apply_apply, horth i, zero_smul]
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀⟩ := hne
    have h1 := congrArg (fun x : EuclideanSpace ℝ V => x.ofLp v₀) hzero
    simp [onesE, ones] at h1
  obtain ⟨i₀, hi₀⟩ := hex_i0
  have huniq_i0 : ∀ i : V, i ≠ i₀ → s i = 0 := by
    intro i hine
    by_contra hsi
    have h1 := (hvec_prop_ones i hsi).2
    have h2 := (hvec_prop_ones i₀ hi₀).2
    have horth : @inner ℝ _ _ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i₀) = 0 :=
      hA.eigenvectorBasis.orthonormal.2 hine
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    simp only [star_trivial, dotProduct] at horth
    have hval : (∑ u : V, vec i₀ u * vec i u) =
        (Fintype.card V : ℝ) * ((s i₀ / ((k * (k - 1) + 1 : ℕ) : ℝ)) *
          (s i / ((k * (k - 1) + 1 : ℕ) : ℝ))) := by
      calc ∑ u : V, vec i₀ u * vec i u
          = ∑ _u : V, (s i₀ / ((k * (k - 1) + 1 : ℕ) : ℝ)) * (s i / ((k * (k - 1) + 1 : ℕ) : ℝ)) :=
            Finset.sum_congr rfl fun u _ => by rw [h1 u, h2 u]
        _ = (Fintype.card V : ℝ) * _ := by simp
    have hzero : (∑ u : V, vec i₀ u * vec i u) = 0 := by
      simpa [vec] using horth
    rw [hval] at hzero
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
    have hden_pos : (0 : ℝ) < ((k * (k - 1) + 1 : ℕ) : ℝ) := by positivity
    have hprod_ne : (Fintype.card V : ℝ) * ((s i₀ / ((k * (k - 1) + 1 : ℕ) : ℝ)) *
        (s i / ((k * (k - 1) + 1 : ℕ) : ℝ))) ≠ 0 :=
      mul_ne_zero hcard_pos.ne' (mul_ne_zero (div_ne_zero hi₀ hden_pos.ne') (div_ne_zero hsi hden_pos.ne'))
    exact hprod_ne hzero
  -- Sum eigenvalues: `0 = A.trace = k + (p - m) * √(k - 1)`.
  let r : ℝ := Real.sqrt ((k - 1 : ℕ) : ℝ)
  have hr_sq : r ^ 2 = ((k - 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  let Pset := (Finset.univ.erase i₀).filter (fun i => lam i = r)
  let Mset := (Finset.univ.erase i₀).filter (fun i => lam i ≠ r)
  have hM_val : ∀ i ∈ Mset, lam i = -r := by
    intro i hi
    have hne : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1
    have hnotr : lam i ≠ r := (Finset.mem_filter.mp hi).2
    have hsq : lam i ^ 2 = r ^ 2 := by rw [hr_sq]; exact hlam_sq_of_s_zero i (huniq_i0 i hne)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact absurd h hnotr
    · exact h
  have hsum_eig : (0 : ℝ) = (k : ℝ) + ((Pset.card : ℝ) - (Mset.card : ℝ)) * r := by
    have ht := hA.trace_eq_sum_eigenvalues
    rw [htrace] at ht
    have hsplit : ∑ i : V, lam i = lam i₀ + ∑ i ∈ Finset.univ.erase i₀, lam i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hpart : ∑ i ∈ Finset.univ.erase i₀, lam i =
        (∑ i ∈ Pset, lam i) + ∑ i ∈ Mset, lam i := by
      simpa [Pset, Mset] using (Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i₀)
        (fun i => lam i = r) lam).symm
    have hPsum : ∑ i ∈ Pset, lam i = (Pset.card : ℝ) * r := by
      calc ∑ i ∈ Pset, lam i = ∑ _i ∈ Pset, r :=
            Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
        _ = (Pset.card : ℝ) * r := by simp
    have hMsum : ∑ i ∈ Mset, lam i = -(Mset.card : ℝ) * r := by
      calc ∑ i ∈ Mset, lam i = ∑ _i ∈ Mset, (-r) :=
            Finset.sum_congr rfl fun i hi => hM_val i hi
        _ = (Mset.card : ℝ) * (-r) := by simp
        _ = -(Mset.card : ℝ) * r := by ring
    have hlam0 : lam i₀ = (k : ℝ) := (hvec_prop_ones i₀ hi₀).1
    have h0 : (0 : ℝ) = ∑ i : V, lam i := by simpa [lam] using ht
    rw [hsplit, hlam0, hpart, hPsum, hMsum] at h0
    linarith
  let d : ℤ := (Mset.card : ℤ) - (Pset.card : ℤ)
  have hkd : (k : ℝ) = (d : ℝ) * r := by
    have hd_eq : ((Pset.card : ℝ) - (Mset.card : ℝ)) = -(d : ℝ) := by push_cast [d]; ring
    rw [hd_eq] at hsum_eig
    linarith
  have hsq_real : ((k : ℤ) ^ 2 : ℝ) = ((d ^ 2 * ((k - 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
    have h1 : (k : ℝ) ^ 2 = (d : ℝ) ^ 2 * r ^ 2 := by rw [hkd]; ring
    rw [hr_sq] at h1
    push_cast
    exact h1
  have hsq_int : (k : ℤ) ^ 2 = d ^ 2 * ((k - 1 : ℕ) : ℤ) := by exact_mod_cast hsq_real
  have hk1_int : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  rw [hk1_int] at hsq_int
  have hdvd : ((k : ℤ) - 1) ∣ 1 := by
    refine ⟨d ^ 2 - ((k : ℤ) + 1), ?_⟩
    have : ((k : ℤ) - 1) * (d ^ 2 - ((k : ℤ) + 1)) = d ^ 2 * ((k : ℤ) - 1) - ((k : ℤ) ^ 2 - 1) := by ring
    linarith
  have hle : ((k : ℤ) - 1).natAbs ≤ 1 := Int.natAbs_le_of_dvd_ne_zero hdvd one_ne_zero
  omega

/-- **Graph-Theoretic Emergence of Mathlib's `Configuration.ProjectivePlane`:**
    If a connected simple graph `G` of maximum degree `≤ k` (`k ≥ 3`) contains a
    `(k * (k - 1) + 1)`-clique `S` in `conflictGraph G`, then `G` is the bipartite incidence
    graph of a `Configuration.ProjectivePlane` of order `k - 1` on `2 * (1 + k * (k - 1))`
    vertices. -/
theorem clique_in_conflictGraph_forces_projective_plane
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k)
    (hconn : G.Connected) (hdeg : ∀ v : V, G.degree v ≤ k)
    (S : Finset V) (hScard : S.card = k * (k - 1) + 1)
    (hSclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (conflictGraph G).Adj u v) :
    ∃ (T : Finset V) (_ : Disjoint S T) (_ : S ∪ T = Finset.univ),
      Fintype.card V = 2 * (1 + k * (k - 1)) ∧
      S.card = 1 + k * (k - 1) ∧ T.card = 1 + k * (k - 1) ∧
      (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧
      (∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v) ∧
      ∃ (_ : Membership ↥S ↥T) (_ : Configuration.ProjectivePlane ↥S ↥T),
        (∀ (p : ↥S) (l : ↥T), (p ∈ l) ↔ G.Adj p.1 l.1) ∧
        Configuration.ProjectivePlane.order ↥S ↥T = k - 1 := by
  classical
  have hk1_pos : 0 < k - 1 := by omega
  -- For every `u ∈ S`, `conflictGraph G` neighborhood equals `S.erase u`, all degrees along
  -- `u` and its neighbors equal `k`, and neighbors of `u` have pairwise disjoint punctured neighborhoods.
  have hS_struct : ∀ u ∈ S,
      G.degree u = k ∧
      (conflictGraph G).neighborFinset u = S.erase u ∧
      (∀ w ∈ G.neighborFinset u, G.degree w = k ∧ G.neighborFinset w ⊆ S) ∧
      (∀ w₁ ∈ G.neighborFinset u, ∀ w₂ ∈ G.neighborFinset u, w₁ ≠ w₂ →
        Disjoint ((G.neighborFinset w₁).erase u) ((G.neighborFinset w₂).erase u)) := by
    intro u hu
    have hsub1 : S.erase u ⊆ (conflictGraph G).neighborFinset u := fun v hv =>
      (SimpleGraph.mem_neighborFinset _ _ _).mpr
        (hSclique u hu v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1.symm)
    have hsub2 : (conflictGraph G).neighborFinset u ⊆
        (G.neighborFinset u).biUnion (fun w => (G.neighborFinset w).erase u) := by
      intro v hv
      rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hv with ⟨hne, w, huw, hvw⟩
      exact Finset.mem_biUnion.mpr ⟨w, (G.mem_neighborFinset u w).mpr huw,
        Finset.mem_erase.mpr ⟨hne.symm, (G.mem_neighborFinset w v).mpr hvw.symm⟩⟩
    have hc0 : (S.erase u).card = k * (k - 1) := by rw [Finset.card_erase_of_mem hu, hScard]; omega
    have hc1 : (S.erase u).card ≤ ((conflictGraph G).neighborFinset u).card :=
      Finset.card_le_card hsub1
    have hc2 : ((conflictGraph G).neighborFinset u).card ≤
        ((G.neighborFinset u).biUnion (fun w => (G.neighborFinset w).erase u)).card :=
      Finset.card_le_card hsub2
    have hc3 : ((G.neighborFinset u).biUnion (fun w => (G.neighborFinset w).erase u)).card ≤
        ∑ w ∈ G.neighborFinset u, ((G.neighborFinset w).erase u).card := Finset.card_biUnion_le
    have hc4 : ∑ w ∈ G.neighborFinset u, ((G.neighborFinset w).erase u).card ≤
        ∑ _w ∈ G.neighborFinset u, (k - 1) :=
      Finset.sum_le_sum fun w hw => by
        have huw : u ∈ G.neighborFinset w :=
          (G.mem_neighborFinset w u).mpr ((G.mem_neighborFinset u w).mp hw).symm
        rw [Finset.card_erase_of_mem huw]
        exact Nat.sub_le_sub_right (hdeg w) 1
    have hc5 : (∑ _w ∈ G.neighborFinset u, (k - 1)) = G.degree u * (k - 1) := by
      rw [Finset.sum_const, smul_eq_mul]; rfl
    have hc6 : G.degree u * (k - 1) ≤ k * (k - 1) := Nat.mul_le_mul_right (k - 1) (hdeg u)
    have hdegu : G.degree u = k := by
      have : G.degree u * (k - 1) = k * (k - 1) := by omega
      exact Nat.eq_of_mul_eq_mul_right hk1_pos this
    have hnb_eq : (conflictGraph G).neighborFinset u = S.erase u :=
      (Finset.eq_of_subset_of_card_le hsub1 (by omega)).symm
    have hbiU_eq : (G.neighborFinset u).biUnion (fun w => (G.neighborFinset w).erase u) = S.erase u := by
      rw [← hnb_eq]
      exact (Finset.eq_of_subset_of_card_le hsub2 (by omega)).symm
    have hsum_eq : ∑ w ∈ G.neighborFinset u, ((G.neighborFinset w).erase u).card =
        ∑ _w ∈ G.neighborFinset u, (k - 1) := by omega
    have hdegw : ∀ w ∈ G.neighborFinset u, G.degree w = k := by
      intro w hw
      have heq_w : ((G.neighborFinset w).erase u).card = k - 1 := by
        by_contra hne
        have huw : u ∈ G.neighborFinset w :=
          (G.mem_neighborFinset w u).mpr ((G.mem_neighborFinset u w).mp hw).symm
        have hle_w : ((G.neighborFinset w).erase u).card ≤ k - 1 := by
          rw [Finset.card_erase_of_mem huw]; exact Nat.sub_le_sub_right (hdeg w) 1
        have hlt_w : ((G.neighborFinset w).erase u).card < k - 1 := by omega
        have hlt_sum : ∑ x ∈ G.neighborFinset u, ((G.neighborFinset x).erase u).card <
            ∑ _x ∈ G.neighborFinset u, (k - 1) :=
          Finset.sum_lt_sum (fun x hx => by
            have hux : u ∈ G.neighborFinset x :=
              (G.mem_neighborFinset x u).mpr ((G.mem_neighborFinset u x).mp hx).symm
            rw [Finset.card_erase_of_mem hux]; exact Nat.sub_le_sub_right (hdeg x) 1) ⟨w, hw, hlt_w⟩
        omega
      have huw : u ∈ G.neighborFinset w :=
        (G.mem_neighborFinset w u).mpr ((G.mem_neighborFinset u w).mp hw).symm
      rw [Finset.card_erase_of_mem huw] at heq_w
      have hpos : 0 < G.degree w := Finset.card_pos.mpr ⟨u, huw⟩
      have hle : G.degree w ≤ k := hdeg w
      change G.degree w - 1 = k - 1 at heq_w
      omega
    have hsubS : ∀ w ∈ G.neighborFinset u, G.neighborFinset w ⊆ S := by
      intro w hw v hv
      by_cases hvu : v = u
      · exact hvu ▸ hu
      · have : v ∈ (G.neighborFinset u).biUnion (fun x => (G.neighborFinset x).erase u) :=
          Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_erase.mpr ⟨hvu, hv⟩⟩
        rw [hbiU_eq] at this
        exact (Finset.mem_erase.mp this).2
    have hdisj : ∀ w₁ ∈ G.neighborFinset u, ∀ w₂ ∈ G.neighborFinset u, w₁ ≠ w₂ →
        Disjoint ((G.neighborFinset w₁).erase u) ((G.neighborFinset w₂).erase u) := by
      have hbi_eq_sum : ((G.neighborFinset u).biUnion (fun w => (G.neighborFinset w).erase u)).card =
          ∑ w ∈ G.neighborFinset u, ((G.neighborFinset w).erase u).card := by omega
      intro w₁ hw₁ w₂ hw₂ hne
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      let f : V → Finset V := fun w => (G.neighborFinset w).erase u
      have hsplit : (G.neighborFinset u).biUnion f =
          f w₁ ∪ ((G.neighborFinset u).erase w₁).biUnion f := by
        conv_lhs => rw [← Finset.insert_erase hw₁, Finset.biUnion_insert]
      have hv_inter : v ∈ f w₁ ∩ ((G.neighborFinset u).erase w₁).biUnion f :=
        Finset.mem_inter.mpr ⟨hv₁, Finset.mem_biUnion.mpr ⟨w₂, Finset.mem_erase.mpr ⟨hne.symm, hw₂⟩, hv₂⟩⟩
      have hinter_pos : 0 < (f w₁ ∩ ((G.neighborFinset u).erase w₁).biUnion f).card :=
        Finset.card_pos.mpr ⟨v, hv_inter⟩
      have hcard_lt : ((G.neighborFinset u).biUnion f).card <
          (f w₁).card + (((G.neighborFinset u).erase w₁).biUnion f).card := by
        rw [hsplit]
        have := Finset.card_union_add_card_inter (f w₁) (((G.neighborFinset u).erase w₁).biUnion f)
        omega
      have hcard_le : (((G.neighborFinset u).erase w₁).biUnion f).card ≤
          ∑ w ∈ (G.neighborFinset u).erase w₁, (f w).card := Finset.card_biUnion_le
      have hsum_split : ∑ w ∈ G.neighborFinset u, (f w).card =
          (f w₁).card + ∑ w ∈ (G.neighborFinset u).erase w₁, (f w).card :=
        (Finset.add_sum_erase _ _ hw₁).symm
      have hbi_eq_sum' : ((G.neighborFinset u).biUnion f).card =
          ∑ w ∈ G.neighborFinset u, (f w).card := hbi_eq_sum
      omega
    exact ⟨hdegu, hnb_eq, fun w hw => ⟨hdegw w hw, hsubS w hw⟩, hdisj⟩
  -- Every two distinct vertices in `S` have a UNIQUE common neighbor in `G`.
  have hS_uniq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∃! w : V, G.Adj u w ∧ G.Adj v w := by
    intro u hu v hv huv
    obtain ⟨_, w, huw, hvw⟩ := hSclique u hu v hv huv
    refine ⟨w, ⟨huw, hvw⟩, fun w' ⟨huw', hvw'⟩ => ?_⟩
    by_contra hne
    have hdisj := (hS_struct u hu).2.2.2 w' ((G.mem_neighborFinset u w').mpr huw')
      w ((G.mem_neighborFinset u w).mpr huw) hne
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_erase.mpr ⟨huv.symm, (G.mem_neighborFinset w' v).mpr hvw'.symm⟩)
      (Finset.mem_erase.mpr ⟨huv.symm, (G.mem_neighborFinset w v).mpr hvw.symm⟩)
  -- Define `T` as the set of all neighbors of `S`.
  let T : Finset V := S.biUnion (fun u => G.neighborFinset u)
  have hST_closed : ∀ a ∈ S ∪ T, ∀ b : V, G.Adj a b → b ∈ S ∪ T := by
    intro a ha b hab
    rcases Finset.mem_union.mp ha with haS | haT
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, haS, (G.mem_neighborFinset a b).mpr hab⟩)
    · obtain ⟨u, huS, hua⟩ := Finset.mem_biUnion.mp haT
      exact Finset.mem_union_left _
        (((hS_struct u huS).2.2.1 a hua).2 ((G.mem_neighborFinset a b).mpr hab))
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hST_univ : S ∪ T = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨u₀, hu₀⟩ := hSne
    obtain ⟨p⟩ := hconn u₀ v
    have haux : ∀ {a b : V} (q : G.Walk a b), a ∈ S ∪ T → b ∈ S ∪ T := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (hST_closed _ ha _ hadj)
    exact haux p (Finset.mem_union_left _ hu₀)
  -- Show `Disjoint S T`: otherwise `S = T = univ`, contradicting the spectral trace obstruction!
  have hDisj : Disjoint S T := by
    by_contra hnot
    rw [Finset.not_disjoint_iff] at hnot
    obtain ⟨w₀, hw₀S, hw₀T⟩ := hnot
    -- First show `S ⊆ T`: every `u ∈ S` has a neighbor in `S` (either `u = w₀` has neighbor in `S`
    -- via `w₀ ∈ T`, or `u ≠ w₀` shares a common neighbor with `w₀` which lies in `N(w₀) ⊆ S`).
    have hNw₀_sub : G.neighborFinset w₀ ⊆ S := by
      obtain ⟨u, huS, huw₀⟩ := Finset.mem_biUnion.mp hw₀T
      exact ((hS_struct u huS).2.2.1 w₀ huw₀).2
    have hS_sub_T : S ⊆ T := by
      intro v hv
      by_cases hvw₀ : v = w₀
      · exact hvw₀ ▸ hw₀T
      · obtain ⟨_, y, hw₀y, hvy⟩ := hSclique w₀ hw₀S v hv (Ne.symm hvw₀)
        have hyS : y ∈ S := hNw₀_sub ((G.mem_neighborFinset w₀ y).mpr hw₀y)
        exact Finset.mem_biUnion.mpr ⟨y, hyS, (G.mem_neighborFinset y v).mpr hvy.symm⟩
    have hT_sub_S : T ⊆ S := by
      intro z hz
      obtain ⟨u, huS, huz⟩ := Finset.mem_biUnion.mp hz
      have huT : u ∈ T := hS_sub_T huS
      obtain ⟨a, haS, hau⟩ := Finset.mem_biUnion.mp huT
      exact ((hS_struct a haS).2.2.1 u hau).2 huz
    have hS_univ : S = Finset.univ := by
      have : S ∪ T = S := Finset.union_eq_left.mpr hT_sub_S
      rw [← this, hST_univ]
    have hVcard : Fintype.card V = k * (k - 1) + 1 := by
      rw [← Finset.card_univ, ← hS_univ, hScard]
    have hVreg : ∀ v : V, G.degree v = k := fun v => (hS_struct v (hS_univ ▸ Finset.mem_univ v)).1
    have hVuniq : ∀ u v : V, u ≠ v → ∃! w : V, G.Adj u w ∧ G.Adj v w :=
      fun u v huv => hS_uniq u (hS_univ ▸ Finset.mem_univ u) v (hS_univ ▸ Finset.mem_univ v) huv
    exact no_nonbipartite_unique_common_neighbor_of_ge_three G hk hVcard hVreg hVuniq
  -- Now `S` and `T` form a bipartition of `G` with all degrees `= k`.
  have hT_deg : ∀ l ∈ T, G.degree l = k := by
    intro l hl
    obtain ⟨u, huS, hul⟩ := Finset.mem_biUnion.mp hl
    exact ((hS_struct u huS).2.2.1 l hul).1
  have hnoSS : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := fun u hu v hv huv =>
    Finset.disjoint_left.mp hDisj hv (Finset.mem_biUnion.mpr ⟨u, hu, (G.mem_neighborFinset u v).mpr huv⟩)
  have hnoTT : ∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v := fun u hu v hv huv => by
    obtain ⟨a, haS, hau⟩ := Finset.mem_biUnion.mp hu
    have hvS : v ∈ S := ((hS_struct a haS).2.2.1 u hau).2 ((G.mem_neighborFinset u v).mpr huv)
    exact Finset.disjoint_left.mp hDisj hvS hv
  -- Double count edges between `S` and `T` to show `T.card = S.card`.
  have hTcard : T.card = k * (k - 1) + 1 := by
    have h1 : ∑ u ∈ S, G.degree u = ∑ l ∈ T, G.degree l := by
      have hL : ∑ u ∈ S, G.degree u = ∑ u ∈ S, ∑ l ∈ T, if G.Adj u l then 1 else 0 := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hsub : G.neighborFinset u ⊆ T := fun w hw => Finset.mem_biUnion.mpr ⟨u, hu, hw⟩
        calc G.degree u = (G.neighborFinset u).card := rfl
          _ = (T.filter (fun l => G.Adj u l)).card := by
              congr 1; ext l
              simp only [Finset.mem_filter, G.mem_neighborFinset]
              exact ⟨fun h => ⟨hsub ((G.mem_neighborFinset u l).mpr h), h⟩, fun h => h.2⟩
          _ = ∑ l ∈ T, if G.Adj u l then 1 else 0 := Finset.card_filter _ _
      have hR : ∑ l ∈ T, G.degree l = ∑ l ∈ T, ∑ u ∈ S, if G.Adj u l then 1 else 0 := by
        refine Finset.sum_congr rfl fun l hl => ?_
        obtain ⟨a, haS, hal⟩ := Finset.mem_biUnion.mp hl
        have hsub : G.neighborFinset l ⊆ S := ((hS_struct a haS).2.2.1 l hal).2
        calc G.degree l = (G.neighborFinset l).card := rfl
          _ = (S.filter (fun u => G.Adj u l)).card := by
              congr 1; ext u
              simp only [Finset.mem_filter, G.mem_neighborFinset]
              exact ⟨fun h => ⟨hsub ((G.mem_neighborFinset l u).mpr h), h.symm⟩,
                fun h => h.2.symm⟩
          _ = ∑ u ∈ S, if G.Adj u l then 1 else 0 := Finset.card_filter _ _
      rw [hL, hR, Finset.sum_comm]
    have hSsum : ∑ u ∈ S, G.degree u = S.card * k := by
      calc ∑ u ∈ S, G.degree u = ∑ _u ∈ S, k := Finset.sum_congr rfl fun u hu => (hS_struct u hu).1
        _ = S.card * k := by simp
    have hTsum : ∑ l ∈ T, G.degree l = T.card * k := by
      calc ∑ l ∈ T, G.degree l = ∑ _l ∈ T, k := Finset.sum_congr rfl fun l hl => hT_deg l hl
        _ = T.card * k := by simp
    have : S.card * k = T.card * k := by linarith
    have heq : T.card = S.card := (Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) this).symm
    rw [heq, hScard]
  have hVcard : Fintype.card V = 2 * (1 + k * (k - 1)) := by
    have h := Finset.card_union_of_disjoint hDisj
    rw [hST_univ, Finset.card_univ, hScard, hTcard] at h
    omega
  -- Instantiate Mathlib's `Configuration.ProjectivePlane ↥S ↥T`!
  let instMem : Membership ↥S ↥T := ⟨fun l p => G.Adj p.1 l.1⟩
  have hMem : ∀ (p : ↥S) (l : ↥T), (p ∈ l) ↔ G.Adj p.1 l.1 := fun _ _ => Iff.rfl
  have hNondeg : Configuration.Nondegenerate ↥S ↥T :=
    { exists_point := fun l => by
        have hlt : (G.neighborFinset l.1).card < S.card := by
          rw [← SimpleGraph.degree, hT_deg l.1 l.2, hScard]
          nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ k)]
        obtain ⟨p, hpS, hpN⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨⟨p, hpS⟩, fun hadj => hpN ((G.mem_neighborFinset l.1 p).mpr hadj.symm)⟩
      exists_line := fun p => by
        have hlt : (G.neighborFinset p.1).card < T.card := by
          rw [← SimpleGraph.degree, (hS_struct p.1 p.2).1, hTcard]
          nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ k)]
        obtain ⟨l, hlT, hlN⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨⟨l, hlT⟩, fun hadj => hlN ((G.mem_neighborFinset p.1 l).mpr hadj)⟩
      eq_or_eq := fun {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ => by
        by_cases hp : p₁ = p₂
        · exact Or.inl hp
        · right
          have hpne : p₁.1 ≠ p₂.1 := fun h => hp (Subtype.ext h)
          obtain ⟨w, _, hwuniq⟩ := hS_uniq p₁.1 p₁.2 p₂.1 p₂.2 hpne
          have h1 : l₁.1 = w := hwuniq l₁.1 ⟨h₁₁, h₂₁⟩
          have h2 : l₂.1 = w := hwuniq l₂.1 ⟨h₁₂, h₂₂⟩
          exact Subtype.ext (h1.trans h2.symm) }
  let instNondeg : Configuration.Nondegenerate ↥S ↥T := hNondeg
  have hHasLines : Configuration.HasLines ↥S ↥T :=
    { mkLine := fun {p₁ p₂} hp =>
        let hw := hS_uniq p₁.1 p₁.2 p₂.1 p₂.2 (fun h => hp (Subtype.ext h))
        let w := Classical.choose hw
        have hwspec : G.Adj p₁.1 w ∧ G.Adj p₂.1 w := (Classical.choose_spec hw).1
        ⟨w, Finset.mem_biUnion.mpr ⟨p₁.1, p₁.2, (G.mem_neighborFinset p₁.1 w).mpr hwspec.1⟩⟩
      mkLine_ax := fun {p₁ p₂} hp =>
        (Classical.choose_spec (hS_uniq p₁.1 p₁.2 p₂.1 p₂.2 (fun h => hp (Subtype.ext h)))).1 }
  let instHasLines : Configuration.HasLines ↥S ↥T := hHasLines
  have hcardST : Fintype.card ↥S = Fintype.card ↥T := by
    simp [hScard, hTcard]
  let instHasPoints : Configuration.HasPoints ↥S ↥T := Configuration.HasLines.hasPoints hcardST
  -- Build the non-collinear configuration `exists_config`.
  have hcfg : ∃ (p₁ p₂ p₃ : ↥S) (l₁ l₂ l₃ : ↥T),
      p₁ ∉ l₂ ∧ p₁ ∉ l₃ ∧ p₂ ∉ l₁ ∧ p₂ ∈ l₂ ∧ p₂ ∈ l₃ ∧ p₃ ∉ l₁ ∧ p₃ ∈ l₂ ∧ p₃ ∉ l₃ := by
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨l₂v, hl₂T⟩ := hTne
    let l₂ : ↥T := ⟨l₂v, hl₂T⟩
    have hl₂_card : 2 ≤ (G.neighborFinset l₂v).card := by
      rw [← SimpleGraph.degree, hT_deg l₂v hl₂T]; omega
    obtain ⟨p₂v, hp₂N, p₃v, hp₃N, hp₂₃⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset l₂v).card)
    obtain ⟨a, haS, hal₂⟩ := Finset.mem_biUnion.mp hl₂T
    have hNl₂_sub : G.neighborFinset l₂v ⊆ S := ((hS_struct a haS).2.2.1 l₂v hal₂).2
    let p₂ : ↥S := ⟨p₂v, hNl₂_sub hp₂N⟩
    let p₃ : ↥S := ⟨p₃v, hNl₂_sub hp₃N⟩
    have hp₂l₂ : p₂ ∈ l₂ := ((G.mem_neighborFinset l₂v p₂v).mp hp₂N).symm
    have hp₃l₂ : p₃ ∈ l₂ := ((G.mem_neighborFinset l₂v p₃v).mp hp₃N).symm
    have hp₂_card : 2 ≤ (G.neighborFinset p₂v).card := by
      rw [← SimpleGraph.degree, (hS_struct p₂v p₂.2).1]; omega
    have hl₂_in_Np₂ : l₂v ∈ G.neighborFinset p₂v := (G.mem_neighborFinset p₂v l₂v).mpr hp₂l₂
    have hex_l₃ : ((G.neighborFinset p₂v).erase l₂v).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hl₂_in_Np₂]; omega)
    obtain ⟨l₃v, hl₃e⟩ := hex_l₃
    have hl₃ne : l₃v ≠ l₂v := (Finset.mem_erase.mp hl₃e).1
    have hl₃N : l₃v ∈ G.neighborFinset p₂v := (Finset.mem_erase.mp hl₃e).2
    let l₃ : ↥T := ⟨l₃v, Finset.mem_biUnion.mpr ⟨p₂v, p₂.2, hl₃N⟩⟩
    have hp₂l₃ : p₂ ∈ l₃ := (G.mem_neighborFinset p₂v l₃v).mp hl₃N
    have hp₃_not_l₃ : p₃ ∉ l₃ := fun h => by
      rcases hNondeg.eq_or_eq hp₂l₂ hp₃l₂ hp₂l₃ h with heq | heq
      · exact hp₂₃ (congrArg Subtype.val heq)
      · exact hl₃ne (congrArg Subtype.val heq).symm
    -- Pick `p₁ ∈ S \ (N(l₂) ∪ N(l₃))`: union has size `≤ 2k - 1 < k(k-1) + 1 = |S|`.
    have hp₁_lt : (G.neighborFinset l₂v ∪ G.neighborFinset l₃v).card < S.card := by
      have h1 : (G.neighborFinset l₂v ∪ G.neighborFinset l₃v).card ≤
          (G.neighborFinset l₂v).card + (G.neighborFinset l₃v).card := Finset.card_union_le _ _
      rw [← SimpleGraph.degree, ← SimpleGraph.degree, hT_deg l₂v hl₂T, hT_deg l₃v l₃.2] at h1
      rw [hScard]
      have hk_sq : 2 * k < k * (k - 1) + 1 := by
        nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ k)]
      omega
    obtain ⟨p₁v, hp₁S, hp₁U⟩ := Finset.exists_mem_notMem_of_card_lt_card hp₁_lt
    let p₁ : ↥S := ⟨p₁v, hp₁S⟩
    have hp₁_not_l₂ : p₁ ∉ l₂ := fun h => hp₁U (Finset.mem_union_left _ ((G.mem_neighborFinset l₂v p₁v).mpr h.symm))
    have hp₁_not_l₃ : p₁ ∉ l₃ := fun h => hp₁U (Finset.mem_union_right _ ((G.mem_neighborFinset l₃v p₁v).mpr h.symm))
    -- Pick `l₁ ∈ T \ (N(p₂) ∪ N(p₃))`.
    have hl₁_lt : (G.neighborFinset p₂v ∪ G.neighborFinset p₃v).card < T.card := by
      have h1 : (G.neighborFinset p₂v ∪ G.neighborFinset p₃v).card ≤
          (G.neighborFinset p₂v).card + (G.neighborFinset p₃v).card := Finset.card_union_le _ _
      rw [← SimpleGraph.degree, ← SimpleGraph.degree, (hS_struct p₂v p₂.2).1,
        (hS_struct p₃v p₃.2).1] at h1
      rw [hTcard]
      have hk_sq : 2 * k < k * (k - 1) + 1 := by
        nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ k)]
      omega
    obtain ⟨l₁v, hl₁T, hl₁U⟩ := Finset.exists_mem_notMem_of_card_lt_card hl₁_lt
    let l₁ : ↥T := ⟨l₁v, hl₁T⟩
    have hp₂_not_l₁ : p₂ ∉ l₁ := fun h => hl₁U (Finset.mem_union_left _ ((G.mem_neighborFinset p₂v l₁v).mpr h))
    have hp₃_not_l₁ : p₃ ∉ l₁ := fun h => hl₁U (Finset.mem_union_right _ ((G.mem_neighborFinset p₃v l₁v).mpr h))
    exact ⟨p₁, p₂, p₃, l₁, l₂, l₃, hp₁_not_l₂, hp₁_not_l₃, hp₂_not_l₁, hp₂l₂, hp₂l₃,
      hp₃_not_l₁, hp₃l₂, hp₃_not_l₃⟩
  let instPP : Configuration.ProjectivePlane ↥S ↥T :=
    { instHasPoints, instHasLines with
      exists_config := hcfg }
  have horder : Configuration.ProjectivePlane.order ↥S ↥T = k - 1 := by
    obtain ⟨p₀, hp₀⟩ := hSne
    have hlc := Configuration.ProjectivePlane.lineCount_eq (P := ↥S) (L := ↥T) ⟨p₀, hp₀⟩
    have hcard_lc : Configuration.lineCount ↥T (⟨p₀, hp₀⟩ : ↥S) = k := by
      rw [Configuration.lineCount, Nat.card_eq_fintype_card]
      have hbij : Fintype.card { l : ↥T // (⟨p₀, hp₀⟩ : ↥S) ∈ l } =
          Fintype.card ↥(G.neighborFinset p₀) :=
        Fintype.card_congr
          { toFun := fun l => ⟨l.1.1, (G.mem_neighborFinset p₀ l.1.1).mpr l.2⟩
            invFun := fun w => ⟨⟨w.1, Finset.mem_biUnion.mpr ⟨p₀, hp₀, w.2⟩⟩,
              (G.mem_neighborFinset p₀ w.1).mp w.2⟩
            left_inv := fun l => by ext; rfl
            right_inv := fun w => by ext; rfl }
      rw [hbij, Fintype.card_coe, ← SimpleGraph.degree, (hS_struct p₀ hp₀).1]
    omega
  exact ⟨T, hDisj, hST_univ, hVcard, by omega, by omega, hnoSS, hnoTT,
    instMem, instPP, hMem, horder⟩

/-- **Headline Theorem 2 (Noise-Proof Projective-Plane Rigidity):**
    Let `G` be any connected finite simple graph of maximum degree `≤ k` (`k ≥ 3`), and let
    `N : NoisyTwoStepNet G` be ANY noisy two-step local network over arbitrary finite alphabets,
    arbitrary joint input distribution `P(X)`, and arbitrary independent stochastic Tick-1 and
    Tick-2 channels.

    If the passive two-step echo sum strictly crosses the Brooks threshold `k * (k - 1) * I(X ; Z)`,
    then `G` MUST be the bipartite incidence graph of a Mathlib `Configuration.ProjectivePlane`
    of order `k - 1` on `2 * (1 + k * (k - 1))` vertices! -/
theorem noisy_echo_threshold_forces_projective_plane
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k)
    (hconn : G.Connected) (hdeg : ∀ v : V, G.degree v ≤ k)
    (N : NoisyTwoStepNet G)
    (hcross : (k * (k - 1) : ℝ) * N.globalMI < ∑ i : V, N.localEcho i) :
    ∃ (S T : Finset V) (_ : Disjoint S T) (_ : S ∪ T = Finset.univ),
      Fintype.card V = 2 * (1 + k * (k - 1)) ∧
      S.card = 1 + k * (k - 1) ∧ T.card = 1 + k * (k - 1) ∧
      (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧
      (∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v) ∧
      ∃ (_ : Membership ↥S ↥T) (_ : Configuration.ProjectivePlane ↥S ↥T),
        (∀ (p : ↥S) (l : ↥T), (p ∈ l) ↔ G.Adj p.1 l.1) ∧
        Configuration.ProjectivePlane.order ↥S ↥T = k - 1 := by
  have hd_ge : 3 ≤ k * (k - 1) := by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hnotcol : ¬ (conflictGraph G).Colorable (k * (k - 1)) := by
    intro hcol
    have hle := N.noisy_coloring_echo_bound hcol
    have hcast : ((k * (k - 1) : ℕ) : ℝ) = (k * (k - 1) : ℝ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ k)]
      rfl
    rw [hcast] at hle
    linarith
  have hclique : ∃ S : Finset V, S.card = k * (k - 1) + 1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (conflictGraph G).Adj u v := by
    by_contra hnoK
    exact hnotcol (brooks_theorem (conflictGraph G) hd_ge
      (NoisyTwoStepNet.conflictGraph_degree_le G hdeg) hnoK)
  obtain ⟨S, hScard, hSclique⟩ := hclique
  obtain ⟨T, hDisj, hUnion, hrest⟩ :=
    clique_in_conflictGraph_forces_projective_plane G hk hconn hdeg S hScard hSclique
  exact ⟨S, T, hDisj, hUnion, hrest⟩

end SpectralAndProjectivePlane

/-! ## Section 4: Sharpness of the Brooks Threshold and Passive Noisy Topological Certification -/

section SharpnessAndNoisyCertification

/-- Uniform finite probability distribution on a nonempty finite type. -/
noncomputable def FinDist.uniform (α : Type*) [Fintype α] [Nonempty α] : FinDist α where
  p _ := (Fintype.card α : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact mul_inv_cancel₀ hpos

/-- Deterministic point-mass distribution on `Unit`. -/
noncomputable def FinDist.unit : FinDist Unit where
  p _ := 1
  nonneg _ := zero_le_one
  sum_one := by simp

/-- Bernoulli distribution on `Bool` putting mass `ε` on `true` and `1 - ε` on `false`. -/
noncomputable def FinDist.bernoulli (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : FinDist Bool where
  p b := if b then ε else 1 - ε
  nonneg b := by cases b <;> dsimp <;> linarith
  sum_one := by simp

private lemma zmod2_add_one_add_one (a : ZMod 2) : a + 1 + 1 = a := by revert a; decide
private lemma zmod2_eq_or_eq_add_one (a b : ZMod 2) : a = b ∨ a = b + 1 := by
  revert a b; decide
private lemma zmod2_ne_add_one (b : ZMod 2) : b ≠ b + 1 := by revert b; decide
private lemma zmod2_univ : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
private lemma zmod2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide
private lemma zmod2_card : Fintype.card (ZMod 2) = 2 := by decide
private lemma zmod2_two_nsmul (y : ZMod 2) : (2 : ℕ) • y = 0 := by revert y; decide

/-- Top-level bipartite vertex alphabets so `Fintype` / `DecidableEq` reduce definitionally on `Sum.inl`/`Sum.inr`. -/
@[reducible] private def bpAlpha {A B : Type} : A ⊕ B → Type
  | Sum.inl _ => ZMod 2
  | Sum.inr _ => Unit

@[reducible] private def bpGamma {A B : Type} : A ⊕ B → Type
  | Sum.inl _ => Option (ZMod 2)
  | Sum.inr _ => Unit

@[reducible] private def bpEps2 {A B : Type} : A ⊕ B → Type
  | Sum.inl _ => Bool
  | Sum.inr _ => Unit

private instance {A B : Type} (v : A ⊕ B) : Fintype (bpAlpha v) :=
  match v with | Sum.inl _ => inferInstanceAs (Fintype (ZMod 2)) | Sum.inr _ => inferInstanceAs (Fintype Unit)
private instance {A B : Type} (v : A ⊕ B) : DecidableEq (bpAlpha v) :=
  match v with | Sum.inl _ => inferInstanceAs (DecidableEq (ZMod 2)) | Sum.inr _ => inferInstanceAs (DecidableEq Unit)
private instance {A B : Type} (v : A ⊕ B) : Fintype (bpGamma v) :=
  match v with | Sum.inl _ => inferInstanceAs (Fintype (Option (ZMod 2))) | Sum.inr _ => inferInstanceAs (Fintype Unit)
private instance {A B : Type} (v : A ⊕ B) : DecidableEq (bpGamma v) :=
  match v with | Sum.inl _ => inferInstanceAs (DecidableEq (Option (ZMod 2))) | Sum.inr _ => inferInstanceAs (DecidableEq Unit)
private instance {A B : Type} (v : A ⊕ B) : Fintype (bpEps2 v) :=
  match v with | Sum.inl _ => inferInstanceAs (Fintype Bool) | Sum.inr _ => inferInstanceAs (Fintype Unit)
private instance {A B : Type} (v : A ⊕ B) : DecidableEq (bpEps2 v) :=
  match v with | Sum.inl _ => inferInstanceAs (DecidableEq Bool) | Sum.inr _ => inferInstanceAs (DecidableEq Unit)

private noncomputable def bpQx {A B : Type} : ∀ v : A ⊕ B, FinDist (bpAlpha v)
  | Sum.inl _ => FinDist.uniform (ZMod 2)
  | Sum.inr _ => FinDist.unit

private noncomputable def bpQe2 {A B : Type} (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∀ v : A ⊕ B, FinDist (bpEps2 v)
  | Sum.inl _ => FinDist.bernoulli ε h0 h1
  | Sum.inr _ => FinDist.unit

private lemma FinDist.prob_snd_eq_sum {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : FinDist Ω) (X : Ω → α) (Y : Ω → β) (b : β) :
    P.prob Y b = ∑ a : α, P.prob (fun ω => (X ω, Y ω)) (a, b) := by
  simp only [FinDist.prob, FinDist.map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (X ω)]
  · by_cases h : Y ω = b <;> simp [h]
  · intro a _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ (X ω)) h

private lemma projPlane_zmod2_parity_identity
    {P L : Type} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [Membership P L] [DecidableRel (fun (p : P) (l : L) => p ∈ l)]
    [Configuration.ProjectivePlane P L]
    (x : P → ZMod 2) (p : P) :
    let q := Configuration.ProjectivePlane.order P L
    (q • x p) + ∑ l ∈ Finset.univ.filter (fun l : L => p ∈ l),
      ∑ p' ∈ Finset.univ.filter (fun p' : P => p' ∈ l), x p' = ∑ p' : P, x p' := by
  classical
  intro q
  have hswap : (∑ l ∈ Finset.univ.filter (fun l : L => p ∈ l),
      ∑ p' ∈ Finset.univ.filter (fun p' : P => p' ∈ l), x p') =
      ∑ p' : P, ∑ l ∈ Finset.univ.filter (fun l : L => p ∈ l ∧ p' ∈ l), x p' := by
    have hL : (∑ l ∈ Finset.univ.filter (fun l : L => p ∈ l),
        ∑ p' ∈ Finset.univ.filter (fun p' : P => p' ∈ l), x p') =
        ∑ l : L, ∑ p' : P, if p ∈ l ∧ p' ∈ l then x p' else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hpl : p ∈ l
      · simp only [hpl, true_and, ↓reduceIte, Finset.sum_filter]
      · simp [hpl]
    have hR : (∑ p' : P, ∑ l ∈ Finset.univ.filter (fun l : L => p ∈ l ∧ p' ∈ l), x p') =
        ∑ p' : P, ∑ l : L, if p ∈ l ∧ p' ∈ l then x p' else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
    rw [hL, hR, Finset.sum_comm]
  rw [hswap]
  have hsplit := (Finset.add_sum_erase (s := (Finset.univ : Finset P))
    (f := fun p' => ∑ l ∈ Finset.univ.filter (fun l : L => p ∈ l ∧ p' ∈ l), x p') (Finset.mem_univ p)).symm
  rw [hsplit]
  have hdiag : (∑ l ∈ Finset.univ.filter (fun l : L => p ∈ l ∧ p ∈ l), x p) = (q + 1) • x p := by
    have hfilt : Finset.univ.filter (fun l : L => p ∈ l ∧ p ∈ l) =
        Finset.univ.filter (fun l : L => p ∈ l) := by ext l; simp
    rw [hfilt, Finset.sum_const]
    congr 1
    have hlc := Configuration.ProjectivePlane.lineCount_eq (P := P) (L := L) p
    rw [Configuration.lineCount, Nat.card_eq_fintype_card] at hlc
    have hcard : (Finset.univ.filter (fun l : L => p ∈ l)).card = Fintype.card { l : L // p ∈ l } :=
      (Fintype.card_subtype _).symm
    rw [hcard, hlc]
  have hoff : ∀ p' ∈ (Finset.univ : Finset P).erase p,
      (∑ l ∈ Finset.univ.filter (fun l : L => p ∈ l ∧ p' ∈ l), x p') = x p' := by
    intro p' hp'
    have hne : p ≠ p' := (Finset.mem_erase.mp hp').1.symm
    let l₀ : L := Configuration.HasLines.mkLine hne
    have hl₀ : p ∈ l₀ ∧ p' ∈ l₀ := Configuration.HasLines.mkLine_ax hne
    have hfilt : Finset.univ.filter (fun l : L => p ∈ l ∧ p' ∈ l) = {l₀} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        exact (Configuration.Nondegenerate.eq_or_eq h1 h2 hl₀.1 hl₀.2).resolve_left hne
      · rintro rfl; exact hl₀
    rw [hfilt, Finset.sum_singleton]
  rw [hdiag, Finset.sum_congr rfl hoff, ← add_assoc, ← add_nsmul]
  have hodd : (q + (q + 1)) • x p = x p := by
    have h2 : (q + (q + 1)) = 2 * q + 1 := by omega
    rw [h2, add_nsmul, one_nsmul, mul_nsmul, zmod2_two_nsmul, smul_zero, zero_add]
  rw [hodd, Finset.add_sum_erase _ _ (Finset.mem_univ p)]

/-- Exact closed-form local echo and global mutual information for a shared binary parity bit
    transmitted over independent `BEC(ε)` Tick-2 channels on an active vertex subset `P_act`. -/
private lemma parity_bec_echo_and_mi
    {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (P_act : Finset V) (hPne : P_act.Nonempty)
    (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (N : NoisyTwoStepNet G)
    (hα_act : ∀ v ∈ P_act, N.α v = ZMod 2)
    (_hα_inact : ∀ v ∉ P_act, Subsingleton (N.α v))
    (hPX : ∀ x : ∀ v : V, N.α v, N.PX.p x = ((2 : ℝ) ^ P_act.card)⁻¹)
    (_hε1 : ∀ v : V, Subsingleton (N.ε1 v))
    (hε2_act : ∀ v ∈ P_act, N.ε2 v = Bool)
    (_hε2_inact : ∀ v ∉ P_act, Subsingleton (N.ε2 v))
    (hPE2_act : ∀ (v : V) (hv : v ∈ P_act) (b : Bool),
      (N.PE2 v).p (cast (hε2_act v hv).symm b) = if b then ε else 1 - ε)
    (hγ_act : ∀ v ∈ P_act, N.γ v = Option (ZMod 2))
    (hγ_inact : ∀ v ∉ P_act, Subsingleton (N.γ v))
    (hZi_act : ∀ (v : V) (hv : v ∈ P_act) (ω : N.Space),
      cast (hγ_act v hv) (N.Zi v ω) =
        if cast (hε2_act v hv) (ω.2.2 v) then none
        else some (∑ p ∈ P_act.attach, cast (hα_act p.1 p.2) (ω.1 p.1))) :
    (∀ v ∈ P_act, N.localEcho v = (1 - ε) * Real.log 2) ∧
    (∀ v ∉ P_act, N.localEcho v = 0) ∧
    N.globalMI = (1 - ε ^ P_act.card) * Real.log 2 := by
  classical
  let S : N.Space → ZMod 2 := fun ω =>
    ∑ p ∈ P_act.attach, cast (hα_act p.1 p.2) (ω.1 p.1)
  have hnoise_sum : ∀ c : ℝ,
      ∑ e1 : (∀ v : V, N.ε1 v), ∑ e2 : (∀ v : V, N.ε2 v),
        c * ((FinDist.pi N.PE1).p e1 * (FinDist.pi N.PE2).p e2) = c := fun c => by
    calc ∑ e1 : (∀ v : V, N.ε1 v), ∑ e2 : (∀ v : V, N.ε2 v),
            c * ((FinDist.pi N.PE1).p e1 * (FinDist.pi N.PE2).p e2)
        = ∑ e1 : (∀ v : V, N.ε1 v),
            (c * (FinDist.pi N.PE1).p e1) * ∑ e2 : (∀ v : V, N.ε2 v), (FinDist.pi N.PE2).p e2 := by
          refine Finset.sum_congr rfl fun e1 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e2 _ => by ring
      _ = c * ∑ e1 : (∀ v : V, N.ε1 v), (FinDist.pi N.PE1).p e1 := by
          rw [(FinDist.pi N.PE2).sum_one]; simp [Finset.mul_sum]
      _ = c := by rw [(FinDist.pi N.PE1).sum_one, mul_one]
  -- Marginal of `S`: `P(S = b) = 1 / 2` for both `b : ZMod 2`.
  have hprobS : ∀ b : ZMod 2, N.dist.prob S b = 1 / 2 := by
    intro b
    obtain ⟨p₀, hp₀⟩ := hPne
    -- First marginalize out noise: `N.dist.prob S b = ∑ x, if S_x x = b then N.PX.p x else 0`.
    let Sx : (∀ v : V, N.α v) → ZMod 2 := fun x =>
      ∑ p ∈ P_act.attach, cast (hα_act p.1 p.2) (x p.1)
    have hmarg : N.dist.prob S b = ∑ x : ∀ v : V, N.α v, if Sx x = b then N.PX.p x else 0 := by
      simp only [FinDist.prob, FinDist.map, NoisyTwoStepNet.dist, FinDist.prod, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : Sx x = b
      · simp only [S, Sx, h, ↓reduceIte]
        exact hnoise_sum (N.PX.p x)
      · simp [S, Sx, h]
    rw [hmarg]
    -- Flip bit at `p₀` to establish an involution between `Sx x = 0` and `Sx x = 1`.
    let flip : (∀ v : V, N.α v) → (∀ v : V, N.α v) := fun x v =>
      if hv : v = p₀ then cast (hα_act v (hv ▸ hp₀)).symm (cast (hα_act v (hv ▸ hp₀)) (x v) + 1)
      else x v
    have hflip_inv : Function.Involutive flip := fun x => by
      funext v
      by_cases hv : v = p₀
      · subst hv
        simp only [flip, ↓reduceDIte, cast_cast, cast_eq, zmod2_add_one_add_one]
      · simp [flip, hv]
    have hflip_S : ∀ x, Sx (flip x) = Sx x + 1 := fun x => by
      dsimp only [Sx]
      have hp₀att : (⟨p₀, hp₀⟩ : {p // p ∈ P_act}) ∈ P_act.attach := Finset.mem_attach _ _
      rw [← Finset.add_sum_erase _ _ hp₀att, ← Finset.add_sum_erase _ _ hp₀att]
      have hhead : cast (hα_act p₀ hp₀) (flip x p₀) = cast (hα_act p₀ hp₀) (x p₀) + 1 := by
        simp [flip]
      have htail : ∀ p ∈ P_act.attach.erase ⟨p₀, hp₀⟩,
          cast (hα_act p.1 p.2) (flip x p.1) = cast (hα_act p.1 p.2) (x p.1) := by
        intro p hp
        have hne : p.1 ≠ p₀ := fun h => (Finset.mem_erase.mp hp).1 (Subtype.ext h)
        simp [flip, hne]
      rw [hhead, Finset.sum_congr rfl htail]
      ring
    have hsum_eq : (∑ x : ∀ v : V, N.α v, if Sx x = b then N.PX.p x else 0) =
        ∑ x : ∀ v : V, N.α v, if Sx x = b + 1 then N.PX.p x else 0 := by
      refine Fintype.sum_equiv hflip_inv.toPerm _ _ fun x => ?_
      simp only [Function.Involutive.coe_toPerm, hPX, hflip_S]
      have hiff : Sx x + 1 = b + 1 ↔ Sx x = b := add_right_cancel_iff
      by_cases h : Sx x = b
      · simp [h]
      · have h' : Sx x + 1 ≠ b + 1 := fun hc => h (hiff.mp hc)
        simp [h, h']
    have htot : (∑ x : ∀ v : V, N.α v, if Sx x = b then N.PX.p x else 0) +
        (∑ x : ∀ v : V, N.α v, if Sx x = b + 1 then N.PX.p x else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hall : ∀ x : ∀ v : V, N.α v,
          (if Sx x = b then N.PX.p x else 0) + (if Sx x = b + 1 then N.PX.p x else 0) = N.PX.p x := by
        intro x
        have hcases := zmod2_eq_or_eq_add_one (Sx x) b
        have hne := zmod2_ne_add_one b
        rcases hcases with h | h
        · simp [h, hne]
        · simp [h, hne.symm]
      rw [Finset.sum_congr rfl (fun x _ => hall x), N.PX.sum_one]
    linarith
  have hHS : N.dist.H S = Real.log 2 := by
    change ∑ b : ZMod 2, Real.negMulLog (N.dist.prob S b) = Real.log 2
    rw [zmod2_univ, Finset.sum_pair zmod2_zero_ne_one, hprobS 0, hprobS 1]
    simp only [Real.negMulLog, one_div, Real.log_inv]
    ring
  -- Helper: joint probability of `(X = x, E2_act = e)` is `N.PX.p x * ∏ p ∈ P_act, PE2(e p)`.
  let E2act : N.Space → (∀ p : ↥P_act, Bool) := fun ω p => cast (hε2_act p.1 p.2) (ω.2.2 p.1)
  have hprob_X_E2 : ∀ (x : ∀ v : V, N.α v) (e : ∀ p : ↥P_act, Bool),
      N.dist.prob (fun ω => (ω.1, E2act ω)) (x, e) =
        N.PX.p x * ∏ p : ↥P_act, if e p then ε else 1 - ε := by
    intro x e
    simp only [FinDist.prob, FinDist.map, NoisyTwoStepNet.dist, FinDist.prod, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · simp only [Prod.mk.injEq, true_and]
      have hsum1 : (∑ e1 : ∀ v, N.ε1 v, ∑ e2 : ∀ v, N.ε2 v,
          if (fun p : ↥P_act => cast (hε2_act p.1 p.2) (e2 p.1)) = e then
            N.PX.p x * ((FinDist.pi N.PE1).p e1 * (FinDist.pi N.PE2).p e2) else 0) =
          N.PX.p x * ((∑ e1 : ∀ v, N.ε1 v, (FinDist.pi N.PE1).p e1) *
            ∑ e2 : ∀ v, N.ε2 v, if (fun p : ↥P_act => cast (hε2_act p.1 p.2) (e2 p.1)) = e then
              (FinDist.pi N.PE2).p e2 else 0) := by
        calc (∑ e1 : (∀ v, N.ε1 v), ∑ e2 : (∀ v, N.ε2 v),
                if (fun p : ↥P_act => cast (hε2_act p.1 p.2) (e2 p.1)) = e then
                  N.PX.p x * ((FinDist.pi N.PE1).p e1 * (FinDist.pi N.PE2).p e2) else 0)
            = ∑ e1 : (∀ v, N.ε1 v), (N.PX.p x * (FinDist.pi N.PE1).p e1) *
                ∑ e2 : (∀ v, N.ε2 v), if (fun p : ↥P_act => cast (hε2_act p.1 p.2) (e2 p.1)) = e then
                  (FinDist.pi N.PE2).p e2 else 0 := by
              refine Finset.sum_congr rfl fun e1 _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e2 _ => by split_ifs <;> ring
          _ = (∑ e1 : (∀ v, N.ε1 v), N.PX.p x * (FinDist.pi N.PE1).p e1) *
                ∑ e2 : (∀ v, N.ε2 v), if (fun p : ↥P_act => cast (hε2_act p.1 p.2) (e2 p.1)) = e then
                  (FinDist.pi N.PE2).p e2 else 0 := (Finset.sum_mul _ _ _).symm
          _ = N.PX.p x * ((∑ e1 : (∀ v, N.ε1 v), (FinDist.pi N.PE1).p e1) *
                ∑ e2 : (∀ v, N.ε2 v), if (fun p : ↥P_act => cast (hε2_act p.1 p.2) (e2 p.1)) = e then
                  (FinDist.pi N.PE2).p e2 else 0) := by
              rw [← Finset.mul_sum, mul_assoc]
      change (∑ e1 : ∀ v, N.ε1 v, ∑ e2 : ∀ v, N.ε2 v,
          if (fun p : ↥P_act => cast (hε2_act p.1 p.2) (e2 p.1)) = e then
            N.PX.p x * ((FinDist.pi N.PE1).p e1 * (FinDist.pi N.PE2).p e2) else 0) = _
      rw [hsum1, (FinDist.pi N.PE1).sum_one, one_mul]
      congr 1
      -- Marginalize `FinDist.pi N.PE2` onto `P_act`.
      let R : Finset V := P_actᶜ
      let eqv : (∀ v : V, N.ε2 v) ≃ (∀ p : ↥P_act, N.ε2 p.1) × (∀ p : ↥R, N.ε2 p.1) :=
        { toFun := fun f => (fun p => f p.1, fun p => f p.1)
          invFun := fun fg v => if hv : v ∈ P_act then fg.1 ⟨v, hv⟩ else fg.2 ⟨v, Finset.mem_compl.mpr hv⟩
          left_inv := fun f => by funext v; by_cases hv : v ∈ P_act <;> simp [hv]
          right_inv := fun ⟨f1, f2⟩ => by
            ext ⟨v, hv⟩
            · simp [hv]
            · have hnv : v ∉ P_act := Finset.mem_compl.mp hv
              simp [hnv] }
      have hfactor : ∀ f : ∀ v : V, N.ε2 v,
          (FinDist.pi N.PE2).p f =
            (∏ p : ↥P_act, (N.PE2 p.1).p (f p.1)) * ∏ p : ↥R, (N.PE2 p.1).p (f p.1) := fun f => by
        change (∏ v : V, (N.PE2 v).p (f v)) = _
        have h1' : (∏ p : ↥P_act, (N.PE2 p.1).p (f p.1)) = ∏ v ∈ P_act, (N.PE2 v).p (f v) :=
          Finset.prod_coe_sort P_act (fun v => (N.PE2 v).p (f v))
        have h2' : (∏ p : ↥R, (N.PE2 p.1).p (f p.1)) = ∏ v ∈ P_actᶜ, (N.PE2 v).p (f v) :=
          Finset.prod_coe_sort R (fun v => (N.PE2 v).p (f v))
        rw [h1', h2']
        exact (Finset.prod_mul_prod_compl P_act (fun v => (N.PE2 v).p (f v))).symm
      rw [Fintype.sum_equiv eqv _ (fun fg =>
          if (fun p : ↥P_act => cast (hε2_act p.1 p.2) (fg.1 p)) = e then
            (∏ p : ↥P_act, (N.PE2 p.1).p (fg.1 p)) * ∏ p : ↥R, (N.PE2 p.1).p (fg.2 p) else 0)
        (fun f => by rw [hfactor f]; rfl)]
      rw [Fintype.sum_prod_type]
      let e' : ∀ p : ↥P_act, N.ε2 p.1 := fun p => cast (hε2_act p.1 p.2).symm (e p)
      rw [Finset.sum_eq_single e']
      · have heq : (fun p : ↥P_act => cast (hε2_act p.1 p.2) (e' p)) = e := by
          funext p; simp [e']
        simp only [heq, ↓reduceIte, ← Finset.mul_sum]
        have hRone : ∑ f2 : ∀ p : ↥R, N.ε2 p.1, ∏ p : ↥R, (N.PE2 p.1).p (f2 p) = 1 :=
          (FinDist.pi (fun p : ↥R => N.PE2 p.1)).sum_one
        rw [hRone, mul_one]
        refine Finset.prod_congr rfl fun p _ => hPE2_act p.1 p.2 (e p)
      · intro f1 _ hne
        have hne' : (fun p : ↥P_act => cast (hε2_act p.1 p.2) (f1 p)) ≠ e := by
          intro h; apply hne; funext p
          have hp := congrFun h p
          simpa [e'] using congrArg (cast (hε2_act p.1 p.2).symm) hp
        exact Finset.sum_eq_zero fun _ _ => by simp [hne']
      · intro h; exact absurd (Finset.mem_univ e') h
    · intro x' _ hne
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ x) h
  -- Joint probability of `(S = b, E2_act = e)` is `(1/2) * ∏ p, PE2(e p)` (since `S ⊥ E2_act`!).
  have hprob_S_E2 : ∀ (b : ZMod 2) (e : ∀ p : ↥P_act, Bool),
      N.dist.prob (fun ω => (S ω, E2act ω)) (b, e) =
        (1 / 2) * ∏ p : ↥P_act, if e p then ε else 1 - ε := by
    intro b e
    let Sx : (∀ v : V, N.α v) → ZMod 2 := fun x =>
      ∑ p ∈ P_act.attach, cast (hα_act p.1 p.2) (x p.1)
    have hsplit : N.dist.prob (fun ω => (S ω, E2act ω)) (b, e) =
        ∑ x : ∀ v : V, N.α v, if Sx x = b then N.dist.prob (fun ω => (ω.1, E2act ω)) (x, e) else 0 := by
      simp only [FinDist.prob, FinDist.map]
      have hmv : ∀ x : ∀ v : V, N.α v,
          (if Sx x = b then ∑ ω : N.Space, if (ω.1, E2act ω) = (x, e) then N.dist.p ω else 0 else 0) =
          ∑ ω : N.Space, if Sx x = b then (if (ω.1, E2act ω) = (x, e) then N.dist.p ω else 0) else 0 :=
        fun x => by split_ifs <;> simp
      simp_rw [hmv]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single ω.1]
      · by_cases h1 : Sx ω.1 = b <;> by_cases h2 : E2act ω = e <;> simp [S, Sx, h1, h2]
      · intro x _ hne
        split_ifs with h1 h2
        · exact absurd (Prod.mk.inj h2).1 hne.symm
        · rfl
        · rfl
      · intro h; exact absurd (Finset.mem_univ ω.1) h
    rw [hsplit]
    have hsumPX : (∑ x : ∀ v : V, N.α v, if Sx x = b then N.PX.p x else 0) = 1 / 2 := by
      rw [← hprobS b]
      simp only [FinDist.prob, FinDist.map, NoisyTwoStepNet.dist, FinDist.prod, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : Sx x = b
      · simp only [S, Sx, h, ↓reduceIte]; exact (hnoise_sum (N.PX.p x)).symm
      · simp [S, Sx, h]
    calc (∑ x : (∀ v : V, N.α v), if Sx x = b then N.dist.prob (fun ω => (ω.1, E2act ω)) (x, e) else 0)
        = ∑ x : (∀ v : V, N.α v), if Sx x = b then
            N.PX.p x * (∏ p : ↥P_act, if e p then ε else 1 - ε) else 0 :=
          Finset.sum_congr rfl fun x _ => by split_ifs; exact hprob_X_E2 x e; rfl
      _ = (∑ x : (∀ v : V, N.α v), if Sx x = b then N.PX.p x else 0) *
            (∏ p : ↥P_act, if e p then ε else 1 - ε) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
      _ = (1 / 2) * ∏ p : ↥P_act, if e p then ε else 1 - ε := by rw [hsumPX]
  -- Helper: compute `globalMI = I(X ; Z) = I(S ; Z) = H(S) - H(S | Z) = (1 - ε ^ |P_act|) * log 2`.
  have hglobal : N.globalMI = (1 - ε ^ P_act.card) * Real.log 2 := by
    -- Observe `N.Z` is injectively equivalent to `Zact : N.Space → (∀ p : ↥P_act, Option (ZMod 2))`
    -- given by `Zact ω p = if E2act ω p then none else some (S ω)`.
    let Zact : N.Space → (∀ p : ↥P_act, Option (ZMod 2)) :=
      fun ω p => if E2act ω p then none else some (S ω)
    have hMI_Z_Zact : N.globalMI = N.dist.MI N.X Zact := by
      let toAct : (∀ v : V, N.γ v) → (∀ p : ↥P_act, Option (ZMod 2)) :=
        fun z p => cast (hγ_act p.1 p.2) (z p.1)
      have htoAct_inj : Function.Injective toAct := by
        intro z₁ z₂ h
        funext v
        by_cases hv : v ∈ P_act
        · have hp := congrFun h ⟨v, hv⟩
          simpa [toAct] using congrArg (cast (hγ_act v hv).symm) hp
        · have := hγ_inact v hv
          exact Subsingleton.elim _ _
      have hcomp : Zact = toAct ∘ N.Z := by
        funext ω p
        simp only [Function.comp_def, toAct, Zact, E2act, S]
        exact (hZi_act p.1 p.2 ω).symm
      rw [NoisyTwoStepNet.globalMI, hcomp]
      simp only [FinDist.MI]
      rw [N.dist.H_comp_injective N.Z toAct htoAct_inj]
      have hpair_inj : Function.Injective (fun p : (∀ v, N.α v) × (∀ v, N.γ v) => (p.1, toAct p.2)) :=
        fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => Prod.ext (Prod.mk.inj h).1 (htoAct_inj (Prod.mk.inj h).2)
      have hpair := N.dist.H_comp_injective (fun ω => (N.X ω, N.Z ω))
        (fun p : (∀ v, N.α v) × (∀ v, N.γ v) => (p.1, toAct p.2)) hpair_inj
      simpa [Function.comp_def] using congrArg (fun t => N.dist.H N.X + N.dist.H N.Z - t) hpair.symm
    -- Show `N.dist.MI N.X Zact = N.dist.MI S Zact` because `Zact` depends on `X` only through `S`.
    have hH_Zact_given_X : N.dist.H_cond Zact N.X = N.dist.H_cond Zact S := by
      -- Both equal `H(Zact | S)` because `(Zact ⊥ X) | S` (i.e., `CMI X Zact S = 0`).
      have hcmi0 : N.dist.CMI N.X Zact S = 0 := by
        rw [FinDist.CMI_eq_zero_iff]
        intro x z b
        -- Define `e_of z : ↥P_act → Bool := fun p => (z p).isNone`.
        let ez : ∀ p : ↥P_act, Bool := fun p => (z p).isNone
        by_cases hcompat : ∀ p : ↥P_act, z p = if ez p then none else some b
        · have hZeq : ∀ ω : N.Space, S ω = b → (Zact ω = z ↔ E2act ω = ez) := by
            intro ω hSb
            constructor
            · intro h
              funext p
              have hp := congrFun h p
              dsimp only [Zact] at hp
              rw [hSb] at hp
              dsimp only [ez]
              rw [← hp]
              cases E2act ω p <;> rfl
            · intro h
              funext p
              rw [hcompat p, ← h]
              dsimp only [Zact]
              rw [hSb]
          have hpXZ : N.dist.prob (fun ω => (N.X ω, (Zact ω, S ω))) (x, (z, b)) =
              if (∑ p ∈ P_act.attach, cast (hα_act p.1 p.2) (x p.1)) = b then
                N.PX.p x * ∏ p : ↥P_act, if ez p then ε else 1 - ε else 0 := by
            by_cases hxb : (∑ p ∈ P_act.attach, cast (hα_act p.1 p.2) (x p.1)) = b
            · simp only [hxb, ↓reduceIte]
              rw [← hprob_X_E2 x ez]
              simp only [FinDist.prob, FinDist.map]
              refine Finset.sum_congr rfl fun ω _ => ?_
              by_cases hx : ω.1 = x
              · have hSω : S ω = b := by dsimp only [S]; rw [hx]; exact hxb
                have hiff := hZeq ω hSω
                by_cases hE : E2act ω = ez
                · simp [NoisyTwoStepNet.X, hx, hSω, hE, hiff.mpr hE]
                · have hZne : Zact ω ≠ z := fun h => hE (hiff.mp h)
                  simp [NoisyTwoStepNet.X, hx, hSω, hE, hZne]
              · simp [NoisyTwoStepNet.X, hx]
            · simp only [hxb, ↓reduceIte]
              simp only [FinDist.prob, FinDist.map]
              refine Finset.sum_eq_zero fun ω _ => ?_
              split_ifs with h
              · exfalso
                have hx := (Prod.mk.inj h).1
                have hb := (Prod.mk.inj (Prod.mk.inj h).2).2
                dsimp only [NoisyTwoStepNet.X] at hx
                dsimp only [S] at hb
                rw [hx] at hb
                exact hxb hb
              · rfl
          have hpX : N.dist.prob (fun ω => (N.X ω, S ω)) (x, b) =
              if (∑ p ∈ P_act.attach, cast (hα_act p.1 p.2) (x p.1)) = b then N.PX.p x else 0 := by
            simp only [FinDist.prob, FinDist.map, NoisyTwoStepNet.dist, FinDist.prod, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single x]
            · by_cases hxb : (∑ p ∈ P_act.attach, cast (hα_act p.1 p.2) (x p.1)) = b
              · simp only [NoisyTwoStepNet.X, S, hxb, ↓reduceIte]
                exact hnoise_sum (N.PX.p x)
              · simp [NoisyTwoStepNet.X, S, hxb]
            · intro x' _ hne
              exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
                simp [NoisyTwoStepNet.X, hne]
            · intro h; exact absurd (Finset.mem_univ x) h
          have hpZ : N.dist.prob (fun ω => (Zact ω, S ω)) (z, b) =
              (1 / 2) * ∏ p : ↥P_act, if ez p then ε else 1 - ε := by
            rw [← hprob_S_E2 b ez]
            simp only [FinDist.prob, FinDist.map]
            refine Finset.sum_congr rfl fun ω _ => ?_
            by_cases hSω : S ω = b
            · have hiff := hZeq ω hSω
              by_cases hE : E2act ω = ez
              · simp [hSω, hE, hiff.mpr hE]
              · have hZne : Zact ω ≠ z := fun h => hE (hiff.mp h)
                simp [hSω, hE, hZne]
            · simp [hSω]
          rw [hpXZ, hpX, hpZ, hprobS b]
          split_ifs <;> ring
        · -- `z` is incompatible with `S = b`, so both `P(X=x, Zact=z, S=b) = 0` and `P(Zact=z, S=b) = 0`.
          have hzero1 : N.dist.prob (fun ω => (N.X ω, (Zact ω, S ω))) (x, (z, b)) = 0 := by
            simp only [FinDist.prob, FinDist.map]
            refine Finset.sum_eq_zero fun ω _ => ?_
            split_ifs with h
            · exfalso; apply hcompat; intro p
              have hZ := (Prod.mk.inj (Prod.mk.inj h).2).1
              have hSb := (Prod.mk.inj (Prod.mk.inj h).2).2
              have hp := congrFun hZ p
              dsimp only [Zact] at hp
              rw [hSb] at hp
              cases hE : E2act ω p <;> simp [hE] at hp <;> simp [ez, ← hp]
            · rfl
          have hzero2 : N.dist.prob (fun ω => (Zact ω, S ω)) (z, b) = 0 := by
            simp only [FinDist.prob, FinDist.map]
            refine Finset.sum_eq_zero fun ω _ => ?_
            split_ifs with h
            · exfalso; apply hcompat; intro p
              have hZ := (Prod.mk.inj h).1
              have hSb := (Prod.mk.inj h).2
              have hp := congrFun hZ p
              dsimp only [Zact] at hp
              rw [hSb] at hp
              cases hE : E2act ω p <;> simp [hE] at hp <;> simp [ez, ← hp]
            · rfl
          rw [hzero1, hzero2]; ring
      -- From `CMI X Zact S = 0`, we get `H_cond Zact (X, S) = H_cond Zact S`, and `H_cond Zact (X, S) = H_cond Zact X`.
      have hXS : N.dist.H_cond Zact (fun ω => (N.X ω, S ω)) = N.dist.H_cond Zact N.X := by
        let Sx : (∀ v : V, N.α v) → ZMod 2 := fun x =>
          ∑ p ∈ P_act.attach, cast (hα_act p.1 p.2) (x p.1)
        let e : (∀ v : V, N.α v) → (∀ v : V, N.α v) × ZMod 2 := fun x => (x, Sx x)
        have he : Function.Injective e := fun a b h => (Prod.mk.inj h).1
        simp only [FinDist.H_cond]
        have h1 : N.dist.H (fun ω => (N.X ω, S ω)) = N.dist.H N.X := by
          simpa [e, S, Sx, NoisyTwoStepNet.X, Function.comp_def] using N.dist.H_comp_injective N.X e he
        let e2 : (∀ p : ↥P_act, Option (ZMod 2)) × (∀ v : V, N.α v) →
            (∀ p : ↥P_act, Option (ZMod 2)) × ((∀ v : V, N.α v) × ZMod 2) :=
          fun q => (q.1, e q.2)
        have he2 : Function.Injective e2 := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h =>
          Prod.ext (Prod.mk.inj h).1 (he (Prod.mk.inj h).2)
        have h2 : N.dist.H (fun ω => (Zact ω, (N.X ω, S ω))) = N.dist.H (fun ω => (Zact ω, N.X ω)) := by
          simpa [e2, e, S, Sx, NoisyTwoStepNet.X, Function.comp_def] using
            N.dist.H_comp_injective (fun ω => (Zact ω, N.X ω)) e2 he2
        rw [h1, h2]
      have hCMI_eq : N.dist.CMI N.X Zact S =
          N.dist.H_cond Zact S - N.dist.H_cond Zact (fun ω => (N.X ω, S ω)) := by
        simp only [FinDist.CMI, FinDist.H_cond]
        have htriple : N.dist.H (fun ω => (N.X ω, (Zact ω, S ω))) =
            N.dist.H (fun ω => (Zact ω, (N.X ω, S ω))) := by
          let sw : (∀ v, N.α v) × ((∀ p : ↥P_act, Option (ZMod 2)) × ZMod 2) ≃
              (∀ p : ↥P_act, Option (ZMod 2)) × ((∀ v, N.α v) × ZMod 2) :=
            { toFun := fun q => (q.2.1, (q.1, q.2.2))
              invFun := fun q => (q.2.1, (q.1, q.2.2))
              left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
              right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
          have hc := (N.dist.H_comp_injective (fun ω => (N.X ω, (Zact ω, S ω))) sw sw.injective).symm
          convert hc using 2
          rfl
        rw [htriple]
        ring
      rw [hXS] at hCMI_eq
      linarith
    have hMI_eq_S : N.dist.MI N.X Zact = N.dist.H S - N.dist.H_cond S Zact := by
      have h1 : N.dist.MI N.X Zact = N.dist.H Zact - N.dist.H_cond Zact N.X := by
        simp only [FinDist.MI, FinDist.H_cond]; rw [N.dist.H_pair_swap Zact N.X]; ring
      have h2 : N.dist.H Zact - N.dist.H_cond Zact S = N.dist.H S - N.dist.H_cond S Zact := by
        simp only [FinDist.H_cond]; rw [N.dist.H_pair_swap Zact S]; ring
      rw [h1, hH_Zact_given_X, h2]
    -- Compute `H_cond S Zact = ε ^ P_act.card * log 2` directly from `H_cond = H(S, Zact) - H(Zact)`.
    let allNone : ∀ p : ↥P_act, Option (ZMod 2) := fun _ => none
    have hH_S_given_Zact : N.dist.H_cond S Zact = ε ^ P_act.card * Real.log 2 := by
      change (∑ x : ZMod 2 × (∀ p : ↥P_act, Option (ZMod 2)),
          Real.negMulLog (N.dist.prob (fun ω => (S ω, Zact ω)) x)) -
        (∑ z : (∀ p : ↥P_act, Option (ZMod 2)), Real.negMulLog (N.dist.prob Zact z)) = _
      rw [Fintype.sum_prod_type_right]
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single allNone]
      · -- At `z = allNone`, `P(S = b, Zact = allNone) = (1/2) * ε^|P_act|` and `P(Zact = allNone) = ε^|P_act|`.
        have hp_all : ∀ b : ZMod 2,
            N.dist.prob (fun ω => (S ω, Zact ω)) (b, allNone) = (1 / 2) * ε ^ P_act.card := by
          intro b
          have heq : N.dist.prob (fun ω => (S ω, Zact ω)) (b, allNone) =
              N.dist.prob (fun ω => (S ω, E2act ω)) (b, fun _ => true) := by
            simp only [FinDist.prob, FinDist.map]
            refine Finset.sum_congr rfl fun ω _ => ?_
            have hiff : Zact ω = allNone ↔ E2act ω = fun _ => true := by
              constructor
              · intro h; funext p
                have hp := congrFun h p
                dsimp only [Zact, allNone] at hp
                cases hE : E2act ω p <;> simp [hE] at hp ⊢
              · intro h; funext p
                dsimp only [Zact, allNone]
                rw [congrFun h p]; rfl
            by_cases h1' : S ω = b <;> by_cases h2' : E2act ω = fun _ => true
            · simp [h1', h2', hiff.mpr h2']
            · have hZne : Zact ω ≠ allNone := fun h => h2' (hiff.mp h)
              simp [h1', h2', hZne]
            · simp [h1']
            · simp [h1']
          rw [heq, hprob_S_E2 b (fun _ => true)]
          simp
        have hp_marg : N.dist.prob Zact allNone = ε ^ P_act.card := by
          rw [N.dist.prob_snd_eq_sum S Zact allNone, zmod2_univ, Finset.sum_pair zmod2_zero_ne_one,
            hp_all 0, hp_all 1]
          ring
        rw [zmod2_univ, Finset.sum_pair zmod2_zero_ne_one, hp_all 0, hp_all 1, hp_marg]
        by_cases hε0 : ε = 0
        · have hpos : 0 < P_act.card := Finset.card_pos.mpr hPne
          have hpow0 : ε ^ P_act.card = 0 := by rw [hε0, zero_pow (by omega)]
          simp [hpow0, Real.negMulLog]
        · have hεpos : 0 < ε := lt_of_le_of_ne h0 (Ne.symm hε0)
          have hpow_pos : 0 < ε ^ P_act.card := pow_pos hεpos _
          simp only [Real.negMulLog]
          rw [Real.log_mul (by norm_num) hpow_pos.ne', one_div, Real.log_inv]
          ring
      · -- For `z ≠ allNone`, there is at most ONE `b : ZMod 2` with `P(S = b, Zact = z) > 0`, so the difference is `0`.
        intro z _ hz_ne
        have hex : ∃ p : ↥P_act, z p ≠ none := by
          by_contra hall; push Not at hall
          exact hz_ne (funext hall)
        obtain ⟨p₁, hp₁⟩ := hex
        cases hzp : z p₁ with
        | none => exact absurd hzp hp₁
        | some b₀ =>
          have hzero : ∀ b : ZMod 2, b ≠ b₀ → N.dist.prob (fun ω => (S ω, Zact ω)) (b, z) = 0 := by
            intro b hbne
            simp only [FinDist.prob, FinDist.map]
            refine Finset.sum_eq_zero fun ω _ => ?_
            split_ifs with h
            · exfalso
              have hSb := (Prod.mk.inj h).1
              have hZz := (Prod.mk.inj h).2
              have hp1 := congrFun hZz p₁
              dsimp only [Zact] at hp1
              rw [hSb, hzp] at hp1
              cases hE : E2act ω p₁ <;> simp [hE] at hp1
              exact hbne hp1
            · rfl
          have hmarg_z : N.dist.prob Zact z = N.dist.prob (fun ω => (S ω, Zact ω)) (b₀, z) := by
            rw [N.dist.prob_snd_eq_sum S Zact z]
            rw [Finset.sum_eq_single b₀]
            · intro b _ hne; exact hzero b hne
            · intro h; exact absurd (Finset.mem_univ b₀) h
          rw [Finset.sum_eq_single b₀]
          · rw [hmarg_z, sub_self]
          · intro b _ hne; rw [hzero b hne]; simp [Real.negMulLog]
          · intro h; exact absurd (Finset.mem_univ b₀) h
      · intro h; exact absurd (Finset.mem_univ allNone) h
    rw [hMI_Z_Zact, hMI_eq_S, hHS, hH_S_given_Zact]
    ring
  -- Inactive vertices have `Subsingleton (N.γ v)`, hence `localEcho v = 0`.
  have hinact : ∀ v ∉ P_act, N.localEcho v = 0 := by
    intro v hnv
    have hsub : Subsingleton (N.γ v) := hγ_inact v hnv
    rw [N.localEcho_eq_sub v]
    have hH0 : ∀ {β : Type} [Fintype β] [DecidableEq β] (Y : N.Space → β),
        N.dist.H_cond (N.Zi v) Y = 0 := by
      intro β _ _ Y
      simp only [FinDist.H_cond]
      have hne_sp : Nonempty N.Space := by
        by_contra hne
        have : ∑ ω : N.Space, N.dist.p ω = 0 := Finset.sum_eq_zero fun ω _ => absurd ⟨ω⟩ hne
        linarith [N.dist.sum_one]
      let g0 : N.γ v := N.Zi v (Classical.choice hne_sp)
      have hconst : ∀ ω : N.Space, N.Zi v ω = g0 := fun ω => hsub.elim _ _
      let e : β → N.γ v × β := fun y => (g0, y)
      have he : Function.Injective e := fun a b h => (Prod.mk.inj h).2
      have hpair : (fun ω => (N.Zi v ω, Y ω)) = e ∘ Y := by
        funext ω; simp [e, hconst ω]
      have hc := N.dist.H_comp_injective Y e he
      have hEq : N.dist.H (fun ω => (N.Zi v ω, Y ω)) = N.dist.H Y := by
        rw [hpair]; convert hc using 2
      rw [hEq, sub_self]
    have h1' : N.dist.H_cond (N.Zi v) (N.Xminus v) = 0 := by
      convert hH0 (N.Xminus v) using 2
    have h2' : N.dist.H_cond (N.Zi v) N.X = 0 := by
      convert hH0 N.X using 2
    rw [h1', h2', sub_self]
  -- Active vertices `v ∈ P_act`: `localEcho v = (1 - ε) * log 2`.
  have hact : ∀ v ∈ P_act, N.localEcho v = (1 - ε) * Real.log 2 := by
    intro v hv
    have hloc : N.localEcho v =
        N.dist.H_cond (N.Xi v) (N.Xminus v) -
          N.dist.H_cond (N.Xi v) (fun ω => (N.Zi v ω, N.Xminus v ω)) := by
      simp only [NoisyTwoStepNet.localEcho, FinDist.CMI, FinDist.H_cond]
    let Xv : N.Space → ZMod 2 := fun ω => cast (hα_act v hv) (ω.1 v)
    let Zv : N.Space → Option (ZMod 2) := fun ω => if E2act ω ⟨v, hv⟩ then none else some (S ω)
    have hH1 : N.dist.H_cond (N.Xi v) (N.Xminus v) = N.dist.H_cond Xv (N.Xminus v) := by
      simp only [FinDist.H_cond]
      let e := (Equiv.cast (hα_act v hv)).prodCongr (Equiv.refl (∀ w : {w : V // w ≠ v}, N.α w.1))
      have h := (N.dist.H_comp_injective (fun ω => (N.Xi v ω, N.Xminus v ω)) e e.injective).symm
      have hfn : (fun ω => (Xv ω, N.Xminus v ω)) = e ∘ fun ω => (N.Xi v ω, N.Xminus v ω) := by
        funext ω; rfl
      have htop : N.dist.H (fun ω => (N.Xi v ω, N.Xminus v ω)) = N.dist.H (fun ω => (Xv ω, N.Xminus v ω)) := by
        rw [hfn]; convert h using 2
      rw [htop]
    have hH2 : N.dist.H_cond (N.Xi v) (fun ω => (N.Zi v ω, N.Xminus v ω)) =
        N.dist.H_cond Xv (fun ω => (Zv ω, N.Xminus v ω)) := by
      simp only [FinDist.H_cond]
      let eZ : N.γ v ≃ Option (ZMod 2) := Equiv.cast (hγ_act v hv)
      let e1 := eZ.prodCongr (Equiv.refl (∀ w : {w : V // w ≠ v}, N.α w.1))
      let e2 := (Equiv.cast (hα_act v hv)).prodCongr e1
      have hA := (N.dist.H_comp_injective (fun ω => (N.Zi v ω, N.Xminus v ω)) e1 e1.injective).symm
      have hB := (N.dist.H_comp_injective (fun ω => (N.Xi v ω, (N.Zi v ω, N.Xminus v ω))) e2 e2.injective).symm
      have hf1 : (fun ω => (Zv ω, N.Xminus v ω)) = e1 ∘ fun ω => (N.Zi v ω, N.Xminus v ω) := by
        funext ω; simp only [Function.comp_def, e1, eZ, Equiv.prodCongr_apply, Prod.map,
          Equiv.cast_apply, Equiv.refl_apply, Zv, E2act, S]
        exact Prod.ext (hZi_act v hv ω).symm rfl
      have hf2 : (fun ω => (Xv ω, (Zv ω, N.Xminus v ω))) =
          e2 ∘ fun ω => (N.Xi v ω, (N.Zi v ω, N.Xminus v ω)) := by
        funext ω; simp only [Function.comp_def, e2, e1, eZ, Equiv.prodCongr_apply, Prod.map,
          Equiv.cast_apply, Equiv.refl_apply, Xv, Zv, E2act, S]
        exact Prod.ext rfl (Prod.ext (hZi_act v hv ω).symm rfl)
      congr 1
      · rw [hf2]; convert hB using 2
      · rw [hf1]; convert hA using 2
    have hprob_X_xm : ∀ (b : ZMod 2) (xm : ∀ w : {w : V // w ≠ v}, N.α w.1),
        N.dist.prob (fun ω => (Xv ω, N.Xminus v ω)) (b, xm) = ((2 : ℝ) ^ P_act.card)⁻¹ := by
      intro b xm
      let x₀ : ∀ w : V, N.α w := fun w =>
        if hw : w = v then cast (hα_act w (hw ▸ hv)).symm b else xm ⟨w, hw⟩
      simp only [FinDist.prob, FinDist.map, NoisyTwoStepNet.dist, FinDist.prod, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x₀]
      · have hmatch : ∀ (e1 : ∀ w, N.ε1 w) (e2 : ∀ w, N.ε2 w),
            (Xv (x₀, (e1, e2)), N.Xminus v (x₀, (e1, e2))) = (b, xm) := fun _ _ => by
          refine Prod.ext (by simp [Xv, x₀]) ?_
          funext ⟨w, hw⟩; simp [NoisyTwoStepNet.Xminus, x₀, hw]
        simp_rw [hmatch]
        simp only [↓reduceIte]
        rw [hnoise_sum (N.PX.p x₀), hPX x₀]
      · intro x _ hne
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
        split_ifs with h
        · exfalso; apply hne; funext w
          by_cases hw : w = v
          · subst hw
            have h1' := (Prod.mk.inj h).1
            dsimp only [Xv] at h1'
            simp only [x₀, ↓reduceDIte]
            simpa using congrArg (cast (hα_act w hv).symm) h1'
          · have h2' := congrFun (Prod.mk.inj h).2 ⟨w, hw⟩
            simpa [x₀, hw, NoisyTwoStepNet.Xminus] using h2'
        · rfl
      · intro h; exact absurd (Finset.mem_univ x₀) h
    have hprob_xm : ∀ xm : ∀ w : {w : V // w ≠ v}, N.α w.1,
        N.dist.prob (N.Xminus v) xm = 2 * ((2 : ℝ) ^ P_act.card)⁻¹ := by
      intro xm
      rw [N.dist.prob_snd_eq_sum Xv (N.Xminus v) xm, zmod2_univ, Finset.sum_pair zmod2_zero_ne_one,
        hprob_X_xm 0 xm, hprob_X_xm 1 xm]
      ring
    have hH1_val : N.dist.H_cond Xv (N.Xminus v) = Real.log 2 := by
      change (∑ x : ZMod 2 × (∀ w : {w : V // w ≠ v}, N.α w.1),
          Real.negMulLog (N.dist.prob (fun ω => (Xv ω, N.Xminus v ω)) x)) -
        (∑ xm : (∀ w : {w : V // w ≠ v}, N.α w.1), Real.negMulLog (N.dist.prob (N.Xminus v) xm)) = _
      rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
      have hterm : ∀ xm : ∀ w : {w : V // w ≠ v}, N.α w.1,
          (∑ b : ZMod 2, Real.negMulLog (N.dist.prob (fun ω => (Xv ω, N.Xminus v ω)) (b, xm))) -
            Real.negMulLog (N.dist.prob (N.Xminus v) xm) =
          (2 * ((2 : ℝ) ^ P_act.card)⁻¹) * Real.log 2 := by
        intro xm
        rw [zmod2_univ, Finset.sum_pair zmod2_zero_ne_one,
          hprob_X_xm 0 xm, hprob_X_xm 1 xm, hprob_xm xm]
        have hpos : (0 : ℝ) < ((2 : ℝ) ^ P_act.card)⁻¹ := by positivity
        simp only [Real.negMulLog]
        rw [Real.log_mul (by norm_num) hpos.ne']
        ring
      rw [Finset.sum_congr rfl (fun xm _ => hterm xm), ← Finset.sum_mul]
      have hsum1 : ∑ xm : (∀ w : {w : V // w ≠ v}, N.α w.1), (2 * ((2 : ℝ) ^ P_act.card)⁻¹) = 1 := by
        calc (∑ xm : (∀ w : {w : V // w ≠ v}, N.α w.1), (2 * ((2 : ℝ) ^ P_act.card)⁻¹))
            = ∑ xm : (∀ w : {w : V // w ≠ v}, N.α w.1), N.dist.prob (N.Xminus v) xm :=
              Finset.sum_congr rfl fun xm _ => (hprob_xm xm).symm
          _ = 1 := (N.dist.map (N.Xminus v)).sum_one
      rw [hsum1, one_mul]
    -- Probability of `(Xv = b, E2_v = e, Xminus v = xm)` is `(2^|P_act|)⁻¹ * (if e then ε else 1 - ε)`.
    have hprob_X_Ev_xm : ∀ (b : ZMod 2) (ev : Bool) (xm : ∀ w : {w : V // w ≠ v}, N.α w.1),
        N.dist.prob (fun ω => (Xv ω, (E2act ω ⟨v, hv⟩, N.Xminus v ω))) (b, (ev, xm)) =
          ((2 : ℝ) ^ P_act.card)⁻¹ * (if ev then ε else 1 - ε) := by
      intro b ev xm
      let x₀ : ∀ w : V, N.α w := fun w =>
        if hw : w = v then cast (hα_act w (hw ▸ hv)).symm b else xm ⟨w, hw⟩
      have hmarg : N.dist.prob (fun ω => (Xv ω, (E2act ω ⟨v, hv⟩, N.Xminus v ω))) (b, (ev, xm)) =
          ∑ e : ∀ p : ↥P_act, Bool, if e ⟨v, hv⟩ = ev then
            N.dist.prob (fun ω => (ω.1, E2act ω)) (x₀, e) else 0 := by
        simp only [FinDist.prob, FinDist.map]
        have hmv : ∀ e : ∀ p : ↥P_act, Bool,
            (if e ⟨v, hv⟩ = ev then ∑ ω : N.Space, if (ω.1, E2act ω) = (x₀, e) then N.dist.p ω else 0 else 0) =
            ∑ ω : N.Space, if e ⟨v, hv⟩ = ev then (if (ω.1, E2act ω) = (x₀, e) then N.dist.p ω else 0) else 0 :=
          fun e => by split_ifs <;> simp
        simp_rw [hmv]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (E2act ω)]
        · have hx_iff : (Xv ω = b ∧ N.Xminus v ω = xm) ↔ ω.1 = x₀ := by
            constructor
            · rintro ⟨h1', h2'⟩; funext w
              by_cases hw : w = v
              · subst hw; simp only [x₀, ↓reduceDIte]
                simpa [Xv] using congrArg (cast (hα_act w hv).symm) h1'
              · have := congrFun h2' ⟨w, hw⟩
                simpa [x₀, hw, NoisyTwoStepNet.Xminus] using this
            · intro h
              exact ⟨by dsimp only [Xv]; rw [h]; simp [x₀],
                by funext ⟨w, hw⟩; dsimp only [NoisyTwoStepNet.Xminus]; rw [h]; simp [x₀, hw]⟩
          by_cases hE : E2act ω ⟨v, hv⟩ = ev <;> by_cases hx : ω.1 = x₀
          · have hpair := hx_iff.mpr hx
            simp [hE, hx, hpair.1, hpair.2]
          · have hnot : ¬ (Xv ω = b ∧ N.Xminus v ω = xm) := fun h => hx (hx_iff.mp h)
            by_cases h1' : Xv ω = b
            · have h2' : N.Xminus v ω ≠ xm := fun h2' => hnot ⟨h1', h2'⟩
              simp [hE, hx, h1', h2']
            · simp [hE, hx, h1']
          · simp [hE]
          · simp [hE]
        · intro e _ hne
          split_ifs with h1' h2'
          · exact absurd (Prod.mk.inj h2').2 hne.symm
          · rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmarg]
      simp_rw [hprob_X_E2, hPX]
      have hfactor : (∑ e : ∀ p : ↥P_act, Bool, if e ⟨v, hv⟩ = ev then
          ((2 : ℝ) ^ P_act.card)⁻¹ * ∏ p : ↥P_act, (if e p then ε else 1 - ε) else 0) =
          ((2 : ℝ) ^ P_act.card)⁻¹ * ∑ e : ∀ p : ↥P_act, Bool, if e ⟨v, hv⟩ = ev then
            ∏ p : ↥P_act, (if e p then ε else 1 - ε) else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
      rw [hfactor]
      congr 1
      -- Marginal of product of independent `Bernoulli(ε)` at coordinate `⟨v, hv⟩` is `if ev then ε else 1 - ε`.
      let Q : ↥P_act → FinDist Bool := fun _ => FinDist.bernoulli ε h0 h1
      have hpi : ∀ e : ∀ p : ↥P_act, Bool,
          (∏ p : ↥P_act, if e p then ε else 1 - ε) = (FinDist.pi Q).p e := fun _ => rfl
      simp_rw [hpi]
      let rest := (Finset.univ : Finset ↥P_act).erase ⟨v, hv⟩
      let eqv : (∀ p : ↥P_act, Bool) ≃ Bool × (∀ p : ↥rest, Bool) :=
        { toFun := fun f => (f ⟨v, hv⟩, fun p => f p.1)
          invFun := fun fg p => if hp : p = ⟨v, hv⟩ then fg.1 else fg.2 ⟨p, Finset.mem_erase.mpr ⟨hp, Finset.mem_univ _⟩⟩
          left_inv := fun f => by funext p; by_cases hp : p = ⟨v, hv⟩ <;> simp [hp]
          right_inv := fun ⟨a, g⟩ => by
            ext
            · simp
            · rename_i p; have hne : p.1 ≠ ⟨v, hv⟩ := (Finset.mem_erase.mp p.2).1; simp [hne] }
      rw [Fintype.sum_equiv eqv _ (fun fg => if fg.1 = ev then
          (if fg.1 then ε else 1 - ε) * ∏ p : ↥rest, (if fg.2 p then ε else 1 - ε) else 0)
        (fun f => by
          dsimp only [eqv, Equiv.coe_fn_mk, FinDist.pi, Q, FinDist.bernoulli]
          have h1' : (∏ p : ↥rest, if f p.1 then ε else 1 - ε) =
              ∏ p ∈ rest, if f p then ε else 1 - ε :=
            Finset.prod_coe_sort rest (fun p => if f p then ε else 1 - ε)
          rw [h1', Finset.mul_prod_erase Finset.univ (fun p => if f p then ε else 1 - ε) (Finset.mem_univ ⟨v, hv⟩)])]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single ev]
      · simp only [↓reduceIte]
        have h1' : (∑ g : ∀ p : ↥rest, Bool, ∏ p : ↥rest, if g p then ε else 1 - ε) = 1 :=
          (FinDist.pi (fun _ : ↥rest => FinDist.bernoulli ε h0 h1)).sum_one
        calc (∑ g : ∀ p : ↥rest, Bool, (if ev then ε else 1 - ε) * ∏ p : ↥rest, if g p then ε else 1 - ε)
            = (if ev then ε else 1 - ε) * ∑ g : ∀ p : ↥rest, Bool, ∏ p : ↥rest, if g p then ε else 1 - ε :=
              (Finset.mul_sum _ _ _).symm
          _ = if ev then ε else 1 - ε := by rw [h1', mul_one]
      · intro a _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ ev) h
    -- Now compute `H_cond Xv (Zv, Xminus v) = ε * log 2` directly!
    have hH2_val : N.dist.H_cond Xv (fun ω => (Zv ω, N.Xminus v ω)) = ε * Real.log 2 := by
      change (∑ x : ZMod 2 × (Option (ZMod 2) × (∀ w : {w : V // w ≠ v}, N.α w.1)),
          Real.negMulLog (N.dist.prob (fun ω => (Xv ω, (Zv ω, N.Xminus v ω))) x)) -
        (∑ y : Option (ZMod 2) × (∀ w : {w : V // w ≠ v}, N.α w.1),
          Real.negMulLog (N.dist.prob (fun ω => (Zv ω, N.Xminus v ω)) y)) = _
      rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
      -- Sum over `z : Option (ZMod 2)`: `none` gives `ε * log 2`, `some s` gives `0`!
      rw [Finset.sum_eq_single (none : Option (ZMod 2))]
      · -- At `z = none`: `Zv ω = none ↔ E2act ω ⟨v, hv⟩ = true`, so `P(Xv = b, Zv = none, Xminus = xm) = (2^|P_act|)⁻¹ * ε`.
        have hp_none : ∀ (b : ZMod 2) (xm : ∀ w : {w : V // w ≠ v}, N.α w.1),
            N.dist.prob (fun ω => (Xv ω, (Zv ω, N.Xminus v ω))) (b, (none, xm)) =
              ((2 : ℝ) ^ P_act.card)⁻¹ * ε := by
          intro b xm
          have hEtrue : ((2 : ℝ) ^ P_act.card)⁻¹ * ε =
              N.dist.prob (fun ω => (Xv ω, (E2act ω ⟨v, hv⟩, N.Xminus v ω))) (b, (true, xm)) := by
            simpa using (hprob_X_Ev_xm b true xm).symm
          rw [hEtrue]
          simp only [FinDist.prob, FinDist.map]
          refine Finset.sum_congr rfl fun ω _ => ?_
          have hiff : Zv ω = none ↔ E2act ω ⟨v, hv⟩ = true := by
            dsimp only [Zv]; cases E2act ω ⟨v, hv⟩ <;> simp
          by_cases hE : E2act ω ⟨v, hv⟩ = true
          · simp [hE, hiff.mpr hE]
          · have hZne : Zv ω ≠ none := fun h => hE (hiff.mp h)
            simp [hE, hZne]
        have hp_marg_none : ∀ xm : ∀ w : {w : V // w ≠ v}, N.α w.1,
            N.dist.prob (fun ω => (Zv ω, N.Xminus v ω)) (none, xm) =
              2 * (((2 : ℝ) ^ P_act.card)⁻¹ * ε) := by
          intro xm
          rw [N.dist.prob_snd_eq_sum Xv (fun ω => (Zv ω, N.Xminus v ω)) (none, xm),
            zmod2_univ, Finset.sum_pair zmod2_zero_ne_one, hp_none 0 xm, hp_none 1 xm]
          ring
        have hterm : ∀ xm : ∀ w : {w : V // w ≠ v}, N.α w.1,
            (∑ b : ZMod 2, Real.negMulLog (N.dist.prob (fun ω => (Xv ω, (Zv ω, N.Xminus v ω))) (b, (none, xm)))) -
              Real.negMulLog (N.dist.prob (fun ω => (Zv ω, N.Xminus v ω)) (none, xm)) =
            (2 * ((2 : ℝ) ^ P_act.card)⁻¹) * (ε * Real.log 2) := by
          intro xm
          rw [zmod2_univ, Finset.sum_pair zmod2_zero_ne_one,
            hp_none 0 xm, hp_none 1 xm, hp_marg_none xm]
          by_cases hε0 : ε = 0
          · simp [hε0, Real.negMulLog]
          · have hεpos : 0 < ε := lt_of_le_of_ne h0 (Ne.symm hε0)
            have hpos : (0 : ℝ) < ((2 : ℝ) ^ P_act.card)⁻¹ * ε := by positivity
            simp only [Real.negMulLog]
            rw [Real.log_mul (by norm_num) hpos.ne']
            ring
        rw [Finset.sum_congr rfl (fun xm _ => hterm xm), ← Finset.sum_mul]
        have hsum1 : ∑ xm : (∀ w : {w : V // w ≠ v}, N.α w.1), (2 * ((2 : ℝ) ^ P_act.card)⁻¹) = 1 := by
          calc (∑ xm : (∀ w : {w : V // w ≠ v}, N.α w.1), (2 * ((2 : ℝ) ^ P_act.card)⁻¹))
              = ∑ xm : (∀ w : {w : V // w ≠ v}, N.α w.1), N.dist.prob (N.Xminus v) xm :=
                Finset.sum_congr rfl fun xm _ => (hprob_xm xm).symm
            _ = 1 := (N.dist.map (N.Xminus v)).sum_one
        rw [hsum1, one_mul]
      · -- At `z = some s`: `Xv` is uniquely determined by `(s, xm)`, so every `xm` contributes `0`!
        intro z _ hz_ne
        cases z with
        | none => exact absurd rfl hz_ne
        | some s =>
          refine Finset.sum_eq_zero fun xm _ => ?_
          let sumRest' : ZMod 2 := ∑ p ∈ (P_act.erase v).attach,
            cast (hα_act p.1 (Finset.mem_erase.mp p.2).2) (xm ⟨p.1, (Finset.mem_erase.mp p.2).1⟩)
          let b₀ : ZMod 2 := s - sumRest'
          have hS_decomp : ∀ ω : N.Space, N.Xminus v ω = xm → S ω = Xv ω + sumRest' := by
            intro ω hxm
            dsimp only [S, Xv, sumRest']
            have h1' : (∑ p ∈ P_act.attach, cast (hα_act p.1 p.2) (ω.1 p.1)) =
                cast (hα_act v hv) (ω.1 v) +
                  ∑ p ∈ P_act.attach.erase ⟨v, hv⟩, cast (hα_act p.1 p.2) (ω.1 p.1) :=
              (Finset.add_sum_erase _ _ (Finset.mem_attach _ ⟨v, hv⟩)).symm
            rw [h1']
            congr 1
            refine Finset.sum_bij
              (fun (p : ↥P_act) (hp : p ∈ P_act.attach.erase ⟨v, hv⟩) =>
                (⟨p.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hp).1 (Subtype.ext h), p.2⟩⟩ : ↥(P_act.erase v)))
              (fun _ _ => Finset.mem_attach _ _)
              (fun a _ b _ h => Subtype.ext (congrArg (Subtype.val : ↥(P_act.erase v) → V) h))
              (fun b _ => ⟨⟨b.1, (Finset.mem_erase.mp b.2).2⟩,
                Finset.mem_erase.mpr ⟨fun (h : (⟨b.1, (Finset.mem_erase.mp b.2).2⟩ : ↥P_act) = ⟨v, hv⟩) =>
                  (Finset.mem_erase.mp b.2).1 (congrArg Subtype.val h),
                  Finset.mem_attach _ _⟩, Subtype.ext rfl⟩)
              (fun p hp => by
                have hne : p.1 ≠ v := fun h => (Finset.mem_erase.mp hp).1 (Subtype.ext h)
                have hval := congrFun hxm ⟨p.1, hne⟩
                dsimp only [NoisyTwoStepNet.Xminus] at hval
                rw [hval])
          have hzero : ∀ b : ZMod 2, b ≠ b₀ →
              N.dist.prob (fun ω => (Xv ω, (Zv ω, N.Xminus v ω))) (b, (some s, xm)) = 0 := by
            intro b hbne
            simp only [FinDist.prob, FinDist.map]
            refine Finset.sum_eq_zero fun ω _ => ?_
            split_ifs with h
            · exfalso
              have h1' := (Prod.mk.inj h).1
              have h2' := (Prod.mk.inj (Prod.mk.inj h).2).1
              have h3' := (Prod.mk.inj (Prod.mk.inj h).2).2
              dsimp only [Zv] at h2'
              cases hE : E2act ω ⟨v, hv⟩ <;> simp [hE] at h2'
              have hS := hS_decomp ω h3'
              rw [h1', h2'] at hS
              apply hbne
              dsimp only [b₀]
              rw [hS]
              ring
            · rfl
          have hmarg_s : N.dist.prob (fun ω => (Zv ω, N.Xminus v ω)) (some s, xm) =
              N.dist.prob (fun ω => (Xv ω, (Zv ω, N.Xminus v ω))) (b₀, (some s, xm)) := by
            rw [N.dist.prob_snd_eq_sum Xv (fun ω => (Zv ω, N.Xminus v ω)) (some s, xm)]
            rw [Finset.sum_eq_single b₀]
            · intro b _ hne; exact hzero b hne
            · intro h; exact absurd (Finset.mem_univ b₀) h
          rw [Finset.sum_eq_single b₀]
          · rw [hmarg_s, sub_self]
          · intro b _ hne; rw [hzero b hne]; simp [Real.negMulLog]
          · intro h; exact absurd (Finset.mem_univ b₀) h
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hloc, hH1, hH2, hH1_val, hH2_val]
    ring
  exact ⟨hact, hinact, hglobal⟩

/-- **Headline Theorem 3A (Sharpness of the Brooks Threshold):**
    Deleting a single point `p₀` from ANY Mathlib `Configuration.ProjectivePlane P L` of order
    `q ≥ 2` (`k = q + 1 ≥ 3`) yields a connected simple graph `G` on `2 * (1 + k * (k - 1)) - 1`
    vertices (hence NOT the incidence graph of any projective plane) of maximum degree `k` that
    attains the EXACT Brooks threshold `∑ i, localEcho i = k * (k - 1) * globalMI` with `0 < globalMI`. -/
theorem punctured_plane_attains_threshold
    {P L : Type} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [Membership P L] [DecidableRel (fun (p : P) (l : L) => p ∈ l)]
    [Configuration.ProjectivePlane P L] (p₀ : P) :
    let q := Configuration.ProjectivePlane.order P L
    let k := q + 1
    let V := { p : P // p ≠ p₀ } ⊕ L
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = 2 * (1 + k * (k - 1)) - 1 ∧
      G.Connected ∧
      (∀ v : V, G.degree v ≤ k) ∧
      ∃ N : NoisyTwoStepNet G,
        0 < N.globalMI ∧
        ∑ i : V, N.localEcho i = (k * (k - 1) : ℝ) * N.globalMI := by
  classical
  intro q k V
  have hq : 2 ≤ q := Configuration.ProjectivePlane.one_lt_order P L
  have hcardP : Fintype.card P = q ^ 2 + q + 1 := Configuration.ProjectivePlane.card_points P L
  have hcardL : Fintype.card L = q ^ 2 + q + 1 := Configuration.ProjectivePlane.card_lines P L
  have hcardP' : Fintype.card { p : P // p ≠ p₀ } = q ^ 2 + q := by
    have hbij : Fintype.card { p : P // p ≠ p₀ } = (Finset.univ.erase p₀).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun p => ⟨p.1, Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩⟩
          invFun := fun p => ⟨p.1, (Finset.mem_erase.mp p.2).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, hcardP]
    omega
  have hR : 1 + k * (k - 1) = q ^ 2 + q + 1 := by
    have : k - 1 = q := Nat.add_sub_cancel q 1
    rw [this]; dsimp only [k]; ring
  let G : SimpleGraph V :=
    { Adj := fun u v => match u, v with
        | Sum.inl p, Sum.inr l => p.1 ∈ l
        | Sum.inr l, Sum.inl p => p.1 ∈ l
        | _, _ => False
      symm := ⟨fun u v h => by cases u <;> cases v <;> simp at h ⊢; exact h; exact h⟩
      loopless := ⟨fun u h => by cases u <;> exact h⟩ }
  let instDec : DecidableRel G.Adj := fun u v => by
    cases u <;> cases v <;> dsimp only [G] <;> infer_instance
  have hcardV : Fintype.card V = 2 * (1 + k * (k - 1)) - 1 := by
    rw [Fintype.card_sum, hcardP', hcardL, hR]; omega
  -- Every line `l` contains at least one point `p ≠ p₀` (since `pointCount P l = q + 1 ≥ 3`).
  have hline_pt : ∀ l : L, ∃ p : { p : P // p ≠ p₀ }, p.1 ∈ l := by
    intro l
    have hpc := Configuration.ProjectivePlane.pointCount_eq (P := P) l
    rw [Configuration.pointCount, Nat.card_eq_fintype_card] at hpc
    have hlt : ({p₀} : Finset P).card < (Finset.univ.filter (fun p : P => p ∈ l)).card := by
      have : (Finset.univ.filter (fun p : P => p ∈ l)).card = Fintype.card { p : P // p ∈ l } :=
        (Fintype.card_subtype _).symm
      rw [this, hpc, Finset.card_singleton]; omega
    obtain ⟨p, hp1, hp2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨⟨p, fun h => hp2 (Finset.mem_singleton.mpr h)⟩, (Finset.mem_filter.mp hp1).2⟩
  have hGconn : G.Connected := by
    have hpt_reach : ∀ p₁ p₂ : { p : P // p ≠ p₀ }, G.Reachable (Sum.inl p₁) (Sum.inl p₂) := by
      intro p₁ p₂
      by_cases h : p₁ = p₂
      · subst h; exact SimpleGraph.Reachable.refl _
      · have hne : p₁.1 ≠ p₂.1 := fun heq => h (Subtype.ext heq)
        let l : L := Configuration.HasLines.mkLine hne
        have hl := Configuration.HasLines.mkLine_ax (L := L) hne
        exact ⟨SimpleGraph.Walk.cons (v := Sum.inr l) hl.1
          (SimpleGraph.Walk.cons (v := Sum.inl p₂) hl.2 SimpleGraph.Walk.nil)⟩
    have : Nonempty V := by
      obtain ⟨p₁, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
        @Configuration.ProjectivePlane.exists_config P L _ _
      exact ⟨Sum.inr (Configuration.Nondegenerate.exists_line p₁).choose⟩
    refine ⟨fun u v => ?_⟩
    cases u with
    | inl p₁ =>
      cases v with
      | inl p₂ => exact hpt_reach p₁ p₂
      | inr l₂ =>
        obtain ⟨p₂, hp₂⟩ := hline_pt l₂
        exact (hpt_reach p₁ p₂).trans ⟨SimpleGraph.Walk.cons (v := Sum.inr l₂) hp₂ SimpleGraph.Walk.nil⟩
    | inr l₁ =>
      obtain ⟨p₁, hp₁⟩ := hline_pt l₁
      have h1 : G.Reachable (Sum.inr l₁) (Sum.inl p₁) :=
        ⟨SimpleGraph.Walk.cons (v := Sum.inl p₁) hp₁ SimpleGraph.Walk.nil⟩
      cases v with
      | inl p₂ => exact h1.trans (hpt_reach p₁ p₂)
      | inr l₂ =>
        obtain ⟨p₂, hp₂⟩ := hline_pt l₂
        exact (h1.trans (hpt_reach p₁ p₂)).trans
          ⟨SimpleGraph.Walk.cons (v := Sum.inr l₂) hp₂ SimpleGraph.Walk.nil⟩
  have hGdeg : ∀ v : V, G.degree v ≤ k := by
    intro v
    cases v with
    | inl p =>
      have hbij : (G.neighborFinset (Sum.inl p)).card = Fintype.card { l : L // p.1 ∈ l } := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun w => match w with
              | ⟨Sum.inr l, hw⟩ => ⟨l, (G.mem_neighborFinset _ _).mp hw⟩
              | ⟨Sum.inl _, hw⟩ => False.elim ((G.mem_neighborFinset _ _).mp hw)
            invFun := fun l => ⟨Sum.inr l.1, (G.mem_neighborFinset _ _).mpr l.2⟩
            left_inv := fun w => by
              rcases w with ⟨u | l, hw⟩
              · exact False.elim ((G.mem_neighborFinset _ _).mp hw)
              · rfl
            right_inv := fun _ => rfl }
      have hlc := Configuration.ProjectivePlane.lineCount_eq (P := P) (L := L) p.1
      rw [Configuration.lineCount, Nat.card_eq_fintype_card] at hlc
      change (G.neighborFinset (Sum.inl p)).card ≤ k
      rw [hbij, hlc]
    | inr l =>
      have hinj : Function.Injective (fun (w : ↥(G.neighborFinset (Sum.inr l))) =>
          match w with
          | ⟨Sum.inl p, hw⟩ => (⟨p.1, (G.mem_neighborFinset _ _).mp hw⟩ : { p : P // p ∈ l })
          | ⟨Sum.inr _, hw⟩ => False.elim ((G.mem_neighborFinset _ _).mp hw)) := by
        rintro ⟨p₁ | l₁, hw₁⟩ ⟨p₂ | l₂, hw₂⟩ heq
        · have hp : p₁.1 = p₂.1 := by simpa using congrArg Subtype.val heq
          exact Subtype.ext (congrArg Sum.inl (Subtype.ext hp))
        · exact False.elim ((G.mem_neighborFinset _ _).mp hw₂)
        · exact False.elim ((G.mem_neighborFinset _ _).mp hw₁)
        · exact False.elim ((G.mem_neighborFinset _ _).mp hw₁)
      have hle : (G.neighborFinset (Sum.inr l)).card ≤ Fintype.card { p : P // p ∈ l } := by
        rw [← Fintype.card_coe]
        exact Fintype.card_le_of_injective _ hinj
      have hpc := Configuration.ProjectivePlane.pointCount_eq (P := P) l
      rw [Configuration.pointCount, Nat.card_eq_fintype_card] at hpc
      change (G.neighborFinset (Sum.inr l)).card ≤ k
      omega
  -- Construct the noiseless binary parity `NoisyTwoStepNet G` on `P_act = {Sum.inl p}`.
  let P_act : Finset V := Finset.univ.filter (fun v : V => v.isLeft)
  have hP_card : P_act.card = q ^ 2 + q := by
    have hbij : P_act.card = Fintype.card { p : P // p ≠ p₀ } := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun v => match v with
            | ⟨Sum.inl p, _⟩ => p
            | ⟨Sum.inr _, hv⟩ => by simp [P_act] at hv
          invFun := fun p => ⟨Sum.inl p, by simp [P_act]⟩
          left_inv := fun v => by
            rcases v with ⟨p | l, hv⟩
            · rfl
            · simp [P_act] at hv
          right_inv := fun _ => rfl }
    rw [hbij, hcardP']
  have hPne : P_act.Nonempty := Finset.card_pos.mp (by rw [hP_card]; nlinarith)
  let N : NoisyTwoStepNet G :=
    { α := bpAlpha
      β := fun _ => ZMod 2
      γ := bpGamma
      ε1 := fun _ => Unit
      ε2 := bpEps2
      PX := FinDist.pi bpQx
      PE1 := fun _ => FinDist.unit
      PE2 := bpQe2 0 le_rfl zero_le_one
      f1 := fun w nbr _ => match w, nbr with
        | Sum.inl _, _ => 0
        | Sum.inr l, nbr => ∑ p : { p : P // p ≠ p₀ },
            if hp : p.1 ∈ l then nbr (Sum.inl p) hp else 0
      f2 := fun v xv msg e2v => match v, xv, msg, e2v with
        | Sum.inl p, xv, msg, e2v => if e2v then none else
            some ((q • xv) + ∑ l : L, if hl : p.1 ∈ l then msg (Sum.inr l) hl else 0)
        | Sum.inr _, _, _, _ => () }
  have hPX_val : ∀ x : ∀ v : V, N.α v, N.PX.p x = ((2 : ℝ) ^ P_act.card)⁻¹ := fun x => by
    change ∏ v : V, (bpQx v).p (x v) = ((2 : ℝ) ^ P_act.card)⁻¹
    rw [← Finset.prod_mul_prod_compl P_act]
    have h1' : (∏ v ∈ P_act, (bpQx v).p (x v)) = ((2 : ℝ) ^ P_act.card)⁻¹ := by
      calc ∏ v ∈ P_act, (bpQx v).p (x v)
          = ∏ _v ∈ P_act, (2 : ℝ)⁻¹ := Finset.prod_congr rfl fun v hv => by
              cases v with
              | inl _ => simp [bpQx, FinDist.uniform]
              | inr _ => simp [P_act] at hv
        _ = ((2 : ℝ)⁻¹) ^ P_act.card := Finset.prod_const _
        _ = ((2 : ℝ) ^ P_act.card)⁻¹ := inv_pow (2 : ℝ) P_act.card
    have h2' : (∏ v ∈ P_actᶜ, (bpQx v).p (x v)) = 1 := Finset.prod_eq_one fun v hv => by
      cases v with
      | inl _ => simp [P_act] at hv
      | inr _ => rfl
    rw [h1', h2', mul_one]
  have hα_act : ∀ v ∈ P_act, N.α v = ZMod 2 := fun v hv => by
    cases v with | inl _ => rfl | inr _ => simp [P_act] at hv
  have hα_inact : ∀ v ∉ P_act, Subsingleton (N.α v) := fun v hv => by
    cases v with | inl _ => simp [P_act] at hv | inr _ => exact inferInstanceAs (Subsingleton Unit)
  have hε2_act : ∀ v ∈ P_act, N.ε2 v = Bool := fun v hv => by
    cases v with | inl _ => rfl | inr _ => simp [P_act] at hv
  have hε2_inact : ∀ v ∉ P_act, Subsingleton (N.ε2 v) := fun v hv => by
    cases v with | inl _ => simp [P_act] at hv | inr _ => exact inferInstanceAs (Subsingleton Unit)
  have hγ_act : ∀ v ∈ P_act, N.γ v = Option (ZMod 2) := fun v hv => by
    cases v with | inl _ => rfl | inr _ => simp [P_act] at hv
  have hγ_inact : ∀ v ∉ P_act, Subsingleton (N.γ v) := fun v hv => by
    cases v with | inl _ => simp [P_act] at hv | inr _ => exact inferInstanceAs (Subsingleton Unit)
  have hZi_act : ∀ (v : V) (hv : v ∈ P_act) (ω : N.Space),
      cast (hγ_act v hv) (N.Zi v ω) =
        if cast (hε2_act v hv) (ω.2.2 v) then none
        else some (∑ p ∈ P_act.attach, cast (hα_act p.1 p.2) (ω.1 p.1)) := by
    intro v hv ω
    cases v with
    | inr _ => simp [P_act] at hv
    | inl p =>
      dsimp only [NoisyTwoStepNet.Zi, NoisyTwoStepNet.U, N]
      simp only [cast_eq]
      split_ifs with he2
      · rfl
      · congr 1
        let xExt : P → ZMod 2 := fun p' => if hp' : p' = p₀ then 0 else ω.1 (Sum.inl ⟨p', hp'⟩)
        let xP' : { p' : P // p' ≠ p₀ } → ZMod 2 := fun p' => ω.1 (Sum.inl p')
        have h1' : (q • xP' p) +
            (∑ l : L, if hl : p.1 ∈ l then ∑ p' : { p' : P // p' ≠ p₀ },
              if hp' : p'.1 ∈ l then xP' p' else (0 : ZMod 2) else 0) =
            (q • xExt p.1) + ∑ l ∈ Finset.univ.filter (fun l : L => p.1 ∈ l),
              ∑ p' ∈ Finset.univ.filter (fun p' : P => p' ∈ l), xExt p' := by
          have hxExtp : xExt p.1 = xP' p := by
            simp only [xExt, xP', p.2, ↓reduceDIte]
          rw [hxExtp]
          congr 1
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs with hl
          · rw [Finset.sum_filter]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
            have h0' : (if p₀ ∈ l then xExt p₀ else 0) = 0 := by simp [xExt]
            rw [h0', zero_add]
            refine Finset.sum_bij (fun p' _ => p'.1)
              (fun p' _ => Finset.mem_erase.mpr ⟨p'.2, Finset.mem_univ _⟩)
              (fun a _ b _ h => Subtype.ext h)
              (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
              (fun p' _ => by simp [xExt, xP', p'.2])
          · rfl
        rw [h1', projPlane_zmod2_parity_identity xExt p.1]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
        have hx0 : xExt p₀ = 0 := by simp [xExt]
        rw [hx0, zero_add]
        refine Finset.sum_bij
          (fun p' hp' => ⟨Sum.inl ⟨p', (Finset.mem_erase.mp hp').1⟩, by simp [P_act]⟩)
          (fun _ _ => Finset.mem_attach _ _)
          (fun a _ b _ h => congrArg Subtype.val (Sum.inl.inj (congrArg Subtype.val h)))
          (fun b _ => by
            rcases b with ⟨p' | l', hb⟩
            · exact ⟨p'.1, Finset.mem_erase.mpr ⟨p'.2, Finset.mem_univ _⟩, rfl⟩
            · simp [P_act] at hb)
          (fun p' hp' => by simp [xExt, (Finset.mem_erase.mp hp').1])
  obtain ⟨hact, hinact, hglob⟩ := parity_bec_echo_and_mi P_act hPne 0 le_rfl zero_le_one N
    hα_act hα_inact hPX_val (fun _ => inferInstanceAs (Subsingleton Unit))
    hε2_act hε2_inact (fun v hv b => by cases v with | inl _ => rfl | inr _ => simp [P_act] at hv)
    hγ_act hγ_inact hZi_act
  have hPpos : 0 < P_act.card := Finset.card_pos.mpr hPne
  have hglob' : N.globalMI = Real.log 2 := by
    rw [hglob, zero_pow (by omega)]; ring
  refine ⟨G, instDec, hcardV, hGconn, hGdeg, N, ?_, ?_⟩
  · rw [hglob']; exact Real.log_pos (by norm_num)
  · rw [← Finset.sum_add_sum_compl P_act]
    have hsum1 : ∑ i ∈ P_act, N.localEcho i = (P_act.card : ℝ) * Real.log 2 := by
      calc ∑ i ∈ P_act, N.localEcho i = ∑ _i ∈ P_act, Real.log 2 :=
            Finset.sum_congr rfl fun i hi => by rw [hact i hi]; ring
        _ = (P_act.card : ℝ) * Real.log 2 := by simp
    have hsum2 : ∑ i ∈ P_actᶜ, N.localEcho i = 0 :=
      Finset.sum_eq_zero fun i hi => hinact i (Finset.mem_compl.mp hi)
    rw [hsum1, hsum2, add_zero, hglob', hP_card]
    have hcast : ((q ^ 2 + q : ℕ) : ℝ) = (k * (k - 1) : ℝ) := by
      dsimp only [k]; push_cast; ring
    rw [hcast]

/-- The Levi bipartite incidence graph of a Mathlib projective plane `(P, L)` on `P ⊕ L`. -/
def projPlaneLeviGraph (P L : Type) [Membership P L] : SimpleGraph (P ⊕ L) where
  Adj u v := match u, v with
    | Sum.inl p, Sum.inr l => p ∈ l
    | Sum.inr l, Sum.inl p => p ∈ l
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp at h ⊢; exact h; exact h⟩
  loopless := ⟨fun u h => by cases u <;> exact h⟩

/-- **Headline Theorem 3B (Passive Noisy Topological Certification):**
    On ANY Mathlib `Configuration.ProjectivePlane P L` of order `q ≥ 2` (`k = q + 1`,
    `R = 1 + k * (k - 1) = q² + q + 1`), for EVERY erasure rate `0 < ε < (R : ℝ)⁻¹`, there
    exists an explicit noisy Tick-2 `BEC(ε)` two-step network `N` on `projPlaneLeviGraph P L`
    with exact local echo `(1 - ε) * log 2`, exact global MI `(1 - ε^R) * log 2 > 0`, strictly
    positive conditional channel noise `0 < H(Z_p | X)` at every point `p`, and strict crossing
    of the Brooks threshold below the noiseless cap `R`:
      `k * (k - 1) * I(X ; Z) < ∑ i, localEcho i < (1 + k * (k - 1)) * I(X ; Z)`.
    Combined with `noisy_echo_threshold_forces_projective_plane`, this certifies projective-plane
    topology passively even under genuine stochastic channel noise! -/
theorem noisy_plane_bec_beats_threshold
    {P L : Type} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [Membership P L] [DecidableRel (fun (p : P) (l : L) => p ∈ l)]
    [Configuration.ProjectivePlane P L]
    {ε : ℝ} (hε0 : 0 < ε)
    (hεR : ε < ((Configuration.ProjectivePlane.order P L ^ 2 +
      Configuration.ProjectivePlane.order P L + 1 : ℕ) : ℝ)⁻¹) :
    let q := Configuration.ProjectivePlane.order P L
    let k := q + 1
    let R := 1 + k * (k - 1)
    let V := P ⊕ L
    let G := projPlaneLeviGraph P L
    ∃ (_ : DecidableRel G.Adj),
      Fintype.card V = 2 * R ∧
      G.Connected ∧
      (∀ v : V, G.degree v = k) ∧
      ∃ N : NoisyTwoStepNet G,
        0 < N.globalMI ∧
        (∀ p : P, N.localEcho (Sum.inl p) = (1 - ε) * Real.log 2) ∧
        N.globalMI = (1 - ε ^ R) * Real.log 2 ∧
        (∀ p : P, 0 < N.dist.H_cond (N.Zi (Sum.inl p)) N.X) ∧
        (k * (k - 1) : ℝ) * N.globalMI < ∑ i : V, N.localEcho i ∧
        ∑ i : V, N.localEcho i < (R : ℝ) * N.globalMI := by
  classical
  intro q k R V G
  have hq : 2 ≤ q := Configuration.ProjectivePlane.one_lt_order P L
  have hcardP : Fintype.card P = q ^ 2 + q + 1 := Configuration.ProjectivePlane.card_points P L
  have hcardL : Fintype.card L = q ^ 2 + q + 1 := Configuration.ProjectivePlane.card_lines P L
  have hR : R = q ^ 2 + q + 1 := by
    dsimp only [R, k]; have : q + 1 - 1 = q := Nat.add_sub_cancel q 1; rw [this]; ring
  have hR_ge : 7 ≤ R := by rw [hR]; nlinarith
  have hε1 : ε < 1 := by
    have h1 : ((q ^ 2 + q + 1 : ℕ) : ℝ)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; exact_mod_cast (by omega : 1 < q ^ 2 + q + 1)
    linarith
  let instDec : DecidableRel G.Adj := fun u v => by
    cases u <;> cases v <;> dsimp only [G, projPlaneLeviGraph] <;> infer_instance
  have hcardV : Fintype.card V = 2 * R := by rw [Fintype.card_sum, hcardP, hcardL, hR]; omega
  have hline_pt : ∀ l : L, ∃ p : P, p ∈ l := fun l => by
    have hpc := Configuration.ProjectivePlane.pointCount_eq (P := P) l
    rw [Configuration.pointCount, Nat.card_eq_fintype_card] at hpc
    have hpos : 0 < Fintype.card { p : P // p ∈ l } := by omega
    obtain ⟨⟨p, hp⟩⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨p, hp⟩
  have hGconn : G.Connected := by
    have hpt_reach : ∀ p₁ p₂ : P, G.Reachable (Sum.inl p₁) (Sum.inl p₂) := by
      intro p₁ p₂
      by_cases h : p₁ = p₂
      · subst h; exact SimpleGraph.Reachable.refl _
      · let l : L := Configuration.HasLines.mkLine h
        have hl := Configuration.HasLines.mkLine_ax (L := L) h
        exact ⟨SimpleGraph.Walk.cons (v := Sum.inr l) hl.1
          (SimpleGraph.Walk.cons (v := Sum.inl p₂) hl.2 SimpleGraph.Walk.nil)⟩
    have : Nonempty V := by
      have hpos : 0 < Fintype.card P := by omega
      obtain ⟨p⟩ := Fintype.card_pos_iff.mp hpos
      exact ⟨Sum.inl p⟩
    refine ⟨fun u v => ?_⟩
    cases u with
    | inl p₁ =>
      cases v with
      | inl p₂ => exact hpt_reach p₁ p₂
      | inr l₂ =>
        obtain ⟨p₂, hp₂⟩ := hline_pt l₂
        exact (hpt_reach p₁ p₂).trans ⟨SimpleGraph.Walk.cons (v := Sum.inr l₂) hp₂ SimpleGraph.Walk.nil⟩
    | inr l₁ =>
      obtain ⟨p₁, hp₁⟩ := hline_pt l₁
      have h1 : G.Reachable (Sum.inr l₁) (Sum.inl p₁) :=
        ⟨SimpleGraph.Walk.cons (v := Sum.inl p₁) hp₁ SimpleGraph.Walk.nil⟩
      cases v with
      | inl p₂ => exact h1.trans (hpt_reach p₁ p₂)
      | inr l₂ =>
        obtain ⟨p₂, hp₂⟩ := hline_pt l₂
        exact (h1.trans (hpt_reach p₁ p₂)).trans
          ⟨SimpleGraph.Walk.cons (v := Sum.inr l₂) hp₂ SimpleGraph.Walk.nil⟩
  have hGdeg : ∀ v : V, G.degree v = k := by
    intro v
    cases v with
    | inl p =>
      have hbij : (G.neighborFinset (Sum.inl p)).card = Fintype.card { l : L // p ∈ l } := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun w => match w with
              | ⟨Sum.inr l, hw⟩ => ⟨l, (G.mem_neighborFinset _ _).mp hw⟩
              | ⟨Sum.inl _, hw⟩ => False.elim ((G.mem_neighborFinset _ _).mp hw)
            invFun := fun l => ⟨Sum.inr l.1, (G.mem_neighborFinset _ _).mpr l.2⟩
            left_inv := fun w => by
              rcases w with ⟨u | l, hw⟩
              · exact False.elim ((G.mem_neighborFinset _ _).mp hw)
              · rfl
            right_inv := fun _ => rfl }
      have hlc := Configuration.ProjectivePlane.lineCount_eq (P := P) (L := L) p
      rw [Configuration.lineCount, Nat.card_eq_fintype_card] at hlc
      change (G.neighborFinset (Sum.inl p)).card = k
      rw [hbij, hlc]
    | inr l =>
      have hbij : (G.neighborFinset (Sum.inr l)).card = Fintype.card { p : P // p ∈ l } := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun w => match w with
              | ⟨Sum.inl p, hw⟩ => ⟨p, (G.mem_neighborFinset _ _).mp hw⟩
              | ⟨Sum.inr _, hw⟩ => False.elim ((G.mem_neighborFinset _ _).mp hw)
            invFun := fun p => ⟨Sum.inl p.1, (G.mem_neighborFinset _ _).mpr p.2⟩
            left_inv := fun w => by
              rcases w with ⟨p | u, hw⟩
              · rfl
              · exact False.elim ((G.mem_neighborFinset _ _).mp hw)
            right_inv := fun _ => rfl }
      have hpc := Configuration.ProjectivePlane.pointCount_eq (P := P) l
      rw [Configuration.pointCount, Nat.card_eq_fintype_card] at hpc
      change (G.neighborFinset (Sum.inr l)).card = k
      rw [hbij, hpc]
  let P_act : Finset V := Finset.univ.filter (fun v : V => v.isLeft)
  have hP_card : P_act.card = R := by
    have hbij : P_act.card = Fintype.card P := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun v => match v with
            | ⟨Sum.inl p, _⟩ => p
            | ⟨Sum.inr _, hv⟩ => by simp [P_act] at hv
          invFun := fun p => ⟨Sum.inl p, by simp [P_act]⟩
          left_inv := fun v => by
            rcases v with ⟨p | l, hv⟩
            · rfl
            · simp [P_act] at hv
          right_inv := fun _ => rfl }
    rw [hbij, hcardP, hR]
  have hPne : P_act.Nonempty := Finset.card_pos.mp (by omega)
  let N : NoisyTwoStepNet G :=
    { α := bpAlpha
      β := fun _ => ZMod 2
      γ := bpGamma
      ε1 := fun _ => Unit
      ε2 := bpEps2
      PX := FinDist.pi bpQx
      PE1 := fun _ => FinDist.unit
      PE2 := bpQe2 ε hε0.le hε1.le
      f1 := fun w nbr _ => match w, nbr with
        | Sum.inl _, _ => 0
        | Sum.inr l, nbr => ∑ p : P, if hp : p ∈ l then nbr (Sum.inl p) hp else 0
      f2 := fun v xv msg e2v => match v, xv, msg, e2v with
        | Sum.inl p, xv, msg, e2v => if e2v then none else
            some ((q • xv) + ∑ l : L, if hl : p ∈ l then msg (Sum.inr l) hl else 0)
        | Sum.inr _, _, _, _ => () }
  have hPX_val : ∀ x : ∀ v : V, N.α v, N.PX.p x = ((2 : ℝ) ^ P_act.card)⁻¹ := fun x => by
    change ∏ v : V, (bpQx v).p (x v) = ((2 : ℝ) ^ P_act.card)⁻¹
    rw [← Finset.prod_mul_prod_compl P_act]
    have h1' : (∏ v ∈ P_act, (bpQx v).p (x v)) = ((2 : ℝ) ^ P_act.card)⁻¹ := by
      calc ∏ v ∈ P_act, (bpQx v).p (x v)
          = ∏ _v ∈ P_act, (2 : ℝ)⁻¹ := Finset.prod_congr rfl fun v hv => by
              cases v with
              | inl _ => simp [bpQx, FinDist.uniform]
              | inr _ => simp [P_act] at hv
        _ = ((2 : ℝ)⁻¹) ^ P_act.card := Finset.prod_const _
        _ = ((2 : ℝ) ^ P_act.card)⁻¹ := inv_pow (2 : ℝ) P_act.card
    have h2' : (∏ v ∈ P_actᶜ, (bpQx v).p (x v)) = 1 := Finset.prod_eq_one fun v hv => by
      cases v with
      | inl _ => simp [P_act] at hv
      | inr _ => rfl
    rw [h1', h2', mul_one]
  have hα_act : ∀ v ∈ P_act, N.α v = ZMod 2 := fun v hv => by
    cases v with | inl _ => rfl | inr _ => simp [P_act] at hv
  have hα_inact : ∀ v ∉ P_act, Subsingleton (N.α v) := fun v hv => by
    cases v with | inl _ => simp [P_act] at hv | inr _ => exact inferInstanceAs (Subsingleton Unit)
  have hε2_act : ∀ v ∈ P_act, N.ε2 v = Bool := fun v hv => by
    cases v with | inl _ => rfl | inr _ => simp [P_act] at hv
  have hε2_inact : ∀ v ∉ P_act, Subsingleton (N.ε2 v) := fun v hv => by
    cases v with | inl _ => simp [P_act] at hv | inr _ => exact inferInstanceAs (Subsingleton Unit)
  have hγ_act : ∀ v ∈ P_act, N.γ v = Option (ZMod 2) := fun v hv => by
    cases v with | inl _ => rfl | inr _ => simp [P_act] at hv
  have hγ_inact : ∀ v ∉ P_act, Subsingleton (N.γ v) := fun v hv => by
    cases v with | inl _ => simp [P_act] at hv | inr _ => exact inferInstanceAs (Subsingleton Unit)
  have hZi_act : ∀ (v : V) (hv : v ∈ P_act) (ω : N.Space),
      cast (hγ_act v hv) (N.Zi v ω) =
        if cast (hε2_act v hv) (ω.2.2 v) then none
        else some (∑ p ∈ P_act.attach, cast (hα_act p.1 p.2) (ω.1 p.1)) := by
    intro v hv ω
    cases v with
    | inr _ => simp [P_act] at hv
    | inl p =>
      dsimp only [NoisyTwoStepNet.Zi, NoisyTwoStepNet.U, N]
      simp only [cast_eq]
      split_ifs with he2
      · rfl
      · congr 1
        let xP : P → ZMod 2 := fun p' => ω.1 (Sum.inl p')
        let xp : ZMod 2 := ω.1 (Sum.inl p)
        have h1' : (q • xp) +
            (∑ l : L, if hl : p ∈ l then ∑ p' : P, if hp' : p' ∈ l then xP p' else 0 else 0) =
            (q • xP p) + ∑ l ∈ Finset.univ.filter (fun l : L => p ∈ l),
              ∑ p' ∈ Finset.univ.filter (fun p' : P => p' ∈ l), xP p' := by
          congr 1
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs with hl
          · rw [Finset.sum_filter]; rfl
          · rfl
        rw [h1', projPlane_zmod2_parity_identity xP p]
        refine Finset.sum_bij
          (fun p' _ => ⟨Sum.inl p', by simp [P_act]⟩)
          (fun _ _ => Finset.mem_attach _ _)
          (fun a _ b _ h => Sum.inl.inj (congrArg Subtype.val h))
          (fun b _ => by
            rcases b with ⟨p' | l', hb⟩
            · exact ⟨p', Finset.mem_univ _, rfl⟩
            · simp [P_act] at hb)
          (fun _ _ => rfl)
  obtain ⟨hact, hinact, hglob⟩ := parity_bec_echo_and_mi P_act hPne ε hε0.le hε1.le N
    hα_act hα_inact hPX_val (fun _ => inferInstanceAs (Subsingleton Unit))
    hε2_act hε2_inact (fun v hv b => by cases v with | inl _ => rfl | inr _ => simp [P_act] at hv)
    hγ_act hγ_inact hZi_act
  have hsum_echo : ∑ i : V, N.localEcho i = (R : ℝ) * (1 - ε) * Real.log 2 := by
    rw [← Finset.sum_add_sum_compl P_act]
    have h1' : ∑ i ∈ P_act, N.localEcho i = (R : ℝ) * ((1 - ε) * Real.log 2) := by
      calc ∑ i ∈ P_act, N.localEcho i = ∑ _i ∈ P_act, ((1 - ε) * Real.log 2) :=
            Finset.sum_congr rfl fun i hi => hact i hi
        _ = (P_act.card : ℝ) * ((1 - ε) * Real.log 2) := by simp
        _ = (R : ℝ) * ((1 - ε) * Real.log 2) := by rw [hP_card]
    have h2' : ∑ i ∈ P_actᶜ, N.localEcho i = 0 :=
      Finset.sum_eq_zero fun i hi => hinact i (Finset.mem_compl.mp hi)
    rw [h1', h2', add_zero]; ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow_lt_eps : ε ^ R < ε := by
    have h := pow_lt_pow_right_of_lt_one₀ hε0 hε1 (by omega : 1 < R)
    simpa using h
  have hpow_lt_one : ε ^ R < 1 := lt_trans hpow_lt_eps hε1
  have hpow_pos : 0 < ε ^ R := pow_pos hε0 R
  have hglob' : N.globalMI = (1 - ε ^ R) * Real.log 2 := by rw [hglob, hP_card]
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hR_eps_lt : (R : ℝ) * ε < 1 := by
    rw [← hR] at hεR
    have hmul := mul_lt_mul_of_pos_left hεR hR_pos
    rwa [mul_inv_cancel₀ hR_pos.ne'] at hmul
  have hk_cast : (k * (k - 1) : ℝ) = (R : ℝ) - 1 := by
    rw [hR]; dsimp only [k]; push_cast; ring
  -- Genuine positive Tick-2 erasure noise: `H(Z_p | X) = H_2(ε) > 0` for every point `p : P`!
  have hnoise_pos : ∀ p : P, 0 < N.dist.H_cond (N.Zi (Sum.inl p)) N.X := by
    intro p
    let bp : N.Space → Bool := fun ω => ω.2.2 (Sum.inl p)
    let Sact : (∀ v : V, N.α v) → ZMod 2 := fun x =>
      ∑ q ∈ P_act.attach, cast (hα_act q.1 q.2) (x q.1)
    have hZ_p : ∀ ω : N.Space,
        N.Zi (Sum.inl p) ω = if bp ω = true then none else some (Sact (N.X ω)) := by
      intro ω
      have hp_act : (Sum.inl p : V) ∈ P_act := by simp [P_act]
      have h1 := hZi_act (Sum.inl p) hp_act ω
      dsimp only [bp, Sact, NoisyTwoStepNet.X]
      simpa using h1
    -- `(N.Zi (Sum.inl p) ω, N.X ω)` is in bijection with `(bp ω, N.X ω)`!
    let enc : Bool × (∀ v : V, N.α v) → N.γ (Sum.inl p) × (∀ v : V, N.α v) :=
      fun ⟨b, x⟩ => (if b = true then none else some (Sact x), x)
    have henc_inj : Function.Injective enc := by
      rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ h
      have hx : x₁ = x₂ := (Prod.mk.inj h).2
      have hb_eq := (Prod.mk.inj h).1
      cases b₁ <;> cases b₂ <;> simp at hb_eq
      · exact Prod.ext rfl hx
      · exact Prod.ext rfl hx
    have hpair_eq : (fun ω => (N.Zi (Sum.inl p) ω, N.X ω)) = enc ∘ fun ω => (bp ω, N.X ω) := by
      funext ω; exact Prod.ext (hZ_p ω) rfl
    have hH_pair : N.dist.H (fun ω => (N.Zi (Sum.inl p) ω, N.X ω)) =
        N.dist.H (fun ω => (bp ω, N.X ω)) := by
      rw [hpair_eq, N.dist.H_comp_injective _ enc henc_inj]
    -- Exact marginal of coordinate `Sum.inl p` under `FinDist.pi N.PE2`:
    have hpi_coord : ∀ b : Bool,
        (∑ e2 : ∀ v, N.ε2 v, if e2 (Sum.inl p) = b then (FinDist.pi N.PE2).p e2 else 0) =
          (N.PE2 (Sum.inl p)).p b := by
      intro b
      let eqv := Equiv.piSplitAt (Sum.inl p) N.ε2
      have hfac : ∀ e2 : ∀ v, N.ε2 v,
          (FinDist.pi N.PE2).p e2 =
            (N.PE2 (Sum.inl p)).p (e2 (Sum.inl p)) *
              ∏ v : {v : V // v ≠ Sum.inl p}, (N.PE2 v.1).p (e2 v.1) := fun e2 => by
        simp only [FinDist.pi]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (Sum.inl p))]
        congr 1
        have hps : ∏ v ∈ Finset.univ.erase (Sum.inl p), (N.PE2 v).p (e2 v) =
            ∏ v : {v : V // v ≠ Sum.inl p}, (N.PE2 v.1).p (e2 v.1) :=
          Finset.prod_subtype (Finset.univ.erase (Sum.inl p)) (fun _ => by simp)
            (fun v => (N.PE2 v).p (e2 v))
        exact hps
      rw [Fintype.sum_equiv eqv _ (fun fg => if fg.1 = b then
          (N.PE2 (Sum.inl p)).p fg.1 * ∏ v : {v : V // v ≠ Sum.inl p}, (N.PE2 v.1).p (fg.2 v) else 0)
        (fun e2 => by rw [hfac e2]; rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
      · simp only [↓reduceIte, ← Finset.mul_sum]
        have hrest1 : (∑ g : ∀ v : {v : V // v ≠ Sum.inl p}, N.ε2 v.1,
            ∏ v : {v : V // v ≠ Sum.inl p}, (N.PE2 v.1).p (g v)) = 1 :=
          (FinDist.pi (fun v : {v : V // v ≠ Sum.inl p} => N.PE2 v.1)).sum_one
        rw [hrest1, mul_one]
      · intro c _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ b) h
    have hbp_prob : ∀ b : Bool, N.dist.prob bp b = if b = true then ε else 1 - ε := by
      intro b
      simp only [FinDist.prob, FinDist.map, NoisyTwoStepNet.dist, FinDist.prod, Fintype.sum_prod_type]
      have hinner : ∀ (x : ∀ v, N.α v) (e1 : ∀ v, N.ε1 v),
          (∑ e2 : ∀ v, N.ε2 v, if bp (x, (e1, e2)) = b then
            N.PX.p x * ((FinDist.pi N.PE1).p e1 * (FinDist.pi N.PE2).p e2) else 0) =
          N.PX.p x * (FinDist.pi N.PE1).p e1 * (N.PE2 (Sum.inl p)).p b := by
        intro x e1
        have h1 : (∑ e2 : ∀ v, N.ε2 v, if e2 (Sum.inl p) = b then
              N.PX.p x * ((FinDist.pi N.PE1).p e1 * (FinDist.pi N.PE2).p e2) else 0) =
            N.PX.p x * (FinDist.pi N.PE1).p e1 *
              ∑ e2 : ∀ v, N.ε2 v, if e2 (Sum.inl p) = b then (FinDist.pi N.PE2).p e2 else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e2 _ => ?_
          by_cases h : e2 (Sum.inl p) = b
          · simp only [h, ↓reduceIte]; ring
          · simp [h]
        rw [h1, hpi_coord b]
      simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum, (FinDist.pi N.PE1).sum_one,
        mul_one, N.PX.sum_one, one_mul]
      cases b <;> rfl
    have hindep_bp_X : ∀ (b : Bool) (x : ∀ v, N.α v),
        N.dist.prob (fun ω => (bp ω, N.X ω)) (b, x) = N.dist.prob bp b * N.dist.prob N.X x := by
      intro b x
      have hX_prob : N.dist.prob N.X x = N.PX.p x := by
        simp only [FinDist.prob, FinDist.map, NoisyTwoStepNet.dist, FinDist.prod, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single x]
        · simp only [NoisyTwoStepNet.X, ↓reduceIte]
          simp_rw [← Finset.mul_sum, (FinDist.pi N.PE2).sum_one, mul_one,
            (FinDist.pi N.PE1).sum_one, mul_one]
        · intro x' _ hne
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [NoisyTwoStepNet.X, hne]
        · intro h; exact absurd (Finset.mem_univ x) h
      rw [hX_prob, hbp_prob b]
      simp only [FinDist.prob, FinDist.map, NoisyTwoStepNet.dist, FinDist.prod, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · have h2 : (∑ e1 : ∀ v, N.ε1 v, ∑ e2 : ∀ v, N.ε2 v,
            if (e2 (Sum.inl p), x) = (b, x) then
              N.PX.p x * ((FinDist.pi N.PE1).p e1 * (FinDist.pi N.PE2).p e2) else 0) =
            N.PX.p x *
              ∑ e2 : ∀ v, N.ε2 v, if e2 (Sum.inl p) = b then (FinDist.pi N.PE2).p e2 else 0 := by
          simp_rw [Prod.mk.injEq, and_true]
          calc (∑ e1 : ∀ v, N.ε1 v, ∑ e2 : ∀ v, N.ε2 v,
                  if e2 (Sum.inl p) = b then
                    N.PX.p x * ((FinDist.pi N.PE1).p e1 * (FinDist.pi N.PE2).p e2) else 0)
              = ∑ e1 : ∀ v, N.ε1 v, N.PX.p x * (FinDist.pi N.PE1).p e1 *
                  ∑ e2 : ∀ v, N.ε2 v, if e2 (Sum.inl p) = b then (FinDist.pi N.PE2).p e2 else 0 := by
                refine Finset.sum_congr rfl fun e1 _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e2 _ => ?_
                by_cases h : e2 (Sum.inl p) = b
                · simp only [h, ↓reduceIte]; ring
                · simp [h]
            _ = (N.PX.p x * ∑ e1 : ∀ v, N.ε1 v, (FinDist.pi N.PE1).p e1) *
                  ∑ e2 : ∀ v, N.ε2 v, if e2 (Sum.inl p) = b then (FinDist.pi N.PE2).p e2 else 0 := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
            _ = _ := by rw [(FinDist.pi N.PE1).sum_one, mul_one]
        have hstep : (∑ e1 : ∀ v, N.ε1 v, ∑ e2 : ∀ v, N.ε2 v,
            if (bp (x, e1, e2), N.X (x, e1, e2)) = (b, x) then
              N.PX.p x * ((FinDist.pi N.PE1).p e1 * (FinDist.pi N.PE2).p e2) else 0) =
            ∑ e1 : ∀ v, N.ε1 v, ∑ e2 : ∀ v, N.ε2 v,
              if (e2 (Sum.inl p), x) = (b, x) then
                N.PX.p x * ((FinDist.pi N.PE1).p e1 * (FinDist.pi N.PE2).p e2) else 0 :=
          Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => by
            by_cases h : e2 (Sum.inl p) = b <;> simp [bp, NoisyTwoStepNet.X, h]
        rw [hstep, h2, hpi_coord b]
        have hp2 : (N.PE2 (Sum.inl p)).p b = if b = true then ε else 1 - ε := by cases b <;> rfl
        rw [hp2]; ring
      · intro x' _ hne
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [NoisyTwoStepNet.X, hne]
      · intro h; exact absurd (Finset.mem_univ x) h
    have hMI0 : N.dist.MI bp N.X = 0 := (N.dist.MI_eq_zero_iff bp N.X).mpr hindep_bp_X
    have hHcond_eq : N.dist.H_cond (N.Zi (Sum.inl p)) N.X = N.dist.H bp := by
      simp only [FinDist.H_cond, FinDist.MI] at hMI0 ⊢
      rw [hH_pair]; linarith
    rw [hHcond_eq]
    simp only [FinDist.H, FinDist.ent]
    have huniv_bool : (Finset.univ : Finset Bool) = {true, false} := by decide
    rw [huniv_bool, Finset.sum_pair (by decide : true ≠ false)]
    have ht : (N.dist.map bp).p true = ε := by simpa [FinDist.prob] using hbp_prob true
    have hf : (N.dist.map bp).p false = 1 - ε := by simpa [FinDist.prob] using hbp_prob false
    rw [ht, hf, Real.negMulLog, Real.negMulLog]
    have hlog1 : Real.log ε < 0 := Real.log_neg hε0 hε1
    have hlog2' : Real.log (1 - ε) < 0 := Real.log_neg (by linarith) (by linarith)
    nlinarith
  refine ⟨instDec, hcardV, hGconn, hGdeg, N, ?_, ?_, hglob', hnoise_pos, ?_, ?_⟩
  · rw [hglob']; exact mul_pos (by linarith) hlog2
  · intro p; exact hact (Sum.inl p) (by simp [P_act])
  · rw [hsum_echo, hglob', hk_cast]
    have h1' : ((R : ℝ) - 1) * (1 - ε ^ R) < (R : ℝ) * (1 - ε) := by
      have hpos_R1 : (0 : ℝ) < (R : ℝ) - 1 := by
        have : (7 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge
        linarith
      nlinarith
    have h2' := mul_lt_mul_of_pos_right h1' hlog2
    linarith
  · rw [hsum_echo, hglob']
    have h1' : (R : ℝ) * (1 - ε) < (R : ℝ) * (1 - ε ^ R) :=
      mul_lt_mul_of_pos_left (by linarith) hR_pos
    have h2' := mul_lt_mul_of_pos_right h1' hlog2
    linarith

end SharpnessAndNoisyCertification

/-! ## Section 5: Emergent Zero-Noise Determinism at Exact Equality -/

section EmergentDeterminism

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Bayesian posterior distribution over global inputs `X` given local Tick-2 observation `Z_p = z`. -/
noncomputable def NoisyTwoStepNet.posterior {G : SimpleGraph V} [DecidableRel G.Adj]
    (N : NoisyTwoStepNet G) (p : V) (z : N.γ p) : (∀ v : V, N.α v) → ℝ :=
  fun x => N.dist.prob (fun ω => (N.X ω, N.Zi p ω)) (x, z) / N.dist.prob (N.Zi p) z

/-- Two random variables that agree everywhere on the positive-probability support of `P`
    have identical pushforward probabilities. -/
private lemma FinDist.prob_congr_ae {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (P : FinDist Ω) {f g : Ω → α} (h : ∀ ω, 0 < P.p ω → f ω = g ω) (a : α) :
    P.prob f a = P.prob g a := by
  simp only [FinDist.prob, FinDist.map]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hp : 0 < P.p ω
  · rw [h ω hp]
  · have h0 : P.p ω = 0 := le_antisymm (not_lt.mp hp) (P.nonneg ω)
    simp [h0]

private lemma FinDist.H_congr_ae {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (P : FinDist Ω) {f g : Ω → α} (h : ∀ ω, 0 < P.p ω → f ω = g ω) :
    P.H f = P.H g := by
  change ∑ a : α, Real.negMulLog (P.prob f a) = ∑ a : α, Real.negMulLog (P.prob g a)
  exact Finset.sum_congr rfl fun a _ => congrArg Real.negMulLog (P.prob_congr_ae h a)

private lemma FinDist.MI_congr_ae_left {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : FinDist Ω) {f₁ f₂ : Ω → α} (g : Ω → β)
    (h : ∀ ω, 0 < P.p ω → f₁ ω = f₂ ω) :
    P.MI f₁ g = P.MI f₂ g := by
  simp only [FinDist.MI]
  have h1 : P.H f₁ = P.H f₂ := P.H_congr_ae h
  have h2 : P.H (fun ω => (f₁ ω, g ω)) = P.H (fun ω => (f₂ ω, g ω)) :=
    P.H_congr_ae fun ω hp => Prod.ext (h ω hp) rfl
  rw [h1, h2]

private lemma FinDist.MI_congr_ae_right {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : FinDist Ω) (f : Ω → α) {g₁ g₂ : Ω → β}
    (h : ∀ ω, 0 < P.p ω → g₁ ω = g₂ ω) :
    P.MI f g₁ = P.MI f g₂ := by
  simp only [FinDist.MI]
  have h1 : P.H g₁ = P.H g₂ := P.H_congr_ae h
  have h2 : P.H (fun ω => (f ω, g₁ ω)) = P.H (fun ω => (f ω, g₂ ω)) :=
    P.H_congr_ae fun ω hp => Prod.ext rfl (h ω hp)
  rw [h1, h2]

/-- Mutual information of `X` with any deterministic function `φ ∘ X` equals `H(φ ∘ X)`. -/
private lemma FinDist.MI_comp_self {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : FinDist Ω) (X : Ω → α) (φ : α → β) :
    P.MI X (φ ∘ X) = P.H (φ ∘ X) := by
  simp only [FinDist.MI]
  let e : α → α × β := fun a => (a, φ a)
  have he : Function.Injective e := fun a₁ a₂ h => (Prod.mk.inj h).1
  have hpair : (fun ω => (X ω, (φ ∘ X) ω)) = e ∘ X := rfl
  rw [hpair, P.H_comp_injective X e he]
  ring

/-- `CMI f g h = H_cond g h - H_cond g (f, h)` (symmetric form of conditional mutual information). -/
private lemma FinDist.CMI_eq_H_cond_sub_right {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : FinDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    P.CMI f g h = P.H_cond g h - P.H_cond g (fun ω => (f ω, h ω)) := by
  simp only [FinDist.CMI, FinDist.H_cond]
  have htr : P.H (fun ω => (f ω, (g ω, h ω))) = P.H (fun ω => (g ω, (f ω, h ω))) := by
    let sw : α × (β × γ) ≃ β × (α × γ) :=
      { toFun := fun q => (q.2.1, (q.1, q.2.2))
        invFun := fun q => (q.2.1, (q.1, q.2.2))
        left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    simpa [sw, Function.comp_def] using
      (P.H_comp_injective (fun ω => (f ω, (g ω, h ω))) sw sw.injective).symm
  rw [htr]
  ring

/-- Helper 5A: Marginalization of a product distribution onto a subset of coordinates. -/
private lemma pi_marginal_sub {τ : V → Type} [∀ v, Fintype (τ v)] [∀ v, DecidableEq (τ v)]
    (Q : ∀ v, FinDist (τ v)) (A : Finset V) (eA : ∀ v : ↥A, τ v.1) :
    (∑ e : ∀ v, τ v, if (fun v : ↥A => e v.1) = eA then (FinDist.pi Q).p e else 0) =
      ∏ v : ↥A, (Q v.1).p (eA v) := by
  classical
  let C : Finset V := Aᶜ
  let eqv : (∀ v : V, τ v) ≃ (∀ v : ↥A, τ v.1) × (∀ v : ↥C, τ v.1) :=
    { toFun := fun e => (fun v => e v.1, fun v => e v.1)
      invFun := fun fg v => if hv : v ∈ A then fg.1 ⟨v, hv⟩ else fg.2 ⟨v, Finset.mem_compl.mpr hv⟩
      left_inv := fun e => by funext v; by_cases hv : v ∈ A <;> simp [hv]
      right_inv := fun ⟨f, g⟩ => by
        ext ⟨v, hv⟩
        · simp [hv]
        · have hnv : v ∉ A := Finset.mem_compl.mp hv; simp [hnv] }
  have hfac : ∀ e : ∀ v, τ v,
      (FinDist.pi Q).p e = (∏ v : ↥A, (Q v.1).p (e v.1)) * ∏ v : ↥C, (Q v.1).p (e v.1) := fun e => by
    change (∏ v : V, (Q v).p (e v)) = _
    rw [Finset.prod_coe_sort A (fun v => (Q v).p (e v)),
      Finset.prod_coe_sort C (fun v => (Q v).p (e v))]
    exact (Finset.prod_mul_prod_compl A (fun v => (Q v).p (e v))).symm
  rw [Fintype.sum_equiv eqv _ (fun fg => if fg.1 = eA then
      (∏ v : ↥A, (Q v.1).p (fg.1 v)) * ∏ v : ↥C, (Q v.1).p (fg.2 v) else 0)
    (fun e => by rw [hfac e]; rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single eA]
  · simp only [↓reduceIte, ← Finset.mul_sum]
    have hC1 : (∑ g : ∀ v : ↥C, τ v.1, ∏ v : ↥C, (Q v.1).p (g v)) = 1 :=
      (FinDist.pi (fun v : ↥C => Q v.1)).sum_one
    rw [hC1, mul_one]
  · intro f _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ eA) h

open Classical in
/-- Helper 5B: Disjoint noise bundles `(E1_B, E2_D)` are unconditionally independent of `(X, E1_A, E2_C)`. -/
private lemma noisy_disjoint_noise_indep {G : SimpleGraph V} [DecidableRel G.Adj]
    (N : NoisyTwoStepNet G) (A B C D : Finset V) (hAB : Disjoint A B) (hCD : Disjoint C D)
    (x : ∀ v, N.α v) (e1A : ∀ v : ↥A, N.ε1 v.1) (e2C : ∀ v : ↥C, N.ε2 v.1)
    (e1B : ∀ v : ↥B, N.ε1 v.1) (e2D : ∀ v : ↥D, N.ε2 v.1) :
    N.dist.prob (fun ω => ((ω.1, (fun v : ↥A => ω.2.1 v.1, fun v : ↥C => ω.2.2 v.1)),
        (fun v : ↥B => ω.2.1 v.1, fun v : ↥D => ω.2.2 v.1)))
      ((x, (e1A, e2C)), (e1B, e2D)) =
    N.dist.prob (fun ω => (ω.1, (fun v : ↥A => ω.2.1 v.1, fun v : ↥C => ω.2.2 v.1)))
      (x, (e1A, e2C)) *
    N.dist.prob (fun ω => (fun v : ↥B => ω.2.1 v.1, fun v : ↥D => ω.2.2 v.1)) (e1B, e2D) := by
  have hsplit_pair : ∀ {τ : V → Type} [∀ v, Fintype (τ v)] [∀ v, DecidableEq (τ v)]
      (Q : ∀ v, FinDist (τ v)) (U W : Finset V) (hUW : Disjoint U W)
      (eU : ∀ v : ↥U, τ v.1) (eW : ∀ v : ↥W, τ v.1),
      (∑ e : ∀ v, τ v, if (fun v : ↥U => e v.1) = eU ∧ (fun v : ↥W => e v.1) = eW then
        (FinDist.pi Q).p e else 0) =
        (∏ v : ↥U, (Q v.1).p (eU v)) * ∏ v : ↥W, (Q v.1).p (eW v) := by
    intro τ _ _ Q U W hUW eU eW
    let eUW : ∀ v : ↥(U ∪ W), τ v.1 := fun v =>
      if hv : v.1 ∈ U then eU ⟨v.1, hv⟩
      else eW ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hv⟩
    have hiff : ∀ e : ∀ v, τ v,
        ((fun v : ↥U => e v.1) = eU ∧ (fun v : ↥W => e v.1) = eW) ↔
          (fun v : ↥(U ∪ W) => e v.1) = eUW := by
      intro e; constructor
      · rintro ⟨h1, h2⟩; funext ⟨v, hv⟩
        by_cases hvU : v ∈ U
        · simp only [eUW, hvU, ↓reduceDIte]; exact congrFun h1 ⟨v, hvU⟩
        · have hvW : v ∈ W := (Finset.mem_union.mp hv).resolve_left hvU
          simp only [eUW, hvU, ↓reduceDIte]; exact congrFun h2 ⟨v, hvW⟩
      · intro h; refine ⟨?_, ?_⟩
        · funext ⟨v, hvU⟩
          have h1 := congrFun h ⟨v, Finset.mem_union_left W hvU⟩
          simpa [eUW, hvU] using h1
        · funext ⟨v, hvW⟩
          have hvU : v ∉ U := Finset.disjoint_right.mp hUW hvW
          have h1 := congrFun h ⟨v, Finset.mem_union_right U hvW⟩
          simpa [eUW, hvU] using h1
    have hsum_eq : (∑ e : ∀ v, τ v, if (fun v : ↥U => e v.1) = eU ∧ (fun v : ↥W => e v.1) = eW then
          (FinDist.pi Q).p e else 0) =
        ∑ e : ∀ v, τ v, if (fun v : ↥(U ∪ W) => e v.1) = eUW then (FinDist.pi Q).p e else 0 :=
      Finset.sum_congr rfl fun e _ => by simp [hiff e]
    rw [hsum_eq, pi_marginal_sub Q (U ∪ W) eUW]
    let f : V → ℝ := fun v =>
      if hvU : v ∈ U then (Q v).p (eU ⟨v, hvU⟩)
      else if hvW : v ∈ W then (Q v).p (eW ⟨v, hvW⟩)
      else 1
    have hLHS : (∏ v : ↥(U ∪ W), (Q v.1).p (eUW v)) = ∏ v ∈ U ∪ W, f v := by
      rw [← Finset.prod_coe_sort (U ∪ W) f]
      refine Finset.prod_congr rfl fun ⟨v, hv⟩ _ => ?_
      by_cases hvU : v ∈ U
      · simp [eUW, f, hvU]
      · have hvW : v ∈ W := (Finset.mem_union.mp hv).resolve_left hvU
        simp [eUW, f, hvU, hvW]
    have hU : (∏ v ∈ U, f v) = ∏ v : ↥U, (Q v.1).p (eU v) := by
      rw [← Finset.prod_coe_sort U f]
      refine Finset.prod_congr rfl fun ⟨v, hv⟩ _ => by simp [f, hv]
    have hW : (∏ v ∈ W, f v) = ∏ v : ↥W, (Q v.1).p (eW v) := by
      rw [← Finset.prod_coe_sort W f]
      refine Finset.prod_congr rfl fun ⟨v, hv⟩ _ => ?_
      have hvU : v ∉ U := Finset.disjoint_right.mp hUW hv
      simp [f, hvU, hv]
    rw [hLHS, Finset.prod_union hUW, hU, hW]
  have hL : N.dist.prob (fun ω => ((ω.1, (fun v : ↥A => ω.2.1 v.1, fun v : ↥C => ω.2.2 v.1)),
        (fun v : ↥B => ω.2.1 v.1, fun v : ↥D => ω.2.2 v.1)))
      ((x, (e1A, e2C)), (e1B, e2D)) =
      N.PX.p x * ((∏ v : ↥A, (N.PE1 v.1).p (e1A v)) * (∏ v : ↥B, (N.PE1 v.1).p (e1B v))) *
        ((∏ v : ↥C, (N.PE2 v.1).p (e2C v)) * (∏ v : ↥D, (N.PE2 v.1).p (e2D v))) := by
    simp only [FinDist.prob, FinDist.map, NoisyTwoStepNet.dist, FinDist.prod, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · have hfac : (∑ e1 : ∀ v, N.ε1 v, ∑ e2 : ∀ v, N.ε2 v,
          if ((x, (fun v : ↥A => e1 v.1, fun v : ↥C => e2 v.1)),
              (fun v : ↥B => e1 v.1, fun v : ↥D => e2 v.1)) = ((x, (e1A, e2C)), (e1B, e2D))
          then N.PX.p x * ((FinDist.pi N.PE1).p e1 * (FinDist.pi N.PE2).p e2) else 0) =
          N.PX.p x * ((∑ e1 : ∀ v, N.ε1 v, if (fun v : ↥A => e1 v.1) = e1A ∧
            (fun v : ↥B => e1 v.1) = e1B then (FinDist.pi N.PE1).p e1 else 0) *
            (∑ e2 : ∀ v, N.ε2 v, if (fun v : ↥C => e2 v.1) = e2C ∧
            (fun v : ↥D => e2 v.1) = e2D then (FinDist.pi N.PE2).p e2 else 0)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e1 _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e2 _ => ?_
        by_cases h1 : (fun v : ↥A => e1 v.1) = e1A <;>
          by_cases h2 : (fun v : ↥B => e1 v.1) = e1B <;>
          by_cases h3 : (fun v : ↥C => e2 v.1) = e2C <;>
          by_cases h4 : (fun v : ↥D => e2 v.1) = e2D <;>
          simp [h1, h2, h3, h4]
      rw [hfac, hsplit_pair N.PE1 A B hAB e1A e1B, hsplit_pair N.PE2 C D hCD e2C e2D]
      ring
    · intro x' _ hne
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hR1 : N.dist.prob (fun ω => (ω.1, (fun v : ↥A => ω.2.1 v.1, fun v : ↥C => ω.2.2 v.1)))
      (x, (e1A, e2C)) =
      N.PX.p x * ((∏ v : ↥A, (N.PE1 v.1).p (e1A v)) * ∏ v : ↥C, (N.PE2 v.1).p (e2C v)) := by
    simp only [FinDist.prob, FinDist.map, NoisyTwoStepNet.dist, FinDist.prod, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · have hfac : (∑ e1 : ∀ v, N.ε1 v, ∑ e2 : ∀ v, N.ε2 v,
          if (x, (fun v : ↥A => e1 v.1, fun v : ↥C => e2 v.1)) = (x, (e1A, e2C))
          then N.PX.p x * ((FinDist.pi N.PE1).p e1 * (FinDist.pi N.PE2).p e2) else 0) =
          N.PX.p x * ((∑ e1 : ∀ v, N.ε1 v, if (fun v : ↥A => e1 v.1) = e1A
            then (FinDist.pi N.PE1).p e1 else 0) *
            (∑ e2 : ∀ v, N.ε2 v, if (fun v : ↥C => e2 v.1) = e2C
            then (FinDist.pi N.PE2).p e2 else 0)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e1 _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e2 _ => ?_
        by_cases h1 : (fun v : ↥A => e1 v.1) = e1A <;>
          by_cases h3 : (fun v : ↥C => e2 v.1) = e2C <;>
          simp [h1, h3]
      rw [hfac, pi_marginal_sub N.PE1 A e1A, pi_marginal_sub N.PE2 C e2C]
    · intro x' _ hne
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hR2 : N.dist.prob (fun ω => (fun v : ↥B => ω.2.1 v.1, fun v : ↥D => ω.2.2 v.1)) (e1B, e2D) =
      (∏ v : ↥B, (N.PE1 v.1).p (e1B v)) * ∏ v : ↥D, (N.PE2 v.1).p (e2D v) := by
    simp only [FinDist.prob, FinDist.map, NoisyTwoStepNet.dist, FinDist.prod, Fintype.sum_prod_type]
    have hfac : ∀ x' : ∀ v, N.α v,
        (∑ e1 : ∀ v, N.ε1 v, ∑ e2 : ∀ v, N.ε2 v,
          if (fun v : ↥B => e1 v.1, fun v : ↥D => e2 v.1) = (e1B, e2D)
          then N.PX.p x' * ((FinDist.pi N.PE1).p e1 * (FinDist.pi N.PE2).p e2) else 0) =
        N.PX.p x' * ((∏ v : ↥B, (N.PE1 v.1).p (e1B v)) * ∏ v : ↥D, (N.PE2 v.1).p (e2D v)) := fun x' => by
      have h1 : (∑ e1 : ∀ v, N.ε1 v, ∑ e2 : ∀ v, N.ε2 v,
          if (fun v : ↥B => e1 v.1, fun v : ↥D => e2 v.1) = (e1B, e2D)
          then N.PX.p x' * ((FinDist.pi N.PE1).p e1 * (FinDist.pi N.PE2).p e2) else 0) =
          N.PX.p x' * ((∑ e1 : ∀ v, N.ε1 v, if (fun v : ↥B => e1 v.1) = e1B
            then (FinDist.pi N.PE1).p e1 else 0) *
            (∑ e2 : ∀ v, N.ε2 v, if (fun v : ↥D => e2 v.1) = e2D
            then (FinDist.pi N.PE2).p e2 else 0)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e1 _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e2 _ => ?_
        by_cases h2 : (fun v : ↥B => e1 v.1) = e1B <;>
          by_cases h4 : (fun v : ↥D => e2 v.1) = e2D <;>
          simp [h2, h4]
      rw [h1, pi_marginal_sub N.PE1 B e1B, pi_marginal_sub N.PE2 D e2D]
    simp_rw [hfac, ← Finset.sum_mul, N.PX.sum_one, one_mul]
  rw [hL, hR1, hR2]; ring

/-- Helper 5C: Deterministic functions of independent random variables remain independent. -/
private lemma FinDist.prob_comp_indep {Ω α β α' β' : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype α'] [Fintype β'] [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    (P : FinDist Ω) (U : Ω → α) (W : Ω → β)
    (hUW : ∀ u w, P.prob (fun ω => (U ω, W ω)) (u, w) = P.prob U u * P.prob W w)
    (f : α → α') (g : β → β') (u' : α') (w' : β') :
    P.prob (fun ω => (f (U ω), g (W ω))) (u', w') = P.prob (f ∘ U) u' * P.prob (g ∘ W) w' := by
  have hL : P.prob (fun ω => (f (U ω), g (W ω))) (u', w') =
      ∑ u : α, ∑ w : β, if f u = u' ∧ g w = w' then P.prob (fun ω => (U ω, W ω)) (u, w) else 0 := by
    simp only [FinDist.prob, FinDist.map]
    have hmv : ∀ (u : α) (w : β),
        (if f u = u' ∧ g w = w' then ∑ ω : Ω, if (U ω, W ω) = (u, w) then P.p ω else 0 else 0) =
        ∑ ω : Ω, if f u = u' ∧ g w = w' then (if (U ω, W ω) = (u, w) then P.p ω else 0) else 0 :=
      fun _ _ => by split_ifs <;> simp
    simp_rw [hmv]
    have hsw : ∀ u : α, (∑ w : β, ∑ ω : Ω,
        if f u = u' ∧ g w = w' then if (U ω, W ω) = (u, w) then P.p ω else 0 else 0) =
        ∑ ω : Ω, ∑ w : β,
        if f u = u' ∧ g w = w' then if (U ω, W ω) = (u, w) then P.p ω else 0 else 0 :=
      fun _ => Finset.sum_comm
    simp_rw [hsw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (U ω)]
    · rw [Finset.sum_eq_single (W ω)]
      · by_cases h1 : f (U ω) = u' <;> by_cases h2 : g (W ω) = w' <;> simp [h1, h2]
      · intro w _ hne; split_ifs with h1 h2
        · exact absurd (Prod.mk.inj h2).2 hne.symm
        · rfl
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hne
      exact Finset.sum_eq_zero fun w _ => by
        split_ifs with h1 h2
        · exact absurd (Prod.mk.inj h2).1 hne.symm
        · rfl
        · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR1 : P.prob (f ∘ U) u' = ∑ u : α, if f u = u' then P.prob U u else 0 := by
    simp only [FinDist.prob, FinDist.map, Function.comp_def]
    have hmv : ∀ u : α, (if f u = u' then ∑ ω : Ω, if U ω = u then P.p ω else 0 else 0) =
        ∑ ω : Ω, if f u = u' then (if U ω = u then P.p ω else 0) else 0 :=
      fun _ => by split_ifs <;> simp
    simp_rw [hmv]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (U ω)]
    · by_cases h : f (U ω) = u' <;> simp [h]
    · intro u _ hne; split_ifs with h1 h2
      · exact absurd h2 hne.symm
      · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR2 : P.prob (g ∘ W) w' = ∑ w : β, if g w = w' then P.prob W w else 0 := by
    simp only [FinDist.prob, FinDist.map, Function.comp_def]
    have hmv : ∀ w : β, (if g w = w' then ∑ ω : Ω, if W ω = w then P.p ω else 0 else 0) =
        ∑ ω : Ω, if g w = w' then (if W ω = w then P.p ω else 0) else 0 :=
      fun _ => by split_ifs <;> simp
    simp_rw [hmv]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (W ω)]
    · by_cases h : g (W ω) = w' <;> simp [h]
    · intro w _ hne; split_ifs with h1 h2
      · exact absurd h2 hne.symm
      · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR1, hR2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hUW u w]
  by_cases h1 : f u = u' <;> by_cases h2 : g w = w' <;> simp [h1, h2]

/-- Helper 5D: At exact equality `∑ i, localEcho i = R * globalMI` on a balanced bipartite graph,
    every `(p, l) ∈ S × T` splits `globalMI` tightly and every `p, p' ∈ S` satisfy
    `CMI X (Zi p') (Zi p) = 0`. -/
private lemma equality_bipartite_cmi_zero
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} {R : ℕ}
    (hDisj : Disjoint S T) (hUnion : S ∪ T = Finset.univ)
    (hScard : S.card = R) (hTcard : T.card = R) (hR_ge : 2 ≤ R)
    (hnoSS : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    (hnoTT : ∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v)
    (N : NoisyTwoStepNet G)
    (heq : ∑ i : V, N.localEcho i = (R : ℝ) * N.globalMI) :
    (∀ p ∈ S, ∀ l ∈ T, N.localEcho p + N.localEcho l = N.globalMI) ∧
    (∀ p ∈ S, N.dist.H_cond (N.Zi p) (N.Xminus p) = N.dist.H (N.Zi p) ∧
      N.localEcho p = N.dist.MI N.X (N.Zi p)) ∧
    (∀ p ∈ S, ∀ p' ∈ S, N.dist.CMI N.X (N.Zi p') (N.Zi p) = 0) := by
  classical
  have hN_S_sub_T : ∀ p ∈ S, G.neighborFinset p ⊆ T := by
    intro p hp w hw
    have hadj : G.Adj p w := (G.mem_neighborFinset p w).mp hw
    have hwU : w ∈ S ∪ T := hUnion.symm ▸ Finset.mem_univ w
    rcases Finset.mem_union.mp hwU with hwS | hwT
    · exact absurd hadj (hnoSS p hp w hwS)
    · exact hwT
  have hN_T_sub_S : ∀ l ∈ T, G.neighborFinset l ⊆ S := by
    intro l hl w hw
    have hadj : G.Adj l w := (G.mem_neighborFinset l w).mp hw
    have hwU : w ∈ S ∪ T := hUnion.symm ▸ Finset.mem_univ w
    rcases Finset.mem_union.mp hwU with hwS | hwT
    · exact hwS
    · exact absurd hadj (hnoTT l hl w hwT)
  have hpair_indep : ∀ p ∈ S, ∀ l ∈ T,
      ∀ i ∈ ({p, l} : Finset V), ∀ j ∈ ({p, l} : Finset V), ¬ (conflictGraph G).Adj i j := by
    intro p hp l hl i hi j hj ⟨hne, w, hiw, hjw⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact hne (hi.trans hj.symm)
    · rw [hi] at hiw; rw [hj] at hjw
      exact Finset.disjoint_left.mp hDisj
        (hN_T_sub_S l hl ((G.mem_neighborFinset l w).mpr hjw))
        (hN_S_sub_T p hp ((G.mem_neighborFinset p w).mpr hiw))
    · rw [hi] at hiw; rw [hj] at hjw
      exact Finset.disjoint_left.mp hDisj
        (hN_T_sub_S l hl ((G.mem_neighborFinset l w).mpr hiw))
        (hN_S_sub_T p hp ((G.mem_neighborFinset p w).mpr hjw))
    · exact hne (hi.trans hj.symm)
  have hpair_eq : ∀ p ∈ S, ∀ l ∈ T, N.localEcho p + N.localEcho l = N.globalMI := by
    intro p hp l hl
    have hcard_eq : Fintype.card ↥S = Fintype.card ↥T := by simp [hScard, hTcard]
    let e0 : ↥S ≃ ↥T := Fintype.equivOfCardEq hcard_eq
    let σ : ↥S ≃ ↥T := e0.trans (Equiv.swap (e0 ⟨p, hp⟩) ⟨l, hl⟩)
    have hσp : σ ⟨p, hp⟩ = ⟨l, hl⟩ := by simp [σ]
    have hle_each : ∀ a : ↥S, N.localEcho a.1 + N.localEcho (σ a).1 ≤ N.globalMI := by
      intro a
      have hne : a.1 ≠ (σ a).1 := fun h => Finset.disjoint_left.mp hDisj a.2 (h ▸ (σ a).2)
      have hbound := N.noisy_indep_echo_le_global_mi {a.1, (σ a).1} (hpair_indep a.1 a.2 (σ a).1 (σ a).2)
      rwa [Finset.sum_pair hne] at hbound
    have hsum_all : ∑ a : ↥S, (N.localEcho a.1 + N.localEcho (σ a).1) = (R : ℝ) * N.globalMI := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ a : ↥S, N.localEcho a.1 = ∑ i ∈ S, N.localEcho i :=
        Finset.sum_coe_sort S N.localEcho
      have h2 : ∑ a : ↥S, N.localEcho (σ a).1 = ∑ j ∈ T, N.localEcho j := by
        rw [Fintype.sum_equiv σ (fun a => N.localEcho (σ a).1) (fun b => N.localEcho b.1) (fun _ => rfl)]
        exact Finset.sum_coe_sort T N.localEcho
      rw [h1, h2, ← Finset.sum_union hDisj, hUnion, heq]
    have hsum_const : ∑ _a : ↥S, N.globalMI = (R : ℝ) * N.globalMI := by simp [hScard]
    by_contra hne_eq
    have hlt : N.localEcho p + N.localEcho l < N.globalMI :=
      lt_of_le_of_ne (by simpa [hσp] using hle_each ⟨p, hp⟩) hne_eq
    have hsum_lt : ∑ a : ↥S, (N.localEcho a.1 + N.localEcho (σ a).1) < ∑ _a : ↥S, N.globalMI :=
      Finset.sum_lt_sum (fun a _ => hle_each a)
        ⟨⟨p, hp⟩, Finset.mem_univ _, by simpa [hσp] using hlt⟩
    linarith
  let XS : N.Space → (∀ a : ↥S, N.α a.1) := fun ω a => ω.1 a.1
  let XT : N.Space → (∀ b : ↥T, N.α b.1) := fun ω b => ω.1 b.1
  let E1S : N.Space → (∀ a : ↥S, N.ε1 a.1) := fun ω a => ω.2.1 a.1
  let E1T : N.Space → (∀ b : ↥T, N.ε1 b.1) := fun ω b => ω.2.1 b.1
  let E2S : N.Space → (∀ a : ↥S, N.ε2 a.1) := fun ω a => ω.2.2 a.1
  let E2T : N.Space → (∀ b : ↥T, N.ε2 b.1) := fun ω b => ω.2.2 b.1
  have hZi_S_factor : ∀ (p : V) (hp : p ∈ S),
      ∃ g : ((∀ a : ↥S, N.α a.1) × ((∀ b : ↥T, N.ε1 b.1) × (∀ a : ↥S, N.ε2 a.1))) → N.γ p,
        N.Zi p = g ∘ fun ω => (XS ω, (E1T ω, E2S ω)) := by
    intro p hp
    refine ⟨fun ⟨xS, e1T, e2S⟩ => N.f2 p (xS ⟨p, hp⟩)
      (fun w hpw =>
        have hwT : w ∈ T := hN_S_sub_T p hp ((G.mem_neighborFinset p w).mpr hpw)
        N.f1 w (fun u hwu =>
          have huS : u ∈ S := hN_T_sub_S w hwT ((G.mem_neighborFinset w u).mpr hwu)
          xS ⟨u, huS⟩) (e1T ⟨w, hwT⟩))
      (e2S ⟨p, hp⟩), ?_⟩
    funext ω; rfl
  have hZi_T_factor : ∀ (l : V) (hl : l ∈ T),
      ∃ g : ((∀ b : ↥T, N.α b.1) × ((∀ a : ↥S, N.ε1 a.1) × (∀ b : ↥T, N.ε2 b.1))) → N.γ l,
        N.Zi l = g ∘ fun ω => (XT ω, (E1S ω, E2T ω)) := by
    intro l hl
    refine ⟨fun ⟨xT, e1S, e2T⟩ => N.f2 l (xT ⟨l, hl⟩)
      (fun w hlw =>
        have hwS : w ∈ S := hN_T_sub_S l hl ((G.mem_neighborFinset l w).mpr hlw)
        N.f1 w (fun u hwu =>
          have huT : u ∈ T := hN_S_sub_T w hwS ((G.mem_neighborFinset w u).mpr hwu)
          xT ⟨u, huT⟩) (e1S ⟨w, hwS⟩))
      (e2T ⟨l, hl⟩), ?_⟩
    funext ω; rfl
  have hpair_tight : ∀ p ∈ S, ∀ l ∈ T,
      N.dist.H_cond (N.Zi p) (N.Xminus p) = N.dist.H (N.Zi p) ∧
      N.dist.H_cond (N.Zi l) (N.Xminus l) = N.dist.H (N.Zi l) ∧
      N.localEcho p = N.dist.MI N.X (N.Zi p) ∧
      N.localEcho l = N.dist.MI N.X (N.Zi l) ∧
      N.dist.MI N.X (fun ω => (N.Zi p ω, N.Zi l ω)) = N.globalMI := by
    intro p hp l hl
    obtain ⟨gS, hgS⟩ := hZi_S_factor p hp
    obtain ⟨gT, hgT⟩ := hZi_T_factor l hl
    have hcond_split : N.dist.H_cond (fun ω => (N.Zi p ω, N.Zi l ω)) N.X =
        N.dist.H_cond (N.Zi p) N.X + N.dist.H_cond (N.Zi l) N.X := by
      apply FinDist.H_cond_pair_of_cond_indep
      intro zp zl x
      have hs := N.prob_split_disjoint_noise T S S T hDisj.symm hDisj
        (fun x' e1T e2S => gS (fun a => x' a.1, (e1T, e2S)))
        (fun x' e1S e2T => gT (fun b => x' b.1, (e1S, e2T))) x zp zl
      have h1 : ∀ ω : N.Space, gS (fun a => ω.1 a.1, (fun v : ↥T => ω.2.1 v.1, fun v : ↥S => ω.2.2 v.1)) = N.Zi p ω :=
        fun ω => congrFun hgS.symm ω
      have h2 : ∀ ω : N.Space, gT (fun b => ω.1 b.1, (fun v : ↥S => ω.2.1 v.1, fun v : ↥T => ω.2.2 v.1)) = N.Zi l ω :=
        fun ω => congrFun hgT.symm ω
      simp_rw [h1, h2] at hs
      exact hs
    have hstep_l : N.dist.H_cond (N.Zi l) (N.Xminus l) ≤ N.dist.H_cond (N.Zi l) (N.Zi p) := by
      have hindep_l : ∀ (zl : N.γ l) (xml : ∀ v : {v : V // v ≠ l}, N.α v.1)
          (eS : (∀ b : ↥T, N.ε1 b.1) × (∀ a : ↥S, N.ε2 a.1)),
          N.dist.prob (fun ω => ((N.Zi l ω, N.Xminus l ω), (E1T ω, E2S ω))) ((zl, xml), eS) =
            N.dist.prob (fun ω => (N.Zi l ω, N.Xminus l ω)) (zl, xml) *
              N.dist.prob (fun ω => (E1T ω, E2S ω)) eS := by
        intro zl xml eS
        let fL : ((∀ v, N.α v) × ((∀ a : ↥S, N.ε1 a.1) × (∀ b : ↥T, N.ε2 b.1))) →
            N.γ l × (∀ v : {v : V // v ≠ l}, N.α v.1) :=
          fun ⟨x, e1S, e2T⟩ => (gT (fun b => x b.1, (e1S, e2T)), fun v => x v.1)
        have hcomp := FinDist.prob_comp_indep
          N.dist (fun ω => (ω.1, (E1S ω, E2T ω))) (fun ω => (E1T ω, E2S ω))
          (fun ⟨x, e1S, e2T⟩ ⟨e1T, e2S⟩ => by
            convert noisy_disjoint_noise_indep N S T T S hDisj hDisj.symm x e1S e2T e1T e2S)
          fL id (zl, xml) eS
        have hfL : (fL ∘ fun ω => (ω.1, (E1S ω, E2T ω))) = fun ω => (N.Zi l ω, N.Xminus l ω) := by
          funext ω; exact Prod.ext (congrFun hgT.symm ω) rfl
        have hfL' : (fun ω => (fL (ω.1, (E1S ω, E2T ω)), id (E1T ω, E2S ω))) =
            fun ω => ((N.Zi l ω, N.Xminus l ω), (E1T ω, E2S ω)) := by
          funext ω; exact Prod.ext (congrFun hfL ω) rfl
        rw [hfL, hfL'] at hcomp
        exact hcomp
      have hdrop : N.dist.H_cond (N.Zi l) (N.Xminus l) =
          N.dist.H_cond (N.Zi l) (fun ω => (N.Xminus l ω, (E1T ω, E2S ω))) := by
        have hd := N.dist.H_cond_drop_indep (N.Zi l) (fun ω => (E1T ω, E2S ω)) (N.Xminus l)
          (fun eS zl xml => by convert hindep_l zl xml eS)
        rw [← hd]
        simp only [FinDist.H_cond]
        rw [N.dist.H_pair_swap (fun ω => (E1T ω, E2S ω)) (N.Xminus l)]
        congr 1
        let e := Equiv.prodCongr (Equiv.refl (N.γ l))
          (Equiv.prodComm ((∀ b : ↥T, N.ε1 b.1) × (∀ a : ↥S, N.ε2 a.1))
            (∀ v : {v : V // v ≠ l}, N.α v.1))
        have hc := (N.dist.H_comp_injective
          (fun ω => (N.Zi l ω, ((E1T ω, E2S ω), N.Xminus l ω))) e e.injective).symm
        convert hc using 2; rfl
      rw [hdrop]
      let proj : (∀ v : {v : V // v ≠ l}, N.α v.1) × ((∀ b : ↥T, N.ε1 b.1) × (∀ a : ↥S, N.ε2 a.1)) → N.γ p :=
        fun ⟨xml, e1T, e2S⟩ => gS (fun a => xml ⟨a.1, fun h => Finset.disjoint_left.mp hDisj a.2 (h ▸ hl)⟩,
          (e1T, e2S))
      have hcomp : N.Zi p = proj ∘ fun ω => (N.Xminus l ω, (E1T ω, E2S ω)) := by
        funext ω; rw [hgS]; rfl
      rw [hcomp]
      exact N.dist.H_cond_le_of_comp (N.Zi l) _ proj
    have hstep_p : N.dist.H_cond (N.Zi p) (N.Xminus p) ≤ N.dist.H_cond (N.Zi p) (N.Zi l) := by
      have hindep_p : ∀ (zp : N.γ p) (xmp : ∀ v : {v : V // v ≠ p}, N.α v.1)
          (eT : (∀ a : ↥S, N.ε1 a.1) × (∀ b : ↥T, N.ε2 b.1)),
          N.dist.prob (fun ω => ((N.Zi p ω, N.Xminus p ω), (E1S ω, E2T ω))) ((zp, xmp), eT) =
            N.dist.prob (fun ω => (N.Zi p ω, N.Xminus p ω)) (zp, xmp) *
              N.dist.prob (fun ω => (E1S ω, E2T ω)) eT := by
        intro zp xmp eT
        let fP : ((∀ v, N.α v) × ((∀ b : ↥T, N.ε1 b.1) × (∀ a : ↥S, N.ε2 a.1))) →
            N.γ p × (∀ v : {v : V // v ≠ p}, N.α v.1) :=
          fun ⟨x, e1T, e2S⟩ => (gS (fun a => x a.1, (e1T, e2S)), fun v => x v.1)
        have hcomp := FinDist.prob_comp_indep
          N.dist (fun ω => (ω.1, (E1T ω, E2S ω))) (fun ω => (E1S ω, E2T ω))
          (fun ⟨x, e1T, e2S⟩ ⟨e1S, e2T⟩ => by
            convert noisy_disjoint_noise_indep N T S S T hDisj.symm hDisj x e1T e2S e1S e2T)
          fP id (zp, xmp) eT
        have hfP : (fP ∘ fun ω => (ω.1, (E1T ω, E2S ω))) = fun ω => (N.Zi p ω, N.Xminus p ω) := by
          funext ω; exact Prod.ext (congrFun hgS.symm ω) rfl
        have hfP' : (fun ω => (fP (ω.1, (E1T ω, E2S ω)), id (E1S ω, E2T ω))) =
            fun ω => ((N.Zi p ω, N.Xminus p ω), (E1S ω, E2T ω)) := by
          funext ω; exact Prod.ext (congrFun hfP ω) rfl
        rw [hfP, hfP'] at hcomp
        exact hcomp
      have hdrop : N.dist.H_cond (N.Zi p) (N.Xminus p) =
          N.dist.H_cond (N.Zi p) (fun ω => (N.Xminus p ω, (E1S ω, E2T ω))) := by
        have hd := N.dist.H_cond_drop_indep (N.Zi p) (fun ω => (E1S ω, E2T ω)) (N.Xminus p)
          (fun eT zp xmp => by convert hindep_p zp xmp eT)
        rw [← hd]
        simp only [FinDist.H_cond]
        rw [N.dist.H_pair_swap (fun ω => (E1S ω, E2T ω)) (N.Xminus p)]
        congr 1
        let e := Equiv.prodCongr (Equiv.refl (N.γ p))
          (Equiv.prodComm ((∀ a : ↥S, N.ε1 a.1) × (∀ b : ↥T, N.ε2 b.1))
            (∀ v : {v : V // v ≠ p}, N.α v.1))
        have hc := (N.dist.H_comp_injective
          (fun ω => (N.Zi p ω, ((E1S ω, E2T ω), N.Xminus p ω))) e e.injective).symm
        convert hc using 2; rfl
      rw [hdrop]
      let proj : (∀ v : {v : V // v ≠ p}, N.α v.1) × ((∀ a : ↥S, N.ε1 a.1) × (∀ b : ↥T, N.ε2 b.1)) → N.γ l :=
        fun ⟨xmp, e1S, e2T⟩ => gT (fun b => xmp ⟨b.1, fun h => Finset.disjoint_left.mp hDisj (h ▸ hp) b.2⟩,
          (e1S, e2T))
      have hcomp : N.Zi l = proj ∘ fun ω => (N.Xminus p ω, (E1S ω, E2T ω)) := by
        funext ω; rw [hgT]; rfl
      rw [hcomp]
      exact N.dist.H_cond_le_of_comp (N.Zi p) _ proj
    have hle_p_uncond : N.dist.H_cond (N.Zi p) (N.Xminus p) ≤ N.dist.H (N.Zi p) := by
      have h := N.dist.MI_nonneg (N.Zi p) (N.Xminus p)
      simp only [FinDist.MI, FinDist.H_cond] at h ⊢; linarith
    have hle_l_uncond : N.dist.H_cond (N.Zi l) (N.Xminus l) ≤ N.dist.H (N.Zi l) := by
      have h := N.dist.MI_nonneg (N.Zi l) (N.Xminus l)
      simp only [FinDist.MI, FinDist.H_cond] at h ⊢; linarith
    have hMI_pair_le : N.dist.MI N.X (fun ω => (N.Zi p ω, N.Zi l ω)) ≤ N.globalMI := by
      let proj : (∀ v : V, N.γ v) → N.γ p × N.γ l := fun z => (z p, z l)
      simpa [NoisyTwoStepNet.globalMI, NoisyTwoStepNet.Z, proj, Function.comp_def] using
        N.dist.MI_comp_le N.X N.Z proj
    have hMI_pair_eq1 : N.dist.MI N.X (fun ω => (N.Zi p ω, N.Zi l ω)) =
        (N.dist.H (N.Zi p) + N.dist.H_cond (N.Zi l) (N.Zi p)) -
          (N.dist.H_cond (N.Zi p) N.X + N.dist.H_cond (N.Zi l) N.X) := by
      rw [← hcond_split]
      simp only [FinDist.MI, FinDist.H_cond]
      rw [N.dist.H_pair_swap (N.Zi l) (N.Zi p), N.dist.H_pair_swap N.X (fun ω => (N.Zi p ω, N.Zi l ω))]
      ring
    have hMI_pair_eq2 : N.dist.MI N.X (fun ω => (N.Zi p ω, N.Zi l ω)) =
        (N.dist.H (N.Zi l) + N.dist.H_cond (N.Zi p) (N.Zi l)) -
          (N.dist.H_cond (N.Zi p) N.X + N.dist.H_cond (N.Zi l) N.X) := by
      rw [← hcond_split]
      simp only [FinDist.MI, FinDist.H_cond]
      rw [N.dist.H_pair_swap N.X (fun ω => (N.Zi p ω, N.Zi l ω))]
      ring
    have heq_pl := hpair_eq p hp l hl
    rw [N.localEcho_eq_sub p, N.localEcho_eq_sub l] at heq_pl
    have hp_eq : N.dist.H_cond (N.Zi p) (N.Xminus p) = N.dist.H (N.Zi p) := by linarith
    have hl_eq : N.dist.H_cond (N.Zi l) (N.Xminus l) = N.dist.H (N.Zi l) := by linarith
    have hMI_eq : N.dist.MI N.X (fun ω => (N.Zi p ω, N.Zi l ω)) = N.globalMI := by linarith
    have hloc_p : N.localEcho p = N.dist.MI N.X (N.Zi p) := by
      rw [N.localEcho_eq_sub p, hp_eq]
      simp only [FinDist.MI, FinDist.H_cond]
      rw [N.dist.H_pair_swap (N.Zi p) N.X]; ring
    have hloc_l : N.localEcho l = N.dist.MI N.X (N.Zi l) := by
      rw [N.localEcho_eq_sub l, hl_eq]
      simp only [FinDist.MI, FinDist.H_cond]
      rw [N.dist.H_pair_swap (N.Zi l) N.X]; ring
    exact ⟨hp_eq, hl_eq, hloc_p, hloc_l, hMI_eq⟩
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨l₀, hl₀⟩ := hTne
  have hcmi_S_zero : ∀ p ∈ S, ∀ p' ∈ S, N.dist.CMI N.X (N.Zi p') (N.Zi p) = 0 := by
    intro p hp p' hp'
    obtain ⟨gS, hgS⟩ := hZi_S_factor p hp
    obtain ⟨gS', hgS'⟩ := hZi_S_factor p' hp'
    obtain ⟨gT, hgT⟩ := hZi_T_factor l₀ hl₀
    obtain ⟨_, hl0_H, hloc_p, hloc_l0, hMI_pl0⟩ := hpair_tight p hp l₀ hl₀
    have hMI_l0_xmi : N.dist.MI (N.Zi l₀) (N.Xminus l₀) = 0 := by
      simp only [FinDist.MI, FinDist.H_cond] at hl0_H ⊢; linarith
    have hMI_l0_XS : N.dist.MI (N.Zi l₀) XS = 0 := by
      let proj : (∀ v : {v : V // v ≠ l₀}, N.α v.1) → (∀ a : ↥S, N.α a.1) :=
        fun xml a => xml ⟨a.1, fun h => Finset.disjoint_left.mp hDisj a.2 (h ▸ hl₀)⟩
      have hle := N.dist.MI_comp_le (N.Zi l₀) (N.Xminus l₀) proj
      have hnonneg := N.dist.MI_nonneg (N.Zi l₀) XS
      have hfn : XS = proj ∘ N.Xminus l₀ := rfl
      rw [← hfn] at hle
      linarith
    have hindep_l0_XS : ∀ zl xS, N.dist.prob (fun ω => (N.Zi l₀ ω, XS ω)) (zl, xS) =
        N.dist.prob (N.Zi l₀) zl * N.dist.prob XS xS :=
      (N.dist.MI_eq_zero_iff (N.Zi l₀) XS).mp hMI_l0_XS
    have hindep_l0_allS : ∀ (zl : N.γ l₀) (xS : ∀ a : ↥S, N.α a.1)
        (eS : (∀ b : ↥T, N.ε1 b.1) × (∀ a : ↥S, N.ε2 a.1)),
        N.dist.prob (fun ω => (N.Zi l₀ ω, (XS ω, (E1T ω, E2S ω)))) (zl, (xS, eS)) =
          N.dist.prob (N.Zi l₀) zl * N.dist.prob (fun ω => (XS ω, (E1T ω, E2S ω))) (xS, eS) := by
      intro zl xS eS
      let f1 : ((∀ v, N.α v) × ((∀ a : ↥S, N.ε1 a.1) × (∀ b : ↥T, N.ε2 b.1))) →
          N.γ l₀ × (∀ a : ↥S, N.α a.1) :=
        fun ⟨x, e1S, e2T⟩ => (gT (fun b => x b.1, (e1S, e2T)), fun a => x a.1)
      have h1 : N.dist.prob (fun ω => ((N.Zi l₀ ω, XS ω), (E1T ω, E2S ω))) ((zl, xS), eS) =
          N.dist.prob (fun ω => (N.Zi l₀ ω, XS ω)) (zl, xS) *
            N.dist.prob (fun ω => (E1T ω, E2S ω)) eS := by
        have hcomp := FinDist.prob_comp_indep
          N.dist (fun ω => (ω.1, (E1S ω, E2T ω))) (fun ω => (E1T ω, E2S ω))
          (fun ⟨x, e1S, e2T⟩ ⟨e1T, e2S⟩ => by
            convert noisy_disjoint_noise_indep N S T T S hDisj hDisj.symm x e1S e2T e1T e2S)
          f1 id (zl, xS) eS
        have hf1 : (f1 ∘ fun ω => (ω.1, (E1S ω, E2T ω))) = fun ω => (N.Zi l₀ ω, XS ω) := by
          funext ω; exact Prod.ext (congrFun hgT.symm ω) rfl
        have hf1' : (fun ω => (f1 (ω.1, (E1S ω, E2T ω)), id (E1T ω, E2S ω))) =
            fun ω => ((N.Zi l₀ ω, XS ω), (E1T ω, E2S ω)) := by
          funext ω; exact Prod.ext (congrFun hf1 ω) rfl
        rw [hf1, hf1'] at hcomp
        exact hcomp
      let f2 : ((∀ v, N.α v) × ((∀ a : ↥S, N.ε1 a.1) × (∀ b : ↥T, N.ε2 b.1))) →
          (∀ a : ↥S, N.α a.1) := fun ⟨x, _, _⟩ => fun a => x a.1
      have h2 : N.dist.prob (fun ω => (XS ω, (E1T ω, E2S ω))) (xS, eS) =
          N.dist.prob XS xS * N.dist.prob (fun ω => (E1T ω, E2S ω)) eS := by
        have hcomp := FinDist.prob_comp_indep
          N.dist (fun ω => (ω.1, (E1S ω, E2T ω))) (fun ω => (E1T ω, E2S ω))
          (fun ⟨x, e1S, e2T⟩ ⟨e1T, e2S⟩ => by
            convert noisy_disjoint_noise_indep N S T T S hDisj hDisj.symm x e1S e2T e1T e2S)
          f2 id xS eS
        exact hcomp
      have hreassoc : N.dist.prob (fun ω => (N.Zi l₀ ω, (XS ω, (E1T ω, E2S ω)))) (zl, (xS, eS)) =
          N.dist.prob (fun ω => ((N.Zi l₀ ω, XS ω), (E1T ω, E2S ω))) ((zl, xS), eS) := by
        simp only [FinDist.prob, FinDist.map]
        refine Finset.sum_congr rfl fun ω _ => by
          by_cases hA : N.Zi l₀ ω = zl <;> by_cases hB : XS ω = xS <;>
            by_cases hC : (E1T ω, E2S ω) = eS <;> simp [hA, hB, hC]
      rw [hreassoc, h1, hindep_l0_XS zl xS, h2]; ring
    have hMI_l0_Zpp : N.dist.MI (N.Zi l₀) (fun ω => (N.Zi p ω, N.Zi p' ω)) = 0 := by
      let mapZ : ((∀ a : ↥S, N.α a.1) × ((∀ b : ↥T, N.ε1 b.1) × (∀ a : ↥S, N.ε2 a.1))) →
          N.γ p × N.γ p' := fun u => (gS u, gS' u)
      have hMI0 : N.dist.MI (N.Zi l₀) (fun ω => (XS ω, (E1T ω, E2S ω))) = 0 :=
        (N.dist.MI_eq_zero_iff _ _).mpr fun zl ⟨xS, eS⟩ => hindep_l0_allS zl xS eS
      have hle := N.dist.MI_comp_le (N.Zi l₀) (fun ω => (XS ω, (E1T ω, E2S ω))) mapZ
      have hnonneg := N.dist.MI_nonneg (N.Zi l₀) (fun ω => (N.Zi p ω, N.Zi p' ω))
      have hfn : (fun ω => (N.Zi p ω, N.Zi p' ω)) = mapZ ∘ fun ω => (XS ω, (E1T ω, E2S ω)) := by
        funext ω; simp [mapZ, hgS, hgS']
      rw [← hfn] at hle
      linarith
    have hH_l0_given_Zpp : N.dist.H_cond (N.Zi l₀) (fun ω => (N.Zi p ω, N.Zi p' ω)) = N.dist.H (N.Zi l₀) := by
      simp only [FinDist.MI, FinDist.H_cond] at hMI_l0_Zpp ⊢; linarith
    have hH_l0_given_XZpp : N.dist.H_cond (N.Zi l₀) (fun ω => (N.X ω, (N.Zi p ω, N.Zi p' ω))) =
        N.dist.H_cond (N.Zi l₀) N.X := by
      have hpair := FinDist.H_cond_pair_of_cond_indep N.dist (N.Zi l₀) (fun ω => (N.Zi p ω, N.Zi p' ω)) N.X
        (fun zl zpp x => by
          have hs := N.prob_split_disjoint_noise S T T S hDisj hDisj.symm
            (fun x' e1S e2T => gT (fun b => x' b.1, (e1S, e2T)))
            (fun x' e1T e2S => (gS (fun a => x' a.1, (e1T, e2S)), gS' (fun a => x' a.1, (e1T, e2S))))
            x zl zpp
          have h1 : ∀ ω : N.Space, gT (fun b => ω.1 b.1, (fun v : ↥S => ω.2.1 v.1, fun v : ↥T => ω.2.2 v.1)) = N.Zi l₀ ω :=
            fun ω => congrFun hgT.symm ω
          have h2 : ∀ ω : N.Space, (gS (fun a => ω.1 a.1, (fun v : ↥T => ω.2.1 v.1, fun v : ↥S => ω.2.2 v.1)),
              gS' (fun a => ω.1 a.1, (fun v : ↥T => ω.2.1 v.1, fun v : ↥S => ω.2.2 v.1))) =
              (N.Zi p ω, N.Zi p' ω) := fun ω => Prod.ext (congrFun hgS.symm ω) (congrFun hgS'.symm ω)
          simp_rw [h1, h2] at hs
          exact hs)
      simp only [FinDist.H_cond] at hpair ⊢
      have htr : N.dist.H (fun ω => ((N.Zi l₀ ω, (N.Zi p ω, N.Zi p' ω)), N.X ω)) =
          N.dist.H (fun ω => (N.Zi l₀ ω, (N.X ω, (N.Zi p ω, N.Zi p' ω)))) := by
        let sw : (N.γ l₀ × (N.γ p × N.γ p')) × (∀ v, N.α v) ≃
            N.γ l₀ × ((∀ v, N.α v) × (N.γ p × N.γ p')) :=
          { toFun := fun q => (q.1.1, (q.2, q.1.2))
            invFun := fun q => ((q.1, q.2.2), q.2.1)
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
        have hc := (N.dist.H_comp_injective
          (fun ω => ((N.Zi l₀ ω, (N.Zi p ω, N.Zi p' ω)), N.X ω)) sw sw.injective).symm
        convert hc using 2; rfl
      rw [N.dist.H_pair_swap N.X (fun ω => (N.Zi p ω, N.Zi p' ω))]
      rw [htr] at hpair
      linarith
    have hCMI_l0 : N.dist.CMI N.X (N.Zi l₀) (fun ω => (N.Zi p ω, N.Zi p' ω)) = N.dist.MI N.X (N.Zi l₀) := by
      rw [N.dist.CMI_eq_H_cond_sub_right, hH_l0_given_Zpp, hH_l0_given_XZpp]
      simp only [FinDist.MI, FinDist.H_cond]
      rw [N.dist.H_pair_swap (N.Zi l₀) N.X]; ring
    have hMI_triple_eq : N.dist.MI N.X (fun ω => ((N.Zi p ω, N.Zi p' ω), N.Zi l₀ ω)) = N.globalMI := by
      have hle1 : N.dist.MI N.X (fun ω => ((N.Zi p ω, N.Zi p' ω), N.Zi l₀ ω)) ≤ N.globalMI := by
        let proj : (∀ v : V, N.γ v) → (N.γ p × N.γ p') × N.γ l₀ := fun z => ((z p, z p'), z l₀)
        simpa [NoisyTwoStepNet.globalMI, NoisyTwoStepNet.Z, proj, Function.comp_def] using
          N.dist.MI_comp_le N.X N.Z proj
      have hge1 : N.dist.MI N.X (fun ω => (N.Zi p ω, N.Zi l₀ ω)) ≤
          N.dist.MI N.X (fun ω => ((N.Zi p ω, N.Zi p' ω), N.Zi l₀ ω)) := by
        let proj : (N.γ p × N.γ p') × N.γ l₀ → N.γ p × N.γ l₀ := fun q => (q.1.1, q.2)
        simpa [proj, Function.comp_def] using
          N.dist.MI_comp_le N.X (fun ω => ((N.Zi p ω, N.Zi p' ω), N.Zi l₀ ω)) proj
      linarith
    have hchain1 := N.dist.MI_pair_eq_add_CMI N.X (fun ω => (N.Zi p ω, N.Zi p' ω)) (N.Zi l₀)
    have hchain2 := N.dist.MI_pair_eq_add_CMI N.X (N.Zi p) (N.Zi p')
    have hsum_eq := hpair_eq p hp l₀ hl₀
    rw [hloc_p, hloc_l0] at hsum_eq
    linarith
  exact ⟨hpair_eq, fun p hp => ⟨(hpair_tight p hp l₀ hl₀).1, (hpair_tight p hp l₀ hl₀).2.2.1⟩,
    hcmi_S_zero⟩

/-- **Headline Theorem 4 (Emergent Zero-Noise Determinism at Equality):**
    Let `G` be a bipartite simple graph with equal parts `S, T` of size `R ≥ 2` (`Disjoint S T`,
    `S ∪ T = Finset.univ`) such that no vertex in `T` is adjacent to all of `S` (in particular,
    any projective plane of order `q ≥ 2` has `R = q² + q + 1 ≥ 7` and every line has `q + 1 < R`
    points). Let `N : NoisyTwoStepNet G` be ANY noisy two-step local network over arbitrary finite
    alphabets, arbitrary (possibly correlated!) joint input law `P(X)`, and arbitrary independent
    stochastic Tick-1 & Tick-2 channels.

    If `N` attains exact equality `∑ i : V, N.localEcho i = (R : ℝ) * N.globalMI`, then:
    1. Every vertex pair `(p, l) ∈ S × T` splits global information exactly:
       `N.localEcho p + N.localEcho l = N.globalMI`.
    2. There exists a **100% deterministic emergent shared variable** `F_S : (∀ v, N.α v) → κ`
       (whose value is the common Bayesian posterior `P(X | Z_p)` on `S`) such that:
       - **Zero surviving noise:** for EVERY `p ∈ S` and EVERY positive-probability sample `ω`,
         `N.posterior p (N.Zi p ω) = val (F_S (N.X ω))` (no Tick-1 or Tick-2 noise survives!).
       - **Side locality:** `F_S` depends on `X` ONLY through the `S`-coordinates `X_S` on `supp(P_X)`.
       - **Exact sufficiency:** for EVERY `p ∈ S`, `N.localEcho p = N.dist.MI N.X (N.Zi p) = N.dist.H (F_S ∘ N.X)`.
       - **Coordinatewise statistical independence:** for EVERY `p ∈ S`, `N.dist.MI (F_S ∘ N.X) (N.Xminus p) = 0`. -/
theorem equality_forces_emergent_determinism
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} {R : ℕ}
    (hDisj : Disjoint S T) (hUnion : S ∪ T = Finset.univ)
    (hScard : S.card = R) (hTcard : T.card = R) (hR_ge : 2 ≤ R)
    (hnoSS : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    (hnoTT : ∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v)
    (havoid_T : ∀ w ∈ T, ∃ p' ∈ S, ¬ G.Adj p' w)
    (N : NoisyTwoStepNet G)
    (heq : ∑ i : V, N.localEcho i = (R : ℝ) * N.globalMI) :
    (∀ p ∈ S, ∀ l ∈ T, N.localEcho p + N.localEcho l = N.globalMI) ∧
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (val : κ → ((∀ v : V, N.α v) → ℝ))
      (F_S : (∀ v : V, N.α v) → κ),
      Function.Injective val ∧
      (∀ s : κ, 0 < N.dist.prob (F_S ∘ N.X) s) ∧
      (∀ p ∈ S, ∀ ω : N.Space, 0 < N.dist.p ω →
        N.posterior p (N.Zi p ω) = val (F_S (N.X ω))) ∧
      (∀ x₁ x₂ : ∀ v : V, N.α v, 0 < N.PX.p x₁ → 0 < N.PX.p x₂ →
        (∀ p ∈ S, x₁ p = x₂ p) → F_S x₁ = F_S x₂) ∧
      (∀ p ∈ S, N.localEcho p = N.dist.MI N.X (N.Zi p) ∧
        N.dist.MI N.X (N.Zi p) = N.dist.H (F_S ∘ N.X)) ∧
      (∀ p ∈ S, N.dist.MI (F_S ∘ N.X) (N.Xminus p) = 0) := by
  classical
  obtain ⟨hpair_eq, hS_tight, hcmi_S_zero⟩ :=
    equality_bipartite_cmi_zero hDisj hUnion hScard hTcard hR_ge hnoSS hnoTT N heq
  have hN_S_sub_T : ∀ p ∈ S, G.neighborFinset p ⊆ T := by
    intro p hp w hw
    have hadj : G.Adj p w := (G.mem_neighborFinset p w).mp hw
    have hwU : w ∈ S ∪ T := hUnion.symm ▸ Finset.mem_univ w
    rcases Finset.mem_union.mp hwU with hwS | hwT
    · exact absurd hadj (hnoSS p hp w hwS)
    · exact hwT
  have hN_T_sub_S : ∀ l ∈ T, G.neighborFinset l ⊆ S := by
    intro l hl w hw
    have hadj : G.Adj l w := (G.mem_neighborFinset l w).mp hw
    have hwU : w ∈ S ∪ T := hUnion.symm ▸ Finset.mem_univ w
    rcases Finset.mem_union.mp hwU with hwS | hwT
    · exact hwS
    · exact absurd hadj (hnoTT l hl w hwT)
  -- Step 4: Posterior agreement on joint support across ALL `p, p' ∈ S`!
  have hpost_agree : ∀ p ∈ S, ∀ p' ∈ S, ∀ ω : N.Space, 0 < N.dist.p ω →
      N.posterior p (N.Zi p ω) = N.posterior p' (N.Zi p' ω) := by
    intro p hp p' hp' ω hωpos
    have hc1 := (N.dist.CMI_eq_zero_iff N.X (N.Zi p') (N.Zi p)).mp (hcmi_S_zero p hp p' hp')
    have hc2 := (N.dist.CMI_eq_zero_iff N.X (N.Zi p) (N.Zi p')).mp (hcmi_S_zero p' hp' p hp)
    let zp := N.Zi p ω
    let zp' := N.Zi p' ω
    have hpp_pos : 0 < N.dist.prob (fun ω' => (N.Zi p' ω', N.Zi p ω')) (zp', zp) :=
      (N.dist.prob_pos_iff _ _).mpr ⟨ω, rfl, hωpos⟩
    have hp_pos : 0 < N.dist.prob (N.Zi p) zp := (N.dist.prob_pos_iff _ _).mpr ⟨ω, rfl, hωpos⟩
    have hp'_pos : 0 < N.dist.prob (N.Zi p') zp' := (N.dist.prob_pos_iff _ _).mpr ⟨ω, rfl, hωpos⟩
    have hswap2 : N.dist.prob (fun ω' => (N.Zi p ω', N.Zi p' ω')) (zp, zp') =
        N.dist.prob (fun ω' => (N.Zi p' ω', N.Zi p ω')) (zp', zp) := by
      simp only [FinDist.prob, FinDist.map]
      refine Finset.sum_congr rfl fun ω' _ => by
        by_cases h1 : N.Zi p ω' = zp <;> by_cases h2 : N.Zi p' ω' = zp' <;> simp [h1, h2]
    funext x
    have hswap3 : N.dist.prob (fun ω' => (N.X ω', (N.Zi p ω', N.Zi p' ω'))) (x, (zp, zp')) =
        N.dist.prob (fun ω' => (N.X ω', (N.Zi p' ω', N.Zi p ω'))) (x, (zp', zp)) := by
      simp only [FinDist.prob, FinDist.map]
      refine Finset.sum_congr rfl fun ω' _ => by
        by_cases h0 : N.X ω' = x <;> by_cases h1 : N.Zi p ω' = zp <;>
          by_cases h2 : N.Zi p' ω' = zp' <;> simp [h0, h1, h2]
    have h1 := hc1 x zp' zp
    have h2 := hc2 x zp zp'
    rw [hswap3, hswap2] at h2
    simp only [NoisyTwoStepNet.posterior]
    rw [div_eq_div_iff hp_pos.ne' hp'_pos.ne']
    have hmul : (N.dist.prob (fun ω' => (N.X ω', N.Zi p ω')) (x, zp) * N.dist.prob (N.Zi p') zp') *
        N.dist.prob (fun ω' => (N.Zi p' ω', N.Zi p ω')) (zp', zp) =
        (N.dist.prob (fun ω' => (N.X ω', N.Zi p' ω')) (x, zp') * N.dist.prob (N.Zi p) zp) *
        N.dist.prob (fun ω' => (N.Zi p' ω', N.Zi p ω')) (zp', zp) := by
      calc (N.dist.prob (fun ω' => (N.X ω', N.Zi p ω')) (x, zp) * N.dist.prob (N.Zi p') zp') *
              N.dist.prob (fun ω' => (N.Zi p' ω', N.Zi p ω')) (zp', zp)
          = (N.dist.prob (fun ω' => (N.X ω', N.Zi p ω')) (x, zp) *
              N.dist.prob (fun ω' => (N.Zi p' ω', N.Zi p ω')) (zp', zp)) * N.dist.prob (N.Zi p') zp' := by ring
        _ = (N.dist.prob (fun ω' => (N.X ω', (N.Zi p' ω', N.Zi p ω'))) (x, (zp', zp)) *
              N.dist.prob (N.Zi p) zp) * N.dist.prob (N.Zi p') zp' := by rw [← h1]
        _ = (N.dist.prob (fun ω' => (N.X ω', (N.Zi p' ω', N.Zi p ω'))) (x, (zp', zp)) *
              N.dist.prob (N.Zi p') zp') * N.dist.prob (N.Zi p) zp := by ring
        _ = (N.dist.prob (fun ω' => (N.X ω', N.Zi p' ω')) (x, zp') *
              N.dist.prob (fun ω' => (N.Zi p' ω', N.Zi p ω')) (zp', zp)) * N.dist.prob (N.Zi p) zp := by rw [h2]
        _ = _ := by ring
    exact mul_right_cancel₀ hpp_pos.ne' hmul
  -- Step 5: Product-space triviality — posterior is independent of ALL noise `(e1, e2)` in support!
  have hpi_pos_iff : ∀ {τ : V → Type} [∀ v, Fintype (τ v)] [∀ v, DecidableEq (τ v)]
      (Q : ∀ v, FinDist (τ v)) (e : ∀ v, τ v),
      0 < (FinDist.pi Q).p e ↔ ∀ v : V, 0 < (Q v).p (e v) := by
    intro τ _ _ Q e
    constructor
    · intro hpos v
      by_contra hle
      have h0 : (Q v).p (e v) = 0 := le_antisymm (not_lt.mp hle) ((Q v).nonneg (e v))
      have hprod0 : (FinDist.pi Q).p e = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v) h0
      linarith
    · intro hall
      exact Finset.prod_pos fun v _ => hall v
  have hdist_pos_iff : ∀ (x : ∀ v, N.α v) (e1 : ∀ v, N.ε1 v) (e2 : ∀ v, N.ε2 v),
      0 < N.dist.p (x, (e1, e2)) ↔
        0 < N.PX.p x ∧ (∀ v, 0 < (N.PE1 v).p (e1 v)) ∧ (∀ v, 0 < (N.PE2 v).p (e2 v)) := by
    intro x e1 e2
    simp only [NoisyTwoStepNet.dist, FinDist.prod]
    constructor
    · intro hpos
      have h1 : 0 < N.PX.p x := by
        by_contra hle
        have h0 : N.PX.p x = 0 := le_antisymm (not_lt.mp hle) (N.PX.nonneg x)
        rw [h0, zero_mul] at hpos; linarith
      have h2 : 0 < (FinDist.pi N.PE1).p e1 := by
        by_contra hle
        have h0 : (FinDist.pi N.PE1).p e1 = 0 :=
          le_antisymm (not_lt.mp hle) ((FinDist.pi N.PE1).nonneg e1)
        rw [h0, zero_mul, mul_zero] at hpos; linarith
      have h3 : 0 < (FinDist.pi N.PE2).p e2 := by
        by_contra hle
        have h0 : (FinDist.pi N.PE2).p e2 = 0 :=
          le_antisymm (not_lt.mp hle) ((FinDist.pi N.PE2).nonneg e2)
        rw [h0, mul_zero, mul_zero] at hpos; linarith
      exact ⟨h1, (hpi_pos_iff N.PE1 e1).mp h2, (hpi_pos_iff N.PE2 e2).mp h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact mul_pos h1 (mul_pos ((hpi_pos_iff N.PE1 e1).mpr h2) ((hpi_pos_iff N.PE2 e2).mpr h3))
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₀, hp₀⟩ := hSne
  -- Single-coordinate flip for `e1`:
  have hflip_e1 : ∀ (x : ∀ v, N.α v) (e1 : ∀ v, N.ε1 v) (e2 : ∀ v, N.ε2 v) (w : V) (ew' : N.ε1 w),
      0 < N.dist.p (x, (e1, e2)) → 0 < (N.PE1 w).p ew' →
      N.posterior p₀ (N.Zi p₀ (x, (e1, e2))) =
        N.posterior p₀ (N.Zi p₀ (x, (Function.update e1 w ew', e2))) := by
    intro x e1 e2 w ew' hpos hew'
    have hpos' : 0 < N.dist.p (x, (Function.update e1 w ew', e2)) := by
      rcases (hdist_pos_iff x e1 e2).mp hpos with ⟨hx, he1, he2⟩
      refine (hdist_pos_iff _ _ _).mpr ⟨hx, fun v => ?_, he2⟩
      by_cases hv : v = w
      · subst hv; simpa using hew'
      · simpa [Function.update_of_ne hv] using he1 v
    -- Find `p' ∈ S` with `¬ G.Adj p' w`!
    have hex_p' : ∃ p' ∈ S, ¬ G.Adj p' w := by
      by_cases hwT : w ∈ T
      · exact havoid_T w hwT
      · have hwS : w ∈ S := (Finset.mem_union.mp (hUnion.symm ▸ Finset.mem_univ w)).resolve_right hwT
        exact ⟨p₀, hp₀, hnoSS p₀ hp₀ w hwS⟩
    obtain ⟨p', hp', hnotadj⟩ := hex_p'
    have hZeq : N.Zi p' (x, (e1, e2)) = N.Zi p' (x, (Function.update e1 w ew', e2)) := by
      simp only [NoisyTwoStepNet.Zi, NoisyTwoStepNet.U]
      congr 1
      funext u hu
      have huw : u ≠ w := fun h => hnotadj (h ▸ hu)
      rw [Function.update_of_ne huw]
    rw [hpost_agree p₀ hp₀ p' hp' _ hpos, hZeq, ← hpost_agree p₀ hp₀ p' hp' _ hpos']
  -- Single-coordinate flip for `e2`:
  have hflip_e2 : ∀ (x : ∀ v, N.α v) (e1 : ∀ v, N.ε1 v) (e2 : ∀ v, N.ε2 v) (w : V) (ew' : N.ε2 w),
      0 < N.dist.p (x, (e1, e2)) → 0 < (N.PE2 w).p ew' →
      N.posterior p₀ (N.Zi p₀ (x, (e1, e2))) =
        N.posterior p₀ (N.Zi p₀ (x, (e1, Function.update e2 w ew'))) := by
    intro x e1 e2 w ew' hpos hew'
    have hpos' : 0 < N.dist.p (x, (e1, Function.update e2 w ew')) := by
      rcases (hdist_pos_iff x e1 e2).mp hpos with ⟨hx, he1, he2⟩
      refine (hdist_pos_iff _ _ _).mpr ⟨hx, he1, fun v => ?_⟩
      by_cases hv : v = w
      · subst hv; simpa using hew'
      · simpa [Function.update_of_ne hv] using he2 v
    have hex_p' : ∃ p' ∈ S, p' ≠ w := by
      have hcard : 1 < S.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
      by_cases haw : a = w
      · exact ⟨b, hb, fun h => hab (haw.trans h.symm)⟩
      · exact ⟨a, ha, haw⟩
    obtain ⟨p', hp', hp'ne⟩ := hex_p'
    have hZeq : N.Zi p' (x, (e1, e2)) = N.Zi p' (x, (e1, Function.update e2 w ew')) := by
      simp only [NoisyTwoStepNet.Zi, NoisyTwoStepNet.U]
      rw [Function.update_of_ne hp'ne]
    rw [hpost_agree p₀ hp₀ p' hp' _ hpos, hZeq, ← hpost_agree p₀ hp₀ p' hp' _ hpos']
  -- Full noise-invariance by induction on the number of differing coordinates!
  have hinv_e1 : ∀ n : ℕ, ∀ (x : ∀ v, N.α v) (e1 e1' : ∀ v, N.ε1 v) (e2 : ∀ v, N.ε2 v),
      (Finset.univ.filter (fun v : V => e1 v ≠ e1' v)).card ≤ n →
      0 < N.dist.p (x, (e1, e2)) → 0 < N.dist.p (x, (e1', e2)) →
      N.posterior p₀ (N.Zi p₀ (x, (e1, e2))) = N.posterior p₀ (N.Zi p₀ (x, (e1', e2))) := by
    intro n
    induction n with
    | zero =>
      intro x e1 e1' e2 hcard _ _
      have hemp : Finset.univ.filter (fun v : V => e1 v ≠ e1' v) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have heq1 : e1 = e1' := by
        funext v; by_contra hne
        have : v ∈ Finset.univ.filter (fun v : V => e1 v ≠ e1' v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      rw [heq1]
    | succ n ih =>
      intro x e1 e1' e2 hcard hpos hpos'
      by_cases hne : (Finset.univ.filter (fun v : V => e1 v ≠ e1' v)).Nonempty
      · obtain ⟨w, hw⟩ := hne
        have hww : e1 w ≠ e1' w := (Finset.mem_filter.mp hw).2
        let e1mid := Function.update e1 w (e1' w)
        have hpos_mid : 0 < N.dist.p (x, (e1mid, e2)) := by
          rcases (hdist_pos_iff x e1 e2).mp hpos with ⟨hx, he1, he2⟩
          rcases (hdist_pos_iff x e1' e2).mp hpos' with ⟨_, he1', _⟩
          refine (hdist_pos_iff _ _ _).mpr ⟨hx, fun v => ?_, he2⟩
          by_cases hv : v = w
          · subst hv; simpa [e1mid] using he1' v
          · simpa [e1mid, Function.update_of_ne hv] using he1 v
        have hsub : Finset.univ.filter (fun v : V => e1mid v ≠ e1' v) ⊆
            (Finset.univ.filter (fun v : V => e1 v ≠ e1' v)).erase w := by
          intro v hv
          have hvne : e1mid v ≠ e1' v := (Finset.mem_filter.mp hv).2
          have hvw : v ≠ w := fun h => hvne (by subst h; simp [e1mid])
          exact Finset.mem_erase.mpr ⟨hvw, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by
            simpa [e1mid, Function.update_of_ne hvw] using hvne⟩⟩
        have hlt : (Finset.univ.filter (fun v : V => e1mid v ≠ e1' v)).card ≤ n := by
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hw] at h1
          omega
        have he1'w : 0 < (N.PE1 w).p (e1' w) := ((hdist_pos_iff x e1' e2).mp hpos').2.1 w
        rw [hflip_e1 x e1 e2 w (e1' w) hpos he1'w]
        exact ih x e1mid e1' e2 hlt hpos_mid hpos'
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have heq1 : e1 = e1' := by
          funext v; by_contra hdiff
          have : v ∈ Finset.univ.filter (fun v : V => e1 v ≠ e1' v) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, hdiff⟩
          rw [hne] at this; exact Finset.notMem_empty _ this
        rw [heq1]
  have hinv_e2 : ∀ n : ℕ, ∀ (x : ∀ v, N.α v) (e1 : ∀ v, N.ε1 v) (e2 e2' : ∀ v, N.ε2 v),
      (Finset.univ.filter (fun v : V => e2 v ≠ e2' v)).card ≤ n →
      0 < N.dist.p (x, (e1, e2)) → 0 < N.dist.p (x, (e1, e2')) →
      N.posterior p₀ (N.Zi p₀ (x, (e1, e2))) = N.posterior p₀ (N.Zi p₀ (x, (e1, e2'))) := by
    intro n
    induction n with
    | zero =>
      intro x e1 e2 e2' hcard _ _
      have hemp : Finset.univ.filter (fun v : V => e2 v ≠ e2' v) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have heq2 : e2 = e2' := by
        funext v; by_contra hne
        have : v ∈ Finset.univ.filter (fun v : V => e2 v ≠ e2' v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      rw [heq2]
    | succ n ih =>
      intro x e1 e2 e2' hcard hpos hpos'
      by_cases hne : (Finset.univ.filter (fun v : V => e2 v ≠ e2' v)).Nonempty
      · obtain ⟨w, hw⟩ := hne
        let e2mid := Function.update e2 w (e2' w)
        have hpos_mid : 0 < N.dist.p (x, (e1, e2mid)) := by
          rcases (hdist_pos_iff x e1 e2).mp hpos with ⟨hx, he1, he2⟩
          rcases (hdist_pos_iff x e1 e2').mp hpos' with ⟨_, _, he2'⟩
          refine (hdist_pos_iff _ _ _).mpr ⟨hx, he1, fun v => ?_⟩
          by_cases hv : v = w
          · subst hv; simpa [e2mid] using he2' v
          · simpa [e2mid, Function.update_of_ne hv] using he2 v
        have hsub : Finset.univ.filter (fun v : V => e2mid v ≠ e2' v) ⊆
            (Finset.univ.filter (fun v : V => e2 v ≠ e2' v)).erase w := by
          intro v hv
          have hvne : e2mid v ≠ e2' v := (Finset.mem_filter.mp hv).2
          have hvw : v ≠ w := fun h => hvne (by subst h; simp [e2mid])
          exact Finset.mem_erase.mpr ⟨hvw, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by
            simpa [e2mid, Function.update_of_ne hvw] using hvne⟩⟩
        have hlt : (Finset.univ.filter (fun v : V => e2mid v ≠ e2' v)).card ≤ n := by
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hw] at h1
          omega
        have he2'w : 0 < (N.PE2 w).p (e2' w) := ((hdist_pos_iff x e1 e2').mp hpos').2.2 w
        rw [hflip_e2 x e1 e2 w (e2' w) hpos he2'w]
        exact ih x e1 e2mid e2' hlt hpos_mid hpos'
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have heq2 : e2 = e2' := by
          funext v; by_contra hdiff
          have : v ∈ Finset.univ.filter (fun v : V => e2 v ≠ e2' v) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, hdiff⟩
          rw [hne] at this; exact Finset.notMem_empty _ this
        rw [heq2]
  -- Pick one fixed positive-probability noise realization `(e1₀, e2₀)`.
  have hex_e1 : ∃ e1₀ : ∀ v, N.ε1 v, 0 < (FinDist.pi N.PE1).p e1₀ := by
    by_contra hall; push Not at hall
    have h0 : ∑ e1 : ∀ v, N.ε1 v, (FinDist.pi N.PE1).p e1 = 0 :=
      Finset.sum_eq_zero fun e1 _ => le_antisymm (hall e1) ((FinDist.pi N.PE1).nonneg e1)
    linarith [(FinDist.pi N.PE1).sum_one]
  have hex_e2 : ∃ e2₀ : ∀ v, N.ε2 v, 0 < (FinDist.pi N.PE2).p e2₀ := by
    by_contra hall; push Not at hall
    have h0 : ∑ e2 : ∀ v, N.ε2 v, (FinDist.pi N.PE2).p e2 = 0 :=
      Finset.sum_eq_zero fun e2 _ => le_antisymm (hall e2) ((FinDist.pi N.PE2).nonneg e2)
    linarith [(FinDist.pi N.PE2).sum_one]
  obtain ⟨e1₀, he1₀⟩ := hex_e1
  obtain ⟨e2₀, he2₀⟩ := hex_e2
  -- Define the canonical finite posterior alphabet `κ := ↥Im` as the EXACT support image on `supp(P_X)`!
  let suppX : Finset (∀ v : V, N.α v) := Finset.univ.filter (fun x => 0 < N.PX.p x)
  have hsuppX_ne : suppX.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ x, N.PX.p x = 0 := Finset.sum_eq_zero fun x _ => by
      by_contra hne
      have hp : 0 < N.PX.p x := lt_of_le_of_ne (N.PX.nonneg x) (Ne.symm hne)
      have hm : x ∈ suppX := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hp⟩
      rw [hemp] at hm; exact Finset.notMem_empty _ hm
    linarith [N.PX.sum_one]
  let Im : Finset ((∀ v : V, N.α v) → ℝ) :=
    suppX.image (fun x => N.posterior p₀ (N.Zi p₀ (x, (e1₀, e2₀))))
  have hIm_nonempty : Im.Nonempty := Finset.Nonempty.image hsuppX_ne _
  obtain ⟨q_def, hq_def⟩ := hIm_nonempty
  let κ : Type := ↥Im
  let val : κ → ((∀ v : V, N.α v) → ℝ) := Subtype.val
  let F_S : (∀ v : V, N.α v) → κ := fun x =>
    if hx : 0 < N.PX.p x then
      ⟨N.posterior p₀ (N.Zi p₀ (x, (e1₀, e2₀))),
        Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, rfl⟩⟩
    else ⟨q_def, hq_def⟩
  have hfull_supp : ∀ s : κ, 0 < N.dist.prob (F_S ∘ N.X) s := by
    intro ⟨q, hq⟩
    rcases Finset.mem_image.mp hq with ⟨x, hx_mem, hxq⟩
    have hx : 0 < N.PX.p x := (Finset.mem_filter.mp hx_mem).2
    have hpos_ω : 0 < N.dist.p (x, (e1₀, e2₀)) :=
      (hdist_pos_iff x e1₀ e2₀).mpr ⟨hx, (hpi_pos_iff _ _).mp he1₀, (hpi_pos_iff _ _).mp he2₀⟩
    refine (N.dist.prob_pos_iff (F_S ∘ N.X) ⟨q, hq⟩).mpr ⟨(x, (e1₀, e2₀)), ?_, hpos_ω⟩
    apply Subtype.ext
    simpa [NoisyTwoStepNet.X, F_S, hx] using hxq
  -- Property 1: Zero surviving noise on `S`: `N.posterior p (N.Zi p ω) = val (F_S (N.X ω))`.
  have hzero_noise : ∀ p ∈ S, ∀ ω : N.Space, 0 < N.dist.p ω →
      N.posterior p (N.Zi p ω) = val (F_S (N.X ω)) := by
    intro p hp ⟨x, e1, e2⟩ hpos
    rw [← hpost_agree p₀ hp₀ p hp _ hpos]
    have hx : 0 < N.PX.p x := ((hdist_pos_iff x e1 e2).mp hpos).1
    have hpos_mid : 0 < N.dist.p (x, (e1₀, e2)) :=
      (hdist_pos_iff _ _ _).mpr ⟨hx, (hpi_pos_iff _ _).mp he1₀, ((hdist_pos_iff _ _ _).mp hpos).2.2⟩
    have hpos_0 : 0 < N.dist.p (x, (e1₀, e2₀)) :=
      (hdist_pos_iff _ _ _).mpr ⟨hx, (hpi_pos_iff _ _).mp he1₀, (hpi_pos_iff _ _).mp he2₀⟩
    have hval_eq : val (F_S x) = N.posterior p₀ (N.Zi p₀ (x, (e1₀, e2₀))) := by
      simp [val, F_S, hx]
    change N.posterior p₀ (N.Zi p₀ (x, (e1, e2))) = val (F_S x)
    rw [hval_eq]
    rw [hinv_e1 (Finset.univ.filter (fun v : V => e1 v ≠ e1₀ v)).card x e1 e1₀ e2 le_rfl hpos hpos_mid]
    exact hinv_e2 (Finset.univ.filter (fun v : V => e2 v ≠ e2₀ v)).card x e1₀ e2 e2₀ le_rfl hpos_mid hpos_0
  -- Property 2: `F_S` depends on `X` ONLY through `X_S` on `supp(P_X)`.
  have hside_local : ∀ x₁ x₂ : ∀ v : V, N.α v, 0 < N.PX.p x₁ → 0 < N.PX.p x₂ →
      (∀ p ∈ S, x₁ p = x₂ p) → F_S x₁ = F_S x₂ := by
    intro x₁ x₂ hx₁ hx₂ hagree
    apply Subtype.ext
    simp only [F_S, hx₁, hx₂, ↓reduceDIte]
    have hZeq : N.Zi p₀ (x₁, (e1₀, e2₀)) = N.Zi p₀ (x₂, (e1₀, e2₀)) := by
      simp only [NoisyTwoStepNet.Zi, NoisyTwoStepNet.U]
      rw [hagree p₀ hp₀]
      congr 1
      funext w hpw
      have hwT : w ∈ T := hN_S_sub_T p₀ hp₀ ((G.mem_neighborFinset p₀ w).mpr hpw)
      congr 1
      funext u hwu
      exact hagree u (hN_T_sub_S w hwT ((G.mem_neighborFinset w u).mpr hwu))
    rw [hZeq]
  -- Property 3 & 4: For every `p ∈ S`, `localEcho p = MI X (Zi p) = H (F_S ∘ X)` and `MI (F_S ∘ X) (Xminus p) = 0`.
  have hMI_and_indep : ∀ p ∈ S,
      (N.localEcho p = N.dist.MI N.X (N.Zi p) ∧ N.dist.MI N.X (N.Zi p) = N.dist.H (F_S ∘ N.X)) ∧
      N.dist.MI (F_S ∘ N.X) (N.Xminus p) = 0 := by
    intro p hp
    obtain ⟨hp_H, hloc_p⟩ := hS_tight p hp
    -- Define deterministic decoder `dec : N.γ p → κ` returning `N.posterior p z` whenever it lies in `Im`.
    let dec : N.γ p → κ := fun z =>
      if h : N.posterior p z ∈ Im then ⟨N.posterior p z, h⟩ else ⟨q_def, hq_def⟩
    have hdec_ae : ∀ ω : N.Space, 0 < N.dist.p ω → dec (N.Zi p ω) = F_S (N.X ω) := by
      intro ω hpos
      have hpost := hzero_noise p hp ω hpos
      have hmem : N.posterior p (N.Zi p ω) ∈ Im := by
        rw [hpost]; exact (F_S (N.X ω)).2
      apply Subtype.ext
      simp only [dec, hmem, ↓reduceDIte]
      exact hpost
    -- Show `CMI X (Zi p) (dec ∘ Zi p) = 0` (Bayesian posterior is a sufficient statistic!).
    have hcmi_suff : N.dist.CMI N.X (N.Zi p) (dec ∘ N.Zi p) = 0 := by
      rw [N.dist.CMI_eq_zero_iff]
      intro x z q
      by_cases hdz : dec z = q
      · -- When `dec z = q`, `prob (X, (Zi p, dec ∘ Zi p)) (x, (z, q)) = prob (X, Zi p) (x, z)` and
        -- `prob (Zi p, dec ∘ Zi p) (z, q) = prob (Zi p) z`.
        have hA : N.dist.prob (fun ω => (N.X ω, (N.Zi p ω, (dec ∘ N.Zi p) ω))) (x, (z, q)) =
            N.dist.prob (fun ω => (N.X ω, N.Zi p ω)) (x, z) := by
          simp only [FinDist.prob, FinDist.map, Function.comp_def]
          refine Finset.sum_congr rfl fun ω _ => by
            by_cases h1 : N.X ω = x <;> by_cases h2 : N.Zi p ω = z
            · simp [h1, h2, hdz]
            · simp [h1, h2]
            · simp [h1]
            · simp [h1]
        have hB : N.dist.prob (fun ω => (N.Zi p ω, (dec ∘ N.Zi p) ω)) (z, q) =
            N.dist.prob (N.Zi p) z := by
          simp only [FinDist.prob, FinDist.map, Function.comp_def]
          refine Finset.sum_congr rfl fun ω _ => by
            by_cases h2 : N.Zi p ω = z
            · simp [h2, hdz]
            · simp [h2]
        rw [hA, hB]
        by_cases hzp : N.dist.prob (N.Zi p) z = 0
        · have hxz0 : N.dist.prob (fun ω => (N.X ω, N.Zi p ω)) (x, z) = 0 := by
            have hle : N.dist.prob (fun ω => (N.X ω, N.Zi p ω)) (x, z) ≤ N.dist.prob (N.Zi p) z := by
              rw [N.dist.prob_snd_eq_sum N.X (N.Zi p) z]
              exact Finset.single_le_sum (fun x' _ => N.dist.prob_nonneg _ (x', z)) (Finset.mem_univ x)
            exact le_antisymm (hzp ▸ hle) (N.dist.prob_nonneg _ _)
          rw [hzp, hxz0]; ring
        · have hzp_pos : 0 < N.dist.prob (N.Zi p) z :=
            lt_of_le_of_ne (N.dist.prob_nonneg _ _) (Ne.symm hzp)
          obtain ⟨ωz, hωz_eq, hωz_pos⟩ := (N.dist.prob_pos_iff (N.Zi p) z).mp hzp_pos
          have hpost_z : N.posterior p z = q.1 := by
            have hmem : N.posterior p z ∈ Im := by
              rw [← hωz_eq, hzero_noise p hp ωz hωz_pos]; exact (F_S (N.X ωz)).2
            have := congrArg Subtype.val hdz
            simpa [dec, hmem] using this
          have hxz_eq : N.dist.prob (fun ω => (N.X ω, N.Zi p ω)) (x, z) =
              q.1 x * N.dist.prob (N.Zi p) z := by
            rw [← hpost_z, NoisyTwoStepNet.posterior, div_mul_cancel₀ _ hzp]
          -- Also `prob (X, dec ∘ Zi p) (x, q) = q.1 x * prob (dec ∘ Zi p) q` by summing over `z'` with `dec z' = q`!
          have hxq_eq : N.dist.prob (fun ω => (N.X ω, (dec ∘ N.Zi p) ω)) (x, q) =
              q.1 x * N.dist.prob (dec ∘ N.Zi p) q := by
            have hsum1 : N.dist.prob (fun ω => (N.X ω, (dec ∘ N.Zi p) ω)) (x, q) =
                ∑ z' : N.γ p, if dec z' = q then N.dist.prob (fun ω => (N.X ω, N.Zi p ω)) (x, z') else 0 := by
              simp only [FinDist.prob, FinDist.map, Function.comp_def]
              have hmv : ∀ z' : N.γ p,
                  (if dec z' = q then ∑ ω : N.Space, if (N.X ω, N.Zi p ω) = (x, z') then N.dist.p ω else 0 else 0) =
                  ∑ ω : N.Space, if dec z' = q then (if (N.X ω, N.Zi p ω) = (x, z') then N.dist.p ω else 0) else 0 :=
                fun _ => by split_ifs <;> simp
              simp_rw [hmv]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [Finset.sum_eq_single (N.Zi p ω)]
              · by_cases h1 : N.X ω = x <;> by_cases h2 : dec (N.Zi p ω) = q <;> simp [h1, h2]
              · intro z' _ hne; split_ifs with h1 h2
                · exact absurd (Prod.mk.inj h2).2 hne.symm
                · rfl
                · rfl
              · intro h; exact absurd (Finset.mem_univ _) h
            have hsum2 : N.dist.prob (dec ∘ N.Zi p) q =
                ∑ z' : N.γ p, if dec z' = q then N.dist.prob (N.Zi p) z' else 0 := by
              simp only [FinDist.prob, FinDist.map, Function.comp_def]
              have hmv : ∀ z' : N.γ p,
                  (if dec z' = q then ∑ ω : N.Space, if N.Zi p ω = z' then N.dist.p ω else 0 else 0) =
                  ∑ ω : N.Space, if dec z' = q then (if N.Zi p ω = z' then N.dist.p ω else 0) else 0 :=
                fun _ => by split_ifs <;> simp
              simp_rw [hmv]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [Finset.sum_eq_single (N.Zi p ω)]
              · by_cases h2 : dec (N.Zi p ω) = q <;> simp [h2]
              · intro z' _ hne; split_ifs with h1 h2
                · exact absurd h2 hne.symm
                · rfl
                · rfl
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsum1, hsum2, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z' _ => ?_
            split_ifs with hdz'
            · by_cases hz'0 : N.dist.prob (N.Zi p) z' = 0
              · have hxz'0 : N.dist.prob (fun ω => (N.X ω, N.Zi p ω)) (x, z') = 0 := by
                  have hle : N.dist.prob (fun ω => (N.X ω, N.Zi p ω)) (x, z') ≤ N.dist.prob (N.Zi p) z' := by
                    rw [N.dist.prob_snd_eq_sum N.X (N.Zi p) z']
                    exact Finset.single_le_sum (fun x' _ => N.dist.prob_nonneg _ (x', z')) (Finset.mem_univ x)
                  exact le_antisymm (hz'0 ▸ hle) (N.dist.prob_nonneg _ _)
                rw [hz'0, hxz'0, mul_zero]
              · have hz'pos : 0 < N.dist.prob (N.Zi p) z' :=
                  lt_of_le_of_ne (N.dist.prob_nonneg _ _) (Ne.symm hz'0)
                obtain ⟨ω', hω'eq, hω'pos⟩ := (N.dist.prob_pos_iff (N.Zi p) z').mp hz'pos
                have hpost_z' : N.posterior p z' = q.1 := by
                  have hmem : N.posterior p z' ∈ Im := by
                    rw [← hω'eq, hzero_noise p hp ω' hω'pos]; exact (F_S (N.X ω')).2
                  have := congrArg Subtype.val hdz'
                  simpa [dec, hmem] using this
                rw [← hpost_z', NoisyTwoStepNet.posterior, div_mul_cancel₀ _ hz'0]
            · simp
          rw [hxz_eq, hxq_eq]; ring
      · have hzero1 : N.dist.prob (fun ω => (N.X ω, (N.Zi p ω, (dec ∘ N.Zi p) ω))) (x, (z, q)) = 0 := by
          simp only [FinDist.prob, FinDist.map, Function.comp_def]
          refine Finset.sum_eq_zero fun ω _ => ?_
          split_ifs with h
          · exfalso
            have h1 := (Prod.mk.inj (Prod.mk.inj h).2).1
            have h2 := (Prod.mk.inj (Prod.mk.inj h).2).2
            exact hdz (h1 ▸ h2)
          · rfl
        have hzero2 : N.dist.prob (fun ω => (N.Zi p ω, (dec ∘ N.Zi p) ω)) (z, q) = 0 := by
          simp only [FinDist.prob, FinDist.map, Function.comp_def]
          refine Finset.sum_eq_zero fun ω _ => ?_
          split_ifs with h
          · exact absurd ((Prod.mk.inj h).1 ▸ (Prod.mk.inj h).2) hdz
          · rfl
        rw [hzero1, hzero2]; ring
    -- Therefore `MI X (Zi p) = MI X (dec ∘ Zi p, Zi p) = MI X (dec ∘ Zi p) + CMI X (Zi p) (dec ∘ Zi p) = MI X (F_S ∘ X) = H (F_S ∘ X)`!
    have hMI_eq_H : N.dist.MI N.X (N.Zi p) = N.dist.H (F_S ∘ N.X) := by
      have h1 : N.dist.MI N.X (N.Zi p) = N.dist.MI N.X (fun ω => ((dec ∘ N.Zi p) ω, N.Zi p ω)) := by
        let e : N.γ p → κ × N.γ p := fun z => (dec z, z)
        have he : Function.Injective e := fun a b h => (Prod.mk.inj h).2
        simp only [FinDist.MI]
        have hA := N.dist.H_comp_injective (N.Zi p) e he
        have hB := N.dist.H_comp_injective (fun ω => (N.X ω, N.Zi p ω))
          (fun q : (∀ v, N.α v) × N.γ p => (q.1, e q.2))
          (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => Prod.ext (Prod.mk.inj h).1 (he (Prod.mk.inj h).2))
        have hA' : N.dist.H (fun ω => ((dec ∘ N.Zi p) ω, N.Zi p ω)) = N.dist.H (N.Zi p) := by
          simpa [e, Function.comp_def] using hA
        have hB' : N.dist.H (fun ω => (N.X ω, ((dec ∘ N.Zi p) ω, N.Zi p ω))) =
            N.dist.H (fun ω => (N.X ω, N.Zi p ω)) := by
          simpa [e, Function.comp_def] using hB
        rw [hA', hB']
      have h2 := N.dist.MI_pair_eq_add_CMI N.X (dec ∘ N.Zi p) (N.Zi p)
      have h3 : N.dist.MI N.X (dec ∘ N.Zi p) = N.dist.MI N.X (F_S ∘ N.X) :=
        N.dist.MI_congr_ae_right N.X hdec_ae
      rw [h1, h2, hcmi_suff, add_zero, h3, N.dist.MI_comp_self N.X F_S]
    -- Coordinatewise independence: `MI (F_S ∘ X) (Xminus p) = MI (dec ∘ Zi p) (Xminus p) ≤ MI (Zi p) (Xminus p) = 0`.
    have hMI_indep : N.dist.MI (F_S ∘ N.X) (N.Xminus p) = 0 := by
      have hMI_Zp_xmi : N.dist.MI (N.Zi p) (N.Xminus p) = 0 := by
        simp only [FinDist.MI, FinDist.H_cond] at hp_H ⊢; linarith
      have hle : N.dist.MI (N.Xminus p) (dec ∘ N.Zi p) ≤ N.dist.MI (N.Xminus p) (N.Zi p) :=
        N.dist.MI_comp_le (N.Xminus p) (N.Zi p) dec
      have hsym1 : N.dist.MI (N.Xminus p) (N.Zi p) = N.dist.MI (N.Zi p) (N.Xminus p) := by
        simp only [FinDist.MI]; rw [N.dist.H_pair_swap (N.Xminus p) (N.Zi p)]; ring
      have hsym2 : N.dist.MI (F_S ∘ N.X) (N.Xminus p) = N.dist.MI (N.Xminus p) (dec ∘ N.Zi p) := by
        have hcongr : N.dist.MI (dec ∘ N.Zi p) (N.Xminus p) = N.dist.MI (F_S ∘ N.X) (N.Xminus p) :=
          N.dist.MI_congr_ae_left (N.Xminus p) hdec_ae
        rw [← hcongr]
        simp only [FinDist.MI]; rw [N.dist.H_pair_swap (dec ∘ N.Zi p) (N.Xminus p)]; ring
      have hnonneg := N.dist.MI_nonneg (F_S ∘ N.X) (N.Xminus p)
      linarith
    exact ⟨⟨hloc_p, hMI_eq_H⟩, hMI_indep⟩
  exact ⟨hpair_eq, κ, inferInstance, inferInstance, val, F_S, Subtype.val_injective, hfull_supp,
    hzero_noise, hside_local, fun p hp => (hMI_and_indep p hp).1, fun p hp => (hMI_and_indep p hp).2⟩

/-- **Corollary 5.2 (Emergent Zero-Noise Determinism on Every Projective Plane).**
Specialization of `equality_forces_emergent_determinism` directly to the Levi incidence graph
of any Mathlib `Configuration.ProjectivePlane P L` (`S = P`, `T = L`, `R = |P| = q^2 + q + 1`).
Every noisy two-step network attaining the exact projective-plane ceiling `R * globalMI`
annihilates all Tick-1 and Tick-2 noise on the point side and produces a deterministic global
function `F_P` of the point inputs alone (with full support on its canonical posterior alphabet `κ`)
that is independent of every `X_{-p}`. -/
theorem projective_plane_equality_forces_emergent_determinism
    {P L : Type} [Membership P L] [Configuration.ProjectivePlane P L]
    [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [DecidableRel (projPlaneLeviGraph P L).Adj]
    (N : NoisyTwoStepNet (projPlaneLeviGraph P L))
    (heq : ∑ i : P ⊕ L, N.localEcho i = (Fintype.card P : ℝ) * N.globalMI) :
    (∀ (p : P) (l : L), N.localEcho (Sum.inl p) + N.localEcho (Sum.inr l) = N.globalMI) ∧
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (val : κ → ((∀ v : P ⊕ L, N.α v) → ℝ))
      (F_P : (∀ v : P ⊕ L, N.α v) → κ),
      Function.Injective val ∧
      (∀ s : κ, 0 < N.dist.prob (F_P ∘ N.X) s) ∧
      (∀ (p : P) (ω : N.Space), 0 < N.dist.p ω →
        N.posterior (Sum.inl p) (N.Zi (Sum.inl p) ω) = val (F_P (N.X ω))) ∧
      (∀ x x' : ∀ v : P ⊕ L, N.α v, 0 < N.PX.p x → 0 < N.PX.p x' →
        (∀ p : P, x (Sum.inl p) = x' (Sum.inl p)) → F_P x = F_P x') ∧
      (∀ p : P, N.localEcho (Sum.inl p) = N.dist.MI N.X (N.Zi (Sum.inl p)) ∧
        N.dist.MI N.X (N.Zi (Sum.inl p)) = N.dist.H (F_P ∘ N.X)) ∧
      (∀ p : P, N.dist.MI (F_P ∘ N.X) (N.Xminus (Sum.inl p)) = 0) := by
  classical
  let S : Finset (P ⊕ L) := Finset.univ.image Sum.inl
  let T : Finset (P ⊕ L) := Finset.univ.image Sum.inr
  let R : ℕ := Fintype.card P
  have hDisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro v hvS hvT
    rcases Finset.mem_image.mp hvS with ⟨p, _, rfl⟩
    rcases Finset.mem_image.mp hvT with ⟨l, _, h⟩
    exact Sum.inl_ne_inr h.symm
  have hUnion : S ∪ T = Finset.univ := by
    ext v; simp only [S, T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    cases v with
    | inl p => left; exact ⟨p, rfl⟩
    | inr l => right; exact ⟨l, rfl⟩
  have hScard : S.card = R := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]
  have hTcard : T.card = R := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ]
    have hP := Configuration.ProjectivePlane.card_points P L
    have hL := Configuration.ProjectivePlane.card_lines P L
    omega
  have hR_ge : 2 ≤ R := by
    have hq := Configuration.ProjectivePlane.one_lt_order P L
    have hP := Configuration.ProjectivePlane.card_points P L
    nlinarith
  have hnoSS : ∀ u ∈ S, ∀ v ∈ S, ¬ (projPlaneLeviGraph P L).Adj u v := by
    intro u hu v hv
    rcases Finset.mem_image.mp hu with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨_, _, rfl⟩
    exact id
  have hnoTT : ∀ u ∈ T, ∀ v ∈ T, ¬ (projPlaneLeviGraph P L).Adj u v := by
    intro u hu v hv
    rcases Finset.mem_image.mp hu with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨_, _, rfl⟩
    exact id
  have havoid_T : ∀ w ∈ T, ∃ p' ∈ S, ¬ (projPlaneLeviGraph P L).Adj p' w := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
    obtain ⟨p, hp⟩ := Configuration.Nondegenerate.exists_point (P := P) l
    exact ⟨Sum.inl p, Finset.mem_image_of_mem _ (Finset.mem_univ p), hp⟩
  obtain ⟨hpair, κ, hfin, hdec, val, F_P, hinj, hfull, hzero, hside, hmi, hindep⟩ :=
    equality_forces_emergent_determinism hDisj hUnion hScard hTcard hR_ge hnoSS hnoTT havoid_T N heq
  refine ⟨fun p l => hpair (Sum.inl p) (Finset.mem_image_of_mem _ (Finset.mem_univ p))
      (Sum.inr l) (Finset.mem_image_of_mem _ (Finset.mem_univ l)),
    κ, hfin, hdec, val, F_P, hinj, hfull,
    fun p ω hω => hzero (Sum.inl p) (Finset.mem_image_of_mem _ (Finset.mem_univ p)) ω hω,
    fun x x' hx hx' heqP => hside x x' hx hx' (fun v hv => by
      rcases Finset.mem_image.mp hv with ⟨p, _, rfl⟩; exact heqP p),
    fun p => hmi (Sum.inl p) (Finset.mem_image_of_mem _ (Finset.mem_univ p)),
    fun p => hindep (Sum.inl p) (Finset.mem_image_of_mem _ (Finset.mem_univ p))⟩

end EmergentDeterminism

/-! ## Section 6: Universal Directed t-Step Law & Reciprocity Separation

We drop undirected edge reciprocity and study general finite directed graphs `D : V → V → Prop`
over any horizon `t : ℕ`:
1. **Random-Permutation Directed `t`-Step Bound** (`directed_t_step_random_perm_bound`):
   For any `t`-step causal dynamics where each `Z_j` depends only on `X_j` and `{X_u | ReachT D t u j}`,
   averaging the chain rule over all permutations `π : Equiv.Perm V` yields
   `∑ i, H(Z_i | X_{-i}) / (1 + r⁺_t(i)) ≤ H(Z)`,
   and under maximum out-degree `≤ k`,
   `∑ i, H(Z_i | X_{-i}) ≤ (1 + k^t) * H(Z)` (`directed_t_step_max_outdeg_bound`).
2. **Reciprocity Separation** (`directed_zero_return_k2_and_k3_beat_reciprocal`):
   Explicit kernel-verified zero-reciprocal `k`-out-regular bipartite digraphs satisfying
   `CB = BC = J_{k^2 + 1} - I_{k^2 + 1}` at `k = 2` (`N = 5`, ratio `5 > 3`) and `k = 3`
   (`N = 10`, ratio `10 > 7 = R_Fano`), proving that reciprocity (`G.symm`) is strictly
   necessary for the projective-plane ceiling `1 + k(k - 1)`.
-/

section DirectedReciprocity

/-- Exact `t`-step directed reachability along relation `D : V → V → Prop`. -/
def ReachT {V : Type} (D : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | t + 1, u, v => ∃ w : V, D u w ∧ ReachT D t w v

instance instDecidableRelReachT {V : Type} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : ∀ t : ℕ, DecidableRel (ReachT D t)
  | 0 => fun u v => inferInstanceAs (Decidable (u = v))
  | t + 1 => fun _ _ =>
    letI := instDecidableRelReachT D t
    Fintype.decidableExistsFintype

/-- Number of vertices `j ≠ i` reachable from `i` in exactly `t` directed steps. -/
def rPlus {V : Type} [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D]
    (t : ℕ) (i : V) : ℕ :=
  (Finset.univ.filter (fun j : V => j ≠ i ∧ ReachT D t i j)).card

/-- Under maximum out-degree `≤ k`, the number of `t`-step reachable vertices from `i` is `≤ k^t`. -/
lemma card_reachT_le_pow {V : Type} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] {k : ℕ}
    (hdeg : ∀ u : V, (Finset.univ.filter (fun w : V => D u w)).card ≤ k) :
    ∀ (t : ℕ) (i : V), (Finset.univ.filter (fun j : V => ReachT D t i j)).card ≤ k ^ t
  | 0, i => by
    have hsub : Finset.univ.filter (fun j : V => ReachT D 0 i j) ⊆ {i} := by
      intro j hj
      have hEq : i = j := (Finset.mem_filter.mp hj).2
      exact Finset.mem_singleton.mpr hEq.symm
    calc (Finset.univ.filter (fun j : V => ReachT D 0 i j)).card
        ≤ ({i} : Finset V).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton i
      _ = k ^ 0 := (pow_zero k).symm
  | t + 1, i => by
    have hsub : Finset.univ.filter (fun j : V => ReachT D (t + 1) i j) ⊆
        (Finset.univ.filter (fun w : V => D i w)).biUnion
          (fun w => Finset.univ.filter (fun j : V => ReachT D t w j)) := by
      intro j hj
      rcases (Finset.mem_filter.mp hj).2 with ⟨w, hDw, hRt⟩
      exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hDw⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hRt⟩⟩
    calc (Finset.univ.filter (fun j : V => ReachT D (t + 1) i j)).card
        ≤ ((Finset.univ.filter (fun w : V => D i w)).biUnion
            (fun w => Finset.univ.filter (fun j : V => ReachT D t w j))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ w ∈ Finset.univ.filter (fun w : V => D i w),
            (Finset.univ.filter (fun j : V => ReachT D t w j)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ Finset.univ.filter (fun w : V => D i w), k ^ t :=
          Finset.sum_le_sum fun w _ => card_reachT_le_pow D hdeg t w
      _ = (Finset.univ.filter (fun w : V => D i w)).card * k ^ t := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ k * k ^ t := Nat.mul_le_mul_right (k ^ t) (hdeg i)
      _ = k ^ (t + 1) := (pow_succ' k t).symm

lemma rPlus_le_pow {V : Type} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] {k : ℕ}
    (hdeg : ∀ u : V, (Finset.univ.filter (fun w : V => D u w)).card ≤ k)
    (t : ℕ) (i : V) :
    rPlus D t i ≤ k ^ t := by
  have hsub : Finset.univ.filter (fun j : V => j ≠ i ∧ ReachT D t i j) ⊆
      Finset.univ.filter (fun j : V => ReachT D t i j) :=
    fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.2⟩
  exact (Finset.card_le_card hsub).trans (card_reachT_le_pow D hdeg t i)

private lemma FinDist.H_const {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (P : FinDist Ω) (c : α) : P.H (fun _ => c) = 0 := by
  simp only [FinDist.H, FinDist.ent]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : a = c
  · subst ha
    have hprob : (P.map (fun _ => a)).p a = 1 := by
      simp [FinDist.map, P.sum_one]
    rw [hprob, Real.negMulLog_one]
  · have hprob : (P.map (fun _ => c)).p a = 0 := by
      simp [FinDist.map, Ne.symm ha]
    rw [hprob, Real.negMulLog_zero]

/-- **Theorem 6.1 (Universal Random-Permutation Directed `t`-Step Bound).**
For any finite directed graph `D` on `V`, any horizon `t : ℕ`, any finite probability space `P`,
and any `t`-step causal outputs `Z_j` depending only on `X_j` and `{X_u | ReachT D t u j}`,
averaging the Shannon chain rule over `Equiv.Perm V` yields
`∑ i : V, H(Z_i | X_{-i}) / (1 + r⁺_t(i)) ≤ H(Z)`. -/
theorem directed_t_step_random_perm_bound {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V]
    {α γ : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    [∀ v, Fintype (γ v)] [∀ v, DecidableEq (γ v)]
    (P : FinDist Ω) (D : V → V → Prop) [DecidableRel D] (t : ℕ)
    (X : ∀ v : V, Ω → α v) (Z : ∀ v : V, Ω → γ v)
    (hCausal : ∀ j : V,
      ∃ g : (∀ u : {u : V // u = j ∨ ReachT D t u j}, α u.1) → γ j,
        Z j = fun ω => g (fun u => X u.1 ω)) :
    ∑ i : V, P.H_cond (Z i) (fun ω (v : {v : V // v ≠ i}) => X v.1 ω) /
        (1 + (rPlus D t i : ℝ)) ≤
      P.H (fun ω v => Z v ω) := by
  classical
  let n : ℕ := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let Zpref (π : Equiv.Perm V) (m : ℕ) (ω : Ω) :
      ∀ j : {j : V // (e (π j)).val < m}, γ j.1 := fun j => Z j.1 ω
  -- Step 1: Chain rule along any vertex permutation `π : Equiv.Perm V`.
  have hchain_aux : ∀ (π : Equiv.Perm V) (m : ℕ), m ≤ n →
      P.H (Zpref π m) =
        ∑ r : Fin n, if r.val < m then
          P.H_cond (Z (π.symm (e.symm r))) (Zpref π r.val) else 0 := by
    intro π m
    induction m with
    | zero =>
      intro _
      have hRHS : (∑ r : Fin n, if r.val < 0 then
          P.H_cond (Z (π.symm (e.symm r))) (Zpref π r.val) else 0) = 0 :=
        Finset.sum_eq_zero fun r _ => by simp
      rw [hRHS]
      let c₀ : ∀ j : {j : V // (e (π j)).val < 0}, γ j.1 :=
        fun j => False.elim (Nat.not_lt_zero _ j.2)
      have hconst : Zpref π 0 = fun _ => c₀ := by
        funext ω j; exact False.elim (Nat.not_lt_zero _ j.2)
      rw [hconst]
      exact P.H_const c₀
    | succ m ih =>
      intro hm
      have hmn : m < n := Nat.lt_of_succ_le hm
      let r₀ : Fin n := ⟨m, hmn⟩
      let i : V := π.symm (e.symm r₀)
      have hei : e (π i) = r₀ := by simp [i]
      have hei_val : (e (π i)).val = m := by rw [hei]
      let eqv : (∀ j : {j : V // (e (π j)).val < m + 1}, γ j.1) ≃
          γ i × (∀ j : {j : V // (e (π j)).val < m}, γ j.1) :=
        { toFun := fun f =>
            (f ⟨i, by rw [hei_val]; exact Nat.lt_succ_self m⟩,
             fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
          invFun := fun ⟨yi, rest⟩ j =>
            if h : j.1 = i then h ▸ yi
            else rest ⟨j.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (fun heq => by
              apply h
              apply π.injective
              apply e.injective
              rw [hei]
              exact Fin.ext heq)⟩
          left_inv := fun f => by
            funext ⟨j, hj⟩
            by_cases h : j = i
            · subst h; simp
            · simp [h]
          right_inv := fun ⟨yi, rest⟩ => by
            apply Prod.ext
            · simp
            · funext ⟨j, hj⟩
              have hne : j ≠ i := fun h => by
                subst h; rw [hei_val] at hj; exact Nat.lt_irrefl m hj
              simp [hne] }
      have hcomp : eqv ∘ Zpref π (m + 1) = fun ω => (Z i ω, Zpref π m ω) := by
        funext ω; rfl
      have hstep : P.H (Zpref π (m + 1)) = P.H (Zpref π m) + P.H_cond (Z i) (Zpref π m) := by
        have h1 := P.H_comp_injective (Zpref π (m + 1)) eqv eqv.injective
        rw [hcomp] at h1
        rw [← h1]
        simp only [FinDist.H_cond]; ring
      have hsum_step : (∑ r : Fin n, if r.val < m + 1 then
            P.H_cond (Z (π.symm (e.symm r))) (Zpref π r.val) else 0) =
          (∑ r : Fin n, if r.val < m then
            P.H_cond (Z (π.symm (e.symm r))) (Zpref π r.val) else 0) +
          P.H_cond (Z i) (Zpref π m) := by
        have hpt : ∀ r : Fin n,
            (if r.val < m + 1 then P.H_cond (Z (π.symm (e.symm r))) (Zpref π r.val) else 0) =
            (if r.val < m then P.H_cond (Z (π.symm (e.symm r))) (Zpref π r.val) else 0) +
            (if r = r₀ then P.H_cond (Z i) (Zpref π m) else 0) := by
          intro r
          by_cases hlt : r.val < m
          · have hlt1 : r.val < m + 1 := Nat.lt_succ_of_lt hlt
            have hne : r ≠ r₀ := fun h => by subst h; exact Nat.lt_irrefl m hlt
            simp [hlt, hlt1, hne]
          · by_cases heq : r = r₀
            · subst heq; simp [r₀, i]
            · have hne_val : r.val ≠ m := fun hv => heq (Fin.ext hv)
              have hnot1 : ¬ r.val < m + 1 := by omega
              simp [hlt, heq, hnot1]
        simp_rw [hpt, Finset.sum_add_distrib]
        congr 1
        simp
      rw [hstep, ih (Nat.le_of_lt hmn), hsum_step]
  have hchain : ∀ π : Equiv.Perm V,
      P.H (fun ω v => Z v ω) = ∑ i : V, P.H_cond (Z i) (Zpref π (e (π i)).val) := by
    intro π
    have hfull := hchain_aux π n le_rfl
    let eqvAll : (∀ j : {j : V // (e (π j)).val < n}, γ j.1) ≃ (∀ v : V, γ v) :=
      { toFun := fun f v => f ⟨v, (e (π v)).isLt⟩
        invFun := fun g j => g j.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hH : P.H (Zpref π n) = P.H (fun ω v => Z v ω) := by
      have h1 := P.H_comp_injective (Zpref π n) eqvAll eqvAll.injective
      exact h1.symm
    rw [← hH, hfull]
    have hsimp : (∑ r : Fin n, if r.val < n then
          P.H_cond (Z (π.symm (e.symm r))) (Zpref π r.val) else 0) =
        ∑ r : Fin n, P.H_cond (Z (π.symm (e.symm r))) (Zpref π r.val) :=
      Finset.sum_congr rfl fun r _ => by simp [r.isLt]
    rw [hsimp]
    exact (Fintype.sum_equiv (π.trans e)
      (fun i => P.H_cond (Z i) (Zpref π (e (π i)).val))
      (fun r => P.H_cond (Z (π.symm (e.symm r))) (Zpref π r.val))
      (fun i => by
        have hEq : ∀ j : V, j = i →
            P.H_cond (Z i) (Zpref π (e (π i)).val) =
              P.H_cond (Z j) (Zpref π (e (π i)).val) := fun j hj => by subst hj; rfl
        exact hEq _ (by simp))).symm
  -- Step 2: Good-event count via exact swap bijection `Good i × Si i ≃ Equiv.Perm V`.
  let Si (i : V) : Finset V :=
    insert i (Finset.univ.filter (fun j : V => j ≠ i ∧ ReachT D t i j))
  let Good (i : V) (π : Equiv.Perm V) : Prop := ∀ j ∈ Si i, e (π i) ≤ e (π j)
  have hSi_card : ∀ i : V, (Si i).card = 1 + rPlus D t i := by
    intro i
    have hnot : i ∉ Finset.univ.filter (fun j : V => j ≠ i ∧ ReachT D t i j) := by simp
    rw [Finset.card_insert_of_notMem hnot, rPlus, Nat.add_comm]
  have hGood_count : ∀ i : V,
      (Finset.univ.filter (fun π : Equiv.Perm V => Good i π)).card * (1 + rPlus D t i) =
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
      have : σ.symm (e.symm (minVal σ)) = u := by
        dsimp only [minVal]; rw [← heq]; simp
      rwa [this]
    let bij : {π : Equiv.Perm V // Good i π} × ↥(Si i) ≃ Equiv.Perm V :=
      { toFun := fun ⟨⟨π, _⟩, ⟨j, _⟩⟩ => π * Equiv.swap i j
        invFun := fun σ =>
          let j : V := σ.symm (e.symm (minVal σ))
          have hj : j ∈ Si i := hmin_mem σ
          have hGood : Good i (σ * Equiv.swap i j) := by
            intro u hu
            have hleft : e ((σ * Equiv.swap i j) i) = minVal σ := by
              simp [j]
            rw [hleft]
            exact hmin_le σ (Equiv.swap i j u) (hswap_mem j hj u hu)
          (⟨σ * Equiv.swap i j, hGood⟩, ⟨j, hj⟩)
        left_inv := fun ⟨⟨π, hπ⟩, ⟨j, hj⟩⟩ => by
          let σ : Equiv.Perm V := π * Equiv.swap i j
          have hmv : minVal σ = e (π i) := by
            apply le_antisymm
            · have h1 := hmin_le σ j hj
              simpa [σ] using h1
            · apply Finset.le_min'
              intro y hy
              rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
              exact hπ (Equiv.swap i j u) (hswap_mem j hj u hu)
          have hj_eq : σ.symm (e.symm (minVal σ)) = j := by
            rw [hmv, Equiv.symm_apply_apply]
            apply σ.injective
            simp [σ]
          apply Prod.ext
          · apply Subtype.ext
            simp only [hj_eq, σ, mul_assoc, Equiv.swap_mul_self, mul_one]
          · exact Subtype.ext hj_eq
        right_inv := fun σ => by
          simp only [mul_assoc, Equiv.swap_mul_self, mul_one] }
    exact Fintype.card_congr bij
  -- Step 3: On `Good i π`, the prefix `Zpref π (e (π i)).val` depends only on `X_{-i}`.
  have hGood_le : ∀ (i : V) (π : Equiv.Perm V), Good i π →
      P.H_cond (Z i) (fun ω (v : {v : V // v ≠ i}) => X v.1 ω) ≤
        P.H_cond (Z i) (Zpref π (e (π i)).val) := by
    intro i π hGood
    let Xmi (ω : Ω) : ∀ v : {v : V // v ≠ i}, α v.1 := fun v => X v.1 ω
    choose g hg using hCausal
    let proj : (∀ v : {v : V // v ≠ i}, α v.1) →
        (∀ j : {j : V // (e (π j)).val < (e (π i)).val}, γ j.1) :=
      fun xm j =>
        g j.1 (fun u => xm ⟨u.1, fun hui => by
          have hj_lt : (e (π j.1)).val < (e (π i)).val := j.2
          rcases u.2 with huj | hR
          · have hji : j.1 = i := huj.symm.trans hui
            rw [hji] at hj_lt; exact Nat.lt_irrefl _ hj_lt
          · have hjne : j.1 ≠ i := fun hji => by rw [hji] at hj_lt; exact Nat.lt_irrefl _ hj_lt
            have hR' : ReachT D t i j.1 := by rw [hui] at hR; exact hR
            have hjSi : j.1 ∈ Si i :=
              Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, hjne, hR'⟩)
            have hle : (e (π i)).val ≤ (e (π j.1)).val := hGood j.1 hjSi
            exact Nat.not_lt_of_ge hle hj_lt⟩)
    have hcomp : Zpref π (e (π i)).val = proj ∘ Xmi := by
      funext ω j
      simp only [Zpref, proj, Function.comp_def, Xmi]
      exact congrFun (hg j.1) ω
    rw [hcomp]
    exact P.H_cond_le_of_comp (Z i) Xmi proj
  -- Step 4: Average the chain rule over all `π : Equiv.Perm V`.
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm V) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨1⟩
  have hsum_le : ∑ i : V,
        ((Finset.univ.filter (fun π : Equiv.Perm V => Good i π)).card : ℝ) *
          P.H_cond (Z i) (fun ω (v : {v : V // v ≠ i}) => X v.1 ω) ≤
      (Fintype.card (Equiv.Perm V) : ℝ) * P.H (fun ω v => Z v ω) := by
    have h1 : (Fintype.card (Equiv.Perm V) : ℝ) * P.H (fun ω v => Z v ω) =
        ∑ i : V, ∑ π : Equiv.Perm V, P.H_cond (Z i) (Zpref π (e (π i)).val) := by
      calc (Fintype.card (Equiv.Perm V) : ℝ) * P.H (fun ω v => Z v ω)
          = ∑ _π : Equiv.Perm V, P.H (fun ω v => Z v ω) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ∑ π : Equiv.Perm V, ∑ i : V, P.H_cond (Z i) (Zpref π (e (π i)).val) :=
            Finset.sum_congr rfl fun π _ => hchain π
        _ = ∑ i : V, ∑ π : Equiv.Perm V, P.H_cond (Z i) (Zpref π (e (π i)).val) :=
            Finset.sum_comm
    rw [h1]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ((Finset.univ.filter (fun π : Equiv.Perm V => Good i π)).card : ℝ) *
            P.H_cond (Z i) (fun ω (v : {v : V // v ≠ i}) => X v.1 ω)
        = ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm V => Good i π),
            P.H_cond (Z i) (fun ω (v : {v : V // v ≠ i}) => X v.1 ω) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm V => Good i π),
            P.H_cond (Z i) (Zpref π (e (π i)).val) :=
          Finset.sum_le_sum fun π hπ => hGood_le i π (Finset.mem_filter.mp hπ).2
      _ ≤ ∑ π : Equiv.Perm V, P.H_cond (Z i) (Zpref π (e (π i)).val) :=
          Finset.sum_le_univ_sum_of_nonneg fun π => P.H_cond_nonneg _ _
  have hterm_eq : ∀ i : V,
      P.H_cond (Z i) (fun ω (v : {v : V // v ≠ i}) => X v.1 ω) / (1 + (rPlus D t i : ℝ)) =
      (((Finset.univ.filter (fun π : Equiv.Perm V => Good i π)).card : ℝ) *
        P.H_cond (Z i) (fun ω (v : {v : V // v ≠ i}) => X v.1 ω)) /
        (Fintype.card (Equiv.Perm V) : ℝ) := by
    intro i
    have hcountR : ((Finset.univ.filter (fun π : Equiv.Perm V => Good i π)).card : ℝ) *
        (1 + (rPlus D t i : ℝ)) = (Fintype.card (Equiv.Perm V) : ℝ) := by
      exact_mod_cast hGood_count i
    have hden_pos : (0 : ℝ) < 1 + (rPlus D t i : ℝ) := by positivity
    rw [div_eq_div_iff hden_pos.ne' hperm_pos.ne']
    calc P.H_cond (Z i) (fun ω (v : {v : V // v ≠ i}) => X v.1 ω) * (Fintype.card (Equiv.Perm V) : ℝ)
        = P.H_cond (Z i) (fun ω (v : {v : V // v ≠ i}) => X v.1 ω) *
            (((Finset.univ.filter (fun π : Equiv.Perm V => Good i π)).card : ℝ) *
              (1 + (rPlus D t i : ℝ))) := by rw [hcountR]
      _ = ((Finset.univ.filter (fun π : Equiv.Perm V => Good i π)).card : ℝ) *
            P.H_cond (Z i) (fun ω (v : {v : V // v ≠ i}) => X v.1 ω) *
            (1 + (rPlus D t i : ℝ)) := by ring
  calc ∑ i : V, P.H_cond (Z i) (fun ω (v : {v : V // v ≠ i}) => X v.1 ω) /
          (1 + (rPlus D t i : ℝ))
      = (∑ i : V, ((Finset.univ.filter (fun π : Equiv.Perm V => Good i π)).card : ℝ) *
          P.H_cond (Z i) (fun ω (v : {v : V // v ≠ i}) => X v.1 ω)) /
          (Fintype.card (Equiv.Perm V) : ℝ) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => hterm_eq i
    _ ≤ ((Fintype.card (Equiv.Perm V) : ℝ) * P.H (fun ω v => Z v ω)) /
          (Fintype.card (Equiv.Perm V) : ℝ) :=
        div_le_div_of_nonneg_right hsum_le hperm_pos.le
    _ = P.H (fun ω v => Z v ω) := mul_div_cancel_left₀ _ hperm_pos.ne'

/-- **Corollary 6.2 (Max Out-Degree Directed `t`-Step Ceiling `1 + k^t`).**
Under maximum out-degree `≤ k`, every `t`-step causal directed dynamics satisfies
`∑ i : V, H(Z_i | X_{-i}) ≤ (1 + k^t) * H(Z)`. -/
theorem directed_t_step_max_outdeg_bound {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V]
    {α γ : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    [∀ v, Fintype (γ v)] [∀ v, DecidableEq (γ v)]
    (P : FinDist Ω) (D : V → V → Prop) [DecidableRel D] (t k : ℕ)
    (hdeg : ∀ u : V, (Finset.univ.filter (fun w : V => D u w)).card ≤ k)
    (X : ∀ v : V, Ω → α v) (Z : ∀ v : V, Ω → γ v)
    (hCausal : ∀ j : V,
      ∃ g : (∀ u : {u : V // u = j ∨ ReachT D t u j}, α u.1) → γ j,
        Z j = fun ω => g (fun u => X u.1 ω)) :
    ∑ i : V, P.H_cond (Z i) (fun ω (v : {v : V // v ≠ i}) => X v.1 ω) ≤
      (1 + (k : ℝ) ^ t) * P.H (fun ω v => Z v ω) := by
  have hbase := directed_t_step_random_perm_bound P D t X Z hCausal
  have hden_pos : (0 : ℝ) < 1 + (k : ℝ) ^ t := by positivity
  have hle_sum : (∑ i : V, P.H_cond (Z i) (fun ω (v : {v : V // v ≠ i}) => X v.1 ω)) /
      (1 + (k : ℝ) ^ t) ≤
      ∑ i : V, P.H_cond (Z i) (fun ω (v : {v : V // v ≠ i}) => X v.1 ω) /
        (1 + (rPlus D t i : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    have hr : (rPlus D t i : ℝ) ≤ (k : ℝ) ^ t := by exact_mod_cast rPlus_le_pow D hdeg t i
    have h1 : (0 : ℝ) < 1 + (rPlus D t i : ℝ) := by positivity
    exact div_le_div_of_nonneg_left (P.H_cond_nonneg _ _) h1 (by linarith)
  exact (div_le_iff₀ hden_pos).mp (hle_sum.trans hbase) |>.trans_eq (mul_comm _ _)

private def bipartiteDigraph {n : ℕ} (B C : Fin n → Fin n → Bool) :
    (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → Prop := fun u v =>
  match u, v with
  | Sum.inl p, Sum.inr l => B l p = true
  | Sum.inr l, Sum.inl p => C p l = true
  | _, _ => False

private instance instDecBipartiteDigraph {n : ℕ} (B C : Fin n → Fin n → Bool) :
    DecidableRel (bipartiteDigraph B C) := fun u v => by
  cases u <;> cases v <;> dsimp only [bipartiteDigraph] <;> infer_instance

/-- General algebraic builder: any zero-reciprocal `k`-regular bipartite digraph `(B, C)` on
`Fin n ⊕ Fin n` with `C * B = J_n - I_n` realizes 2-step causal binary parity dynamics with
exact sharing sum `n * H(Z)` and `H(Z) = log 2 > 0`. -/
private lemma bipartite_digraph_xor_echo {n k : ℕ} (hn : 1 ≤ n)
    (B C : Fin n → Fin n → Bool)
    (hBcol : ∀ p : Fin n, (Finset.univ.filter (fun l : Fin n => B l p = true)).card = k)
    (hCcol : ∀ l : Fin n, (Finset.univ.filter (fun p : Fin n => C p l = true)).card = k)
    (hBrow : ∀ l : Fin n, (Finset.univ.filter (fun p : Fin n => B l p = true)).card = k)
    (hCrow : ∀ p : Fin n, (Finset.univ.filter (fun l : Fin n => C p l = true)).card = k)
    (hCB : ∀ i j : Fin n,
      (Finset.univ.filter (fun l : Fin n => C i l = true ∧ B l j = true)).card =
        if i = j then 0 else 1)
    (hBC : ∀ i j : Fin n,
      (Finset.univ.filter (fun p : Fin n => B i p = true ∧ C p j = true)).card =
        if i = j then 0 else 1)
    (hNoRecip : ∀ p l : Fin n, ¬ (B l p = true ∧ C p l = true)) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (D : V → V → Prop) (_ : DecidableRel D),
      Fintype.card V = 2 * n ∧
      (∀ u v : V, ¬ (D u v ∧ D v u)) ∧
      (∀ u : V, (Finset.univ.filter (fun v : V => D u v)).card = k) ∧
      (∀ u : V, (Finset.univ.filter (fun v : V => D v u)).card = k) ∧
      (∀ u v : V, u ≠ v → ((∃ w : V, D u w ∧ D w v) ↔
        (Finset.univ.filter (fun w : V => D u w ∧ D w v)).card = 1)) ∧
      ∃ (Ω : Type) (_ : Fintype Ω) (P : FinDist Ω)
        (X Z : V → Ω → ZMod 2),
        (∀ j : V, ∃ g : ({u : V // u = j ∨ ReachT D 2 u j} → ZMod 2) → ZMod 2,
          Z j = fun ω => g (fun u => X u.1 ω)) ∧
        0 < P.H (fun ω v => Z v ω) ∧
        ∑ v : V, P.H_cond (Z v) (fun ω (u : {u : V // u ≠ v}) => X u.1 ω) =
          (n : ℝ) * P.H (fun ω v => Z v ω) := by
  let V := Fin n ⊕ Fin n
  let D : V → V → Prop := bipartiteDigraph B C
  have hNoRec : ∀ u v : V, ¬ (D u v ∧ D v u) := by
    rintro (p | l) (p' | l') ⟨h1, h2⟩
    · exact h1
    · exact hNoRecip p l' ⟨h1, h2⟩
    · exact hNoRecip p' l ⟨h2, h1⟩
    · exact h1
  have hOutDeg : ∀ u : V, (Finset.univ.filter (fun v : V => D u v)).card = k := by
    intro u
    cases u with
    | inl p =>
      have heq : (Finset.univ.filter (fun v : V => D (Sum.inl p) v)) =
          (Finset.univ.filter (fun l : Fin n => B l p = true)).image Sum.inr := by
        ext v
        rw [Finset.mem_filter, Finset.mem_image]
        cases v with
        | inl p' => simp [D, bipartiteDigraph]
        | inr l =>
          simp only [Finset.mem_univ, true_and, Finset.mem_filter, D, bipartiteDigraph]
          exact ⟨fun h => ⟨l, h, rfl⟩, fun ⟨a, ha, he⟩ => Sum.inr.inj he ▸ ha⟩
      rw [heq, Finset.card_image_of_injective _ Sum.inr_injective, hBcol p]
    | inr l =>
      have heq : (Finset.univ.filter (fun v : V => D (Sum.inr l) v)) =
          (Finset.univ.filter (fun p : Fin n => C p l = true)).image Sum.inl := by
        ext v
        rw [Finset.mem_filter, Finset.mem_image]
        cases v with
        | inl p =>
          simp only [Finset.mem_univ, true_and, Finset.mem_filter, D, bipartiteDigraph]
          exact ⟨fun h => ⟨p, h, rfl⟩, fun ⟨a, ha, he⟩ => Sum.inl.inj he ▸ ha⟩
        | inr l' => simp [D, bipartiteDigraph]
      rw [heq, Finset.card_image_of_injective _ Sum.inl_injective, hCcol l]
  have hInDeg : ∀ u : V, (Finset.univ.filter (fun v : V => D v u)).card = k := by
    intro u
    cases u with
    | inl p =>
      have heq : (Finset.univ.filter (fun v : V => D v (Sum.inl p))) =
          (Finset.univ.filter (fun l : Fin n => C p l = true)).image Sum.inr := by
        ext v
        rw [Finset.mem_filter, Finset.mem_image]
        cases v with
        | inl p' => simp [D, bipartiteDigraph]
        | inr l =>
          simp only [Finset.mem_univ, true_and, Finset.mem_filter, D, bipartiteDigraph]
          exact ⟨fun h => ⟨l, h, rfl⟩, fun ⟨a, ha, he⟩ => Sum.inr.inj he ▸ ha⟩
      rw [heq, Finset.card_image_of_injective _ Sum.inr_injective, hCrow p]
    | inr l =>
      have heq : (Finset.univ.filter (fun v : V => D v (Sum.inr l))) =
          (Finset.univ.filter (fun p : Fin n => B l p = true)).image Sum.inl := by
        ext v
        rw [Finset.mem_filter, Finset.mem_image]
        cases v with
        | inl p =>
          simp only [Finset.mem_univ, true_and, Finset.mem_filter, D, bipartiteDigraph]
          exact ⟨fun h => ⟨p, h, rfl⟩, fun ⟨a, ha, he⟩ => Sum.inl.inj he ▸ ha⟩
        | inr l' => simp [D, bipartiteDigraph]
      rw [heq, Finset.card_image_of_injective _ Sum.inl_injective, hBrow l]
  have hUniq2 : ∀ u v : V, u ≠ v →
      ((∃ w : V, D u w ∧ D w v) ↔ (Finset.univ.filter (fun w : V => D u w ∧ D w v)).card = 1) := by
    intro u v hne
    constructor
    · rintro ⟨w, h1, h2⟩
      cases u with
      | inl p₁ =>
        cases v with
        | inl p₂ =>
          have hp : p₂ ≠ p₁ := fun h => hne (congrArg Sum.inl h.symm)
          have heq : Finset.univ.filter (fun w : V => D (Sum.inl p₁) w ∧ D w (Sum.inl p₂)) =
              (Finset.univ.filter (fun l : Fin n => C p₂ l = true ∧ B l p₁ = true)).image Sum.inr := by
            ext x; rw [Finset.mem_filter, Finset.mem_image]
            cases x with
            | inl _ => simp [D, bipartiteDigraph]
            | inr l =>
              simp only [Finset.mem_univ, true_and, Finset.mem_filter, D, bipartiteDigraph]
              exact ⟨fun ⟨hb, hc⟩ => ⟨l, ⟨hc, hb⟩, rfl⟩, fun ⟨a, ⟨hc, hb⟩, he⟩ => by
                have := Sum.inr.inj he; subst this; exact ⟨hb, hc⟩⟩
          rw [heq, Finset.card_image_of_injective _ Sum.inr_injective, hCB p₂ p₁]
          simp [hp]
        | inr l₂ =>
          cases w with
          | inl _ => exact False.elim h1
          | inr _ => exact False.elim h2
      | inr l₁ =>
        cases v with
        | inl p₂ =>
          cases w with
          | inl _ => exact False.elim h2
          | inr _ => exact False.elim h1
        | inr l₂ =>
          have hl : l₂ ≠ l₁ := fun h => hne (congrArg Sum.inr h.symm)
          have heq : Finset.univ.filter (fun w : V => D (Sum.inr l₁) w ∧ D w (Sum.inr l₂)) =
              (Finset.univ.filter (fun p : Fin n => B l₂ p = true ∧ C p l₁ = true)).image Sum.inl := by
            ext x; rw [Finset.mem_filter, Finset.mem_image]
            cases x with
            | inl p =>
              simp only [Finset.mem_univ, true_and, Finset.mem_filter, D, bipartiteDigraph]
              exact ⟨fun ⟨hc, hb⟩ => ⟨p, ⟨hb, hc⟩, rfl⟩, fun ⟨a, ⟨hb, hc⟩, he⟩ => by
                have := Sum.inl.inj he; subst this; exact ⟨hc, hb⟩⟩
            | inr _ => simp [D, bipartiteDigraph]
          rw [heq, Finset.card_image_of_injective _ Sum.inl_injective, hBC l₂ l₁]
          simp [hl]
    · intro hcard
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun w : V => D u w ∧ D w v)).card)
      exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  let Ω := Fin n → ZMod 2
  let unif : FinDist (ZMod 2) :=
    { p := fun _ => (1 / 2 : ℝ)
      nonneg := fun _ => by norm_num
      sum_one := by
        have h : (∑ _ : ZMod 2, (1 / 2 : ℝ)) = (Fintype.card (ZMod 2) : ℝ) * (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [h, ZMod.card 2]; norm_num }
  let P : FinDist Ω := FinDist.pi (fun _ : Fin n => unif)
  let X : V → Ω → ZMod 2 := fun v ω => match v with
    | Sum.inl p => ω p
    | Sum.inr _ => 0
  let U : Fin n → Ω → ZMod 2 := fun l ω =>
    ∑ p ∈ Finset.univ.filter (fun p : Fin n => B l p = true), ω p
  let Z : V → Ω → ZMod 2 := fun v ω => match v with
    | Sum.inl p => ω p + ∑ l ∈ Finset.univ.filter (fun l : Fin n => C p l = true), U l ω
    | Sum.inr _ => 0
  -- Key identity: `Z (Sum.inl p) ω = ∑ q : Fin n, ω q` for every `p : Fin n`!
  have hZ_sum : ∀ (p : Fin n) (ω : Ω), Z (Sum.inl p) ω = ∑ q : Fin n, ω q := by
    intro p ω
    have hdouble : (∑ l ∈ Finset.univ.filter (fun l : Fin n => C p l = true), U l ω) =
        ∑ q : Fin n,
          ((Finset.univ.filter (fun l : Fin n => C p l = true ∧ B l q = true)).card : ZMod 2) *
            ω q := by
      simp only [U]
      calc (∑ l ∈ Finset.univ.filter (fun l : Fin n => C p l = true),
              ∑ q ∈ Finset.univ.filter (fun q : Fin n => B l q = true), ω q)
          = ∑ l : Fin n, ∑ q : Fin n,
              if C p l = true ∧ B l q = true then ω q else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun l _ => ?_
            by_cases hC : C p l = true
            · simp only [hC, ↓reduceIte, true_and, Finset.sum_filter]
            · simp [hC]
        _ = ∑ q : Fin n, ∑ l : Fin n,
              if C p l = true ∧ B l q = true then ω q else 0 := Finset.sum_comm
        _ = ∑ q : Fin n,
              ((Finset.univ.filter (fun l : Fin n => C p l = true ∧ B l q = true)).card : ZMod 2) *
                ω q := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp only [Z, hdouble]
    have hcoeff : ∀ q : Fin n,
        ((Finset.univ.filter (fun l : Fin n => C p l = true ∧ B l q = true)).card : ZMod 2) * ω q =
        if q = p then 0 else ω q := by
      intro q
      rw [hCB p q]
      by_cases hqp : q = p
      · subst hqp; simp
      · have hpq : p ≠ q := Ne.symm hqp
        simp [hpq, hqp]
    simp_rw [hcoeff]
    have hsplit : (∑ q : Fin n, ω q) = ω p + ∑ q : Fin n, if q = p then 0 else ω q := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      congr 1
      rw [← Finset.sum_filter_ne_zero]
      have h1 : (∑ q : Fin n, if q = p then (0 : ZMod 2) else ω q) =
          ∑ q ∈ Finset.univ.erase p, ω q := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun q hq => by
          have hne : q ≠ p := (Finset.mem_erase.mp hq).1
          simp [hne]
      rw [h1, Finset.sum_filter_ne_zero]
    exact hsplit.symm
  -- 2-step causal locality:
  have hCausal : ∀ j : V, ∃ g : ({u : V // u = j ∨ ReachT D 2 u j} → ZMod 2) → ZMod 2,
      Z j = fun ω => g (fun u => X u.1 ω) := by
    intro j
    cases j with
    | inr l =>
      exact ⟨fun _ => 0, rfl⟩
    | inl p =>
      refine ⟨fun x =>
        x ⟨Sum.inl p, Or.inl rfl⟩ +
        ∑ l ∈ Finset.univ.filter (fun l : Fin n => C p l = true),
          ∑ q ∈ Finset.univ.filter (fun q : Fin n => B l q = true),
            if h : ReachT D 2 (Sum.inl q) (Sum.inl p) then x ⟨Sum.inl q, Or.inr h⟩ else 0, ?_⟩
      funext ω
      simp only [Z, U, X]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      have hC : C p l = true := (Finset.mem_filter.mp hl).2
      refine Finset.sum_congr rfl fun q hq => ?_
      have hB : B l q = true := (Finset.mem_filter.mp hq).2
      have hR2 : ReachT D 2 (Sum.inl q) (Sum.inl p) :=
        ⟨Sum.inr l, hB, ⟨Sum.inl p, hC, rfl⟩⟩
      simp [hR2]
  -- Exact uniform bit marginal for global parity `S(ω) = ∑ q, ω q`:
  let Sfn : Ω → ZMod 2 := fun ω => ∑ q : Fin n, ω q
  let p₀ : Fin n := ⟨0, hn⟩
  have hP_val : ∀ ω : Ω, P.p ω = (1 / 2 : ℝ) ^ n := by
    intro ω
    simp only [P, FinDist.pi, unif, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hS_prob : ∀ b : ZMod 2, P.prob Sfn b = (1 / 2 : ℝ) := by
    intro b
    let flip (ω : Ω) : Ω := Function.update ω p₀ (ω p₀ + 1)
    have hflip_inv : Function.Involutive flip := by
      intro ω; funext q
      by_cases hq : q = p₀
      · subst hq
        have h2 : (1 : ZMod 2) + 1 = 0 := by decide
        simp [flip, add_assoc, h2]
      · simp [flip, hq]
    have hflip_sum : ∀ ω : Ω, Sfn (flip ω) = Sfn ω + 1 := by
      intro ω
      simp only [Sfn]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
      have hrest : ∑ q ∈ Finset.univ.erase p₀, flip ω q = ∑ q ∈ Finset.univ.erase p₀, ω q :=
        Finset.sum_congr rfl fun q hq => by
          simp [flip, (Finset.mem_erase.mp hq).1]
      rw [hrest]; simp [flip]; ring
    have heq_prob : ∀ c : ZMod 2, P.prob Sfn c = P.prob Sfn (c + 1) := fun c => by
      simp only [FinDist.prob, FinDist.map]
      refine Fintype.sum_equiv (Equiv.ofBijective flip hflip_inv.bijective) _ _ fun ω => ?_
      change (if Sfn ω = c then P.p ω else 0) = if Sfn (flip ω) = c + 1 then P.p (flip ω) else 0
      rw [hP_val ω, hP_val (flip ω), hflip_sum ω]
      have hiff : Sfn ω = c ↔ Sfn ω + 1 = c + 1 := ⟨fun h => by rw [h], fun h => add_right_cancel h⟩
      by_cases hs : Sfn ω = c
      · simp only [hs, ↓reduceIte]
      · have hs' : ¬ Sfn ω + 1 = c + 1 := fun h => hs (hiff.mpr h)
        simp only [hs, hs', ↓reduceIte]
    have htot : P.prob Sfn 0 + P.prob Sfn 1 = 1 := by
      have hsum := (P.map Sfn).sum_one
      have hfin2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [hfin2, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at hsum
      exact hsum
    have h01 : P.prob Sfn 0 = P.prob Sfn 1 := by simpa using heq_prob 0
    have hb_cases : b = 0 ∨ b = 1 := by
      fin_cases b
      · left; rfl
      · right; rfl
    rcases hb_cases with rfl | rfl <;> linarith
  have hH_S : P.H Sfn = Real.log 2 := by
    simp only [FinDist.H, FinDist.ent]
    have hfin2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [hfin2, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    have h0 : (P.map Sfn).p 0 = (1 / 2 : ℝ) := hS_prob 0
    have h1 : (P.map Sfn).p 1 = (1 / 2 : ℝ) := hS_prob 1
    rw [h0, h1, Real.negMulLog]
    have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    rw [hlog]; ring
  -- `H(Z) = H(Sfn) = log 2 > 0` because `Z` is an injective deterministic function of `Sfn`!
  have hH_Z : P.H (fun ω v => Z v ω) = Real.log 2 := by
    let emb : ZMod 2 → (V → ZMod 2) := fun b v => match v with
      | Sum.inl _ => b
      | Sum.inr _ => 0
    have hemb : Function.Injective emb := by
      intro b₁ b₂ h
      exact congrFun h (Sum.inl p₀)
    have hZ_eq : (fun ω v => Z v ω) = emb ∘ Sfn := by
      funext ω v
      cases v with
      | inl p => exact hZ_sum p ω
      | inr l => rfl
    rw [hZ_eq, P.H_comp_injective Sfn emb hemb, hH_S]
  -- For every `p : Fin n`, `H(Z (inl p) | X_{-inl p}) = H(ω p | ω_{-p}) = H(ω p) = log 2`!
  have hH_cond_inl : ∀ p : Fin n,
      P.H_cond (Z (Sum.inl p)) (fun ω (u : {u : V // u ≠ Sum.inl p}) => X u.1 ω) = Real.log 2 := by
    intro p
    let Xmp (ω : Ω) : ∀ u : {u : V // u ≠ Sum.inl p}, ZMod 2 := fun u => X u.1 ω
    have hZ_p : Z (Sum.inl p) = Sfn := funext (hZ_sum p)
    rw [hZ_p]
    -- `(Sfn ω, Xmp ω)` is injective on `Ω`, and `Xmp` is in bijection with `{q : Fin n // q ≠ p} → ZMod 2`:
    have hinj_pair : Function.Injective (fun ω : Ω => (Sfn ω, Xmp ω)) := by
      intro ω₁ ω₂ h
      have hS := (Prod.mk.inj h).1
      have hX := (Prod.mk.inj h).2
      have hne_eq : ∀ q : Fin n, q ≠ p → ω₁ q = ω₂ q := fun q hq =>
        congrFun hX ⟨Sum.inl q, fun he => hq (Sum.inl.inj he)⟩
      funext q
      by_cases hqp : q = p
      · subst hqp
        have h1 : ω₁ q + ∑ r ∈ Finset.univ.erase q, ω₁ r = ω₂ q + ∑ r ∈ Finset.univ.erase q, ω₂ r := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ q),
              Finset.add_sum_erase _ _ (Finset.mem_univ q)]
          exact hS
        have hrest : ∑ r ∈ Finset.univ.erase q, ω₁ r = ∑ r ∈ Finset.univ.erase q, ω₂ r :=
          Finset.sum_congr rfl fun r hr => hne_eq r (Finset.mem_erase.mp hr).1
        rw [hrest] at h1
        exact add_right_cancel h1
      · exact hne_eq q hqp
    have hH_pair : P.H (fun ω => (Sfn ω, Xmp ω)) = P.H (id : Ω → Ω) := by
      have := P.H_comp_injective (id : Ω → Ω) (fun ω => (Sfn ω, Xmp ω)) hinj_pair
      simpa using this
    have hH_id : P.H (id : Ω → Ω) = (n : ℝ) * Real.log 2 := by
      simp only [FinDist.H, FinDist.ent]
      have hprob_id : ∀ ω : Ω, (P.map (id : Ω → Ω)).p ω = (1 / 2 : ℝ) ^ n := fun ω => by
        simp [FinDist.map, hP_val]
      simp_rw [hprob_id]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, ZMod.card 2, nsmul_eq_mul, Real.negMulLog,
          Real.log_pow, one_div, Real.log_inv]
      have hmul : ((2 ^ n : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ n = 1 := by
        push_cast; rw [← mul_pow]; norm_num
      calc ((2 ^ n : ℕ) : ℝ) * (-(2⁻¹ : ℝ) ^ n * ((n : ℝ) * -Real.log 2))
          = (((2 ^ n : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ n) * ((n : ℝ) * Real.log 2) := by ring
        _ = (n : ℝ) * Real.log 2 := by rw [hmul, one_mul]
    -- Compute `P.H Xmp = (n - 1) * Real.log 2` via bijection `Xmp` with `rest : Ω → ({q : Fin n // q ≠ p} → ZMod 2)`:
    let rest (ω : Ω) : ∀ q : {q : Fin n // q ≠ p}, ZMod 2 := fun q => ω q.1
    let liftX : (∀ q : {q : Fin n // q ≠ p}, ZMod 2) → (∀ u : {u : V // u ≠ Sum.inl p}, ZMod 2) :=
      fun f u => match u with
        | ⟨Sum.inl q, hq⟩ => f ⟨q, fun h => hq (congrArg Sum.inl h)⟩
        | ⟨Sum.inr _, _⟩ => 0
    have hlift_inj : Function.Injective liftX := by
      intro f₁ f₂ h
      funext ⟨q, hq⟩
      have := congrFun h ⟨Sum.inl q, fun he => hq (Sum.inl.inj he)⟩
      simpa [liftX] using this
    have hXmp_eq : Xmp = liftX ∘ rest := by
      funext ω ⟨u, hu⟩
      cases u <;> rfl
    have hH_Xmp : P.H Xmp = P.H rest := by
      rw [hXmp_eq, P.H_comp_injective rest liftX hlift_inj]
    have hprob_rest : ∀ f : (∀ q : {q : Fin n // q ≠ p}, ZMod 2),
        (P.map rest).p f = (1 / 2 : ℝ) ^ (n - 1) := by
      intro f
      let extF (b : ZMod 2) : Ω := fun q => if hq : q = p then b else f ⟨q, hq⟩
      have hcard_fib : (Finset.univ.filter (fun ω : Ω => rest ω = f)).card = 2 := by
        have heq : Finset.univ.filter (fun ω : Ω => rest ω = f) = {extF 0, extF 1} := by
          ext ω
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hr
            have h01 : ω p = 0 ∨ ω p = 1 := by
              generalize ω p = b
              fin_cases b
              · left; rfl
              · right; rfl
            rcases h01 with h0 | h1
            · left; funext q; by_cases hq : q = p
              · subst hq; simp [extF, h0]
              · simp [extF, hq]; exact congrFun hr ⟨q, hq⟩
            · right; funext q; by_cases hq : q = p
              · subst hq; simp [extF, h1]
              · simp [extF, hq]; exact congrFun hr ⟨q, hq⟩
          · rintro (rfl | rfl) <;> (funext ⟨q, hq⟩; simp [rest, extF, hq])
        rw [heq, Finset.card_pair]
        intro h
        have h01 : (0 : ZMod 2) = 1 := by
          have := congrFun h p; simp [extF] at this
        exact absurd h01 (by decide)
      simp only [FinDist.map]
      rw [← Finset.sum_filter]
      calc (∑ ω ∈ Finset.univ.filter (fun ω : Ω => rest ω = f), P.p ω)
          = ∑ _ω ∈ Finset.univ.filter (fun ω : Ω => rest ω = f), (1 / 2 : ℝ) ^ n :=
            Finset.sum_congr rfl fun ω _ => hP_val ω
        _ = (2 : ℝ) * (1 / 2 : ℝ) ^ n := by
            rw [Finset.sum_const, hcard_fib]; norm_num
        _ = (1 / 2 : ℝ) ^ (n - 1) := by
            have hn' : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
            conv_lhs => rw [hn', pow_succ]
            ring
    have hH_rest : P.H rest = ((n - 1 : ℕ) : ℝ) * Real.log 2 := by
      simp only [FinDist.H, FinDist.ent]
      simp_rw [hprob_rest]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          Finset.card_univ, ZMod.card 2, nsmul_eq_mul, Real.negMulLog]
      have hcard_sub : Fintype.card {q : Fin n // q ≠ p} = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [hcard_sub, Real.log_pow, one_div, Real.log_inv]
      have hmul : ((2 ^ (n - 1) : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ (n - 1) = 1 := by
        push_cast; rw [← mul_pow]; norm_num
      calc ((2 ^ (n - 1) : ℕ) : ℝ) * (-(2⁻¹ : ℝ) ^ (n - 1) * (((n - 1 : ℕ) : ℝ) * -Real.log 2))
          = (((2 ^ (n - 1) : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ (n - 1)) *
              (((n - 1 : ℕ) : ℝ) * Real.log 2) := by ring
        _ = ((n - 1 : ℕ) : ℝ) * Real.log 2 := by rw [hmul, one_mul]
    simp only [FinDist.H_cond]
    rw [hH_pair, hH_id, hH_Xmp, hH_rest]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hcast]; ring
  -- For every `l : Fin n`, `Z (inr l) = 0`, so `H(Z (inr l) | X_{-inr l}) = 0`!
  have hH_cond_inr : ∀ l : Fin n,
      P.H_cond (Z (Sum.inr l)) (fun ω (u : {u : V // u ≠ Sum.inr l}) => X u.1 ω) = 0 := by
    intro l
    have hle : P.H_cond (Z (Sum.inr l)) (fun ω (u : {u : V // u ≠ Sum.inr l}) => X u.1 ω) ≤
        P.H (Z (Sum.inr l)) := by
      have h := P.MI_nonneg (Z (Sum.inr l)) (fun ω (u : {u : V // u ≠ Sum.inr l}) => X u.1 ω)
      simp only [FinDist.MI, FinDist.H_cond] at h ⊢; linarith
    have h0 : P.H (Z (Sum.inr l)) = 0 := P.H_const (0 : ZMod 2)
    linarith [P.H_cond_nonneg (Z (Sum.inr l)) (fun ω (u : {u : V // u ≠ Sum.inr l}) => X u.1 ω)]
  refine ⟨V, inferInstance, inferInstance, D, inferInstance,
    by simp [V, two_mul], hNoRec, hOutDeg, hInDeg, hUniq2, Ω, inferInstance, P, X, Z, hCausal, ?_, ?_⟩
  · rw [hH_Z]; exact Real.log_pos (by norm_num)
  · rw [Fintype.sum_sum_type, hH_Z]
    have h1 : (∑ p : Fin n, P.H_cond (Z (Sum.inl p))
          (fun ω (u : {u : V // u ≠ Sum.inl p}) => X u.1 ω)) = (n : ℝ) * Real.log 2 := by
      simp_rw [hH_cond_inl]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : (∑ l : Fin n, P.H_cond (Z (Sum.inr l))
          (fun ω (u : {u : V // u ≠ Sum.inr l}) => X u.1 ω)) = 0 :=
      Finset.sum_eq_zero fun l _ => hH_cond_inr l
    rw [h1, h2, add_zero]

private lemma fin_card_filter_eq_countP {n : ℕ} (p : Fin n → Bool) :
    (Finset.univ.filter (fun x : Fin n => p x = true)).card = (List.finRange n).countP p := by
  rw [List.countP_eq_length_filter]
  have h1 : (Finset.univ : Finset (Fin n)) = (List.finRange n).toFinset := by
    ext x; simp
  rw [h1, ← List.toFinset_filter]
  exact List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)

private def B2_mat (l p : Fin 5) : Bool :=
  decide ((p.val + 5 - l.val) % 5 = 0 ∨ (p.val + 5 - l.val) % 5 = 1)

private def C2_mat (p l : Fin 5) : Bool :=
  decide ((l.val + 5 - p.val) % 5 = 1 ∨ (l.val + 5 - p.val) % 5 = 3)

private def B3_rows (l p : Fin 10) : Bool :=
  match l.val, p.val with
  | 0, 2 | 0, 3 | 0, 7
  | 1, 5 | 1, 8 | 1, 9
  | 2, 1 | 2, 4 | 2, 6
  | 3, 0 | 3, 1 | 3, 2
  | 4, 0 | 4, 5 | 4, 8
  | 5, 0 | 5, 2 | 5, 8
  | 6, 3 | 6, 4 | 6, 7
  | 7, 3 | 7, 4 | 7, 6
  | 8, 5 | 8, 7 | 8, 9
  | 9, 1 | 9, 6 | 9, 9 => true
  | _, _ => false

private def C3_rows (p l : Fin 10) : Bool :=
  match p.val, l.val with
  | 0, 0 | 0, 1 | 0, 2
  | 1, 5 | 1, 7 | 1, 8
  | 2, 4 | 2, 6 | 2, 9
  | 3, 2 | 3, 5 | 3, 8
  | 4, 0 | 4, 4 | 4, 9
  | 5, 5 | 5, 6 | 5, 9
  | 6, 1 | 6, 3 | 6, 6
  | 7, 1 | 7, 3 | 7, 7
  | 8, 3 | 8, 7 | 8, 8
  | 9, 0 | 9, 2 | 9, 4 => true
  | _, _ => false

private lemma B2_col : ∀ p : Fin 5, (Finset.univ.filter (fun l : Fin 5 => B2_mat l p = true)).card = 2 := by
  intro p; rw [fin_card_filter_eq_countP]; revert p; decide

private lemma C2_col : ∀ l : Fin 5, (Finset.univ.filter (fun p : Fin 5 => C2_mat p l = true)).card = 2 := by
  intro l; rw [fin_card_filter_eq_countP]; revert l; decide

private lemma CB2_eq : ∀ i j : Fin 5,
    (Finset.univ.filter (fun l : Fin 5 => C2_mat i l = true ∧ B2_mat l j = true)).card =
      if i = j then 0 else 1 := by
  intro i j
  have h : (Finset.univ.filter (fun l : Fin 5 => C2_mat i l = true ∧ B2_mat l j = true)) =
      Finset.univ.filter (fun l : Fin 5 => (C2_mat i l && B2_mat l j) = true) := by
    ext l; simp [Bool.and_eq_true]
  rw [h, fin_card_filter_eq_countP]; revert i j; decide

private lemma B2_row : ∀ l : Fin 5, (Finset.univ.filter (fun p : Fin 5 => B2_mat l p = true)).card = 2 := by
  intro l; rw [fin_card_filter_eq_countP]; revert l; decide

private lemma C2_row : ∀ p : Fin 5, (Finset.univ.filter (fun l : Fin 5 => C2_mat p l = true)).card = 2 := by
  intro p; rw [fin_card_filter_eq_countP]; revert p; decide

private lemma BC2_eq : ∀ i j : Fin 5,
    (Finset.univ.filter (fun p : Fin 5 => B2_mat i p = true ∧ C2_mat p j = true)).card =
      if i = j then 0 else 1 := by
  intro i j
  have h : (Finset.univ.filter (fun p : Fin 5 => B2_mat i p = true ∧ C2_mat p j = true)) =
      Finset.univ.filter (fun p : Fin 5 => (B2_mat i p && C2_mat p j) = true) := by
    ext p; simp [Bool.and_eq_true]
  rw [h, fin_card_filter_eq_countP]; revert i j; decide

private lemma noRecip2 : ∀ p l : Fin 5, ¬ (B2_mat l p = true ∧ C2_mat p l = true) := by
  decide

private lemma B3_col : ∀ p : Fin 10, (Finset.univ.filter (fun l : Fin 10 => B3_rows l p = true)).card = 3 := by
  intro p; rw [fin_card_filter_eq_countP]; revert p; decide

private lemma C3_col : ∀ l : Fin 10, (Finset.univ.filter (fun p : Fin 10 => C3_rows p l = true)).card = 3 := by
  intro l; rw [fin_card_filter_eq_countP]; revert l; decide

private lemma B3_row : ∀ l : Fin 10, (Finset.univ.filter (fun p : Fin 10 => B3_rows l p = true)).card = 3 := by
  intro l; rw [fin_card_filter_eq_countP]; revert l; decide

private lemma C3_row : ∀ p : Fin 10, (Finset.univ.filter (fun l : Fin 10 => C3_rows p l = true)).card = 3 := by
  intro p; rw [fin_card_filter_eq_countP]; revert p; decide

private lemma CB3_eq : ∀ i j : Fin 10,
    (Finset.univ.filter (fun l : Fin 10 => C3_rows i l = true ∧ B3_rows l j = true)).card =
      if i = j then 0 else 1 := by
  intro i j
  have h : (Finset.univ.filter (fun l : Fin 10 => C3_rows i l = true ∧ B3_rows l j = true)) =
      Finset.univ.filter (fun l : Fin 10 => (C3_rows i l && B3_rows l j) = true) := by
    ext l; simp [Bool.and_eq_true]
  rw [h, fin_card_filter_eq_countP]; revert i j; decide

private lemma BC3_eq : ∀ i j : Fin 10,
    (Finset.univ.filter (fun p : Fin 10 => B3_rows i p = true ∧ C3_rows p j = true)).card =
      if i = j then 0 else 1 := by
  intro i j
  have h : (Finset.univ.filter (fun p : Fin 10 => B3_rows i p = true ∧ C3_rows p j = true)) =
      Finset.univ.filter (fun p : Fin 10 => (B3_rows i p && C3_rows p j) = true) := by
    ext p; simp [Bool.and_eq_true]
  rw [h, fin_card_filter_eq_countP]; revert i j; decide

private lemma noRecip3 : ∀ p l : Fin 10, ¬ (B3_rows l p = true ∧ C3_rows p l = true) := by
  decide

/-- **Theorem 6.3 (Reciprocity Separation at `k = 2` and `k = 3`).**
Dropping edge reciprocity (`G.symm`) strictly breaks the undirected projective-plane ceiling
`1 + k(k - 1)`, even when BOTH out-degree AND in-degree equal `k` at every vertex (no unbounded
fan-in or fan-out) and both `CB = J - I` and `BC = J - I` hold:
- At `k = 2`, there exists a zero-reciprocal `2`-in- and `2`-out-regular directed graph on `10`
  vertices with 2-step causal dynamics attaining `∑ H(Z_v | X_{-v}) = 5 * H(Z) > 3 * H(Z)` (`3 = 1 + 2·1`).
- At `k = 3`, there exists a zero-reciprocal `3`-in- and `3`-out-regular directed graph on `20`
  vertices with 2-step causal dynamics attaining `∑ H(Z_v | X_{-v}) = 10 * H(Z) > 7 * H(Z)`
  (strictly exceeding the undirected Fano projective-plane ceiling `7 = 1 + 3·2`, and saturating
  the directed 2-step upper bound `1 + 3^2 = 10`). -/
theorem directed_zero_return_k2_and_k3_beat_reciprocal :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
       (D : V → V → Prop) (_ : DecidableRel D),
       Fintype.card V = 10 ∧
       (∀ u v : V, ¬ (D u v ∧ D v u)) ∧
       (∀ u : V, (Finset.univ.filter (fun v : V => D u v)).card = 2) ∧
       (∀ u : V, (Finset.univ.filter (fun v : V => D v u)).card = 2) ∧
       ∃ (Ω : Type) (_ : Fintype Ω) (P : FinDist Ω) (X Z : V → Ω → ZMod 2),
         (∀ j : V, ∃ g : ({u : V // u = j ∨ ReachT D 2 u j} → ZMod 2) → ZMod 2,
           Z j = fun ω => g (fun u => X u.1 ω)) ∧
         0 < P.H (fun ω v => Z v ω) ∧
         ∑ v : V, P.H_cond (Z v) (fun ω (u : {u : V // u ≠ v}) => X u.1 ω) =
           (5 : ℝ) * P.H (fun ω v => Z v ω) ∧
         (1 + 2 * (2 - 1) : ℝ) * P.H (fun ω v => Z v ω) <
           ∑ v : V, P.H_cond (Z v) (fun ω (u : {u : V // u ≠ v}) => X u.1 ω)) ∧
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
       (D : V → V → Prop) (_ : DecidableRel D),
       Fintype.card V = 20 ∧
       (∀ u v : V, ¬ (D u v ∧ D v u)) ∧
       (∀ u : V, (Finset.univ.filter (fun v : V => D u v)).card = 3) ∧
       (∀ u : V, (Finset.univ.filter (fun v : V => D v u)).card = 3) ∧
       ∃ (Ω : Type) (_ : Fintype Ω) (P : FinDist Ω) (X Z : V → Ω → ZMod 2),
         (∀ j : V, ∃ g : ({u : V // u = j ∨ ReachT D 2 u j} → ZMod 2) → ZMod 2,
           Z j = fun ω => g (fun u => X u.1 ω)) ∧
         0 < P.H (fun ω v => Z v ω) ∧
         ∑ v : V, P.H_cond (Z v) (fun ω (u : {u : V // u ≠ v}) => X u.1 ω) =
           (10 : ℝ) * P.H (fun ω v => Z v ω) ∧
         (1 + 3 * (3 - 1) : ℝ) * P.H (fun ω v => Z v ω) <
           ∑ v : V, P.H_cond (Z v) (fun ω (u : {u : V // u ≠ v}) => X u.1 ω)) := by
  constructor
  · obtain ⟨V, hfinV, hdecV, D, instD, hcardV, hNoRec, hOut, hIn, _, Ω, hfin, P, X, Z, hCaus, hPos, hEq⟩ :=
      bipartite_digraph_xor_echo (by omega : 1 ≤ 5) B2_mat C2_mat B2_col C2_col B2_row C2_row CB2_eq BC2_eq noRecip2
    have hEq' : ∑ v : V, P.H_cond (Z v) (fun ω (u : {u : V // u ≠ v}) => X u.1 ω) =
        (5 : ℝ) * P.H (fun ω v => Z v ω) := by
      simpa only [Nat.cast_ofNat] using hEq
    refine ⟨V, hfinV, hdecV, D, instD, hcardV, hNoRec, hOut, hIn, Ω, hfin, P, X, Z, hCaus, hPos, hEq', ?_⟩
    rw [hEq']; linarith
  · obtain ⟨V, hfinV, hdecV, D, instD, hcardV, hNoRec, hOut, hIn, _, Ω, hfin, P, X, Z, hCaus, hPos, hEq⟩ :=
      bipartite_digraph_xor_echo (by omega : 1 ≤ 10) B3_rows C3_rows B3_col C3_col B3_row C3_row CB3_eq BC3_eq noRecip3
    have hEq' : ∑ v : V, P.H_cond (Z v) (fun ω (u : {u : V // u ≠ v}) => X u.1 ω) =
        (10 : ℝ) * P.H (fun ω v => Z v ω) := by
      simpa only [Nat.cast_ofNat] using hEq
    refine ⟨V, hfinV, hdecV, D, instD, hcardV, hNoRec, hOut, hIn, Ω, hfin, P, X, Z, hCaus, hPos, hEq', ?_⟩
    rw [hEq']; linarith

end DirectedReciprocity

end MathDiscovery.InformationGeometryCore
