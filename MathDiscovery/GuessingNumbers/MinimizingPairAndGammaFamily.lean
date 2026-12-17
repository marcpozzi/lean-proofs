import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import MathDiscovery.StorageCodeRigidity
import MathDiscovery.BreakthroughPaths.SRGAndQuantumStorage

/-!
# Minimizing-Pair Entropy Bound, Infinite Generalized-Clebsch Family `Γ_m`, and Higman–Sims `60`

This module formalizes three major additions and formal-gap closures for the graph guessing paper
(`papers/guessing-numbers/`), using pure standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`, zero `native_decide`, and zero modifications to frozen files:

1. **Theorem 2.1 (`minimizing_pair_storage_code_bound`) & Corollary 2.2 (`srg_triangle_free_storage_code_bound`):**
   The 10-line, automorphism-free, LP-free minimizing-pair entropy bound proving `|C| ≤ |S|^{|V| - δ - 1}`
   for every finite simple triangle-free graph `G` with a nonedge, minimum degree `δ`, and
   `max(|N(u) \ N(v)|, |N(v) \ N(u)|) ≥ 2` on every nonedge.
2. **Infinite Generalized-Clebsch Family `Γ_m` (`gammaM m`, `4m` vertices, `(m+1)`-regular, triangle-free):**
   Contains the Clebsch graph as `Γ_4` (`gammaM4_iso_clebsch`), satisfies `|C| ≤ |S|^{3m - 2}` for all
   `m ≥ 3` by Theorem 2.1 (`gammaM_upper_bound`), and admits the neighbor-sum abelian group code
   `C_G(Γ_m)` of exact size `|G[m - 4]| · |G|^{3m - 3}` (`gammaMGroupCode_card_exact`).
   Consequently `M_q(Γ_m) = q^{3m - 2}` for `m = 4` (every `q`) and for every `m ≥ 5` whenever every
   prime divisor of `q` divides `m - 4` (`gammaM_exact_attainment`), settling `gn(Γ_m) = 3m - 2`
   for `m = 4` and every `m ≥ 6`.
3. **Upgraded Higman–Sims Lower Bounds (`58 → 60` for ALL alphabets & `[[100, 20]]` CSS):**
   Using an explicit packing of 5 vertex-disjoint induced Clebsch subgraphs and 10 matching edges
   in `hsGraph`, proves `M_q(HS) ≥ q^{60}` for EVERY finite alphabet `α` (`hs_all_alphabet_code_ge_60`)
   and certifies a single-copy `[[100, 20]]` self-orthogonal binary CSS quantum storage code
   (`hs_css_single_copy_k_20`).
-/

namespace GuessingNumbers

open MathDiscovery.CausalPolymatroidZigZag MathDiscovery.StorageCodeRigidity
open MathDiscovery.BreakthroughPaths.SRGAndQuantumStorage

/-! ## Section 1: Automorphism-Free Minimizing-Pair Entropy Bound (Theorem 2.1 & Corollary 2.2) -/

/-- Recoverability of a finite code `C ⊆ (V → S)` on a simple graph `G`. -/
def IsRecoverableCode {V S : Type*} (G : SimpleGraph V) (C : Finset (V → S)) : Prop :=
  ∀ v : V, ∀ c₁ ∈ C, ∀ c₂ ∈ C, (∀ u : V, G.Adj u v → c₁ u = c₂ u) → c₁ v = c₂ v

/-- Adjoining an independent set `I` with no edge to `S` increases a polymatroid `F` with exact
non-neighbor marginal `c` by exactly `I.card * c`. -/
lemma polymatroid_union_indep_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (F : Finset V → ℝ) (c : ℝ)
    (hgain : ∀ (v : V) (A : Finset V), v ∉ A → (∀ u ∈ A, ¬ G.Adj u v) → F (insert v A) - F A = c)
    (S I : Finset V) (hdisj : Disjoint S I)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hcross : ∀ x ∈ I, ∀ u ∈ S, ¬ G.Adj u x) :
    F (S ∪ I) = F S + (I.card : ℝ) * c := by
  induction I using Finset.induction with
  | empty => simp
  | @insert a I' ha ih =>
    have hdisj' : Disjoint S I' := Disjoint.mono_right (Finset.subset_insert a I') hdisj
    have hind' : ∀ x ∈ I', ∀ y ∈ I', ¬ G.Adj x y := fun x hx y hy =>
      hind x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    have hcross' : ∀ x ∈ I', ∀ u ∈ S, ¬ G.Adj u x := fun x hx u hu =>
      hcross x (Finset.mem_insert_of_mem hx) u hu
    have haS : a ∉ S := fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self a I')
    have haU : a ∉ S ∪ I' := by simp [haS, ha]
    have hno : ∀ u ∈ S ∪ I', ¬ G.Adj u a := by
      intro u hu
      rcases Finset.mem_union.mp hu with huS | huI
      · exact hcross a (Finset.mem_insert_self a I') u huS
      · exact hind u (Finset.mem_insert_of_mem huI) a (Finset.mem_insert_self a I')
    have hunion : S ∪ insert a I' = insert a (S ∪ I') := by ext x; simp
    rw [hunion, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have hstep := hgain a (S ∪ I') haU hno
    have hih := ih hdisj' hind' hcross'
    linarith

/-- **Polymatroid Form of Theorem 2.1 (Automorphism-Free Minimizing-Pair Bound):**
If `G` is finite, simple, triangle-free, has a nonedge, has minimum degree `≥ δ`, and satisfies
`max(|N(u) \ N(v)|, |N(v) \ N(u)|) ≥ 2` on every nonedge `{u, v}`, then any polymatroid `F` with
exact non-neighbor gain `c ≥ 0` satisfies `(δ + 1 : ℝ) * c ≤ F Finset.univ`. -/
theorem minimizing_pair_polymatroid_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hne : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v)
    (δ : ℕ) (hdeg : ∀ v : V, δ ≤ (G.neighborFinset v).card)
    (hpriv : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      2 ≤ (G.neighborFinset u \ G.neighborFinset v).card ∨
      2 ≤ (G.neighborFinset v \ G.neighborFinset u).card)
    (F : Finset V → ℝ) (c : ℝ)
    (hpoly : IsPolymatroid F)
    (hgain : ∀ (v : V) (A : Finset V), v ∉ A → (∀ u ∈ A, ¬ G.Adj u v) → F (insert v A) - F A = c) :
    ((δ + 1 : ℕ) : ℝ) * c ≤ F Finset.univ := by
  -- Collect all ordered nonedges `p = (u, v)` with `u ≠ v ∧ ¬ G.Adj u v`.
  let nonedges : Finset (V × V) := Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)
  have hne_nonempty : nonedges.Nonempty := by
    rcases hne with ⟨u, v, huv, hadj⟩
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hadj⟩⟩
  -- Pick a nonedge `(u₀, v₀)` minimizing `F (N(u) ∪ N(v))`.
  obtain ⟨⟨u₀, v₀⟩, hp₀_mem, hp₀_min⟩ :=
    nonedges.exists_min_image (fun p => F (G.neighborFinset p.1 ∪ G.neighborFinset p.2)) hne_nonempty
  have hp₀ : u₀ ≠ v₀ ∧ ¬ G.Adj u₀ v₀ := (Finset.mem_filter.mp hp₀_mem).2
  -- Orient the minimizing pair as `(u, v)` so that `2 ≤ (N(u) \ N(v)).card`.
  have hmin_orient : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
      2 ≤ (G.neighborFinset u \ G.neighborFinset v).card ∧
      ∀ p ∈ nonedges, F (G.neighborFinset u ∪ G.neighborFinset v) ≤
        F (G.neighborFinset p.1 ∪ G.neighborFinset p.2) := by
    rcases hpriv u₀ v₀ hp₀.1 hp₀.2 with hL | hR
    · exact ⟨u₀, v₀, hp₀.1, hp₀.2, hL, fun p hp => hp₀_min p hp⟩
    · refine ⟨v₀, u₀, hp₀.1.symm, fun h => hp₀.2 (G.symm.symm _ _ h), hR, fun p hp => ?_⟩
      rw [Finset.union_comm]
      exact hp₀_min p hp
  obtain ⟨u, v, huv, hnuv, hD2, hmin⟩ := hmin_orient
  let Nu := G.neighborFinset u
  let Nv := G.neighborFinset v
  let T := Nu ∩ Nv
  let D := Nu \ Nv
  let A := (Nu ∪ Nv) \ T
  let B := Finset.univ \ insert v Nv
  -- Pick two distinct vertices `y, z ∈ D`.
  have hD_lt : 1 < D.card := Nat.lt_of_lt_of_le (by decide) hD2
  obtain ⟨y, hyD, z, hzD, hyz⟩ := Finset.one_lt_card.mp hD_lt
  have hyNu : y ∈ Nu := (Finset.mem_sdiff.mp hyD).1
  have hzNu : z ∈ Nu := (Finset.mem_sdiff.mp hzD).1
  have hyNv : y ∉ Nv := (Finset.mem_sdiff.mp hyD).2
  have hzNv : z ∉ Nv := (Finset.mem_sdiff.mp hzD).2
  have hmemN : ∀ {a b : V}, b ∈ G.neighborFinset a ↔ G.Adj a b :=
    fun {a b} => G.mem_neighborFinset a b
  have hyz_nadj : ¬ G.Adj y z := fun hadj =>
    htf y u z (G.symm.symm _ _ (hmemN.mp hyNu)) (hmemN.mp hzNu) hadj
  have hyz_mem : (y, z) ∈ nonedges :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz, hyz_nadj⟩
  -- Key set identities: `A ∩ B = D`, `A ∪ B = univ \ insert v T`, and `N(y) ∪ N(z) ⊆ A ∪ B`.
  have hv_not_Nu : v ∉ Nu := fun h => hnuv (hmemN.mp h)
  have hv_not_Nv : v ∉ Nv := fun h => G.loopless.irrefl v (hmemN.mp h)
  have hAB_inter : A ∩ B = D := by
    ext x
    simp only [A, B, T, D, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_insert, Finset.mem_univ, true_and, not_or]
    constructor
    · rintro ⟨⟨hxU, _⟩, _, hxNv⟩
      exact ⟨hxU.resolve_right hxNv, hxNv⟩
    · rintro ⟨hxNu, hxNv⟩
      refine ⟨⟨Or.inl hxNu, fun h => hxNv h.2⟩, ?_, hxNv⟩
      rintro rfl; exact hv_not_Nu hxNu
  have hAB_union : A ∪ B = Finset.univ \ insert v T := by
    ext x
    simp only [A, B, T, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
      Finset.mem_insert, Finset.mem_univ, true_and, not_or]
    constructor
    · rintro (⟨hxU, hxT⟩ | ⟨hxv, hxNv⟩)
      · refine ⟨?_, hxT⟩
        rintro rfl; exact hxU.elim hv_not_Nu hv_not_Nv
      · exact ⟨hxv, fun h => hxNv h.2⟩
    · rintro ⟨hxv, hxT⟩
      by_cases hxNv : x ∈ Nv
      · exact Or.inl ⟨Or.inr hxNv, hxT⟩
      · exact Or.inr ⟨hxv, hxNv⟩
  have hNyz_sub : G.neighborFinset y ∪ G.neighborFinset z ⊆ A ∪ B := by
    rw [hAB_union]
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
    rcases Finset.mem_union.mp hx with hxy | hxz
    · have h1 : G.Adj y x := hmemN.mp hxy
      refine ⟨?_, ?_⟩
      · rintro rfl; exact hyNv (hmemN.mpr (G.symm.symm _ _ h1))
      · intro hxT
        have hxu : G.Adj u x := hmemN.mp (Finset.mem_inter.mp hxT).1
        exact htf y u x (G.symm.symm _ _ (hmemN.mp hyNu)) hxu h1
    · have h1 : G.Adj z x := hmemN.mp hxz
      refine ⟨?_, ?_⟩
      · rintro rfl; exact hzNv (hmemN.mpr (G.symm.symm _ _ h1))
      · intro hxT
        have hxu : G.Adj u x := hmemN.mp (Finset.mem_inter.mp hxT).1
        exact htf z u x (G.symm.symm _ _ (hmemN.mp hzNu)) hxu h1
  -- `F (Nu ∪ Nv) = F A + |T| * c` because `T ⊆ Nu ∩ Nv` has no edges inside `Nu ∪ Nv`.
  have hAT_union : A ∪ T = Nu ∪ Nv := by
    ext x; simp only [A, T, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hF_AT : F (Nu ∪ Nv) = F A + (T.card : ℝ) * c := by
    rw [← hAT_union]
    refine polymatroid_union_indep_eq G F c hgain A T (Finset.sdiff_disjoint) ?_ ?_
    · intro x hx y hy hadj
      exact htf x u y (G.symm.symm _ _ (hmemN.mp (Finset.mem_inter.mp hx).1))
        (hmemN.mp (Finset.mem_inter.mp hy).1) hadj
    · intro x hx w hw hadj
      have hxNu : G.Adj u x := hmemN.mp (Finset.mem_inter.mp hx).1
      have hxNv : G.Adj v x := hmemN.mp (Finset.mem_inter.mp hx).2
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hw).1 with hwNu | hwNv
      · exact htf w u x (G.symm.symm _ _ (hmemN.mp hwNu)) hxNu hadj
      · exact htf w v x (G.symm.symm _ _ (hmemN.mp hwNv)) hxNv hadj
  -- `F D = |D| * c` because `D ⊆ Nu` is independent.
  have hF_D : F D = (D.card : ℝ) * c := by
    have h0 := polymatroid_union_indep_eq G F c hgain ∅ D (Finset.disjoint_empty_left D)
      (fun x hx y hy hadj =>
        htf x u y (G.symm.symm _ _ (hmemN.mp (Finset.mem_sdiff.mp hx).1))
          (hmemN.mp (Finset.mem_sdiff.mp hy).1) hadj)
      (fun _ _ _ h => absurd h (Finset.notMem_empty _))
    rw [Finset.empty_union, hpoly.empty_eq, zero_add] at h0
    exact h0
  -- Combine monotonicity, minimizer choice, and submodularity.
  have hmono1 : F (G.neighborFinset y ∪ G.neighborFinset z) ≤ F (A ∪ B) := hpoly.mono hNyz_sub
  have hmin1 : F (Nu ∪ Nv) ≤ F (G.neighborFinset y ∪ G.neighborFinset z) := hmin (y, z) hyz_mem
  have hsm : F (A ∪ B) + F (A ∩ B) ≤ F A + F B := hpoly.submod A B
  rw [hAB_inter, hF_D] at hsm
  have hDT_card : T.card + D.card = Nu.card := by
    have hdisj : Disjoint T D := Finset.disjoint_left.mpr fun x hxT hxD =>
      (Finset.mem_sdiff.mp hxD).2 (Finset.mem_inter.mp hxT).2
    have hun : T ∪ D = Nu := by
      ext x; simp only [T, D, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  have hFB : (Nu.card : ℝ) * c ≤ F B := by
    have hcast : ((T.card : ℝ) + (D.card : ℝ)) * c = (Nu.card : ℝ) * c := by
      exact_mod_cast congrArg (fun n : ℕ => (n : ℝ) * c) hDT_card
    linarith
  -- Adjoining `v` to `B` adds `c`.
  have hv_not_B : v ∉ B := by simp [B]
  have hv_nadj_B : ∀ w ∈ B, ¬ G.Adj w v := fun w hw hadj =>
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem (hmemN.mpr (G.symm.symm _ _ hadj)))
  have hstep_v : F (insert v B) - F B = c := hgain v B hv_not_B hv_nadj_B
  have hmono_univ : F (insert v B) ≤ F Finset.univ := hpoly.mono (Finset.subset_univ _)
  have hdeg_u : (δ : ℝ) ≤ (Nu.card : ℝ) := Nat.cast_le.mpr (hdeg u)
  have hc_nonneg : 0 ≤ c := by
    have h1 := hgain v ∅ (Finset.notMem_empty v) (fun _ h => absurd h (Finset.notMem_empty _))
    have h2 : F ∅ ≤ F (insert v ∅) := hpoly.mono (Finset.empty_subset _)
    linarith
  have hmul : (δ : ℝ) * c ≤ (Nu.card : ℝ) * c := mul_le_mul_of_nonneg_right hdeg_u hc_nonneg
  rw [Nat.cast_add, Nat.cast_one]
  linarith

/-- **Theorem 2.1 (`paper.tex`):** For any finite simple triangle-free graph `G` with a nonedge,
minimum degree `δ`, and `max(|N(u) \ N(v)|, |N(v) \ N(u)|) ≥ 2` on every nonedge, every
recoverable code `C ⊆ (V → S)` over ANY finite alphabet `S` satisfies
`|C| · |S|^{δ + 1} ≤ |S|^{|V|}` (equivalently `|C| ≤ |S|^{|V| - δ - 1}` whenever `δ + 1 ≤ |V|`). -/
theorem minimizing_pair_storage_code_bound {V S : Type*}
    [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hne : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v)
    (δ : ℕ) (hdeg : ∀ v : V, δ ≤ (G.neighborFinset v).card)
    (hpriv : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      2 ≤ (G.neighborFinset u \ G.neighborFinset v).card ∨
      2 ≤ (G.neighborFinset v \ G.neighborFinset u).card)
    (C : Finset (V → S)) (hrec : IsRecoverableCode G C) :
    C.card * (Fintype.card S) ^ (δ + 1) ≤ (Fintype.card S) ^ (Fintype.card V) := by
  by_cases hC0 : C.card = 0
  · rw [hC0, zero_mul]; exact Nat.zero_le _
  · have hC_pos : 0 < C.card := Nat.pos_of_ne_zero hC0
    have hC_ne : C.Nonempty := Finset.card_pos.mp hC_pos
    have : Nonempty {c // c ∈ C} := ⟨⟨hC_ne.choose, hC_ne.choose_spec⟩⟩
    have : Nonempty V := by rcases hne with ⟨u, _⟩; exact ⟨u⟩
    have : Nonempty S := ⟨hC_ne.choose (Classical.arbitrary V)⟩
    have hS_pos : 0 < Fintype.card S := Fintype.card_pos
    obtain ⟨hpoly, huniv, hgain⟩ :=
      dualCodePolymatroid_spec G.Adj (fun v => G.loopless.irrefl v) C hrec
    have hbound := minimizing_pair_polymatroid_bound G htf hne δ hdeg hpriv
      (dualCodePolymatroid C) (Real.log (Fintype.card S : ℝ)) hpoly hgain
    rw [huniv] at hbound
    -- `log |C| + (δ + 1) * log |S| ≤ |V| * log |S|` → `|C| * |S|^{δ+1} ≤ |S|^{|V|}`.
    have hlog_lhs : Real.log ((C.card * (Fintype.card S) ^ (δ + 1) : ℕ) : ℝ) =
        Real.log (C.card : ℝ) + ((δ + 1 : ℕ) : ℝ) * Real.log (Fintype.card S : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hlog_rhs : Real.log (((Fintype.card S) ^ (Fintype.card V) : ℕ) : ℝ) =
        (Fintype.card V : ℝ) * Real.log (Fintype.card S : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    have hlog_le : Real.log ((C.card * (Fintype.card S) ^ (δ + 1) : ℕ) : ℝ) ≤
        Real.log (((Fintype.card S) ^ (Fintype.card V) : ℕ) : ℝ) := by
      rw [hlog_lhs, hlog_rhs]; linarith
    have hreal : ((C.card * (Fintype.card S) ^ (δ + 1) : ℕ) : ℝ) ≤
        (((Fintype.card S) ^ (Fintype.card V) : ℕ) : ℝ) :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
    exact_mod_cast hreal

/-- **Corollary 2.2 (`paper.tex`):** For any noncomplete triangle-free strongly regular graph with
parameters `(n, k, 0, μ)` and `k - μ ≥ 2`, every recoverable code over any finite alphabet `S`
satisfies `|C| ≤ |S|^{n - k - 1}`. -/
theorem srg_triangle_free_storage_code_bound {V S : Type*}
    [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (k μ : ℕ) (hreg : ∀ v : V, (G.neighborFinset v).card = k)
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hmu : ∀ u v : V, u ≠ v → ¬ G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card = μ)
    (hne : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v)
    (hgap : μ + 2 ≤ k)
    (C : Finset (V → S)) (hrec : IsRecoverableCode G C) :
    C.card ≤ (Fintype.card S) ^ (Fintype.card V - k - 1) := by
  have hpriv : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      2 ≤ (G.neighborFinset u \ G.neighborFinset v).card ∨
      2 ≤ (G.neighborFinset v \ G.neighborFinset u).card := by
    intro u v huv hn
    left
    have hsd := Finset.card_sdiff_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
    rw [hreg u, hmu u v huv hn] at hsd
    omega
  have hmul := minimizing_pair_storage_code_bound G htf hne k (fun v => (hreg v).ge) hpriv C hrec
  by_cases hS0 : Fintype.card S = 0
  · by_cases hC0 : C.card = 0
    · omega
    · exfalso; obtain ⟨c, _⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hC0)
      rcases hne with ⟨u, _⟩
      exact absurd (Fintype.card_pos_iff.mpr ⟨c u⟩) (by omega)
  · have hS_pos : 0 < Fintype.card S := Nat.pos_of_ne_zero hS0
    -- `k + 1 ≤ |V|` because a vertex `u` and its `k` neighbors are `k + 1` distinct vertices.
    have hk1 : k + 1 ≤ Fintype.card V := by
      rcases hne with ⟨u, _⟩
      have hsub : insert u (G.neighborFinset u) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp), hreg u, Finset.card_univ] at hle
      exact hle
    have hpow : (Fintype.card S) ^ (Fintype.card V) =
        (Fintype.card S) ^ (Fintype.card V - k - 1) * (Fintype.card S) ^ (k + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow] at hmul
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hS_pos)

/-! ## Section 2: Infinite Generalized-Clebsch Family `Γ_m` -/

/-- The adjacency relation of the generalized-Clebsch graph `Γ_m` on `Fin 4 × Fin m`:
blocks `0, 1, 2, 3` (`A, B, C, D`) with a 4-cycle `A_i - B_i - C_i - D_i - A_i` in each slice `i`,
and cross crown edges `A_i - C_j`, `B_i - D_j` for all `i ≠ j`.
Equivalently `Cay(ℤ/4ℤ × ℤ/mℤ, {(±1, 0)} ∪ ({2} × (ℤ/mℤ \ {0})))`. -/
def gammaMAdj (m : ℕ) (x y : Fin 4 × Fin m) : Prop :=
  (x.2 = y.2 ∧ (y.1 = x.1 + 1 ∨ x.1 = y.1 + 1)) ∨
  (x.2 ≠ y.2 ∧ y.1 = x.1 + 2)

instance decidableGammaMAdj (m : ℕ) : DecidableRel (gammaMAdj m) := by
  intro x y; unfold gammaMAdj; infer_instance

/-- The generalized-Clebsch graph `Γ_m` as a `SimpleGraph (Fin 4 × Fin m)`. -/
def gammaM (m : ℕ) : SimpleGraph (Fin 4 × Fin m) where
  Adj := gammaMAdj m
  symm := ⟨by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩ h
    rcases h with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩
    · exact Or.inl ⟨h2.symm, Or.inr h1⟩
    · exact Or.inl ⟨h2.symm, Or.inl h1⟩
    · refine Or.inr ⟨h2.symm, ?_⟩
      dsimp only at h1 ⊢
      subst h1; fin_cases x1 <;> decide⟩
  loopless := ⟨by
    rintro ⟨x1, x2⟩ h
    rcases h with ⟨_, h1 | h1⟩ | ⟨h2, _⟩
    · dsimp only at h1; fin_cases x1 <;> simp at h1
    · dsimp only at h1; fin_cases x1 <;> simp at h1
    · exact h2 rfl⟩

instance decidableGammaM (m : ℕ) : DecidableRel (gammaM m).Adj :=
  decidableGammaMAdj m

/-- `Γ_m` is triangle-free for EVERY `m : ℕ`. -/
theorem gammaM_triangle_free (m : ℕ) :
    ∀ a b c : Fin 4 × Fin m, (gammaM m).Adj a b → (gammaM m).Adj b c → ¬ (gammaM m).Adj a c := by
  intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ hab hbc hac
  rcases hab with ⟨hab2, hab1⟩ | ⟨hab2, hab1⟩ <;>
  rcases hbc with ⟨hbc2, hbc1⟩ | ⟨hbc2, hbc1⟩ <;>
  rcases hac with ⟨hac2, hac1⟩ | ⟨hac2, hac1⟩
  · fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;> simp_all
  · exact hac2 (hab2.trans hbc2)
  · exact hbc2 (hab2.symm.trans hac2)
  · fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;> simp_all
  · exact hab2 (hac2.trans hbc2.symm)
  · fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;> simp_all
  · fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;> simp_all
  · fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;> simp_all

/-- Explicit description of the neighborhood finset of `(b, i)` in `Γ_m`:
`{(b + 1, i), (b + 3, i)} ∪ {(b + 2, j) | j ≠ i}`. -/
lemma gammaM_neighborFinset (m : ℕ) (x : Fin 4 × Fin m) :
    (gammaM m).neighborFinset x =
      {(x.1 + 1, x.2), (x.1 + 3, x.2)} ∪
      (Finset.univ.erase x.2).image (fun j => (x.1 + 2, j)) := by
  rcases x with ⟨x1, x2⟩
  ext ⟨b, j⟩
  rw [SimpleGraph.mem_neighborFinset]
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_erase, Finset.mem_univ, and_true, Prod.mk.injEq]
  change gammaMAdj m (x1, x2) (b, j) ↔ _
  unfold gammaMAdj
  dsimp only
  constructor
  · rintro (⟨h2, h1 | h1⟩ | ⟨h2, h1⟩)
    · left; left; exact ⟨h1, h2.symm⟩
    · left; right
      refine ⟨?_, h2.symm⟩
      fin_cases x1 <;> fin_cases b <;> simp_all
    · right; exact ⟨j, h2.symm, h1.symm, rfl⟩
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨k, hk, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · refine Or.inl ⟨rfl, Or.inr ?_⟩
      fin_cases x1 <;> decide
    · exact Or.inr ⟨hk.symm, rfl⟩

/-- `Γ_m` is `(m + 1)`-regular for every `m ≥ 1`. -/
theorem gammaM_degree (m : ℕ) (hm : 1 ≤ m) (x : Fin 4 × Fin m) :
    ((gammaM m).neighborFinset x).card = m + 1 := by
  rcases x with ⟨x1, x2⟩
  rw [gammaM_neighborFinset]
  have hdisj : Disjoint ({(x1 + 1, x2), (x1 + 3, x2)} : Finset (Fin 4 × Fin m))
      ((Finset.univ.erase x2).image (fun j => (x1 + 2, j))) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.mp hy2 with ⟨j, _, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hy1
    rcases hy1 with ⟨h1, _⟩ | ⟨h1, _⟩
    · fin_cases x1 <;> simp at h1
    · fin_cases x1 <;> simp at h1
  have hne13 : (x1 + 1, x2) ≠ (x1 + 3, x2) := by
    intro h; have h1 := congrArg Prod.fst h; fin_cases x1 <;> simp at h1
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne13,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- Every nonedge `{u, v}` of `Γ_m` (`m ≥ 3`) satisfies `2 ≤ |N(u) \ N(v)|`. -/
theorem gammaM_min_priv (m : ℕ) (hm : 3 ≤ m) (u v : Fin 4 × Fin m)
    (huv : u ≠ v) (hnuv : ¬ (gammaM m).Adj u v) :
    2 ≤ ((gammaM m).neighborFinset u \ (gammaM m).neighborFinset v).card := by
  rcases u with ⟨u1, u2⟩
  rcases v with ⟨v1, v2⟩
  rcases eq_or_ne u2 v2 with h2 | h2
  · -- Same slice `u2 = v2`, nonadjacent => `v1 = u1 + 2`!
    have hdiff : v1 = u1 + 2 := by
      have h1 : u1 ≠ v1 := fun h => huv (Prod.ext h h2)
      have hn1 : ¬ (v1 = u1 + 1 ∨ u1 = v1 + 1) := fun h => hnuv (Or.inl ⟨h2, h⟩)
      fin_cases u1 <;> fin_cases v1 <;> simp_all
    have hsub : (Finset.univ.erase u2).image (fun j => (u1 + 2, j)) ⊆
        (gammaM m).neighborFinset (u1, u2) \ (gammaM m).neighborFinset (v1, v2) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      have hju : j ≠ u2 := (Finset.mem_erase.mp hj).1
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      refine ⟨Or.inr ⟨hju.symm, rfl⟩, ?_⟩
      rintro (⟨h2', _⟩ | ⟨_, h1'⟩)
      · exact hju (h2'.symm.trans h2.symm)
      · dsimp only at h1'; rw [hdiff] at h1'; fin_cases u1 <;> simp at h1'
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
    omega
  · -- Different slices `u2 ≠ v2`, nonadjacent => `v1 ≠ u1 + 2`.
    have hv_ne2 : v1 ≠ u1 + 2 := fun h => hnuv (Or.inr ⟨h2, h⟩)
    have hcases : v1 = u1 ∨ v1 = u1 + 1 ∨ v1 = u1 + 3 := by
      fin_cases u1 <;> fin_cases v1 <;> simp_all
    rcases hcases with hv1 | hv1 | hv1
    · -- `v1 = u1`: `{(u1 + 1, u2), (u1 + 3, u2)} ⊆ N(u) \ N(v)`.
      have hne : (u1 + 1, u2) ≠ (u1 + 3, u2) := by
        intro h; have h1 := congrArg Prod.fst h; fin_cases u1 <;> simp at h1
      have hsub : ({(u1 + 1, u2), (u1 + 3, u2)} : Finset (Fin 4 × Fin m)) ⊆
          (gammaM m).neighborFinset (u1, u2) \ (gammaM m).neighborFinset (v1, v2) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        rcases hx with rfl | rfl
        · refine ⟨Or.inl ⟨rfl, Or.inl rfl⟩, ?_⟩
          rintro (⟨h2', _⟩ | ⟨_, h1'⟩)
          · exact h2 h2'.symm
          · dsimp only at h1'; rw [hv1] at h1'; fin_cases u1 <;> simp at h1'
        · refine ⟨Or.inl ⟨rfl, Or.inr (by dsimp only; fin_cases u1 <;> decide)⟩, ?_⟩
          rintro (⟨h2', _⟩ | ⟨_, h1'⟩)
          · exact h2 h2'.symm
          · dsimp only at h1'; rw [hv1] at h1'; fin_cases u1 <;> simp at h1'
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_pair hne] at hle
    · -- `v1 = u1 + 1` (and `u2 ≠ v2`): `{(u1 + 1, u2), (u1 + 2, j)}` for `j ≠ u2, v2` (`m ≥ 3`)!
      have hexj : ∃ j : Fin m, j ≠ u2 ∧ j ≠ v2 := by
        have hlt : ({u2, v2} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          have hle2 : ({u2, v2} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
          omega
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        exact ⟨j, hj.1, hj.2⟩
      obtain ⟨j, hju, hjv⟩ := hexj
      have hne : (u1 + 1, u2) ≠ (u1 + 2, j) := fun h => hju (congrArg Prod.snd h).symm
      have hsub : ({(u1 + 1, u2), (u1 + 2, j)} : Finset (Fin 4 × Fin m)) ⊆
          (gammaM m).neighborFinset (u1, u2) \ (gammaM m).neighborFinset (v1, v2) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        rcases hx with rfl | rfl
        · refine ⟨Or.inl ⟨rfl, Or.inl rfl⟩, ?_⟩
          rintro (⟨h2', _⟩ | ⟨_, h1'⟩)
          · exact h2 h2'.symm
          · dsimp only at h1'; rw [hv1] at h1'; fin_cases u1 <;> simp at h1'
        · refine ⟨Or.inr ⟨hju.symm, rfl⟩, ?_⟩
          rintro (⟨h2', _⟩ | ⟨_, h1'⟩)
          · exact hjv h2'.symm
          · dsimp only at h1'; rw [hv1] at h1'; fin_cases u1 <;> simp at h1'
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_pair hne] at hle
    · -- `v1 = u1 + 3` (and `u2 ≠ v2`): `{(u1 + 3, u2), (u1 + 2, j)}` for `j ≠ u2, v2`!
      have hexj : ∃ j : Fin m, j ≠ u2 ∧ j ≠ v2 := by
        have hlt : ({u2, v2} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          have hle2 : ({u2, v2} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
          omega
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        exact ⟨j, hj.1, hj.2⟩
      obtain ⟨j, hju, hjv⟩ := hexj
      have hne : (u1 + 3, u2) ≠ (u1 + 2, j) := fun h => hju (congrArg Prod.snd h).symm
      have hsub : ({(u1 + 3, u2), (u1 + 2, j)} : Finset (Fin 4 × Fin m)) ⊆
          (gammaM m).neighborFinset (u1, u2) \ (gammaM m).neighborFinset (v1, v2) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        rcases hx with rfl | rfl
        · refine ⟨Or.inl ⟨rfl, Or.inr (by dsimp only; fin_cases u1 <;> decide)⟩, ?_⟩
          rintro (⟨h2', _⟩ | ⟨_, h1'⟩)
          · exact h2 h2'.symm
          · dsimp only at h1'; rw [hv1] at h1'; fin_cases u1 <;> simp at h1'
        · refine ⟨Or.inr ⟨hju.symm, rfl⟩, ?_⟩
          rintro (⟨h2', _⟩ | ⟨_, h1'⟩)
          · exact hjv h2'.symm
          · dsimp only at h1'; rw [hv1] at h1'; fin_cases u1 <;> simp at h1'
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_pair hne] at hle

/-- **Universal Upper Bound on `Γ_m` (`m ≥ 3`):** For every `m ≥ 3`, every finite alphabet `S`,
and every recoverable code `C` (linear or nonlinear!) on `Γ_m`, `|C| ≤ |S|^{3m - 2}`. -/
theorem gammaM_upper_bound (m : ℕ) (hm : 3 ≤ m) {S : Type*} [Fintype S] [DecidableEq S]
    (C : Finset ((Fin 4 × Fin m) → S)) (hrec : IsRecoverableCode (gammaM m) C) :
    C.card ≤ (Fintype.card S) ^ (3 * m - 2) := by
  have hne : ∃ u v : Fin 4 × Fin m, u ≠ v ∧ ¬ (gammaM m).Adj u v := by
    refine ⟨(0, ⟨0, by omega⟩), (2, ⟨0, by omega⟩),
      fun h => absurd (show (0 : Fin 4) = 2 from congrArg Prod.fst h) (by decide), ?_⟩
    rintro (⟨_, h1 | h1⟩ | ⟨h2, _⟩)
    · exact absurd (show (2 : Fin 4) = 0 + 1 from h1) (by decide)
    · exact absurd (show (0 : Fin 4) = 2 + 1 from h1) (by decide)
    · exact h2 rfl
  have hmul := minimizing_pair_storage_code_bound (gammaM m) (gammaM_triangle_free m) hne
    (m + 1) (fun v => (gammaM_degree m (by omega) v).ge)
    (fun u v huv hnuv => Or.inl (gammaM_min_priv m hm u v huv hnuv)) C hrec
  by_cases hS0 : Fintype.card S = 0
  · by_cases hC0 : C.card = 0
    · omega
    · exfalso; obtain ⟨c, _⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hC0)
      exact absurd (Fintype.card_pos_iff.mpr ⟨c (0, ⟨0, by omega⟩)⟩) (by omega)
  · have hS_pos : 0 < Fintype.card S := Nat.pos_of_ne_zero hS0
    have hcard : Fintype.card (Fin 4 × Fin m) = 4 * m := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hpow : (Fintype.card S) ^ (Fintype.card (Fin 4 × Fin m)) =
        (Fintype.card S) ^ (3 * m - 2) * (Fintype.card S) ^ (m + 1 + 1) := by
      rw [hcard, ← pow_add]; congr 1; omega
    rw [hpow] at hmul
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hS_pos)

/-- The neighbor-sum abelian group code `C_G(Γ_m)` for any finite abelian group `G`. -/
def gammaMGroupCode (m : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    Finset ((Fin 4 × Fin m) → G) :=
  Finset.univ.filter (fun c =>
    ∀ x : Fin 4 × Fin m, c x = ∑ y ∈ (gammaM m).neighborFinset x, c y)

/-- `C_G(Γ_m)` is always recoverable on `Γ_m`. -/
theorem gammaMGroupCode_recoverable (m : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    IsRecoverableCode (gammaM m) (gammaMGroupCode m G) := by
  intro v c₁ hc₁ c₂ hc₂ hnbr
  have h1 := (Finset.mem_filter.mp hc₁).2 v
  have h2 := (Finset.mem_filter.mp hc₂).2 v
  rw [h1, h2]
  refine Finset.sum_congr rfl fun u hu => hnbr u ((gammaM m).symm.symm _ _ (((gammaM m).mem_neighborFinset v u).mp hu))

/-- Explicit expansion of the neighborhood sum in `Γ_m`. -/
lemma gammaM_neighborSum {m : ℕ} {G : Type*} [AddCommGroup G] (c : (Fin 4 × Fin m) → G)
    (b : Fin 4) (i : Fin m) :
    ∑ y ∈ (gammaM m).neighborFinset (b, i), c y =
      c (b + 1, i) + c (b + 3, i) + (∑ j : Fin m, c (b + 2, j)) - c (b + 2, i) := by
  rw [gammaM_neighborFinset]
  have hdisj : Disjoint ({(b + 1, i), (b + 3, i)} : Finset (Fin 4 × Fin m))
      ((Finset.univ.erase i).image (fun j => (b + 2, j))) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.mp hy2 with ⟨j, _, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hy1
    rcases hy1 with ⟨h1, _⟩ | ⟨h1, _⟩
    · fin_cases b <;> simp at h1
    · fin_cases b <;> simp at h1
  have hne13 : (b + 1, i) ≠ (b + 3, i) := by
    intro h; have h1 := congrArg Prod.fst h; fin_cases b <;> simp at h1
  rw [Finset.sum_union hdisj, Finset.sum_pair hne13,
      Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
  have herase : ∑ j ∈ Finset.univ.erase i, c (b + 2, j) + c (b + 2, i) =
      ∑ j : Fin m, c (b + 2, j) :=
    Finset.sum_erase_add Finset.univ (fun j => c (b + 2, j)) (Finset.mem_univ i)
  rw [← herase]
  abel

/-- **Exact Torsion Cardinality Law for `C_G(Γ_m)` (ALL `m ≥ 1`, ALL Finite Abelian Groups `G`):**
`|C_G(Γ_m)| = |G[m - 4]| · |G|^{3m - 3}`, where `G[m - 4] = {s ∈ G | (m - 4 : ℤ) • s = 0}`. -/
theorem gammaMGroupCode_card_exact (m : ℕ) (hm : 1 ≤ m)
    (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    (gammaMGroupCode m G).card =
      Fintype.card {s : G // ((m : ℤ) - 4) • s = 0} * (Fintype.card G) ^ (3 * m - 3) := by
  classical
  -- Construct an explicit bijection between `{c // c ∈ gammaMGroupCode m G}` and
  -- `{s : G // ((m : ℤ) - 4) • s = 0} × (Fin 3 → {i : Fin m // i ≠ ⟨0, _⟩} → G)`.
  let i₀ : Fin m := ⟨0, by omega⟩
  let Rest := {i : Fin m // i ≠ i₀}
  have hRest_card : Fintype.card Rest = m - 1 := by
    have h1 : Fintype.card Rest = (Finset.univ.erase i₀).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
          invFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  -- Helper: from `c ∈ C_G(Γ_m)`, extract `s = ∑ j, c (0, j)` and check `((m : ℤ) - 4) • s = 0`.
  have h_w_eq : ∀ c ∈ gammaMGroupCode m G,
      let SA := ∑ j : Fin m, c (0, j)
      let SB := ∑ j : Fin m, c (1, j)
      let SC := ∑ j : Fin m, c (2, j)
      let SD := ∑ j : Fin m, c (3, j)
      (∀ i : Fin m, c (0, i) + c (2, i) - c (1, i) - c (3, i) = SC) ∧
      (∀ i : Fin m, c (0, i) + c (2, i) - c (1, i) - c (3, i) = SA) ∧
      (∀ i : Fin m, c (0, i) + c (2, i) - c (1, i) - c (3, i) = -SD) ∧
      (∀ i : Fin m, c (0, i) + c (2, i) - c (1, i) - c (3, i) = -SB) := by
    intro c hc
    have hmem := (Finset.mem_filter.mp hc).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; have h0 := hmem (0, i); rw [gammaM_neighborSum] at h0
      change c (0, i) = c (1, i) + c (3, i) + (∑ j, c (2, j)) - c (2, i) at h0
      rw [h0]; abel
    · intro i; have h2 := hmem (2, i); rw [gammaM_neighborSum] at h2
      change c (2, i) = c (3, i) + c (1, i) + (∑ j, c (0, j)) - c (0, i) at h2
      rw [h2]; abel
    · intro i; have h1 := hmem (1, i); rw [gammaM_neighborSum] at h1
      change c (1, i) = c (2, i) + c (0, i) + (∑ j, c (3, j)) - c (3, i) at h1
      rw [h1]; abel
    · intro i; have h3 := hmem (3, i); rw [gammaM_neighborSum] at h3
      change c (3, i) = c (0, i) + c (2, i) + (∑ j, c (1, j)) - c (1, i) at h3
      rw [h3]; abel
  -- Forward map: `c ↦ (s, (a_rest, b_rest, c_rest))`
  let toParam : {c // c ∈ gammaMGroupCode m G} →
      {s : G // ((m : ℤ) - 4) • s = 0} × (Fin 3 → Rest → G) := fun ⟨c, hc⟩ =>
    let s : G := ∑ j : Fin m, c (0, j)
    have hs : ((m : ℤ) - 4) • s = 0 := by
      obtain ⟨hSC, hSA, hSD, hSB⟩ := h_w_eq c hc
      have hSC_eq : ∑ j : Fin m, c (2, j) = s := (hSC i₀).symm.trans (hSA i₀)
      have hSB_eq : -(∑ j : Fin m, c (1, j)) = s := (hSB i₀).symm.trans (hSA i₀)
      have hSD_eq : -(∑ j : Fin m, c (3, j)) = s := (hSD i₀).symm.trans (hSA i₀)
      have hsum_w : ∑ i : Fin m, (c (0, i) + c (2, i) - c (1, i) - c (3, i)) = (m : ℤ) • s := by
        calc ∑ i : Fin m, (c (0, i) + c (2, i) - c (1, i) - c (3, i))
            = ∑ _i : Fin m, s := Finset.sum_congr rfl fun i _ => hSA i
          _ = m • s := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          _ = (m : ℤ) • s := (natCast_zsmul s m).symm
      have hsum_expand : ∑ i : Fin m, (c (0, i) + c (2, i) - c (1, i) - c (3, i)) = (4 : ℤ) • s := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hB : ∑ j : Fin m, c (1, j) = -s := by rw [← neg_neg (∑ j, c (1, j)), hSB_eq]
        have hD : ∑ j : Fin m, c (3, j) = -s := by rw [← neg_neg (∑ j, c (3, j)), hSD_eq]
        rw [hSC_eq, hB, hD]
        have h4 : (4 : ℤ) • s = s + s + s + s := by
          rw [show (4 : ℤ) = 1 + 1 + 1 + 1 by norm_num]; simp; abel
        rw [h4]; abel
      rw [sub_smul, hsum_w.symm, hsum_expand, sub_self]
    (⟨s, hs⟩, fun k i => c (⟨k.val, by omega⟩, i.1))
  -- Inverse map: from `(s, f)` construct `c : Fin 4 × Fin m → G`
  let buildC (s : G) (f : Fin 3 → Rest → G) : (Fin 4 × Fin m) → G := fun ⟨b, i⟩ =>
    let aVal (j : Fin m) : G := if hj : j = i₀ then s - ∑ r : Rest, f 0 r else f 0 ⟨j, hj⟩
    let bVal (j : Fin m) : G := if hj : j = i₀ then -s - ∑ r : Rest, f 1 r else f 1 ⟨j, hj⟩
    let cVal (j : Fin m) : G := if hj : j = i₀ then s - ∑ r : Rest, f 2 r else f 2 ⟨j, hj⟩
    match b with
    | ⟨0, _⟩ => aVal i
    | ⟨1, _⟩ => bVal i
    | ⟨2, _⟩ => cVal i
    | ⟨3, _⟩ => aVal i + cVal i - bVal i - s
  have hbuild_sums : ∀ (s : G) (f : Fin 3 → Rest → G),
      (∑ j : Fin m, buildC s f (0, j) = s) ∧
      (∑ j : Fin m, buildC s f (1, j) = -s) ∧
      (∑ j : Fin m, buildC s f (2, j) = s) := by
    intro s f
    have hsplit : ∀ (val0 : G) (g : Rest → G),
        ∑ j : Fin m, (if hj : j = i₀ then val0 else g ⟨j, hj⟩) = val0 + ∑ r : Rest, g r := by
      intro val0 g
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp only [↓reduceDIte]
      congr 1
      refine (Finset.sum_bij (fun (j : Fin m) (hj : j ∈ Finset.univ.erase i₀) =>
          (⟨j, (Finset.mem_erase.mp hj).1⟩ : Rest))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun r _ => ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩)
        (fun j hj => by
          have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
          simp [hne]))
    refine ⟨?_, ?_, ?_⟩
    · change ∑ j : Fin m, (if hj : j = i₀ then s - ∑ r : Rest, f 0 r else f 0 ⟨j, hj⟩) = s
      rw [hsplit]; abel
    · change ∑ j : Fin m, (if hj : j = i₀ then -s - ∑ r : Rest, f 1 r else f 1 ⟨j, hj⟩) = -s
      rw [hsplit]; abel
    · change ∑ j : Fin m, (if hj : j = i₀ then s - ∑ r : Rest, f 2 r else f 2 ⟨j, hj⟩) = s
      rw [hsplit]; abel
  let fromParam : {s : G // ((m : ℤ) - 4) • s = 0} × (Fin 3 → Rest → G) →
      {c // c ∈ gammaMGroupCode m G} := fun ⟨⟨s, hs⟩, f⟩ =>
    ⟨buildC s f, by
      rw [gammaMGroupCode, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun ⟨b, i⟩ => ?_⟩
      obtain ⟨hA, hB, hC⟩ := hbuild_sums s f
      have hD_pt : ∀ j : Fin m, buildC s f (3, j) =
          buildC s f (0, j) + buildC s f (2, j) - buildC s f (1, j) - s := fun _ => rfl
      have hD : ∑ j : Fin m, buildC s f (3, j) = -s := by
        simp_rw [hD_pt, Finset.sum_sub_distrib, Finset.sum_add_distrib, hA, hB, hC,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        have hm4 : (m : ℤ) • s = (4 : ℤ) • s := sub_eq_zero.mp (by rw [← sub_smul]; exact hs)
        have hms : m • s = s + s + s + s := by
          rw [← natCast_zsmul, hm4, show (4 : ℤ) = 1 + 1 + 1 + 1 by norm_num]
          simp; abel
        rw [hms]; abel
      rw [gammaM_neighborSum]
      fin_cases b
      · change buildC s f (0, i) = buildC s f (1, i) + buildC s f (3, i) + (∑ j, buildC s f (2, j)) - buildC s f (2, i)
        rw [hD_pt i, hC]; abel
      · change buildC s f (1, i) = buildC s f (2, i) + buildC s f (0, i) + (∑ j, buildC s f (3, j)) - buildC s f (3, i)
        rw [hD_pt i, hD]; abel
      · change buildC s f (2, i) = buildC s f (3, i) + buildC s f (1, i) + (∑ j, buildC s f (0, j)) - buildC s f (0, i)
        rw [hD_pt i, hA]; abel
      · change buildC s f (3, i) = buildC s f (0, i) + buildC s f (2, i) + (∑ j, buildC s f (1, j)) - buildC s f (1, i)
        rw [hD_pt i, hB]; abel⟩
  have hleft : Function.LeftInverse fromParam toParam := by
    intro ⟨c, hc⟩
    apply Subtype.ext
    funext ⟨b, i⟩
    obtain ⟨hSC, hSA, hSD, hSB⟩ := h_w_eq c hc
    let s := ∑ j : Fin m, c (0, j)
    have hSC_eq : ∑ j : Fin m, c (2, j) = s := (hSC i₀).symm.trans (hSA i₀)
    have hSB_eq : ∑ j : Fin m, c (1, j) = -s := by
      have h := (hSB i₀).symm.trans (hSA i₀); rw [← neg_neg (∑ j, c (1, j)), h]
    have hrest_sum : ∀ (b : Fin 4),
        c (b, i₀) + ∑ r : Rest, c (b, r.1) = ∑ j : Fin m, c (b, j) := by
      intro b
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      congr 1
      symm
      exact Finset.sum_bij (fun (j : Fin m) (hj : j ∈ Finset.univ.erase i₀) =>
          (⟨j, (Finset.mem_erase.mp hj).1⟩ : Rest))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun r _ => ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)
    have ha_eq : ∀ j : Fin m, (fromParam (toParam ⟨c, hc⟩)).1 (0, j) = c (0, j) := by
      intro j
      change (if hj : j = i₀ then s - ∑ r : Rest, c (0, r.1) else c (0, j)) = c (0, j)
      split_ifs with hj
      · subst hj; have h := hrest_sum 0; dsimp only [s]; rw [← h]; abel
      · rfl
    have hb_eq : ∀ j : Fin m, (fromParam (toParam ⟨c, hc⟩)).1 (1, j) = c (1, j) := by
      intro j
      change (if hj : j = i₀ then -s - ∑ r : Rest, c (1, r.1) else c (1, j)) = c (1, j)
      split_ifs with hj
      · subst hj; have h := hrest_sum 1; rw [← hSB_eq, ← h]; abel
      · rfl
    have hc_eq : ∀ j : Fin m, (fromParam (toParam ⟨c, hc⟩)).1 (2, j) = c (2, j) := by
      intro j
      change (if hj : j = i₀ then s - ∑ r : Rest, c (2, r.1) else c (2, j)) = c (2, j)
      split_ifs with hj
      · subst hj; have h := hrest_sum 2; rw [← hSC_eq, ← h]; abel
      · rfl
    fin_cases b
    · exact ha_eq i
    · exact hb_eq i
    · exact hc_eq i
    · change (fromParam (toParam ⟨c, hc⟩)).1 (0, i) + (fromParam (toParam ⟨c, hc⟩)).1 (2, i) -
          (fromParam (toParam ⟨c, hc⟩)).1 (1, i) - s = c (3, i)
      rw [ha_eq i, hb_eq i, hc_eq i]
      have h := hSA i; dsimp only [s]; rw [← h]; abel
  have hright : Function.RightInverse fromParam toParam := by
    rintro ⟨⟨s, hs⟩, f⟩
    apply Prod.ext
    · apply Subtype.ext; exact (hbuild_sums s f).1
    · funext k r
      fin_cases k
      · change (if hj : r.1 = i₀ then _ else f 0 ⟨r.1, hj⟩) = f 0 r; simp [r.2]
      · change (if hj : r.1 = i₀ then _ else f 1 ⟨r.1, hj⟩) = f 1 r; simp [r.2]
      · change (if hj : r.1 = i₀ then _ else f 2 ⟨r.1, hj⟩) = f 2 r; simp [r.2]
  have heq : Fintype.card {c // c ∈ gammaMGroupCode m G} =
      Fintype.card ({s : G // ((m : ℤ) - 4) • s = 0} × (Fin 3 → Rest → G)) :=
    Fintype.card_congr ⟨toParam, fromParam, hleft, hright⟩
  rw [Fintype.card_coe] at heq
  rw [heq, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, hRest_card, ← pow_mul]
  congr 2; omega

/-- Helper: for any `q ≥ 1` and `d : ℕ` such that every prime factor of `q` divides `d`
(or `d = 0`), there exists a finite abelian group `G` of cardinality `q` with `(d : ℤ) • x = 0`
for all `x : G` (namely, a direct product of elementary abelian `p`-groups `ZMod p`). -/
lemma exists_addCommGroup_of_rad_dvd (q d : ℕ) (hq : 1 ≤ q)
    (hrad : d = 0 ∨ ∀ p : ℕ, p.Prime → p ∣ q → p ∣ d) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G),
      Fintype.card G = q ∧ ∀ x : G, (d : ℤ) • x = 0 := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases hq1 : q = 1
    · subst hq1
      refine ⟨PUnit, inferInstance, inferInstance, inferInstance, Fintype.card_punit, fun _ => rfl⟩
    · have hq2 : 2 ≤ q := by omega
      let p := q.minFac
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ q := Nat.minFac_dvd q
      let q' := q / p
      have hq'_mul : p * q' = q := Nat.mul_div_cancel' hp_dvd
      have hq'_lt : q' < q := Nat.div_lt_self (by omega) hp_prime.one_lt
      have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos
      have hrad' : d = 0 ∨ ∀ r : ℕ, r.Prime → r ∣ q' → r ∣ d :=
        hrad.imp id (fun h r hr hrq' => h r hr (dvd_trans hrq' (Nat.div_dvd_of_dvd hp_dvd)))
      obtain ⟨G', instG', finG', decG', hcard', htor'⟩ := ih q' hq'_lt hq'_pos hrad'
      have : NeZero p := ⟨hp_prime.ne_zero⟩
      refine ⟨ZMod p × G', inferInstance, inferInstance, inferInstance, ?_, ?_⟩
      · rw [Fintype.card_prod, ZMod.card, hcard', hq'_mul]
      · intro ⟨a, b⟩
        apply Prod.ext
        · change (d : ℤ) • a = 0
          rcases hrad with rfl | h
          · simp
          · obtain ⟨k, hk⟩ := h p hp_prime hp_dvd
            have hpa : (p : ℤ) • a = 0 := by
              rw [zsmul_eq_mul]; simp
            rw [hk, Nat.cast_mul, mul_comm, mul_smul, hpa, smul_zero]
        · exact htor' b

/-- **Exact Attainment on `Γ_m` (`m = 4` for all `q`, and every `m ≥ 5` when `rad(q) ∣ (m - 4)`):**
Combined with `gammaM_upper_bound`, this establishes `M_q(Γ_m) = q^{3m - 2}` whenever `m = 4`
or every prime divisor of `q` divides `m - 4`, hence `gn(Γ_m) = 3m - 2` for `m = 4` and ALL `m ≥ 6`! -/
theorem gammaM_exact_attainment (m : ℕ) (hm : 4 ≤ m) {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S]
    (hrad : m = 4 ∨ ∀ p : ℕ, p.Prime → p ∣ Fintype.card S → p ∣ (m - 4)) :
    ∃ C : Finset ((Fin 4 × Fin m) → S),
      IsRecoverableCode (gammaM m) C ∧ C.card = (Fintype.card S) ^ (3 * m - 2) := by
  have hrad' : m - 4 = 0 ∨ ∀ p : ℕ, p.Prime → p ∣ Fintype.card S → p ∣ (m - 4) :=
    hrad.imp (fun h => by omega) id
  obtain ⟨G, instG, finG, decG, hcardG, htorG⟩ :=
    exists_addCommGroup_of_rad_dvd (Fintype.card S) (m - 4) Fintype.card_pos hrad'
  let e : G ≃ S := Fintype.equivOfCardEq hcardG
  let mapC : ((Fin 4 × Fin m) → G) → ((Fin 4 × Fin m) → S) := fun c v => e (c v)
  have hmap_inj : Function.Injective mapC := fun c₁ c₂ h =>
    funext fun v => e.injective (congrFun h v)
  let C : Finset ((Fin 4 × Fin m) → S) := (gammaMGroupCode m G).image mapC
  refine ⟨C, ?_, ?_⟩
  · intro v c₁ hc₁ c₂ hc₂ hnbr
    rcases Finset.mem_image.mp hc₁ with ⟨g₁, hg₁, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨g₂, hg₂, rfl⟩
    exact congrArg e (gammaMGroupCode_recoverable m G v g₁ hg₁ g₂ hg₂
      (fun u hu => e.injective (hnbr u hu)))
  · rw [Finset.card_image_of_injective _ hmap_inj, gammaMGroupCode_card_exact m (by omega) G]
    have hall : ∀ s : G, ((m : ℤ) - 4) • s = 0 := by
      intro s
      have hcast : ((m - 4 : ℕ) : ℤ) = (m : ℤ) - 4 := by omega
      rw [← hcast]; exact htorG s
    have htor_card : Fintype.card {s : G // ((m : ℤ) - 4) • s = 0} = Fintype.card G :=
      Fintype.card_congr
        { toFun := Subtype.val
          invFun := fun s => ⟨s, hall s⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [htor_card, hcardG, ← pow_succ']
    congr 1; omega

/-- Explicit isomorphism between `Γ_4` and the Clebsch graph (`clebschAdj` on `Fin 16`). -/
def gammaM4ToClebsch : Fin 4 × Fin 4 → Fin 16
  | (0, 0) => 0  | (1, 0) => 1  | (3, 0) => 2  | (2, 0) => 3
  | (2, 1) => 4  | (3, 1) => 5  | (1, 1) => 6  | (0, 1) => 7
  | (2, 2) => 8  | (3, 2) => 9  | (1, 2) => 10 | (0, 2) => 11
  | (0, 3) => 12 | (1, 3) => 13 | (3, 3) => 14 | (2, 3) => 15

theorem gammaM4_iso_clebsch :
    Function.Bijective gammaM4ToClebsch ∧
    ∀ x y : Fin 4 × Fin 4, (gammaM 4).Adj x y ↔ clebschAdj (gammaM4ToClebsch x) (gammaM4ToClebsch y) := by
  constructor
  · exact (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨by decide, by decide⟩
  · decide

/-! ## Section 3: Higman–Sims Upgraded All-Alphabet Lower Bound (`58 → 60`) & `[[100, 20]]` CSS -/

/-- The 5 vertex-disjoint Clebsch embeddings (`Fin 16 → Fin 100`) inside `hsGraph`. -/
private def hsPackIsoList : List (List (Fin 100)) :=
  [ [0, 4, 11, 44, 12, 45, 38, 55, 13, 48, 90, 78, 67, 83, 42, 16],
    [15, 26, 43, 21, 54, 96, 20, 51, 64, 56, 39, 47, 33, 36, 88, 70],
    [17, 23, 28, 65, 62, 97, 89, 27, 63, 18, 52, 25, 85, 60, 22, 87],
    [1, 86, 92, 74, 93, 37, 73, 59, 94, 57, 69, 9, 24, 10, 61, 98],
    [3, 53, 79, 6, 81, 46, 50, 35, 82, 19, 72, 31, 41, 29, 5, 95] ]

/-- The 10 disjoint matching edges covering the remaining 20 vertices of `hsGraph`. -/
private def hsPackMatchList : List (Fin 100 × Fin 100) :=
  [ (2, 99), (7, 76), (8, 75), (14, 71), (30, 49),
    (32, 80), (34, 91), (40, 77), (58, 68), (66, 84) ]

private def hsPackVertex (idx : Fin 5 × Fin 16 ⊕ Fin 10 × Fin 2) : Fin 100 :=
  match idx with
  | Sum.inl (b, i) => (hsPackIsoList.getD b.val []).getD i.val 0
  | Sum.inr (e, s) =>
    let pair := hsPackMatchList.getD e.val (0, 0)
    if s.val == 0 then pair.1 else pair.2

private lemma hsPackVertex_bijective : Function.Bijective hsPackVertex := by
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨by decide, by decide⟩

private noncomputable def hsPackEquiv : (Fin 5 × Fin 16 ⊕ Fin 10 × Fin 2) ≃ Fin 100 :=
  Equiv.ofBijective hsPackVertex hsPackVertex_bijective

private lemma clebschAdj_symm_local (i j : Fin 16) (h : clebschAdj j i) : clebschAdj i j := by
  revert i j h; decide

private lemma hsPack_clebsch_adj (b : Fin 5) (i j : Fin 16) (h : clebschAdj i j) :
    hsGraph.Adj (hsPackVertex (Sum.inl (b, i))) (hsPackVertex (Sum.inl (b, j))) := by
  revert b i j h; decide

private lemma hsPack_match_adj (e : Fin 10) :
    hsGraph.Adj (hsPackVertex (Sum.inr (e, 0))) (hsPackVertex (Sum.inr (e, 1))) := by
  revert e; decide

/-- **Upgraded All-Alphabet Higman–Sims Lower Bound (`M_q(HS) ≥ q^{60}` for EVERY `q ≥ 1`):**
Strictly improves the original paper's `q^{58}` (and Lean's binary-only `2^{58}`) to `q^{60}`
for EVERY finite alphabet `α` via 5 vertex-disjoint Clebsch subgraphs (`5 × 10 = 50`) plus
10 disjoint matching edges (`+10`). -/
theorem hs_all_alphabet_code_ge_60 {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    ∃ C : Finset (Fin 100 → α),
      IsFiniteStorageCode hsGraph C ∧ C.card = (Fintype.card α) ^ 60 := by
  classical
  let q := Fintype.card α
  have : NeZero q := ⟨Fintype.card_ne_zero⟩
  let eA : ZMod q ≃ α := Fintype.equivOfCardEq (ZMod.card q)
  let Ccl : Finset (Fin 16 → ZMod q) := clebschGroupCode (ZMod q)
  have hCcl_card : Ccl.card = q ^ 10 := by
    simpa [Ccl, ZMod.card] using clebschGroupCode_card_exact (ZMod q)
  -- Product space of 5 Clebsch codewords and 10 edge symbols (`q^{50} · q^{10} = q^{60}`).
  let PType := (Fin 5 → {c : Fin 16 → ZMod q // c ∈ Ccl}) × (Fin 10 → ZMod q)
  let enc : PType → (Fin 100 → α) := fun ⟨cb, em⟩ v =>
    match hsPackEquiv.symm v with
    | Sum.inl (b, i) => eA ((cb b).1 i)
    | Sum.inr (e, _) => eA (em e)
  have henc_inj : Function.Injective enc := by
    intro ⟨cb₁, em₁⟩ ⟨cb₂, em₂⟩ h
    apply Prod.ext
    · funext b; apply Subtype.ext; funext i
      have hv := congrFun h (hsPackEquiv (Sum.inl (b, i)))
      simp only [enc, Equiv.symm_apply_apply] at hv
      exact eA.injective hv
    · funext e
      have hv := congrFun h (hsPackEquiv (Sum.inr (e, 0)))
      simp only [enc, Equiv.symm_apply_apply] at hv
      exact eA.injective hv
  let C : Finset (Fin 100 → α) := Finset.univ.image enc
  refine ⟨C, ?_, ?_⟩
  · intro v x₁ hx₁ x₂ hx₂ hnbr
    rcases Finset.mem_image.mp hx₁ with ⟨⟨cb₁, em₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨⟨cb₂, em₂⟩, _, rfl⟩
    dsimp only [enc]
    cases hsym : hsPackEquiv.symm v with
    | inl bi =>
      rcases bi with ⟨b, i⟩
      have h1 := (Finset.mem_filter.mp (cb₁ b).2).2 i
      have h2 := (Finset.mem_filter.mp (cb₂ b).2).2 i
      apply congrArg eA
      rw [h1, h2]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hadj_cl : clebschAdj j i := (Finset.mem_filter.mp hj).2
      have hadj_hs : hsGraph.Adj (hsPackEquiv (Sum.inl (b, i))) (hsPackEquiv (Sum.inl (b, j))) :=
        hsPack_clebsch_adj b i j (clebschAdj_symm_local i j hadj_cl)
      have hv_eq : hsPackEquiv (Sum.inl (b, i)) = v := by
        rw [← hsym]; exact hsPackEquiv.apply_symm_apply v
      rw [hv_eq] at hadj_hs
      have hagree := hnbr (hsPackEquiv (Sum.inl (b, j))) ((hsGraph.mem_neighborFinset v _).mpr hadj_hs)
      simp only [enc, Equiv.symm_apply_apply] at hagree
      exact eA.injective hagree
    | inr es =>
      rcases es with ⟨e, s⟩
      let s' : Fin 2 := if s = 0 then 1 else 0
      have hadj_hs : hsGraph.Adj (hsPackEquiv (Sum.inr (e, s))) (hsPackEquiv (Sum.inr (e, s'))) := by
        fin_cases s
        · exact hsPack_match_adj e
        · exact hsGraph.symm.symm _ _ (hsPack_match_adj e)
      have hv_eq : hsPackEquiv (Sum.inr (e, s)) = v := by
        rw [← hsym]; exact hsPackEquiv.apply_symm_apply v
      rw [hv_eq] at hadj_hs
      have hagree := hnbr (hsPackEquiv (Sum.inr (e, s'))) ((hsGraph.mem_neighborFinset v _).mpr hadj_hs)
      simp only [enc, Equiv.symm_apply_apply] at hagree
      exact hagree
  · rw [Finset.card_image_of_injective _ henc_inj, Finset.card_univ]
    dsimp only [PType]
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, hCcl_card,
        ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_add]


private def hsCSS20RowMasks : BTree Nat := .node 20 (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 9973638047853885756866561) (.leaf 351652342409503334338532474882)) (.node 1 (.leaf 633825300114114700748351602692) (.node 1 (.leaf 39621939274968671085662306312) (.leaf 9973638048183739245199376)))) (.node 2 (.node 1 (.leaf 39614085979508786964602028064) (.leaf 39618916960411823616481558592)) (.node 1 (.leaf 75557863725914323419264) (.node 1 (.leaf 37778931862957161709824) (.leaf 321864439141575882811866350080))))) (.node 5 (.node 2 (.node 1 (.leaf 346700611176856520815512912896) (.leaf 9671554131186282422929408)) (.node 1 (.leaf 1238242270740582999355625472) (.node 1 (.leaf 1247913824871439428290158592) (.leaf 2361183241434822623232)))) (.node 2 (.node 1 (.leaf 309486190415358392157634560) (.leaf 618970057693603389371449344)) (.node 1 (.leaf 158649753160819937359916433408) (.node 1 (.leaf 39617108294056697671992213504) (.leaf 309485009913677657179947008)))))) (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 79537648723214128242032115712) (.leaf 38685678109135840902905856)) (.node 1 (.leaf 773712576439333978755825664) (.node 1 (.leaf 316990031346847305748583546880) (.leaf 158495010697418942591061196800)))) (.node 2 (.node 1 (.leaf 309485028288504943125463040) (.leaf 159230037599198898043307950080)) (.node 1 (.leaf 2422574014789730890153984) (.node 1 (.leaf 562951027163136) (.leaf 39619521423330640297134653440))))) (.node 5 (.node 2 (.node 1 (.leaf 1208925819614633469673472) (.leaf 79228163694928024778395615232)) (.node 1 (.leaf 2475880078570760566978117632) (.node 1 (.leaf 336719719020398792880175448064) (.leaf 1247913824907521276745089024)))) (.node 2 (.node 1 (.leaf 79537647542532576819315474432) (.leaf 151115727452928158466048)) (.node 1 (.leaf 14855289919183947987672891392) (.node 1 (.leaf 295436135555504537600) (.leaf 19342886900810361633505280))))))
private def hsCSS20RowSupp : BTree (List Nat) := .node 20 (.node 10 (.node 5 (.node 2 (.node 1 (.leaf [0, 16, 42, 55, 78, 83]) (.leaf [1, 86, 92, 93, 94, 98])) (.node 1 (.leaf [2, 99]) (.node 1 (.leaf [3, 53, 79, 81, 82, 95]) (.leaf [4, 16, 44, 45, 48, 55, 78, 83])))) (.node 2 (.node 1 (.leaf [5, 41, 50, 53, 72, 95]) (.leaf [6, 35, 46, 50, 82, 95])) (.node 1 (.leaf [7, 76]) (.node 1 (.leaf [8, 75]) (.leaf [9, 59, 61, 69, 73, 74, 92, 98]))))) (.node 5 (.node 2 (.node 1 (.leaf [10, 69, 73, 74, 86, 93, 94, 98]) (.leaf [11, 16, 45, 48, 67, 83])) (.node 1 (.leaf [12, 16, 44, 48, 78, 90]) (.node 1 (.leaf [13, 16, 42, 48, 67, 78, 83, 90]) (.leaf [14, 71])))) (.node 2 (.node 1 (.leaf [15, 36, 47, 51, 70, 88]) (.leaf [17, 28, 52, 60, 65, 89])) (.node 1 (.leaf [18, 28, 60, 85, 87, 97]) (.node 1 (.leaf [19, 35, 41, 53, 72, 79, 81, 95]) (.leaf [20, 43, 51, 54, 56, 88])))))) (.node 10 (.node 5 (.node 2 (.node 1 (.leaf [21, 43, 54, 56, 64, 70, 88, 96]) (.leaf [22, 60, 62, 63, 65, 85])) (.node 1 (.leaf [23, 52, 60, 62, 63, 65, 87, 89]) (.node 1 (.leaf [24, 61, 69, 73, 86, 98]) (.leaf [25, 28, 52, 60, 62, 65, 85, 97])))) (.node 2 (.node 1 (.leaf [26, 36, 43, 47, 51, 54, 64, 88]) (.leaf [27, 63, 65, 87, 89, 97])) (.node 1 (.leaf [29, 35, 46, 53, 72, 81]) (.node 1 (.leaf [30, 49]) (.leaf [31, 41, 46, 50, 53, 79, 82, 95]))))) (.node 5 (.node 2 (.node 1 (.leaf [32, 80]) (.leaf [33, 36, 43, 56, 70, 96])) (.node 1 (.leaf [34, 91]) (.node 1 (.leaf [37, 59, 73, 74, 94, 98]) (.leaf [38, 42, 44, 45, 48, 55, 67, 78, 83, 90])))) (.node 2 (.node 1 (.leaf [39, 43, 47, 64, 88, 96]) (.leaf [40, 77])) (.node 1 (.leaf [57, 59, 61, 73, 92, 93]) (.node 1 (.leaf [58, 68]) (.leaf [66, 84]))))))
private def hsCSS20Pivots : BTree Nat := .node 20 (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 0) (.leaf 1)) (.node 1 (.leaf 2) (.node 1 (.leaf 3) (.leaf 4)))) (.node 2 (.node 1 (.leaf 5) (.leaf 6)) (.node 1 (.leaf 7) (.node 1 (.leaf 8) (.leaf 9))))) (.node 5 (.node 2 (.node 1 (.leaf 10) (.leaf 11)) (.node 1 (.leaf 12) (.node 1 (.leaf 13) (.leaf 14)))) (.node 2 (.node 1 (.leaf 15) (.leaf 17)) (.node 1 (.leaf 18) (.node 1 (.leaf 19) (.leaf 20)))))) (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 21) (.leaf 22)) (.node 1 (.leaf 23) (.node 1 (.leaf 24) (.leaf 25)))) (.node 2 (.node 1 (.leaf 26) (.leaf 27)) (.node 1 (.leaf 29) (.node 1 (.leaf 30) (.leaf 31))))) (.node 5 (.node 2 (.node 1 (.leaf 32) (.leaf 33)) (.node 1 (.leaf 34) (.node 1 (.leaf 37) (.leaf 38)))) (.node 2 (.node 1 (.leaf 39) (.leaf 40)) (.node 1 (.leaf 57) (.node 1 (.leaf 58) (.leaf 66))))))
private def hsCSS20RecCombo : BTree (List Nat) := .node 50 (.node 25 (.node 12 (.node 6 (.node 3 (.node 1 (.leaf [0, 4, 11, 12, 13]) (.node 1 (.leaf [1]) (.leaf [2]))) (.node 1 (.leaf [3]) (.node 1 (.leaf [0, 4]) (.leaf [5])))) (.node 3 (.node 1 (.leaf [6, 29]) (.node 1 (.leaf [7]) (.leaf [8]))) (.node 1 (.leaf [9, 37]) (.node 1 (.leaf [10, 23, 33, 37]) (.leaf [0, 11, 34]))))) (.node 6 (.node 3 (.node 1 (.leaf [0, 12, 34]) (.node 1 (.leaf [0, 13]) (.leaf [14]))) (.node 1 (.leaf [15, 25]) (.node 1 (.leaf [0]) (.leaf [16, 22])))) (.node 3 (.node 1 (.leaf [17, 22, 24]) (.node 1 (.leaf [18, 27, 29]) (.leaf [19]))) (.node 2 (.node 1 (.leaf [20, 25, 31]) (.leaf [21, 22])) (.node 1 (.leaf [16, 17, 21, 22]) (.leaf [10, 23])))))) (.node 12 (.node 6 (.node 3 (.node 1 (.leaf [17, 24]) (.node 1 (.leaf [15, 20, 25]) (.leaf [26]))) (.node 1 (.leaf [16]) (.node 1 (.leaf [18, 27]) (.leaf [28])))) (.node 3 (.node 1 (.leaf [6, 18, 29]) (.node 1 (.leaf [30]) (.leaf [20, 31]))) (.node 1 (.leaf [32]) (.node 1 (.leaf [6]) (.leaf [31]))))) (.node 6 (.node 3 (.node 1 (.leaf [10, 33]) (.node 1 (.leaf [11, 12, 34]) (.leaf [35]))) (.node 1 (.leaf [36]) (.node 1 (.leaf [5, 6, 27]) (.leaf [4, 34])))) (.node 3 (.node 1 (.leaf [15, 19, 20, 35]) (.node 1 (.leaf [4, 11]) (.leaf [4, 12]))) (.node 2 (.node 1 (.leaf [27]) (.leaf [20, 35])) (.node 1 (.leaf [4, 13, 34]) (.leaf [28]))))))) (.node 25 (.node 12 (.node 6 (.node 3 (.node 1 (.leaf [5, 18]) (.node 1 (.leaf [19, 20]) (.leaf [21, 24]))) (.node 1 (.leaf [3, 5, 6, 18]) (.node 1 (.leaf [15, 19, 31]) (.leaf [13, 34])))) (.node 3 (.node 1 (.leaf [19, 25]) (.node 1 (.leaf [9, 10, 37]) (.leaf [38]))) (.node 1 (.leaf [33]) (.node 1 (.leaf [17]) (.leaf [23]))))) (.node 6 (.node 3 (.node 1 (.leaf [16, 24]) (.node 1 (.leaf [16, 17, 26]) (.leaf [15, 31, 35]))) (.node 1 (.leaf [22, 24, 26]) (.node 1 (.leaf [39]) (.leaf [12, 13])))) (.node 3 (.node 1 (.leaf [38]) (.node 1 (.leaf [9, 33]) (.leaf [15]))) (.node 2 (.node 1 (.leaf [14]) (.leaf [5, 29])) (.node 1 (.leaf [37]) (.leaf [9, 23])))))) (.node 12 (.node 6 (.node 3 (.node 1 (.leaf [8]) (.node 1 (.leaf [7]) (.leaf [36]))) (.node 1 (.leaf [12]) (.node 1 (.leaf [3, 6, 27]) (.leaf [30])))) (.node 3 (.node 1 (.leaf [3, 29]) (.node 1 (.leaf [3, 18]) (.leaf [11]))) (.node 1 (.leaf [39]) (.node 1 (.leaf [21]) (.leaf [1, 33, 37]))))) (.node 6 (.node 3 (.node 1 (.leaf [16, 21, 24, 26]) (.node 1 (.leaf [19, 25, 31, 35]) (.leaf [17, 21, 26]))) (.node 1 (.leaf [11, 13]) (.node 1 (.leaf [32]) (.leaf [1, 10])))) (.node 3 (.node 1 (.leaf [1, 9, 23, 33]) (.node 1 (.leaf [1, 23, 37]) (.leaf [3, 5, 27, 29]))) (.node 2 (.node 1 (.leaf [25, 35]) (.leaf [22, 26])) (.node 1 (.leaf [1, 9, 10]) (.leaf [2])))))))

private def hsAdjTree : BTree Nat := (.node 50 (.node 25 (.node 12 (.node 6 (.node 3 (.node 1 (.leaf 8388606) (.node 1 (.leaf 1267649995765319594182115852289) (.leaf 1228037123424783667977663807489))) (.node 1 (.leaf 39623714893978343110049005569) (.node 1 (.leaf 113895357169101608956578496513) (.leaf 63753945117826329674730438657)))) (.node 3 (.node 1 (.leaf 168989397044935713348680417281) (.node 1 (.leaf 178730105556402760790801645569) (.leaf 653749050562627883663483731969))) (.node 1 (.leaf 328095273508595559043925278721) (.node 1 (.leaf 324495788639330351133289873409) (.leaf 635232566249072367308944441345))))) (.node 6 (.node 3 (.node 1 (.leaf 646515715731136440495782232065) (.node 1 (.leaf 80795622352009959772463824897) (.leaf 44923686207949124236073762817))) (.node 1 (.leaf 336749995315021108529172840449) (.node 1 (.leaf 81793810726043681492113031169) (.leaf 49769060075129442505240608769)))) (.node 3 (.node 1 (.leaf 639417949165899942780131606529) (.node 1 (.leaf 160995230419257046675478282241) (.leaf 317923624022907257996741443585))) (.node 2 (.node 1 (.leaf 164724648347866750045455908865) (.leaf 80041941074181475261252370433)) (.node 1 (.leaf 496419518738059348111419461632) (.leaf 227820919650597621254887648256)))))) (.node 12 (.node 6 (.node 3 (.node 1 (.leaf 138814379630397902978008486400) (.node 1 (.leaf 129676960461641647818919152896) (.leaf 203800866130512084998492893952))) (.node 1 (.leaf 716154215722747028921898943104) (.node 1 (.leaf 689533246671322736124994617472) (.leaf 368920941698735015342054318464)))) (.node 3 (.node 1 (.leaf 381365363792932900069693732928) (.node 1 (.leaf 734102207023474933557534278720) (.leaf 693580170557752636351522604608))) (.node 1 (.leaf 126290591755958630454767127488) (.node 1 (.leaf 120201124501866243026485286080) (.leaf 406123858870025615901054486688))))) (.node 6 (.node 3 (.node 1 (.leaf 802270110875070227468085421088) (.node 1 (.leaf 242678146972682928791145846816) (.leaf 238010066693524648195806070560))) (.node 1 (.leaf 955734629792055459903703294176) (.node 1 (.leaf 396322378722058285162640200032) (.leaf 358230202684296471834555908432)))) (.node 3 (.node 1 (.leaf 676111278102308219764337582160) (.node 1 (.leaf 200934058987293405741068880400) (.leaf 199339861628586963111880168720))) (.node 2 (.node 1 (.leaf 478467928920284349012790896912) (.leaf 357204498338417878426835818640)) (.node 1 (.leaf 674146911405881321260380071568) (.leaf 792457751852018746696521564720))))))) (.node 25 (.node 12 (.node 6 (.node 3 (.node 1 (.leaf 951060509126550326737147396144) (.node 1 (.leaf 723024686939078008720791176360) (.leaf 490553085916373368440667310376))) (.node 1 (.leaf 718546822078440365704186724968) (.node 1 (.leaf 251456590144073600135888945416) (.leaf 981222243754749006424918548488)))) (.node 3 (.node 1 (.leaf 819525982264972497839939789320) (.node 1 (.leaf 258207227613486539208814255624) (.leaf 402959161609539903628581147016))) (.node 1 (.leaf 418771932340941043452053162056) (.node 1 (.leaf 475649448015558932111040983096) (.leaf 954548499259566574663408566488))))) (.node 6 (.node 3 (.node 1 (.leaf 794486736828150505670327895064) (.node 1 (.leaf 3763990539563805066827006100) (.leaf 2092046131498391208739786772))) (.node 1 (.leaf 448511479491358591589289076) (.node 1 (.leaf 11785817817234619439658386820) (.leaf 20481621238249000711101756420)))) (.node 3 (.node 1 (.leaf 32208806155144890442341959684) (.node 1 (.leaf 25689069207380139712424118788) (.leaf 8982318841072997288774893892))) (.node 2 (.node 1 (.leaf 22521079098508900786870968900) (.leaf 10411873624241626986353885220)) (.node 1 (.leaf 15023321167989260094996488484) (.leaf 5063585800698147831782838948)))))) (.node 12 (.node 6 (.node 3 (.node 1 (.leaf 3588091832616221012442219292) (.node 1 (.leaf 18066187448322749580793915532) (.leaf 31345028650968891685061002252))) (.node 1 (.leaf 26209511769246656600768319564) (.node 1 (.leaf 24524948093520828179786) (.leaf 12516116774943136452618)))) (.node 3 (.node 1 (.leaf 11123387919313825759882) (.node 1 (.leaf 27374968209415140280346) (.leaf 217387172441014940059714))) (.node 1 (.leaf 359308138522407984865282) (.node 1 (.leaf 382711719396232716108546) (.leaf 247983192769088485261570))))) (.node 6 (.node 3 (.node 1 (.leaf 356558332750974601530498) (.node 1 (.leaf 195430009522897156075650) (.leaf 114171979625149773381730))) (.node 1 (.leaf 454636454882032677300770) (.node 1 (.leaf 117185914200769537053730) (.leaf 407894778758029067437074)))) (.node 3 (.node 1 (.leaf 241209686306628919497298) (.node 1 (.leaf 456742211927395025322418) (.leaf 488247302176814))) (.node 2 (.node 1 (.leaf 1038082862693294102) (.leaf 6003985360775282886)) (.node 1 (.leaf 4365332813592954374) (.leaf 7038854789337454854))))))))

private lemma hsAdjTree_checkSimple : checkSimpleGraph 100 hsAdjTree = true := by decide

private lemma hsAdjTree_adj_iff (u v : Fin 100) :
    (graphFromTree 100 hsAdjTree hsAdjTree_checkSimple).Adj u v ↔ hsGraph.Adj u v := by
  have hall : ∀ (a b c d : Fin 10),
      let u' : Fin 100 := ⟨10 * a.val + b.val, by omega⟩
      let v' : Fin 100 := ⟨10 * c.val + d.val, by omega⟩
      (graphFromTree 100 hsAdjTree hsAdjTree_checkSimple).Adj u' v' ↔ hsGraph.Adj u' v' := by
    decide
  have h := hall ⟨u.val / 10, by omega⟩ ⟨u.val % 10, by omega⟩
    ⟨v.val / 10, by omega⟩ ⟨v.val % 10, by omega⟩
  have hu : (⟨10 * (u.val / 10) + u.val % 10, by omega⟩ : Fin 100) = u := by
    apply Fin.ext; dsimp; omega
  have hv : (⟨10 * (v.val / 10) + v.val % 10, by omega⟩ : Fin 100) = v := by
    apply Fin.ext; dsimp; omega
  simpa only [hu, hv] using h

/-- **Upgraded Single-Copy `[[100, 20]]` Self-Orthogonal Binary CSS Quantum Storage Code on Higman–Sims:**
Constructed from 5 vertex-disjoint induced Clebsch subgraphs (`5 × 6 = 30` stabilizers) plus 10
disjoint matched-edge weight-2 stabilizers (`dim R = 40`, `S univ = 100 - 2*40 = 20`), strictly
improving the previous `[[100, 16]]` single-copy CSS code (`hs_css_single_copy_k_16`) by `+4` qubits! -/
theorem hs_css_single_copy_k_20 :
    ∃ S : Finset (Fin 100) → ℝ,
      IsQuantumEntropy S ∧ IsUnitBounded S ∧ IsQuantumStorageCode hsGraph S ∧
      S Finset.univ = 20 := by
  have hc : checkBinCSS 100 40 hsAdjTree hsCSS20RowMasks hsCSS20RowSupp
      hsCSS20Pivots hsCSS20RecCombo = true := by decide
  obtain ⟨S, hQ, hU, hC, hUniv⟩ := checkBinCSS_sound (hG := hsAdjTree_checkSimple) (by omega) hc
  have hnbr_eq : (fun v : Fin 100 => (graphFromTree 100 hsAdjTree hsAdjTree_checkSimple).neighborFinset v) =
      (fun v : Fin 100 => hsGraph.neighborFinset v) := by
    funext v; ext w
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    exact hsAdjTree_adj_iff v w
  have hC' : IsQuantumStorageCode hsGraph S := by
    unfold IsQuantumStorageCode at hC ⊢
    rwa [← hnbr_eq]
  norm_num at hUniv
  exact ⟨S, hQ, hU, hC', hUniv⟩

end GuessingNumbers
