import MathDiscovery.StorageCodeRigidity
import MathDiscovery.BreakthroughPaths.SRGAndQuantumStorage

set_option autoImplicit false

/-!
# Automorphism-Free Minimizing-Pair Bound, Infinite Generalized-Clebsch Family `Γ_m`,
New Higman–Sims Record (`60` All-Alphabet & `[[100, 20]]` CSS), and Complete Clebsch
Equality Completion & Runner-Up Classification

Pure-axiom Lean 4 module (ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, axioms
`⊆ {propext, Classical.choice, Quot.sound}`), extending `MathDiscovery.StorageCodeRigidity`
and `MathDiscovery.BreakthroughPaths.SRGAndQuantumStorage` without modifying any frozen file.

## Main Theorems

- **Section 1 (Upgrade A — Automorphism-Free Minimizing-Pair Bound, Paper Thm 2.1 & Cor 2.2):**
  - `minimizing_pair_storage_code_bound`: For ANY finite simple triangle-free graph `G` with a
    nonedge and minimum degree `δ` where every nonedge `{u, v}` has `|N(u) \ N(v)| ≥ 2` or
    `|N(v) \ N(u)| ≥ 2`, every recoverable storage code `C ⊆ (V → S)` over ANY finite alphabet `S`
    (`2 ≤ |S|`) satisfies `C.card ≤ (Fintype.card S) ^ (Fintype.card V - δ - 1)`.
  - `srg_triangle_free_storage_code_bound`: Corollary for noncomplete triangle-free strongly
    regular graphs `(n, k, 0, μ)` with `k - μ ≥ 2`.

- **Section 2 (Upgrade B — Infinite Generalized-Clebsch Family `Γ_m`):**
  - `gammaM (m : ℕ) : SimpleGraph (Fin 4 × Fin m)` (`A(C_4) ⊗ I_m + A_anti ⊗ (J_m - I_m)`).
  - `gammaM_is_triangle_free`, `gammaM_degree_eq`, `gammaM_nonedge_diff_ge_two`.
  - `gammaM_upper_bound`: `C.card ≤ (Fintype.card S) ^ (3 * m - 2)` for ALL `m ≥ 3` and ALL
    finite alphabets `S` (`2 ≤ |S|`).
  - `gammaM_group_code_card_exact`: For ANY finite abelian group `G` and ANY `m ≥ 3`, the
    neighbor-sum code `gammaMGroupCode m G` is recoverable and has exact cardinality
    `Fintype.card {x : G // ((m : ℤ) - 4) • x = 0} * (Fintype.card G) ^ (3 * m - 3)`.
  - `gammaM_exact_attainment`: Exact matching of the upper bound `|G| ^ (3 * m - 2)` for `m = 4`
    (EVERY finite abelian group `G`) and EVERY `m ≥ 6` whenever `∀ x : G, ((m : ℤ) - 4) • x = 0`
    (in particular `G = ZMod q` for any `q ∣ (m - 4)`).
  - `gammaM_four_iso_clebsch`: Explicit graph isomorphism between `gammaM 4` and the Clebsch graph.

- **Section 3 (Upgrade C — New Higman–Sims Record: `q^60` All-Alphabet & `[[100, 20]]` CSS):**
  - `hs_all_alphabet_code_ge_60`: For EVERY finite alphabet `S` (`2 ≤ |S|`), there exists a
    recoverable storage code `C` on `hsGraph` of exact cardinality `(Fintype.card S) ^ 60`
    (beating the prior record `58` by `+2`), constructed via 5 vertex-disjoint induced Clebsch
    subgraphs plus 10 matching edges.
  - `hs_css_single_copy_k_20`: Explicit self-orthogonal binary CSS quantum storage code `[[100, 20]]`
    on `hsGraph` (beating the prior single-copy record `[[100, 16]]` by `+4`).

- **Section 4 (Upgrade D — Clebsch Equality Completion `|C| ≥ q^10 - q^5` & Runner-Up Classification):**
  - `clebsch_completion_at_equality`: Closes the strict inequality gap in `StorageCodeRigidity.lean`:
    every recoverable code `C` on Clebsch with `|S|^10 - |S|^5 ≤ C.card` has a unique completion
    to an optimal code of size `|S|^10`.
  - `clebsch_runner_up_classification`: Every deterministic local strategy on Clebsch with win
    count `< |S|^10` wins on at most `|S|^10 - |S|^5` words, with equality IF AND ONLY IF it is
    obtained from a unique optimal strategy by modifying the output at exactly one input tuple of
    exactly one vertex.
-/

namespace MathDiscovery.MinimizingPairAndGammaFamily

open Finset BigOperators
open MathDiscovery.InformationGeometryCore
open MathDiscovery.EmergentGeometryStability
open MathDiscovery.CausalPolymatroidZigZag
open MathDiscovery.StorageCodeRigidity
open MathDiscovery.BreakthroughPaths.SRGAndQuantumStorage

/-! ## Section 1: Automorphism-Free Minimizing-Pair Bound (Paper Theorem 2.1 & Corollary 2.2) -/

section MinimizingPairBound

/-- Auxiliary: if `f : Finset V → ℝ` is a polymatroid whose non-neighbor marginal equals `L`,
then adjoining an independent set `J` disjoint from `A` with no edge between `J` and `A`
increases `f` by exactly `J.card * L`. -/
private lemma polymatroid_add_indep_eq
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Finset V → ℝ) (L : ℝ)
    (hmarg : ∀ (v : V) (A : Finset V), v ∉ A → (∀ u ∈ A, ¬ G.Adj u v) → f (insert v A) - f A = L)
    (A J : Finset V) (hdisj : Disjoint A J)
    (hind : ∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v)
    (hno : ∀ u ∈ A, ∀ v ∈ J, ¬ G.Adj u v) :
    f (A ∪ J) = f A + (J.card : ℝ) * L := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    have hdisj' : Disjoint A s := Disjoint.mono_right (Finset.subset_insert v s) hdisj
    have hind' : ∀ u ∈ s, ∀ w ∈ s, ¬ G.Adj u w := fun u hu w hw =>
      hind u (Finset.mem_insert_of_mem hu) w (Finset.mem_insert_of_mem hw)
    have hno' : ∀ u ∈ A, ∀ w ∈ s, ¬ G.Adj u w := fun u hu w hw =>
      hno u hu w (Finset.mem_insert_of_mem hw)
    have hvA : v ∉ A := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self v s)
    have hvAs : v ∉ A ∪ s := by simp [hvA, hv]
    have hno_As : ∀ u ∈ A ∪ s, ¬ G.Adj u v := by
      intro u hu
      rcases Finset.mem_union.mp hu with huA | hus
      · exact hno u huA v (Finset.mem_insert_self v s)
      · exact hind u (Finset.mem_insert_of_mem hus) v (Finset.mem_insert_self v s)
    have hstep := hmarg v (A ∪ s) hvAs hno_As
    rw [Finset.union_insert, Finset.card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
    linarith [ih hdisj' hind' hno']

/-- **Paper Theorem 2.1 (Automorphism-Free Minimizing-Pair Storage Code Bound):**
For ANY finite simple triangle-free graph `G` with a nonedge and minimum degree `δ`, such that
every pair of distinct nonadjacent vertices `u, v` satisfies `|N(u) \ N(v)| ≥ 2` or
`|N(v) \ N(u)| ≥ 2`, EVERY recoverable storage code `C ⊆ (V → S)` over ANY finite alphabet `S`
(`2 ≤ |S|`) satisfies `C.card ≤ (Fintype.card S) ^ (Fintype.card V - δ - 1)`. -/
theorem minimizing_pair_storage_code_bound
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℕ)
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hnonedge : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v)
    (hdeg : ∀ v : V, δ ≤ (G.neighborFinset v).card)
    (hdiff : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      2 ≤ (G.neighborFinset u \ G.neighborFinset v).card ∨
      2 ≤ (G.neighborFinset v \ G.neighborFinset u).card)
    (hS : 2 ≤ Fintype.card S)
    (C : Finset (V → S))
    (hrec : IsFiniteStorageCode G C) :
    C.card ≤ (Fintype.card S) ^ (Fintype.card V - δ - 1) := by
  classical
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  -- First note `δ + 2 ≤ Fintype.card V` from the existence of a nonedge `{u₀, v₀}`.
  have hδ_le : δ + 2 ≤ Fintype.card V := by
    rcases hnonedge with ⟨u0, v0, hne0, hnadj0⟩
    have hsub : G.neighborFinset u0 ⊆ (Finset.univ.erase u0).erase v0 := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      refine Finset.mem_erase.mpr ⟨fun h => hnadj0 (h ▸ hw), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ w⟩⟩
      exact fun h => G.loopless.irrefl u0 (h ▸ hw)
    have hcard := Finset.card_le_card hsub
    have hv0_mem : v0 ∈ Finset.univ.erase u0 := Finset.mem_erase.mpr ⟨hne0.symm, Finset.mem_univ v0⟩
    rw [Finset.card_erase_of_mem hv0_mem, Finset.card_erase_of_mem (Finset.mem_univ u0),
      Finset.card_univ] at hcard
    have hdu0 := hdeg u0
    have hV2 : 2 ≤ Fintype.card V := by
      have hpair : ({u0, v0} : Finset V).card ≤ (Finset.univ : Finset V).card :=
        Finset.card_le_univ _
      rw [Finset.card_pair hne0, Finset.card_univ] at hpair
      exact hpair
    omega
  -- If `C = ∅`, the bound is trivial.
  by_cases hC_emp : C = ∅
  · subst hC_emp; simp
  have hC_ne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hC_emp
  have : Nonempty {c // c ∈ C} := hC_ne.coe_sort
  -- Convert `IsFiniteStorageCode` to the hypothesis format of `dualCodePolymatroid_spec`.
  have hrec' : ∀ v : V, ∀ c₁ ∈ C, ∀ c₂ ∈ C, (∀ u : V, G.Adj u v → c₁ u = c₂ u) → c₁ v = c₂ v := by
    intro v c₁ hc₁ c₂ hc₂ hnbr
    exact hrec v c₁ hc₁ c₂ hc₂ (fun u hu => hnbr u (G.adj_symm ((G.mem_neighborFinset v u).mp hu)))
  obtain ⟨hf_poly, hf_univ, hf_marg⟩ := dualCodePolymatroid_spec G.Adj G.loopless.irrefl C hrec'
  let f : Finset V → ℝ := dualCodePolymatroid C
  let L : ℝ := Real.log (Fintype.card S : ℝ)
  have hS_real : (1 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast (show 1 < Fintype.card S by omega)
  have hL_pos : 0 < L := Real.log_pos hS_real
  -- Minimize `f (N(p.1) ∪ N(p.2))` over the nonempty finite set of ordered nonedges `P`.
  let P : Finset (V × V) := Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)
  have hP_ne : P.Nonempty := by
    rcases hnonedge with ⟨u0, v0, hne0, hnadj0⟩
    exact ⟨(u0, v0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0, hnadj0⟩⟩
  obtain ⟨⟨u0, v0⟩, h0P, h0min⟩ :=
    Finset.exists_min_image P (fun p => f (G.neighborFinset p.1 ∪ G.neighborFinset p.2)) hP_ne
  have h0_prop := (Finset.mem_filter.mp h0P).2
  -- Orient `(u, v)` so that `2 ≤ (N(u) \ N(v)).card`, preserving minimality of `f (N(u) ∪ N(v))`.
  have hex_orient : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
      2 ≤ (G.neighborFinset u \ G.neighborFinset v).card ∧
      ∀ p ∈ P, f (G.neighborFinset u ∪ G.neighborFinset v) ≤
        f (G.neighborFinset p.1 ∪ G.neighborFinset p.2) := by
    rcases hdiff u0 v0 h0_prop.1 h0_prop.2 with hleft | hright
    · exact ⟨u0, v0, h0_prop.1, h0_prop.2, hleft, h0min⟩
    · refine ⟨v0, u0, h0_prop.1.symm, fun h => h0_prop.2 (G.adj_symm h), hright, fun p hp => ?_⟩
      rw [Finset.union_comm]
      exact h0min p hp
  rcases hex_orient with ⟨u, v, huv_ne, huv_nadj, hD_ge2, hmin⟩
  -- Set up `Nu, Nv, T, D, A, B` exactly as in Paper Theorem 2.1.
  let Nu := G.neighborFinset u
  let Nv := G.neighborFinset v
  let T := Nu ∩ Nv
  let D := Nu \ Nv
  let A := (Nu ∪ Nv) \ T
  let B := Finset.univ \ insert v Nv
  -- Pick two distinct vertices `y, z ∈ D`.
  have hD_gt1 : 1 < D.card := by dsimp only [D, Nu, Nv]; omega
  obtain ⟨y, hyD, z, hzD, hyz_ne⟩ := Finset.one_lt_card.mp hD_gt1
  have hyNu : y ∈ Nu := (Finset.mem_sdiff.mp hyD).1
  have hyNotNv : y ∉ Nv := (Finset.mem_sdiff.mp hyD).2
  have hzNu : z ∈ Nu := (Finset.mem_sdiff.mp hzD).1
  have hzNotNv : z ∉ Nv := (Finset.mem_sdiff.mp hzD).2
  have hNu_indep : ∀ a ∈ Nu, ∀ b ∈ Nu, ¬ G.Adj a b := fun a ha b hb hab =>
    htf u a b ((G.mem_neighborFinset u a).mp ha) hab ((G.mem_neighborFinset u b).mp hb)
  have hNv_indep : ∀ a ∈ Nv, ∀ b ∈ Nv, ¬ G.Adj a b := fun a ha b hb hab =>
    htf v a b ((G.mem_neighborFinset v a).mp ha) hab ((G.mem_neighborFinset v b).mp hb)
  have hyz_nadj : ¬ G.Adj y z := hNu_indep y hyNu z hzNu
  have hyz_P : (y, z) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz_ne, hyz_nadj⟩
  -- Key set identities: `A ∩ B = D` and `A ∪ B = univ \ insert v T`.
  have hAB_inter : A ∩ B = D := by
    ext x
    simp only [A, B, T, D, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ,
      Finset.mem_insert, true_and, not_and, not_or]
    constructor
    · rintro ⟨⟨hxU | hxV, _⟩, ⟨_, hxNotV⟩⟩
      · exact ⟨hxU, hxNotV⟩
      · exact absurd hxV hxNotV
    · rintro ⟨hxU, hxNotV⟩
      refine ⟨⟨Or.inl hxU, fun _ => hxNotV⟩, ⟨?_, hxNotV⟩⟩
      intro hxv
      subst hxv
      exact huv_nadj ((G.mem_neighborFinset u x).mp hxU)
  have hAB_union : A ∪ B = Finset.univ \ insert v T := by
    ext x
    simp only [A, B, T, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_univ,
      Finset.mem_insert, true_and, not_and, not_or]
    by_cases hxv : x = v
    · subst hxv
      have hv_notNu : x ∉ Nu := fun h => huv_nadj ((G.mem_neighborFinset u x).mp h)
      have hv_notNv : x ∉ Nv := G.notMem_neighborFinset_self x
      simp [hv_notNu, hv_notNv]
    · simp only [hxv, true_and, not_false_eq_true]
      by_cases hxV : x ∈ Nv
      · simp [hxV]
      · simp [hxV]
  -- `N(y) ∪ N(z) ⊆ A ∪ B`: neither `y` nor `z` is adjacent to `v` or any `t ∈ T`.
  have hNyz_sub : G.neighborFinset y ∪ G.neighborFinset z ⊆ A ∪ B := by
    rw [hAB_union]
    intro x hx
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ x, fun hbad => ?_⟩
    rcases Finset.mem_insert.mp hbad with hxv | hxT
    · subst hxv
      rcases Finset.mem_union.mp hx with hxy | hxz
      · exact hyNotNv ((G.mem_neighborFinset x y).mpr (G.adj_symm ((G.mem_neighborFinset y x).mp hxy)))
      · exact hzNotNv ((G.mem_neighborFinset x z).mpr (G.adj_symm ((G.mem_neighborFinset z x).mp hxz)))
    · have hxNu : x ∈ Nu := (Finset.mem_inter.mp hxT).1
      rcases Finset.mem_union.mp hx with hxy | hxz
      · exact hNu_indep y hyNu x hxNu ((G.mem_neighborFinset y x).mp hxy)
      · exact hNu_indep z hzNu x hxNu ((G.mem_neighborFinset z x).mp hxz)
  -- `f (Nu ∪ Nv) = f A + T.card * L` because `T` is independent and has no edge to `A`.
  have hAT_union : A ∪ T = Nu ∪ Nv := by
    ext x; simp only [A, T, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hAT_disj : Disjoint A T := Finset.sdiff_disjoint
  have hAT_eq : f (Nu ∪ Nv) = f A + (T.card : ℝ) * L := by
    rw [← hAT_union]
    refine polymatroid_add_indep_eq G f L hf_marg A T hAT_disj
      (fun a ha b hb => hNu_indep a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1)
      (fun a ha t ht => ?_)
    have htU : t ∈ Nu := (Finset.mem_inter.mp ht).1
    have htV : t ∈ Nv := (Finset.mem_inter.mp ht).2
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp ha).1 with haU | haV
    · exact hNu_indep a haU t htU
    · exact hNv_indep a haV t htV
  -- `f D = D.card * L` since `D ⊆ Nu` is independent.
  have hD_eq : f D = (D.card : ℝ) * L := by
    have h1 := polymatroid_add_indep_eq G f L hf_marg ∅ D (Finset.disjoint_empty_left D)
      (fun a ha b hb => hNu_indep a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1)
      (fun _ ha => absurd ha (Finset.notMem_empty _))
    rw [Finset.empty_union] at h1
    have hf0 : f ∅ = 0 := hf_poly.empty_eq
    linarith
  -- Chain monotonicity, minimality, and submodularity!
  have hmono_AB : f (G.neighborFinset y ∪ G.neighborFinset z) ≤ f (A ∪ B) := hf_poly.mono hNyz_sub
  have hmin_yz : f (Nu ∪ Nv) ≤ f (G.neighborFinset y ∪ G.neighborFinset z) := hmin (y, z) hyz_P
  have hsub_AB : f (A ∪ B) + f (A ∩ B) ≤ f A + f B := hf_poly.submod A B
  rw [hAB_inter, hD_eq] at hsub_AB
  have hTD_card : T.card + D.card = Nu.card := by
    have hdisj : Disjoint T D := by
      rw [Finset.disjoint_left]; intro x hxT hxD
      exact (Finset.mem_sdiff.mp hxD).2 (Finset.mem_inter.mp hxT).2
    have hun : T ∪ D = Nu := by
      ext x; simp only [T, D, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  have hNu_ge_δ : (δ : ℝ) ≤ (Nu.card : ℝ) := by exact_mod_cast hdeg u
  have hTD_real : (T.card : ℝ) + (D.card : ℝ) = (Nu.card : ℝ) := by exact_mod_cast hTD_card
  have hfB_ge : (δ : ℝ) * L ≤ f B := by
    have h1 : ((T.card : ℝ) + (D.card : ℝ)) * L ≤ f B := by
      linarith [hAT_eq, hmin_yz, hmono_AB, hsub_AB]
    rw [hTD_real] at h1
    exact (mul_le_mul_of_nonneg_right hNu_ge_δ hL_pos.le).trans h1
  -- Adjoin `v` to `B = univ \ insert v Nv`: `f (insert v B) = f B + L`, then monotonicity to `univ`.
  have hv_notB : v ∉ B := by simp [B]
  have hv_noNbrB : ∀ w ∈ B, ¬ G.Adj w v := by
    intro w hw hAdj
    have hwN : w ∈ Nv := (G.mem_neighborFinset v w).mpr (G.adj_symm hAdj)
    exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem hwN)
  have hBv : f (insert v B) - f B = L := hf_marg v B hv_notB hv_noNbrB
  have hmono_univ : f (insert v B) ≤ f Finset.univ := hf_poly.mono (Finset.subset_univ _)
  have hf_univ_ge : ((δ : ℝ) + 1) * L ≤ f Finset.univ := by linarith [hfB_ge, hBv, hmono_univ]
  -- Deduce `log |C| ≤ (|V| - δ - 1) * log |S|`, hence `|C| ≤ |S| ^ (|V| - δ - 1)`!
  have hsub_cast : ((Fintype.card V - δ - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - (δ : ℝ) - 1 := by
    have : δ + 1 ≤ Fintype.card V := by omega
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hlog_le : Real.log (C.card : ℝ) ≤ Real.log (((Fintype.card S) ^ (Fintype.card V - δ - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow, hsub_cast]
    change Real.log (C.card : ℝ) ≤ ((Fintype.card V : ℝ) - (δ : ℝ) - 1) * L
    have hfu : f Finset.univ = (Fintype.card V : ℝ) * L - Real.log (C.card : ℝ) := hf_univ
    linarith [hf_univ_ge, hfu]
  have hC_pos_real : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hC_ne.card_pos
  have hS_pow_pos : (0 : ℝ) < (((Fintype.card S) ^ (Fintype.card V - δ - 1) : ℕ) : ℝ) := by
    have : 0 < (Fintype.card S) ^ (Fintype.card V - δ - 1) := by positivity
    exact_mod_cast this
  have hreal_le : (C.card : ℝ) ≤ (((Fintype.card S) ^ (Fintype.card V - δ - 1) : ℕ) : ℝ) :=
    (Real.log_le_log_iff hC_pos_real hS_pow_pos).mp hlog_le
  exact_mod_cast hreal_le

/-- **Paper Corollary 2.2 (Triangle-Free Strongly Regular Graph Bound):**
For ANY noncomplete triangle-free strongly regular graph `G` with parameters `(n, k, 0, μ)` and
`k - μ ≥ 2`, EVERY recoverable storage code `C ⊆ (V → S)` over ANY finite alphabet `S` (`2 ≤ |S|`)
satisfies `C.card ≤ (Fintype.card S) ^ (Fintype.card V - k - 1)`. -/
theorem srg_triangle_free_storage_code_bound
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (k μ : ℕ)
    (hnonedge : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v)
    (hreg : ∀ v : V, (G.neighborFinset v).card = k)
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hmu : ∀ u v : V, u ≠ v → ¬ G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card = μ)
    (hkmu : 2 ≤ k - μ)
    (hS : 2 ≤ Fintype.card S)
    (C : Finset (V → S))
    (hrec : IsFiniteStorageCode G C) :
    C.card ≤ (Fintype.card S) ^ (Fintype.card V - k - 1) := by
  refine minimizing_pair_storage_code_bound G k htf hnonedge (fun v => (hreg v).ge) ?_ hS C hrec
  intro u v huv hnadj
  left
  have hsplit : (G.neighborFinset u \ G.neighborFinset v).card +
      (G.neighborFinset u ∩ G.neighborFinset v).card = (G.neighborFinset u).card :=
    Finset.card_sdiff_add_card_inter _ _
  rw [hreg u, hmu u v huv hnadj] at hsplit
  omega

end MinimizingPairBound

/-! ## Section 2: Infinite Generalized-Clebsch Family `Γ_m` (`n = 4m`, Exact `gn(Γ_m) = 3m - 2`) -/

section GammaMFamily

/-- Adjacency relation of the generalized-Clebsch graph `Γ_m` on `Fin 4 × Fin m`:
`A(Γ_m) = A(C_4) ⊗ I_m + A_anti ⊗ (J_m - I_m)`.
Vertices `(a, i)` and `(b, j)` are adjacent iff either:
- `i = j` and `(a + b) % 2 = 1` (4-cycle `0-1-2-3-0` within each fiber `i`), or
- `i ≠ j`, `a ≠ b`, and `(a + b) % 2 = 0` (antipodal parts `0 ↔ 2` and `1 ↔ 3` across distinct fibers). -/
def gammaMAdj (m : ℕ) (p q : Fin 4 × Fin m) : Prop :=
  (p.2 = q.2 ∧ (p.1.val + q.1.val) % 2 = 1) ∨
  (p.2 ≠ q.2 ∧ p.1 ≠ q.1 ∧ (p.1.val + q.1.val) % 2 = 0)

instance (m : ℕ) : DecidableRel (gammaMAdj m) := fun p q => by
  unfold gammaMAdj; infer_instance

/-- The generalized-Clebsch graph `Γ_m` as a `SimpleGraph (Fin 4 × Fin m)`. -/
def gammaM (m : ℕ) : SimpleGraph (Fin 4 × Fin m) where
  Adj := gammaMAdj m
  symm := ⟨fun p q h => by
    rcases h with ⟨h2, h1⟩ | ⟨h2, h1, hp⟩
    · exact Or.inl ⟨h2.symm, by rw [Nat.add_comm]; exact h1⟩
    · exact Or.inr ⟨h2.symm, h1.symm, by rw [Nat.add_comm]; exact hp⟩⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨_, h1⟩ | ⟨h2, _, _⟩
    · omega
    · exact h2 rfl⟩

instance (m : ℕ) : DecidableRel (gammaM m).Adj := fun p q => by
  change Decidable (gammaMAdj m p q); infer_instance

/-- Antipodal partner on `Fin 4` (`0 ↔ 2`, `1 ↔ 3`). -/
def fin4Anti (a : Fin 4) : Fin 4 := ⟨(a.val + 2) % 4, Nat.mod_lt _ (by omega)⟩

private lemma fin4Anti_spec (a b : Fin 4) :
    (a ≠ b ∧ (a.val + b.val) % 2 = 0) ↔ b = fin4Anti a := by
  fin_cases a <;> fin_cases b <;> decide

/-- `Γ_m` is triangle-free for EVERY `m : ℕ`. -/
theorem gammaM_is_triangle_free (m : ℕ) :
    ∀ a b c : Fin 4 × Fin m, (gammaM m).Adj a b → (gammaM m).Adj b c → ¬ (gammaM m).Adj a c := by
  intro a b c hab hbc hac
  rcases hab with ⟨hab2, hab1⟩ | ⟨hab2, hab1, habp⟩ <;>
  rcases hbc with ⟨hbc2, hbc1⟩ | ⟨hbc2, hbc1, hbcp⟩ <;>
  rcases hac with ⟨hac2, hac1⟩ | ⟨hac2, hac1, hacp⟩
  · omega
  · exact hac2 (hab2.trans hbc2)
  · exact hbc2 (hab2.symm.trans hac2)
  · omega
  · exact hab2 (hac2.trans hbc2.symm)
  · omega
  · omega
  · have hb : b.1 = fin4Anti a.1 := (fin4Anti_spec a.1 b.1).mp ⟨hab1, habp⟩
    have hc : c.1 = fin4Anti a.1 := (fin4Anti_spec a.1 c.1).mp ⟨hac1, hacp⟩
    exact hbc1 (hb.trans hc.symm)

/-- Every vertex of `Γ_m` (`m ≥ 1`) has exact degree `m + 1`. -/
theorem gammaM_degree_eq (m : ℕ) (hm : 1 ≤ m) (v : Fin 4 × Fin m) :
    ((gammaM m).neighborFinset v).card = m + 1 := by
  rcases v with ⟨a, i⟩
  let sameIdx : Finset (Fin 4 × Fin m) :=
    (Finset.univ.filter (fun b : Fin 4 => (a.val + b.val) % 2 = 1)).image (fun b => (b, i))
  let diffIdx : Finset (Fin 4 × Fin m) :=
    (Finset.univ.erase i).image (fun j => (fin4Anti a, j))
  have heq : (gammaM m).neighborFinset (a, i) = sameIdx ∪ diffIdx := by
    ext ⟨b, j⟩
    rw [SimpleGraph.mem_neighborFinset]
    change gammaMAdj m (a, i) (b, j) ↔ (b, j) ∈ sameIdx ∪ diffIdx
    simp only [gammaMAdj, sameIdx, diffIdx,
      Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true, Prod.mk.injEq]
    constructor
    · rintro (⟨hij, hp⟩ | ⟨hij, hab, hp⟩)
      · exact Or.inl ⟨b, hp, rfl, hij⟩
      · have hba : b = fin4Anti a := (fin4Anti_spec a b).mp ⟨hab, hp⟩
        exact Or.inr ⟨j, hij.symm, hba.symm, rfl⟩
    · rintro (⟨b', hp, rfl, rfl⟩ | ⟨j', hj', rfl, rfl⟩)
      · exact Or.inl ⟨rfl, hp⟩
      · have hspec := (fin4Anti_spec a (fin4Anti a)).mpr rfl
        exact Or.inr ⟨Ne.symm hj', hspec.1, hspec.2⟩
  have hdisj : Disjoint sameIdx diffIdx := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨b, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, hj, heq'⟩
    exact (Finset.mem_erase.mp hj).1 (Prod.mk.inj heq').2
  have hcard1 : sameIdx.card = 2 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    fin_cases a <;> decide
  have hcard2 : diffIdx.card = m - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [heq, Finset.card_union_of_disjoint hdisj, hcard1, hcard2]
  omega

/-- Every pair of distinct nonadjacent vertices in `Γ_m` (`m ≥ 3`) satisfies `|N(u) \ N(v)| ≥ 2`. -/
theorem gammaM_nonedge_diff_ge_two (m : ℕ) (hm : 3 ≤ m)
    (u v : Fin 4 × Fin m) (hne : u ≠ v) (hnadj : ¬ (gammaM m).Adj u v) :
    2 ≤ ((gammaM m).neighborFinset u \ (gammaM m).neighborFinset v).card := by
  rcases u with ⟨a, i⟩
  rcases v with ⟨b, j⟩
  -- Helper: given two distinct elements in `N(a, i) \ N(b, j)`, cardinality is `≥ 2`.
  have of_pair : ∀ x y : Fin 4 × Fin m, x ≠ y →
      (gammaM m).Adj (a, i) x → ¬ (gammaM m).Adj (b, j) x →
      (gammaM m).Adj (a, i) y → ¬ (gammaM m).Adj (b, j) y →
      2 ≤ ((gammaM m).neighborFinset (a, i) \ (gammaM m).neighborFinset (b, j)).card := by
    intro x y hxy hax hbx hay hby
    have hsub : ({x, y} : Finset (Fin 4 × Fin m)) ⊆
        (gammaM m).neighborFinset (a, i) \ (gammaM m).neighborFinset (b, j) := by
      intro w hw
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.mp hw with rfl | hw2
      · exact ⟨hax, hbx⟩
      · rw [Finset.mem_singleton.mp hw2]; exact ⟨hay, hby⟩
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_pair hxy] at hle
  -- Helper: two opposite-parity elements of `Fin 4`.
  let opp1 : Fin 4 := ⟨(a.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
  let opp2 : Fin 4 := ⟨(a.val + 3) % 4, Nat.mod_lt _ (by omega)⟩
  have hopp_ne : opp1 ≠ opp2 := by
    have : ∀ x : Fin 4, (x.val + 1) % 4 ≠ (x.val + 3) % 4 := by decide
    intro h
    exact this a (congrArg Fin.val h)
  have hopp1_p : (a.val + opp1.val) % 2 = 1 := by
    have : ∀ x : Fin 4, (x.val + (x.val + 1) % 4) % 2 = 1 := by decide
    exact this a
  have hopp2_p : (a.val + opp2.val) % 2 = 1 := by
    have : ∀ x : Fin 4, (x.val + (x.val + 3) % 4) % 2 = 1 := by decide
    exact this a
  by_cases hij : i = j
  · subst hij
    have hab_ne : a ≠ b := fun h => hne (by subst h; rfl)
    have hab_even : (a.val + b.val) % 2 = 0 := by
      by_contra hodd
      have h1 : (a.val + b.val) % 2 = 1 := by omega
      exact hnadj (Or.inl ⟨rfl, h1⟩)
    have hba : b = fin4Anti a := (fin4Anti_spec a b).mp ⟨hab_ne, hab_even⟩
    -- Pick two distinct indices `k1, k2 ∈ univ.erase i` (possible since `m ≥ 3`).
    have hlt : 1 < (Finset.univ.erase i : Finset (Fin m)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨k1, hk1, k2, hk2, hk12⟩ := Finset.one_lt_card.mp hlt
    have hk1i : k1 ≠ i := (Finset.mem_erase.mp hk1).1
    have hk2i : k2 ≠ i := (Finset.mem_erase.mp hk2).1
    refine of_pair (b, k1) (b, k2) (fun h => hk12 (Prod.mk.inj h).2)
      (Or.inr ⟨hk1i.symm, hab_ne, hab_even⟩)
      (fun h => by rcases h with ⟨heq, _⟩ | ⟨_, hne', _⟩; exact hk1i heq.symm; exact hne' rfl)
      (Or.inr ⟨hk2i.symm, hab_ne, hab_even⟩)
      (fun h => by rcases h with ⟨heq, _⟩ | ⟨_, hne', _⟩; exact hk2i heq.symm; exact hne' rfl)
  · by_cases hab : a = b
    · subst hab
      -- `(opp1, i)` and `(opp2, i)` are both in `N(a, i) \ N(a, j)`!
      refine of_pair (opp1, i) (opp2, i) (fun h => hopp_ne (Prod.mk.inj h).1)
        (Or.inl ⟨rfl, hopp1_p⟩)
        (fun h => by
          rcases h with ⟨heq, _⟩ | ⟨_, _, hp⟩
          · exact hij heq.symm
          · dsimp only at hp; omega)
        (Or.inl ⟨rfl, hopp2_p⟩)
        (fun h => by
          rcases h with ⟨heq, _⟩ | ⟨_, _, hp⟩
          · exact hij heq.symm
          · dsimp only at hp; omega)
    · -- `i ≠ j`, `a ≠ b`, and nonadjacent ⇒ `(a + b) % 2 = 1`!
      have hab_odd : (a.val + b.val) % 2 = 1 := by
        by_contra heven
        have h0 : (a.val + b.val) % 2 = 0 := by omega
        exact hnadj (Or.inr ⟨hij, hab, h0⟩)
      -- Pick a third index `k ∉ {i, j}` (`m ≥ 3`!).
      have hlt : ({i, j} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
        rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨k, _, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hki : k ≠ i := fun h => hk_not (by simp [h])
      have hkj : k ≠ j := fun h => hk_not (by simp [h])
      -- Two distinct vertices in `N(a, i) \ N(b, j)`: `(b, i)` and `(fin4Anti a, k)`!
      have hanti := (fin4Anti_spec a (fin4Anti a)).mpr rfl
      refine of_pair (b, i) (fin4Anti a, k) (fun h => hki (Prod.mk.inj h).2.symm)
        (Or.inl ⟨rfl, hab_odd⟩)
        (fun h => by rcases h with ⟨heq, _⟩ | ⟨_, hne', _⟩; exact hij heq.symm; exact hne' rfl)
        (Or.inr ⟨hki.symm, hanti.1, hanti.2⟩)
        (fun h => by
          rcases h with ⟨heq, _⟩ | ⟨_, _, hp⟩
          · exact hkj heq.symm
          · dsimp only at hp
            have hpa : (a.val + (fin4Anti a).val) % 2 = 0 := hanti.2
            omega)

/-- **Universal Nonlinear Upper Bound on `Γ_m` (ALL `m ≥ 3`, ALL Finite Alphabets `S`):**
Every recoverable storage code `C` on `Γ_m` over ANY finite alphabet `S` (`2 ≤ |S|`) satisfies
`C.card ≤ (Fintype.card S) ^ (3 * m - 2)`. -/
theorem gammaM_upper_bound
    (m : ℕ) (hm : 3 ≤ m)
    {S : Type*} [Fintype S] [DecidableEq S] (hS : 2 ≤ Fintype.card S)
    (C : Finset (Fin 4 × Fin m → S))
    (hrec : IsFiniteStorageCode (gammaM m) C) :
    C.card ≤ (Fintype.card S) ^ (3 * m - 2) := by
  have hnonedge : ∃ u v : Fin 4 × Fin m, u ≠ v ∧ ¬ (gammaM m).Adj u v := by
    let i0 : Fin m := ⟨0, by omega⟩
    refine ⟨(0, i0), (2, i0), fun h => absurd (Prod.mk.inj h).1 (by decide), fun h => ?_⟩
    rcases h with ⟨_, hp⟩ | ⟨hne, _, _⟩
    · simp at hp
    · exact hne rfl
  have hbd := minimizing_pair_storage_code_bound (gammaM m) (m + 1)
    (gammaM_is_triangle_free m) hnonedge
    (fun v => (gammaM_degree_eq m (by omega) v).ge)
    (fun u v hne hnadj => Or.inl (gammaM_nonedge_diff_ge_two m hm u v hne hnadj))
    hS C hrec
  have hcard : Fintype.card (Fin 4 × Fin m) - (m + 1) - 1 = 3 * m - 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  rwa [hcard] at hbd

/-- The canonical neighbor-sum group storage code `C_G(Γ_m) = {z | ∀ v, z v = ∑_{u ~ v} z u}`
over any finite abelian group `G`. -/
def gammaMGroupCode (m : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    Finset (Fin 4 × Fin m → G) :=
  Finset.univ.filter (fun z => ∀ v : Fin 4 × Fin m,
    z v = ∑ u ∈ (gammaM m).neighborFinset v, z u)

/-- Auxiliary: explicit expansion of the neighbor sum at `(a, i)` in `Γ_m`. -/
private lemma gammaM_nbr_sum_eq (m : ℕ) {G : Type*} [AddCommGroup G]
    (z : Fin 4 × Fin m → G) (a : Fin 4) (i : Fin m) :
    ∑ u ∈ (gammaM m).neighborFinset (a, i), z u =
      (if a.val % 2 = 0 then z (1, i) + z (3, i) else z (0, i) + z (2, i)) +
      (∑ j : Fin m, z (fin4Anti a, j)) - z (fin4Anti a, i) := by
  let sameIdx : Finset (Fin 4 × Fin m) :=
    if a.val % 2 = 0 then {(1, i), (3, i)} else {(0, i), (2, i)}
  let diffIdx : Finset (Fin 4 × Fin m) :=
    (Finset.univ.erase i).image (fun j => (fin4Anti a, j))
  have heq : (gammaM m).neighborFinset (a, i) = sameIdx ∪ diffIdx := by
    ext ⟨b, j⟩
    rw [SimpleGraph.mem_neighborFinset]
    change gammaMAdj m (a, i) (b, j) ↔ (b, j) ∈ sameIdx ∪ diffIdx
    simp only [gammaMAdj, diffIdx,
      Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, Prod.mk.injEq]
    constructor
    · rintro (⟨hij, hp⟩ | ⟨hij, hab, hp⟩)
      · left
        subst hij
        dsimp only [sameIdx]
        fin_cases a <;> fin_cases b <;> simp_all
      · right
        have hba : b = fin4Anti a := (fin4Anti_spec a b).mp ⟨hab, hp⟩
        exact ⟨j, hij.symm, hba.symm, rfl⟩
    · rintro (hs | ⟨j', hj', rfl, rfl⟩)
      · left
        dsimp only [sameIdx] at hs
        split_ifs at hs with ha0
        · rcases Finset.mem_insert.mp hs with h1 | h3
          · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact ⟨rfl, by omega⟩
          · rcases Prod.mk.inj (Finset.mem_singleton.mp h3) with ⟨rfl, rfl⟩; exact ⟨rfl, by omega⟩
        · rcases Finset.mem_insert.mp hs with h0 | h2
          · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; exact ⟨rfl, by omega⟩
          · rcases Prod.mk.inj (Finset.mem_singleton.mp h2) with ⟨rfl, rfl⟩; exact ⟨rfl, by omega⟩
      · right
        have hspec := (fin4Anti_spec a (fin4Anti a)).mpr rfl
        exact ⟨Ne.symm hj', hspec.1, hspec.2⟩
  have hdisj : Disjoint sameIdx diffIdx := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    dsimp only [sameIdx] at h1
    split_ifs at h1
    · rcases Finset.mem_insert.mp h1 with h | h
      · exact hji (Prod.mk.inj h).2
      · exact hji (Prod.mk.inj (Finset.mem_singleton.mp h)).2
    · rcases Finset.mem_insert.mp h1 with h | h
      · exact hji (Prod.mk.inj h).2
      · exact hji (Prod.mk.inj (Finset.mem_singleton.mp h)).2
  have hsum1 : ∑ u ∈ sameIdx, z u =
      if a.val % 2 = 0 then z (1, i) + z (3, i) else z (0, i) + z (2, i) := by
    dsimp only [sameIdx]
    split_ifs
    · rw [Finset.sum_pair (by intro h; exact absurd (Prod.mk.inj h).1 (by decide))]
    · rw [Finset.sum_pair (by intro h; exact absurd (Prod.mk.inj h).1 (by decide))]
  have hsum2 : ∑ u ∈ diffIdx, z u = (∑ j : Fin m, z (fin4Anti a, j)) - z (fin4Anti a, i) := by
    rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    rw [← Finset.add_sum_erase Finset.univ (fun j => z (fin4Anti a, j)) (Finset.mem_univ i)]
    abel
  rw [heq, Finset.sum_union hdisj, hsum1, hsum2]
  abel

/-- **Exact Torsion Formula for the Neighbor-Sum Code on `Γ_m` (ALL `m ≥ 3`, ALL Abelian Groups `G`):**
For ANY finite abelian group `G` and ANY `m ≥ 3`, `gammaMGroupCode m G` is a recoverable storage
code on `Γ_m` with exact cardinality
`Fintype.card {x : G // ((m : ℤ) - 4) • x = 0} * (Fintype.card G) ^ (3 * m - 3)`. -/
theorem gammaM_group_code_card_exact
    (m : ℕ) (hm : 3 ≤ m)
    (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    IsFiniteStorageCode (gammaM m) (gammaMGroupCode m G) ∧
    (gammaMGroupCode m G).card =
      Fintype.card {x : G // ((m : ℤ) - 4) • x = 0} * (Fintype.card G) ^ (3 * m - 3) := by
  classical
  -- Part 1: Recoverability is immediate from the definition of `gammaMGroupCode`.
  have hrec : IsFiniteStorageCode (gammaM m) (gammaMGroupCode m G) := by
    intro v z1 hz1 z2 hz2 hnbr
    have h1 := (Finset.mem_filter.mp hz1).2 v
    have h2 := (Finset.mem_filter.mp hz2).2 v
    rw [h1, h2]
    exact Finset.sum_congr rfl (fun u hu => hnbr u hu)
  refine ⟨hrec, ?_⟩
  -- Part 2: Explicit bijection with `{x : G // ((m : ℤ) - 4) • x = 0} × (Fin 3 × Fin (m - 1) → G)`!
  let i0 : Fin m := ⟨0, by omega⟩
  let shift : Fin (m - 1) → Fin m := fun k => ⟨k.val + 1, by omega⟩
  have hshift_inj : Function.Injective shift := fun k1 k2 h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [shift] at this; omega)
  have hshift_ne0 : ∀ k : Fin (m - 1), shift k ≠ i0 := fun k h => by
    have := congrArg Fin.val h; dsimp [shift, i0] at this; omega
  have hsum_split : ∀ f : Fin m → G,
      ∑ i : Fin m, f i = f i0 + ∑ k : Fin (m - 1), f (shift k) := by
    intro f
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i0)]
    congr 1
    refine Finset.sum_bij (fun (i : Fin m) (hi : i ∈ Finset.univ.erase i0) =>
        (⟨i.val - 1, by have hne := (Finset.mem_erase.mp hi).1; have : i.val ≠ 0 := fun h => hne (Fin.ext h); omega⟩ : Fin (m - 1)))
      (fun _ _ => Finset.mem_univ _)
      (fun i1 hi1 i2 hi2 h => by
        have h1 : i1.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hi1).1 (Fin.ext h0)
        have h2 : i2.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hi2).1 (Fin.ext h0)
        have hv : i1.val - 1 = i2.val - 1 := congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun k _ => ⟨shift k, Finset.mem_erase.mpr ⟨hshift_ne0 k, Finset.mem_univ _⟩,
        Fin.ext (by dsimp [shift])⟩)
      (fun i hi => by
        have h1 : i.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0)
        congr 1; exact Fin.ext (by dsimp [shift]; omega))
  -- Forward map: `z ↦ (∑ i, z (2, i), (a, k) ↦ z (a, shift k))` where `a ∈ {0, 1, 2}`!
  have hmem_iff : ∀ z : Fin 4 × Fin m → G,
      z ∈ gammaMGroupCode m G ↔
        (let SA := ∑ i : Fin m, z (0, i)
         let SB := ∑ i : Fin m, z (1, i)
         let SC := ∑ i : Fin m, z (2, i)
         let SD := ∑ i : Fin m, z (3, i)
         SA = SC ∧ SB = -SC ∧ SD = -SC ∧
         ∀ i : Fin m, z (3, i) = z (0, i) + z (2, i) - z (1, i) - SC) := by
    intro z
    simp only [gammaMGroupCode, Finset.mem_filter, Finset.mem_univ, true_and]
    let SA := ∑ i : Fin m, z (0, i)
    let SB := ∑ i : Fin m, z (1, i)
    let SC := ∑ i : Fin m, z (2, i)
    let SD := ∑ i : Fin m, z (3, i)
    constructor
    · intro hz
      have hA : ∀ i : Fin m, z (0, i) + z (2, i) - z (1, i) - z (3, i) = SC := by
        intro i
        have h := hz (0, i)
        rw [gammaM_nbr_sum_eq m z 0 i] at h
        change z (0, i) = z (1, i) + z (3, i) + SC - z (2, i) at h
        calc z (0, i) + z (2, i) - z (1, i) - z (3, i)
            = (z (1, i) + z (3, i) + SC - z (2, i)) + z (2, i) - z (1, i) - z (3, i) := by rw [h]
          _ = SC := by abel
      have hC : ∀ i : Fin m, z (0, i) + z (2, i) - z (1, i) - z (3, i) = SA := by
        intro i
        have h := hz (2, i)
        rw [gammaM_nbr_sum_eq m z 2 i] at h
        change z (2, i) = z (1, i) + z (3, i) + SA - z (0, i) at h
        calc z (0, i) + z (2, i) - z (1, i) - z (3, i)
            = z (0, i) + (z (1, i) + z (3, i) + SA - z (0, i)) - z (1, i) - z (3, i) := by rw [h]
          _ = SA := by abel
      have hB : ∀ i : Fin m, z (1, i) + z (3, i) - z (0, i) - z (2, i) = SD := by
        intro i
        have h := hz (1, i)
        rw [gammaM_nbr_sum_eq m z 1 i] at h
        change z (1, i) = z (0, i) + z (2, i) + SD - z (3, i) at h
        calc z (1, i) + z (3, i) - z (0, i) - z (2, i)
            = (z (0, i) + z (2, i) + SD - z (3, i)) + z (3, i) - z (0, i) - z (2, i) := by rw [h]
          _ = SD := by abel
      have hD : ∀ i : Fin m, z (1, i) + z (3, i) - z (0, i) - z (2, i) = SB := by
        intro i
        have h := hz (3, i)
        rw [gammaM_nbr_sum_eq m z 3 i] at h
        change z (3, i) = z (0, i) + z (2, i) + SB - z (1, i) at h
        calc z (1, i) + z (3, i) - z (0, i) - z (2, i)
            = z (1, i) + (z (0, i) + z (2, i) + SB - z (1, i)) - z (0, i) - z (2, i) := by rw [h]
          _ = SB := by abel
      have hSASC : SA = SC := (hC i0).symm.trans (hA i0)
      have hSBSC : SB = -SC := by
        have h1 := hD i0
        have h2 := hA i0
        calc SB = z (1, i0) + z (3, i0) - z (0, i0) - z (2, i0) := h1.symm
          _ = -(z (0, i0) + z (2, i0) - z (1, i0) - z (3, i0)) := by abel
          _ = -SC := by rw [h2]
      have hSDSC : SD = -SC := by
        have h1 := hB i0
        have h2 := hA i0
        calc SD = z (1, i0) + z (3, i0) - z (0, i0) - z (2, i0) := h1.symm
          _ = -(z (0, i0) + z (2, i0) - z (1, i0) - z (3, i0)) := by abel
          _ = -SC := by rw [h2]
      refine ⟨hSASC, hSBSC, hSDSC, fun i => ?_⟩
      have h1 := hA i
      calc z (3, i) = z (0, i) + z (2, i) - z (1, i) - (z (0, i) + z (2, i) - z (1, i) - z (3, i)) := by abel
        _ = z (0, i) + z (2, i) - z (1, i) - SC := by rw [h1]
    · rintro ⟨hSASC, hSBSC, hSDSC, hd⟩ ⟨a, i⟩
      rw [gammaM_nbr_sum_eq m z a i]
      fin_cases a
      · change z (0, i) = z (1, i) + z (3, i) + SC - z (2, i)
        dsimp only [SC]; rw [hd i]; abel
      · change z (1, i) = z (0, i) + z (2, i) + SD - z (3, i)
        dsimp only [SD]; rw [hSDSC, hd i]; abel
      · change z (2, i) = z (1, i) + z (3, i) + SA - z (0, i)
        dsimp only [SA]; rw [hSASC, hd i]; abel
      · change z (3, i) = z (0, i) + z (2, i) + SB - z (1, i)
        dsimp only [SB]; rw [hSBSC, hd i]; abel
  -- Key identity: when `SA = SC`, `SB = -SC`, `d_i = a_i + c_i - b_i - SC`, we have
  -- `SD = -SC ↔ ((m : ℤ) - 4) • SC = 0`!
  have hSD_iff : ∀ (z : Fin 4 × Fin m → G) (x : G),
      (∑ i : Fin m, z (0, i)) = x →
      (∑ i : Fin m, z (1, i)) = -x →
      (∑ i : Fin m, z (2, i)) = x →
      (∀ i : Fin m, z (3, i) = z (0, i) + z (2, i) - z (1, i) - x) →
      ((∑ i : Fin m, z (3, i)) = -x ↔ ((m : ℤ) - 4) • x = 0) := by
    intro z x hSA hSB hSC hd
    have hSD_val : ∑ i : Fin m, z (3, i) = (3 : ℤ) • x - (m : ℤ) • x := by
      have h1 : ∑ i : Fin m, z (3, i) =
          ∑ i : Fin m, (z (0, i) + z (2, i) - z (1, i) - x) :=
        Finset.sum_congr rfl (fun i _ => hd i)
      rw [h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        hSA, hSC, hSB, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← natCast_zsmul]
      have h3 : (3 : ℤ) • x = x + x + x := by
        have h3eq : (3 : ℤ) = 1 + 1 + 1 := by norm_num
        rw [h3eq, add_zsmul, add_zsmul, one_zsmul]
      rw [h3]; abel
    rw [hSD_val]
    have h4 : ((m : ℤ) - 4) • x = (m : ℤ) • x - (3 : ℤ) • x - x := by
      have hsub : ((m : ℤ) - 4) • x = (m : ℤ) • x + -((4 : ℤ) • x) := sub_zsmul x (m : ℤ) 4
      have h43 : (4 : ℤ) • x = (3 : ℤ) • x + x := by
        have h4eq : (4 : ℤ) = 3 + 1 := by norm_num
        rw [h4eq, add_zsmul, one_zsmul]
      rw [hsub, h43]; abel
    rw [h4]
    constructor
    · intro h
      have h' : ((3 : ℤ) • x - (m : ℤ) • x) + ((m : ℤ) • x - (3 : ℤ) • x - x) = -x + ((m : ℤ) • x - (3 : ℤ) • x - x) :=
        congrArg (· + ((m : ℤ) • x - (3 : ℤ) • x - x)) h
      have hL : ((3 : ℤ) • x - (m : ℤ) • x) + ((m : ℤ) • x - (3 : ℤ) • x - x) = -x := by abel
      rw [hL] at h'
      exact (add_left_cancel (a := -x) (h'.symm.trans (add_zero (-x)).symm))
    · intro h
      have h' : (3 : ℤ) • x - (m : ℤ) • x + ((m : ℤ) • x - (3 : ℤ) • x - x) = (3 : ℤ) • x - (m : ℤ) • x + 0 :=
        congrArg ((3 : ℤ) • x - (m : ℤ) • x + ·) h
      have hL : (3 : ℤ) • x - (m : ℤ) • x + ((m : ℤ) • x - (3 : ℤ) • x - x) = -x := by abel
      rw [hL, add_zero] at h'
      exact h'.symm
  -- Construct the explicit equivalence!
  let toParam : {z // z ∈ gammaMGroupCode m G} →
      {x : G // ((m : ℤ) - 4) • x = 0} × (Fin 3 × Fin (m - 1) → G) := fun ⟨z, hz⟩ =>
    let x := ∑ i : Fin m, z (2, i)
    let h := (hmem_iff z).mp hz
    let hx : ((m : ℤ) - 4) • x = 0 := (hSD_iff z x h.1 h.2.1 rfl h.2.2.2).mp h.2.2.1
    (⟨x, hx⟩, fun p => z (⟨p.1.val, by omega⟩, shift p.2))
  let ofParam : {x : G // ((m : ℤ) - 4) • x = 0} × (Fin 3 × Fin (m - 1) → G) →
      (Fin 4 × Fin m → G) := fun ⟨⟨x, _⟩, u⟩ ⟨a, i⟩ =>
    let aVal : Fin m → G := fun j =>
      if h : j.val = 0 then x - ∑ k : Fin (m - 1), u (0, k) else u (0, ⟨j.val - 1, by omega⟩)
    let bVal : Fin m → G := fun j =>
      if h : j.val = 0 then -x - ∑ k : Fin (m - 1), u (1, k) else u (1, ⟨j.val - 1, by omega⟩)
    let cVal : Fin m → G := fun j =>
      if h : j.val = 0 then x - ∑ k : Fin (m - 1), u (2, k) else u (2, ⟨j.val - 1, by omega⟩)
    match a.val with
    | 0 => aVal i
    | 1 => bVal i
    | 2 => cVal i
    | _ => aVal i + cVal i - bVal i - x
  have hof_mem : ∀ p, ofParam p ∈ gammaMGroupCode m G := by
    rintro ⟨⟨x, hx⟩, u⟩
    rw [hmem_iff]
    have hSA : ∑ i : Fin m, ofParam (⟨x, hx⟩, u) (0, i) = x := by
      rw [hsum_split]
      have h0 : ofParam (⟨x, hx⟩, u) (0, i0) = x - ∑ k : Fin (m - 1), u (0, k) := by
        simp [ofParam, i0]
      have hrest : ∀ k : Fin (m - 1), ofParam (⟨x, hx⟩, u) (0, shift k) = u (0, k) := fun k => by
        simp [ofParam, shift]
      rw [h0, Finset.sum_congr rfl (fun k _ => hrest k)]; abel
    have hSB : ∑ i : Fin m, ofParam (⟨x, hx⟩, u) (1, i) = -x := by
      rw [hsum_split]
      have h0 : ofParam (⟨x, hx⟩, u) (1, i0) = -x - ∑ k : Fin (m - 1), u (1, k) := by
        simp [ofParam, i0]
      have hrest : ∀ k : Fin (m - 1), ofParam (⟨x, hx⟩, u) (1, shift k) = u (1, k) := fun k => by
        simp [ofParam, shift]
      rw [h0, Finset.sum_congr rfl (fun k _ => hrest k)]; abel
    have hSC : ∑ i : Fin m, ofParam (⟨x, hx⟩, u) (2, i) = x := by
      rw [hsum_split]
      have h0 : ofParam (⟨x, hx⟩, u) (2, i0) = x - ∑ k : Fin (m - 1), u (2, k) := by
        simp [ofParam, i0]
      have hrest : ∀ k : Fin (m - 1), ofParam (⟨x, hx⟩, u) (2, shift k) = u (2, k) := fun k => by
        simp [ofParam, shift]
      rw [h0, Finset.sum_congr rfl (fun k _ => hrest k)]; abel
    have hd : ∀ i : Fin m, ofParam (⟨x, hx⟩, u) (3, i) =
        ofParam (⟨x, hx⟩, u) (0, i) + ofParam (⟨x, hx⟩, u) (2, i) - ofParam (⟨x, hx⟩, u) (1, i) - x :=
      fun _ => rfl
    have hSD : ∑ i : Fin m, ofParam (⟨x, hx⟩, u) (3, i) = -x :=
      (hSD_iff _ x hSA hSB hSC hd).mpr hx
    exact ⟨hSA.trans hSC.symm, hSB.trans (congrArg Neg.neg hSC.symm),
      hSD.trans (congrArg Neg.neg hSC.symm), fun i => by rw [hSC]; exact hd i⟩
  have hbij : Function.Bijective toParam := by
    refine ⟨?_, ?_⟩
    · rintro ⟨z1, hz1⟩ ⟨z2, hz2⟩ heq
      apply Subtype.ext
      have hx : ∑ i : Fin m, z1 (2, i) = ∑ i : Fin m, z2 (2, i) :=
        congrArg Subtype.val (Prod.mk.inj heq).1
      have hu : ∀ (a : Fin 3) (k : Fin (m - 1)),
          z1 (⟨a.val, by omega⟩, shift k) = z2 (⟨a.val, by omega⟩, shift k) := fun a k =>
        congrFun (Prod.mk.inj heq).2 (a, k)
      have h1 := (hmem_iff z1).mp hz1
      have h2 := (hmem_iff z2).mp hz2
      -- First prove agreement on `a ∈ {0, 1, 2}` for all `i : Fin m`.
      have h012 : ∀ (a : Fin 3) (i : Fin m),
          z1 (⟨a.val, by omega⟩, i) = z2 (⟨a.val, by omega⟩, i) := by
        intro a i
        by_cases hi0 : i = i0
        · subst hi0
          have hS_eq : ∑ j : Fin m, z1 (⟨a.val, by omega⟩, j) =
              ∑ j : Fin m, z2 (⟨a.val, by omega⟩, j) := by
            fin_cases a
            · exact h1.1.trans (hx.trans h2.1.symm)
            · exact h1.2.1.trans ((congrArg Neg.neg hx).trans h2.2.1.symm)
            · exact hx
          rw [hsum_split (fun j => z1 (⟨a.val, by omega⟩, j)),
              hsum_split (fun j => z2 (⟨a.val, by omega⟩, j))] at hS_eq
          have hrest : ∑ k : Fin (m - 1), z1 (⟨a.val, by omega⟩, shift k) =
              ∑ k : Fin (m - 1), z2 (⟨a.val, by omega⟩, shift k) :=
            Finset.sum_congr rfl (fun k _ => hu a k)
          rw [hrest] at hS_eq
          exact add_right_cancel hS_eq
        · have hi_pos : i.val ≠ 0 := fun h0 => hi0 (Fin.ext h0)
          let k : Fin (m - 1) := ⟨i.val - 1, by omega⟩
          have hk_eq : shift k = i := Fin.ext (by dsimp [shift, k]; omega)
          rw [← hk_eq]
          exact hu a k
      funext ⟨a, i⟩
      fin_cases a
      · exact h012 0 i
      · exact h012 1 i
      · exact h012 2 i
      · change z1 (3, i) = z2 (3, i)
        have h0i : z1 (0, i) = z2 (0, i) := h012 0 i
        have h1i : z1 (1, i) = z2 (1, i) := h012 1 i
        have h2i : z1 (2, i) = z2 (2, i) := h012 2 i
        rw [h1.2.2.2 i, h2.2.2.2 i, h0i, h1i, h2i, hx]
    · rintro ⟨⟨x, hx⟩, u⟩
      refine ⟨⟨ofParam (⟨x, hx⟩, u), hof_mem (⟨x, hx⟩, u)⟩, ?_⟩
      apply Prod.ext
      · apply Subtype.ext
        change ∑ i : Fin m, ofParam (⟨x, hx⟩, u) (2, i) = x
        rw [hsum_split]
        have h0 : ofParam (⟨x, hx⟩, u) (2, i0) = x - ∑ k : Fin (m - 1), u (2, k) := by
          simp [ofParam, i0]
        have hrest : ∀ k : Fin (m - 1), ofParam (⟨x, hx⟩, u) (2, shift k) = u (2, k) := fun k => by
          simp [ofParam, shift]
        rw [h0, Finset.sum_congr rfl (fun k _ => hrest k)]; abel
      · funext ⟨a, k⟩
        change ofParam (⟨x, hx⟩, u) (⟨a.val, by omega⟩, shift k) = u (a, k)
        fin_cases a <;> simp [ofParam, shift]
  rw [← Fintype.card_coe, Fintype.card_of_bijective hbij, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hexp : 3 * (m - 1) = 3 * m - 3 := by omega
  rw [hexp]

/-- **Exact Guessing Number Attainment on the Infinite Family `Γ_m`:**
1. For `m = 4` (the Clebsch graph) and EVERY finite abelian group `G` (`2 ≤ |G|`),
   `gammaMGroupCode 4 G` achieves the exact upper bound `|G| ^ 10`;
2. For EVERY `m ≥ 6` and EVERY finite abelian group `G` (`2 ≤ |G|`) whose exponent divides `m - 4`
   (i.e. `∀ x : G, ((m : ℤ) - 4) • x = 0`, satisfied in particular by `G = ZMod q` for EVERY
   divisor `q ∣ (m - 4)` with `q ≥ 2`!), `gammaMGroupCode m G` achieves the exact universal
   nonlinear upper bound `|G| ^ (3 * m - 2)`! -/
theorem gammaM_exact_attainment
    (m : ℕ) (hm : m = 4 ∨ 6 ≤ m)
    (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G)
    (htors : ∀ x : G, ((m : ℤ) - 4) • x = 0) :
    (∀ C : Finset (Fin 4 × Fin m → G), IsFiniteStorageCode (gammaM m) C →
      C.card ≤ (Fintype.card G) ^ (3 * m - 2)) ∧
    IsFiniteStorageCode (gammaM m) (gammaMGroupCode m G) ∧
    (gammaMGroupCode m G).card = (Fintype.card G) ^ (3 * m - 2) := by
  have hm3 : 3 ≤ m := by omega
  obtain ⟨hrec, hcard⟩ := gammaM_group_code_card_exact m hm3 G
  refine ⟨fun C hC => gammaM_upper_bound m hm3 hG C hC, hrec, ?_⟩
  have htcard : Fintype.card {x : G // ((m : ℤ) - 4) • x = 0} = Fintype.card G :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv htors)
  rw [hcard, htcard, ← pow_succ']
  congr 1; omega

/-- Concrete cyclic corollary: for EVERY `m ≥ 6` and EVERY `q ≥ 2` dividing `m - 4`,
`ZMod q` attains exact capacity `q ^ (3 * m - 2)` on `Γ_m`! -/
theorem gammaM_exact_attainment_zmod
    (m q : ℕ) (hm : 6 ≤ m) (hq : 2 ≤ q) (hdvd : q ∣ (m - 4)) :
    letI : NeZero q := ⟨by omega⟩
    (∀ C : Finset (Fin 4 × Fin m → ZMod q), IsFiniteStorageCode (gammaM m) C →
      C.card ≤ q ^ (3 * m - 2)) ∧
    IsFiniteStorageCode (gammaM m) (gammaMGroupCode m (ZMod q)) ∧
    (gammaMGroupCode m (ZMod q)).card = q ^ (3 * m - 2) := by
  have : NeZero q := ⟨by omega⟩
  have htors : ∀ x : ZMod q, ((m : ℤ) - 4) • x = 0 := by
    intro x
    rcases hdvd with ⟨k, hk⟩
    have hm4 : (m : ℤ) - 4 = ((q * k : ℕ) : ℤ) := by omega
    have hqx : q • x = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [hm4, natCast_zsmul, mul_nsmul, hqx, smul_zero]
  have h := gammaM_exact_attainment m (Or.inr hm) (ZMod q) (by rw [ZMod.card]; exact hq) htors
  simpa [ZMod.card] using h

/-- Explicit bijection `Fin 4 × Fin 4 → Fin 16` identifying `Γ_4` with the Clebsch graph
(`clebschAdj` from `StorageCodeRigidity.lean`). -/
def gamma4ToClebsch (p : Fin 4 × Fin 4) : Fin 16 :=
  match p.1.val, p.2.val with
  | 0, 0 => 0  | 0, 1 => 7  | 0, 2 => 11 | 0, _ => 12
  | 1, 0 => 1  | 1, 1 => 6  | 1, 2 => 10 | 1, _ => 13
  | 2, 0 => 3  | 2, 1 => 4  | 2, 2 => 8  | 2, _ => 15
  | _, 0 => 2  | _, 1 => 5  | _, 2 => 9  | _, _ => 14

/-- **`Γ_4` Is Graph-Isomorphic to the Clebsch Graph (`clebschAdj`):**
Explicit pure-kernel isomorphism `e : Fin 4 × Fin 4 ≃ Fin 16` preserving adjacency in both directions. -/
theorem gammaM_four_iso_clebsch :
    ∃ e : Fin 4 × Fin 4 ≃ Fin 16,
      ∀ u v : Fin 4 × Fin 4, (gammaM 4).Adj u v ↔ clebschAdj (e u) (e v) := by
  have hinj : Function.Injective gamma4ToClebsch := by decide
  have hbij : Function.Bijective gamma4ToClebsch :=
    (Fintype.bijective_iff_injective_and_card gamma4ToClebsch).mpr ⟨hinj, by decide⟩
  refine ⟨Equiv.ofBijective gamma4ToClebsch hbij, ?_⟩
  have hadj : ∀ u v : Fin 4 × Fin 4,
      (gammaM 4).Adj u v ↔ clebschAdj (gamma4ToClebsch u) (gamma4ToClebsch v) := by decide
  exact hadj

end GammaMFamily

/-! ## Section 3: New Higman–Sims Record (`60` All-Alphabet & `[[100, 20]]` Binary CSS) -/

section HigmanSimsRecord60

/-- General Disjoint Subgraph Partition Product Lemma:
Given a finite simple graph `G` on `V` partitioned via an equivalence `e : (Σ i : ι, W i) ≃ V`
into pairwise vertex-disjoint subgraphs `(H i)` (each embedding edges into `G`) carrying
recoverable storage codes `C i` over ANY finite alphabet `S`, the product code
`{c : V → S | ∀ i, (fun w => c (e ⟨i, w⟩)) ∈ C i}` is recoverable on `G` and has exact
cardinality `∏ i, (C i).card`. -/
theorem disjoint_partition_storage_code
    {ι V S : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    {W : ι → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (H i).Adj]
    (e : (Σ i : ι, W i) ≃ V)
    (he : ∀ (i : ι) (u w : W i), (H i).Adj u w → G.Adj (e ⟨i, u⟩) (e ⟨i, w⟩))
    (C : ∀ i : ι, Finset (W i → S))
    (hC : ∀ i : ι, IsFiniteStorageCode (H i) (C i)) :
    ∃ C_G : Finset (V → S),
      IsFiniteStorageCode G C_G ∧ C_G.card = ∏ i : ι, (C i).card := by
  classical
  let C_G : Finset (V → S) := Finset.univ.filter (fun c => ∀ i : ι, (fun w => c (e ⟨i, w⟩)) ∈ C i)
  have hrec : IsFiniteStorageCode G C_G := by
    intro v c1 hc1 c2 hc2 hnbr
    obtain ⟨⟨i, w⟩, rfl⟩ := e.surjective v
    have h1 : (fun u => c1 (e ⟨i, u⟩)) ∈ C i := (Finset.mem_filter.mp hc1).2 i
    have h2 : (fun u => c2 (e ⟨i, u⟩)) ∈ C i := (Finset.mem_filter.mp hc2).2 i
    exact hC i w _ h1 _ h2 (fun u hu =>
      hnbr (e ⟨i, u⟩) ((G.mem_neighborFinset _ _).mpr (he i w u ((H i).mem_neighborFinset w u |>.mp hu))))
  let equivProd : {c // c ∈ C_G} ≃ (∀ i : ι, {f // f ∈ C i}) :=
    { toFun := fun c i => ⟨fun w => c.1 (e ⟨i, w⟩), (Finset.mem_filter.mp c.2).2 i⟩
      invFun := fun g =>
        ⟨fun v => (g (e.symm v).1).1 (e.symm v).2,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
           have heq : (fun w : W i => (g (e.symm (e ⟨i, w⟩)).1).1 (e.symm (e ⟨i, w⟩)).2) = (g i).1 := by
             funext w
             have h := e.symm_apply_apply ⟨i, w⟩
             rw [h]
           rw [heq]; exact (g i).2⟩⟩
      left_inv := fun ⟨c, _⟩ => by
        apply Subtype.ext; funext v
        have h : e (e.symm v) = v := e.apply_symm_apply v
        exact congrArg c h
      right_inv := fun g => by
        funext i; apply Subtype.ext; funext w
        have h := e.symm_apply_apply ⟨i, w⟩
        dsimp only
        rw [h] }
  refine ⟨C_G, hrec, ?_⟩
  rw [← Fintype.card_coe, Fintype.card_congr equivProd, Fintype.card_pi]
  refine Finset.prod_congr rfl (fun i _ => Fintype.card_coe (C i))

/-- The 100-vertex 5-Clebsch + 10-matching partition of `hsGraph` (`probes/hs_clebsch_5pack.json`):
positions `0..79` are 5 vertex-disjoint induced Clebsch subgraphs (ordered to match `clebschAdj`),
and positions `80..99` are 10 vertex-disjoint matching edges in `hsGraph`.
Encoded as an `O(1)`-depth 2-level dispatch for instant pure-kernel verification. -/
private def hsPack5FwdNat (i : Nat) : Nat :=
  match i / 10 with
  | 0 => match i % 10 with
    | 0 => 0  | 1 => 4  | 2 => 11 | 3 => 44 | 4 => 12
    | 5 => 45 | 6 => 38 | 7 => 55 | 8 => 13 | _ => 48
  | 1 => match i % 10 with
    | 0 => 90 | 1 => 78 | 2 => 67 | 3 => 83 | 4 => 42
    | 5 => 16 | 6 => 15 | 7 => 26 | 8 => 43 | _ => 21
  | 2 => match i % 10 with
    | 0 => 54 | 1 => 96 | 2 => 20 | 3 => 51 | 4 => 64
    | 5 => 56 | 6 => 39 | 7 => 47 | 8 => 33 | _ => 36
  | 3 => match i % 10 with
    | 0 => 88 | 1 => 70 | 2 => 17 | 3 => 23 | 4 => 28
    | 5 => 65 | 6 => 62 | 7 => 97 | 8 => 89 | _ => 27
  | 4 => match i % 10 with
    | 0 => 63 | 1 => 18 | 2 => 52 | 3 => 25 | 4 => 85
    | 5 => 60 | 6 => 22 | 7 => 87 | 8 => 1  | _ => 86
  | 5 => match i % 10 with
    | 0 => 92 | 1 => 74 | 2 => 93 | 3 => 37 | 4 => 73
    | 5 => 59 | 6 => 94 | 7 => 57 | 8 => 69 | _ => 9
  | 6 => match i % 10 with
    | 0 => 24 | 1 => 10 | 2 => 61 | 3 => 98 | 4 => 3
    | 5 => 53 | 6 => 79 | 7 => 6  | 8 => 81 | _ => 46
  | 7 => match i % 10 with
    | 0 => 50 | 1 => 35 | 2 => 82 | 3 => 19 | 4 => 72
    | 5 => 31 | 6 => 41 | 7 => 29 | 8 => 5  | _ => 95
  | 8 => match i % 10 with
    | 0 => 2  | 1 => 99 | 2 => 7  | 3 => 76 | 4 => 8
    | 5 => 75 | 6 => 14 | 7 => 71 | 8 => 30 | _ => 49
  | _ => match i % 10 with
    | 0 => 32 | 1 => 80 | 2 => 34 | 3 => 91 | 4 => 40
    | 5 => 77 | 6 => 58 | 7 => 68 | 8 => 66 | _ => 84

private def hsPack5InvNat (v : Nat) : Nat :=
  match v / 10 with
  | 0 => match v % 10 with
    | 0 => 0  | 1 => 48 | 2 => 80 | 3 => 64 | 4 => 1
    | 5 => 78 | 6 => 67 | 7 => 82 | 8 => 84 | _ => 59
  | 1 => match v % 10 with
    | 0 => 61 | 1 => 2  | 2 => 4  | 3 => 8  | 4 => 86
    | 5 => 16 | 6 => 15 | 7 => 32 | 8 => 41 | _ => 73
  | 2 => match v % 10 with
    | 0 => 22 | 1 => 19 | 2 => 46 | 3 => 33 | 4 => 60
    | 5 => 43 | 6 => 17 | 7 => 39 | 8 => 34 | _ => 77
  | 3 => match v % 10 with
    | 0 => 88 | 1 => 75 | 2 => 90 | 3 => 28 | 4 => 92
    | 5 => 71 | 6 => 29 | 7 => 53 | 8 => 6  | _ => 26
  | 4 => match v % 10 with
    | 0 => 94 | 1 => 76 | 2 => 14 | 3 => 18 | 4 => 3
    | 5 => 5  | 6 => 69 | 7 => 27 | 8 => 9  | _ => 89
  | 5 => match v % 10 with
    | 0 => 70 | 1 => 23 | 2 => 42 | 3 => 65 | 4 => 20
    | 5 => 7  | 6 => 25 | 7 => 57 | 8 => 96 | _ => 55
  | 6 => match v % 10 with
    | 0 => 45 | 1 => 62 | 2 => 36 | 3 => 40 | 4 => 24
    | 5 => 35 | 6 => 98 | 7 => 12 | 8 => 97 | _ => 58
  | 7 => match v % 10 with
    | 0 => 31 | 1 => 87 | 2 => 74 | 3 => 54 | 4 => 51
    | 5 => 85 | 6 => 83 | 7 => 95 | 8 => 11 | _ => 66
  | 8 => match v % 10 with
    | 0 => 91 | 1 => 68 | 2 => 72 | 3 => 13 | 4 => 99
    | 5 => 44 | 6 => 49 | 7 => 47 | 8 => 30 | _ => 38
  | _ => match v % 10 with
    | 0 => 10 | 1 => 93 | 2 => 50 | 3 => 52 | 4 => 56
    | 5 => 79 | 6 => 21 | 7 => 37 | 8 => 63 | _ => 81

private def hsPack5FwdVal (i : Fin 100) : Fin 100 :=
  ⟨hsPack5FwdNat i.val % 100, Nat.mod_lt _ (by omega)⟩

private def hsPack5InvVal (v : Fin 100) : Fin 100 :=
  ⟨hsPack5InvNat v.val % 100, Nat.mod_lt _ (by omega)⟩

private lemma hsPack5_left_inv : ∀ i : Fin 100, hsPack5InvVal (hsPack5FwdVal i) = i := by
  have h : allRange 7 0 100 (fun i => hsPack5InvNat (hsPack5FwdNat i % 100) % 100 == i) = true := by
    decide
  intro i
  exact Fin.ext (beq_iff_eq.mp (allRange_true h i.val (Nat.zero_le _) i.isLt))

private lemma hsPack5_right_inv : ∀ v : Fin 100, hsPack5FwdVal (hsPack5InvVal v) = v := by
  have h : allRange 7 0 100 (fun v => hsPack5FwdNat (hsPack5InvNat v % 100) % 100 == v) = true := by
    decide
  intro v
  exact Fin.ext (beq_iff_eq.mp (allRange_true h v.val (Nat.zero_le _) v.isLt))

/-- Vertex `u : Fin 16` inside Clebsch block `b : Fin 5` of Higman–Sims. -/
private def hsBlock5 (b : Fin 5) (u : Fin 16) : Fin 100 :=
  hsPack5FwdVal ⟨16 * b.val + u.val, by omega⟩

/-- Endpoint `s : Fin 2` of matching edge `j : Fin 10` on the remaining 20 vertices of Higman–Sims. -/
private def hsMatch10 (j : Fin 10) (s : Fin 2) : Fin 100 :=
  hsPack5FwdVal ⟨80 + 2 * j.val + s.val, by omega⟩

private lemma hsBlock5_preserves_clebsch :
    ∀ (b : Fin 5) (u : Fin 16) (k : Fin 5),
      hsGraph.Adj (hsBlock5 b u) (hsBlock5 b (xor16 u (clebschStep k))) := by
  have h : allRange 3 0 5 (fun b =>
      allRange 4 0 16 (fun u =>
        allRange 3 0 5 (fun k =>
          if hb : b < 5 then
            if hu : u < 16 then
              if hk : k < 5 then
                decide (hsGraph.Adj (hsBlock5 ⟨b, hb⟩ ⟨u, hu⟩)
                  (hsBlock5 ⟨b, hb⟩ (xor16 ⟨u, hu⟩ (clebschStep ⟨k, hk⟩))))
              else true
            else true
          else true))) = true := by decide
  intro b u k
  have h1 := allRange_true h b.val (Nat.zero_le _) b.isLt
  have h2 := allRange_true h1 u.val (Nat.zero_le _) u.isLt
  have h3 := allRange_true h2 k.val (Nat.zero_le _) k.isLt
  simp only [b.isLt, u.isLt, k.isLt, ↓reduceDIte, decide_eq_true_eq] at h3
  exact h3

private lemma hsMatch10_preserves_edge :
    ∀ (j : Fin 10), hsGraph.Adj (hsMatch10 j 0) (hsMatch10 j 1) := by decide

/-- `clebschAdj` packaged as a `SimpleGraph (Fin 16)`. -/
def clebschSimpleGraph : SimpleGraph (Fin 16) where
  Adj := clebschAdj
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel clebschSimpleGraph.Adj := fun u v => by
  change Decidable (clebschAdj u v); infer_instance

/-- The 15-block index type (`Fin 5 ⊕ Fin 10`): 5 Clebsch blocks (`Fin 16`) + 10 edges (`Fin 2`). -/
private def hsPartVert : Fin 5 ⊕ Fin 10 → Type
  | Sum.inl _ => Fin 16
  | Sum.inr _ => Fin 2

private instance : ∀ i : Fin 5 ⊕ Fin 10, Fintype (hsPartVert i)
  | Sum.inl _ => inferInstanceAs (Fintype (Fin 16))
  | Sum.inr _ => inferInstanceAs (Fintype (Fin 2))

private instance : ∀ i : Fin 5 ⊕ Fin 10, DecidableEq (hsPartVert i)
  | Sum.inl _ => inferInstanceAs (DecidableEq (Fin 16))
  | Sum.inr _ => inferInstanceAs (DecidableEq (Fin 2))

private def hsPartGraph : ∀ i : Fin 5 ⊕ Fin 10, SimpleGraph (hsPartVert i)
  | Sum.inl _ => clebschSimpleGraph
  | Sum.inr _ => ⊤

private instance : ∀ i : Fin 5 ⊕ Fin 10, DecidableRel (hsPartGraph i).Adj
  | Sum.inl _ => inferInstanceAs (DecidableRel clebschSimpleGraph.Adj)
  | Sum.inr _ => fun u v => by change Decidable (u ≠ v); infer_instance

/-- Explicit bijection `(Σ i : Fin 5 ⊕ Fin 10, hsPartVert i) ≃ Fin 100` realizing the
5-Clebsch + 10-matching partition of `hsGraph`. -/
private def hsPack5Equiv : (Σ i : Fin 5 ⊕ Fin 10, hsPartVert i) ≃ Fin 100 where
  toFun
    | ⟨Sum.inl b, u⟩ => hsBlock5 b u
    | ⟨Sum.inr j, s⟩ => hsMatch10 j s
  invFun v :=
    let idx := (hsPack5InvVal v).val
    if h : idx < 80 then
      ⟨Sum.inl ⟨idx / 16, by omega⟩, ⟨idx % 16, Nat.mod_lt _ (by omega)⟩⟩
    else
      ⟨Sum.inr ⟨(idx - 80) / 2, by have := (hsPack5InvVal v).isLt; omega⟩,
       ⟨(idx - 80) % 2, Nat.mod_lt _ (by omega)⟩⟩
  left_inv := by
    rintro ⟨i, u⟩
    cases i with
    | inl b =>
      dsimp only [hsPartVert] at u ⊢
      have hval : (hsPack5InvVal (hsBlock5 b u)).val = 16 * b.val + u.val :=
        congrArg Fin.val (hsPack5_left_inv ⟨16 * b.val + u.val, by omega⟩)
      have hlt : (hsPack5InvVal (hsBlock5 b u)).val < 80 := by omega
      simp only [hlt, ↓reduceDIte]
      have h1 : (hsPack5InvVal (hsBlock5 b u)).val / 16 = b.val := by rw [hval]; omega
      have h2 : (hsPack5InvVal (hsBlock5 b u)).val % 16 = u.val := by rw [hval]; omega
      refine Sigma.ext (congrArg Sum.inl (Fin.ext h1)) ?_
      exact heq_of_eq (Fin.ext h2)
    | inr j =>
      dsimp only [hsPartVert] at u ⊢
      have hval : (hsPack5InvVal (hsMatch10 j u)).val = 80 + 2 * j.val + u.val :=
        congrArg Fin.val (hsPack5_left_inv ⟨80 + 2 * j.val + u.val, by omega⟩)
      have hge : ¬ ((hsPack5InvVal (hsMatch10 j u)).val < 80) := by omega
      simp only [hge, ↓reduceDIte]
      have h1 : ((hsPack5InvVal (hsMatch10 j u)).val - 80) / 2 = j.val := by rw [hval]; omega
      have h2 : ((hsPack5InvVal (hsMatch10 j u)).val - 80) % 2 = u.val := by rw [hval]; omega
      refine Sigma.ext (congrArg Sum.inr (Fin.ext h1)) ?_
      exact heq_of_eq (Fin.ext h2)
  right_inv := by
    intro v
    dsimp only
    split_ifs with h
    · simp only [hsBlock5]
      have hrec : 16 * ((hsPack5InvVal v).val / 16) + (hsPack5InvVal v).val % 16 = (hsPack5InvVal v).val := by omega
      have hfin : (⟨16 * ((hsPack5InvVal v).val / 16) + (hsPack5InvVal v).val % 16, by omega⟩ : Fin 100) =
          hsPack5InvVal v := Fin.ext hrec
      rw [hfin, hsPack5_right_inv]
    · simp only [hsMatch10]
      have hlt := (hsPack5InvVal v).isLt
      have hrec : 80 + 2 * (((hsPack5InvVal v).val - 80) / 2) + ((hsPack5InvVal v).val - 80) % 2 =
          (hsPack5InvVal v).val := by omega
      have hfin : (⟨80 + 2 * (((hsPack5InvVal v).val - 80) / 2) + ((hsPack5InvVal v).val - 80) % 2, by omega⟩ : Fin 100) =
          hsPack5InvVal v := Fin.ext hrec
      rw [hfin, hsPack5_right_inv]

private lemma hsPack5Equiv_adj :
    ∀ (i : Fin 5 ⊕ Fin 10) (u w : hsPartVert i),
      (hsPartGraph i).Adj u w → hsGraph.Adj (hsPack5Equiv ⟨i, u⟩) (hsPack5Equiv ⟨i, w⟩) := by
  intro i
  cases i with
  | inl b =>
    intro u w huw
    rcases (clebschAdj_iff_exists_step u w).mp (clebschSimpleGraph.adj_symm huw) with ⟨k, rfl⟩
    exact hsBlock5_preserves_clebsch b u k
  | inr j =>
    intro u w huw
    change u ≠ w at huw
    fin_cases u <;> fin_cases w
    · exact absurd rfl huw
    · exact hsMatch10_preserves_edge j
    · exact hsGraph.adj_symm (hsMatch10_preserves_edge j)
    · exact absurd rfl huw

/-- **New Higman–Sims Record (`M_q(HS) ≥ q^60` for EVERY Finite Alphabet `S`):**
For EVERY finite alphabet `S` (`2 ≤ |S|`, including binary `q = 2` and all even/composite sizes!),
there exists a recoverable storage code `C ⊆ (Fin 100 → S)` on `hsGraph` (`srg(100, 22, 0, 6)`)
of exact cardinality `(Fintype.card S) ^ 60` (beating the prior record `58` by `+2`). -/
theorem hs_all_alphabet_code_ge_60
    {S : Type*} [Fintype S] [DecidableEq S] (hS : 2 ≤ Fintype.card S) :
    ∃ C : Finset (Fin 100 → S),
      IsFiniteStorageCode hsGraph C ∧ C.card = (Fintype.card S) ^ 60 := by
  classical
  have : NeZero (Fintype.card S) := ⟨by omega⟩
  let q := Fintype.card S
  let φ : S ≃ ZMod q := (Fintype.equivFin S).trans (ZMod.finEquiv q).toEquiv
  -- Clebsch code on `S` transported from `clebschGroupCode (ZMod q)` via `φ` (size `q^10`)!
  let clebschS : Finset (Fin 16 → S) :=
    (clebschGroupCode (ZMod q)).image (fun z v => φ.symm (z v))
  have hclebschS_rec : IsFiniteStorageCode clebschSimpleGraph clebschS := by
    intro v c1 hc1 c2 hc2 hnbr
    rcases Finset.mem_image.mp hc1 with ⟨z1, hz1, rfl⟩
    rcases Finset.mem_image.mp hc2 with ⟨z2, hz2, rfl⟩
    have h1 := (Finset.mem_filter.mp hz1).2 v
    have h2 := (Finset.mem_filter.mp hz2).2 v
    apply congrArg φ.symm
    rw [h1, h2]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    have hu' : u ∈ clebschSimpleGraph.neighborFinset v := by
      rw [SimpleGraph.mem_neighborFinset]
      exact clebschSimpleGraph.adj_symm (Finset.mem_filter.mp hu).2
    exact φ.symm.injective (hnbr u hu')
  have hclebschS_card : clebschS.card = q ^ 10 := by
    have hinj : Function.Injective (fun (z : Fin 16 → ZMod q) (v : Fin 16) => φ.symm (z v)) := by
      intro z1 z2 h; funext v; exact φ.symm.injective (congrFun h v)
    rw [Finset.card_image_of_injective _ hinj, clebschGroupCode_card_exact (ZMod q), ZMod.card]
  -- Repetition code on `K_2` over `S` (size `q`)!
  let edgeS : Finset (Fin 2 → S) := Finset.univ.image (fun a (_ : Fin 2) => a)
  have hedgeS_rec : IsFiniteStorageCode (⊤ : SimpleGraph (Fin 2)) edgeS := by
    intro v c1 hc1 c2 hc2 hnbr
    rcases Finset.mem_image.mp hc1 with ⟨a1, _, rfl⟩
    rcases Finset.mem_image.mp hc2 with ⟨a2, _, rfl⟩
    let w : Fin 2 := ⟨1 - v.val, by omega⟩
    have hwv : w ≠ v := fun h => by have := congrArg Fin.val h; dsimp [w] at this; omega
    have hw : w ∈ (⊤ : SimpleGraph (Fin 2)).neighborFinset v := by
      rw [SimpleGraph.mem_neighborFinset]; exact hwv.symm
    exact hnbr w hw
  have hedgeS_card : edgeS.card = q := by
    have hinj : Function.Injective (fun (a : S) (_ : Fin 2) => a) := fun a1 a2 h => congrFun h 0
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  let blockCodes : ∀ i : Fin 5 ⊕ Fin 10, Finset (hsPartVert i → S)
    | Sum.inl _ => clebschS
    | Sum.inr _ => edgeS
  have hblockCodes_rec : ∀ i : Fin 5 ⊕ Fin 10, IsFiniteStorageCode (hsPartGraph i) (blockCodes i) := by
    intro i; cases i with
    | inl _ => exact hclebschS_rec
    | inr _ => exact hedgeS_rec
  obtain ⟨C_G, hrec, hcard⟩ := disjoint_partition_storage_code hsGraph hsPartGraph hsPack5Equiv
    hsPack5Equiv_adj blockCodes hblockCodes_rec
  refine ⟨C_G, hrec, ?_⟩
  rw [hcard, Fintype.prod_sum_type]
  have hL : (∏ _b : Fin 5, (blockCodes (Sum.inl _b)).card) = q ^ 50 := by
    change (∏ _b : Fin 5, clebschS.card) = q ^ 50
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hclebschS_card]
    ring
  have hR : (∏ _j : Fin 10, (blockCodes (Sum.inr _j)).card) = q ^ 10 := by
    change (∏ _j : Fin 10, edgeS.card) = q ^ 10
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hedgeS_card]
  rw [hL, hR]
  ring

/-- The 6 RREF self-orthogonal binary stabilizer rows on Clebsch (`Fin 16 → ZMod 2`),
spanning the closed-neighborhood space `{e_v + ∑_{u ~ v} e_u | v : Fin 16}`. -/
private def clebschCSSMask : Fin 6 → Nat
  | ⟨0, _⟩ => 59521
  | ⟨1, _⟩ => 45604
  | ⟨2, _⟩ => 54338
  | ⟨3, _⟩ => 32488
  | ⟨4, _⟩ => 65280
  | ⟨_, _⟩ => 61680

private def clebschCSSPivot : Fin 6 → Fin 16
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 8
  | ⟨_, _⟩ => 4

private def clebschCSSRow (i : Fin 6) (u : Fin 16) : ZMod 2 :=
  if ((clebschCSSMask i >>> u.val) % 2 == 1) then 1 else 0

private lemma clebschCSSRow_ortho :
    ∀ i j : Fin 6, ∑ u : Fin 16, clebschCSSRow i u * clebschCSSRow j u = 0 := by decide

private lemma clebschCSSRow_pivot :
    ∀ i j : Fin 6, clebschCSSRow i (clebschCSSPivot j) = if i = j then 1 else 0 := by decide

private lemma clebschCSSRow_closedNbr :
    ∀ v : Fin 16, ∃ coeff : Fin 6 → ZMod 2,
      (∀ u : Fin 16, (∑ i : Fin 6, coeff i * clebschCSSRow i u) =
        if u = v ∨ clebschAdj v u then 1 else 0) := by
  intro v
  refine ⟨fun i => if (clebschCSSPivot i = v ∨ clebschAdj v (clebschCSSPivot i)) then 1 else 0, ?_⟩
  revert v
  decide

/-- **New Higman–Sims Single-Copy Quantum CSS Record (`[[100, 20]]`):**
Direct sum of 5 self-orthogonal 6-dimensional Clebsch stabilizer blocks (`5 × 6 = 30`) and
10 weight-2 matching-edge stabilizers (`+10`, total `dim R = 40`) along our 100-vertex partition
produces a self-orthogonal binary CSS quantum storage code on `hsGraph` with
`S Finset.univ = 100 - 2 * 40 = 20` (beating the prior single-copy record `[[100, 16]]` by `+4`). -/
theorem hs_css_single_copy_k_20 :
    ∃ S : Finset (Fin 100) → ℝ,
      IsQuantumEntropy S ∧ IsUnitBounded S ∧ IsQuantumStorageCode hsGraph S ∧
      S Finset.univ = 20 := by
  classical
  -- Define the 40 basis vectors indexed by `Fin 5 × Fin 6 ⊕ Fin 10` on `Fin 100 → ZMod 2`.
  let basisVec : (Fin 5 × Fin 6 ⊕ Fin 10) → (Fin 100 → ZMod 2) := fun idx v =>
    match idx, hsPack5Equiv.symm v with
    | Sum.inl (b, i), ⟨Sum.inl b', u⟩ => if b = b' then clebschCSSRow i u else 0
    | Sum.inr j, ⟨Sum.inr j', _⟩ => if j = j' then 1 else 0
    | _, _ => 0
  let pivCol : (Fin 5 × Fin 6 ⊕ Fin 10) → Fin 100 := fun idx =>
    match idx with
    | Sum.inl (b, i) => hsPack5Equiv ⟨Sum.inl b, clebschCSSPivot i⟩
    | Sum.inr j => hsPack5Equiv ⟨Sum.inr j, (0 : Fin 2)⟩
  -- Check pivot identity: `basisVec idx1 (pivCol idx2) = if idx1 = idx2 then 1 else 0`!
  have hpiv : ∀ idx1 idx2 : Fin 5 × Fin 6 ⊕ Fin 10,
      basisVec idx1 (pivCol idx2) = if idx1 = idx2 then 1 else 0 := by
    intro idx1 idx2
    cases idx1 with
    | inl p1 =>
      rcases p1 with ⟨b1, i1⟩
      cases idx2 with
      | inl p2 =>
        rcases p2 with ⟨b2, i2⟩
        simp only [basisVec, pivCol, Equiv.symm_apply_apply]
        by_cases hb : b1 = b2
        · subst hb
          simp only [↓reduceIte, clebschCSSRow_pivot i1 i2, Sum.inl.injEq, Prod.mk.injEq, true_and]
        · simp [hb]
      | inr j2 =>
        simp [basisVec, pivCol]
    | inr j1 =>
      cases idx2 with
      | inl p2 =>
        rcases p2 with ⟨b2, i2⟩
        simp [basisVec, pivCol]
      | inr j2 =>
        simp [basisVec, pivCol]
  -- Pairwise orthogonality of all 40 basis vectors via `hsPack5Equiv`!
  have hortho : ∀ idx1 idx2 : Fin 5 × Fin 6 ⊕ Fin 10,
      ∑ v : Fin 100, basisVec idx1 v * basisVec idx2 v = 0 := by
    intro idx1 idx2
    rw [Fintype.sum_equiv hsPack5Equiv.symm _ (fun p => basisVec idx1 (hsPack5Equiv p) * basisVec idx2 (hsPack5Equiv p))
      (fun v => by simp)]
    rw [Fintype.sum_sigma, Fintype.sum_sum_type]
    change (∑ b : Fin 5, ∑ u : Fin 16,
        basisVec idx1 (hsPack5Equiv ⟨Sum.inl b, u⟩) * basisVec idx2 (hsPack5Equiv ⟨Sum.inl b, u⟩)) +
      (∑ j : Fin 10, ∑ s : Fin 2,
        basisVec idx1 (hsPack5Equiv ⟨Sum.inr j, s⟩) * basisVec idx2 (hsPack5Equiv ⟨Sum.inr j, s⟩)) = 0
    cases idx1 with
    | inl p1 =>
      rcases p1 with ⟨b1, i1⟩
      cases idx2 with
      | inl p2 =>
        rcases p2 with ⟨b2, i2⟩
        have hR : ∑ j : Fin 10, ∑ s : Fin 2,
            basisVec (Sum.inl (b1, i1)) (hsPack5Equiv ⟨Sum.inr j, s⟩) *
            basisVec (Sum.inl (b2, i2)) (hsPack5Equiv ⟨Sum.inr j, s⟩) = 0 := by
          simp [basisVec]
        rw [hR, add_zero]
        by_cases hb : b1 = b2
        · subst hb
          rw [Finset.sum_eq_single b1]
          · simp only [basisVec, Equiv.symm_apply_apply, ↓reduceIte]
            exact clebschCSSRow_ortho i1 i2
          · intro b _ hbb; simp [basisVec, Ne.symm hbb]
          · intro h; exact absurd (Finset.mem_univ b1) h
        · refine Finset.sum_eq_zero (fun b _ => Finset.sum_eq_zero (fun u _ => ?_))
          simp only [basisVec, Equiv.symm_apply_apply]
          by_cases h1 : b1 = b
          · subst h1; simp [Ne.symm hb]
          · simp [h1]
      | inr j2 =>
        have hL : ∑ b : Fin 5, ∑ u : Fin 16,
            basisVec (Sum.inl (b1, i1)) (hsPack5Equiv ⟨Sum.inl b, u⟩) *
            basisVec (Sum.inr j2) (hsPack5Equiv ⟨Sum.inl b, u⟩) = 0 := by simp [basisVec]
        have hR : ∑ j : Fin 10, ∑ s : Fin 2,
            basisVec (Sum.inl (b1, i1)) (hsPack5Equiv ⟨Sum.inr j, s⟩) *
            basisVec (Sum.inr j2) (hsPack5Equiv ⟨Sum.inr j, s⟩) = 0 := by simp [basisVec]
        rw [hL, hR, add_zero]
    | inr j1 =>
      cases idx2 with
      | inl p2 =>
        rcases p2 with ⟨b2, i2⟩
        have hL : ∑ b : Fin 5, ∑ u : Fin 16,
            basisVec (Sum.inr j1) (hsPack5Equiv ⟨Sum.inl b, u⟩) *
            basisVec (Sum.inl (b2, i2)) (hsPack5Equiv ⟨Sum.inl b, u⟩) = 0 := by simp [basisVec]
        have hR : ∑ j : Fin 10, ∑ s : Fin 2,
            basisVec (Sum.inr j1) (hsPack5Equiv ⟨Sum.inr j, s⟩) *
            basisVec (Sum.inl (b2, i2)) (hsPack5Equiv ⟨Sum.inr j, s⟩) = 0 := by simp [basisVec]
        rw [hL, hR, add_zero]
      | inr j2 =>
        have hL : ∑ b : Fin 5, ∑ u : Fin 16,
            basisVec (Sum.inr j1) (hsPack5Equiv ⟨Sum.inl b, u⟩) *
            basisVec (Sum.inr j2) (hsPack5Equiv ⟨Sum.inl b, u⟩) = 0 := by simp [basisVec]
        rw [hL, zero_add]
        by_cases hj : j1 = j2
        · subst hj
          rw [Finset.sum_eq_single j1]
          · simp only [basisVec, Equiv.symm_apply_apply, ↓reduceIte, mul_one, Fin.sum_univ_two]
            decide
          · intro j _ hjj; simp [basisVec, Ne.symm hjj]
          · intro h; exact absurd (Finset.mem_univ j1) h
        · refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun s _ => ?_))
          simp only [basisVec, Equiv.symm_apply_apply]
          by_cases h1 : j1 = j
          · subst h1; simp [Ne.symm hj]
          · simp [h1]
  -- Define `R := span (range basisVec)`, prove `R ≤ binOrtho R` and `finrank R = 40`!
  let R : Submodule (ZMod 2) (Fin 100 → ZMod 2) := Submodule.span (ZMod 2) (Set.range basisVec)
  have hso : R ≤ binOrtho R := by
    intro x hx y hy
    dsimp only [R] at hx hy
    refine Submodule.span_induction (s := Set.range basisVec)
      (p := fun z _ => ∑ v : Fin 100, z v * x v = 0) ?_ ?_ ?_ ?_ hy
    · rintro z ⟨j, rfl⟩
      refine Submodule.span_induction (s := Set.range basisVec)
        (p := fun w _ => ∑ v : Fin 100, basisVec j v * w v = 0) ?_ ?_ ?_ ?_ hx
      · rintro w ⟨i, rfl⟩; exact hortho j i
      · simp
      · intro a b _ _ ha hb; simp [mul_add, Finset.sum_add_distrib, ha, hb]
      · intro c a _ ha
        have : ∑ v : Fin 100, basisVec j v * (c • a) v = c * ∑ v : Fin 100, basisVec j v * a v := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by simp [mul_left_comm]
        rw [this, ha, mul_zero]
    · simp
    · intro a b _ _ ha hb; simp [add_mul, Finset.sum_add_distrib, ha, hb]
    · intro c a _ ha
      have : ∑ v : Fin 100, (c • a) v * x v = c * ∑ v : Fin 100, a v * x v := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by simp [mul_assoc]
      rw [this, ha, mul_zero]
  have hli : LinearIndependent (ZMod 2) basisVec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hp := congrFun hg (pivCol j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hpiv] at hp
    simpa using hp
  have hdim : Module.finrank (ZMod 2) R = 40 := by
    rw [finrank_span_eq_card hli, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
  -- Local recovery: every `v : Fin 100` has `r ∈ R` with `r v = 1` and `supp(r) ⊆ N[v]`!
  have hclosed : ∀ v : Fin 100, ∃ r ∈ R, r v = 1 ∧ ∀ u : Fin 100, r u ≠ 0 → u = v ∨ hsGraph.Adj v u := by
    intro v
    obtain ⟨p, rfl⟩ := hsPack5Equiv.surjective v
    rcases p with ⟨i, w⟩
    cases i with
    | inl b =>
      dsimp only [hsPartVert] at w
      obtain ⟨coeff, hcoeff⟩ := clebschCSSRow_closedNbr w
      let r : Fin 100 → ZMod 2 := ∑ i : Fin 6, coeff i • basisVec (Sum.inl (b, i))
      have hrR : r ∈ R := Submodule.sum_mem R (fun i _ =>
        Submodule.smul_mem R _ (Submodule.subset_span ⟨Sum.inl (b, i), rfl⟩))
      refine ⟨r, hrR, ?_, ?_⟩
      · have hval : r (hsPack5Equiv ⟨Sum.inl b, w⟩) = ∑ i : Fin 6, coeff i * clebschCSSRow i w := by
          simp [r, basisVec]
        rw [hval, hcoeff w]
        simp
      · intro u hru
        obtain ⟨q, rfl⟩ := hsPack5Equiv.surjective u
        rcases q with ⟨i', u'⟩
        cases i' with
        | inl b' =>
          dsimp only [hsPartVert] at u'
          by_cases hbb : b = b'
          · subst hbb
            have hval : r (hsPack5Equiv ⟨Sum.inl b, u'⟩) = ∑ i : Fin 6, coeff i * clebschCSSRow i u' := by
              simp [r, basisVec]
            rw [hval, hcoeff u'] at hru
            split_ifs at hru with hcond
            · rcases hcond with rfl | hadj
              · exact Or.inl rfl
              · exact Or.inr (hsPack5Equiv_adj (Sum.inl b) w u' hadj)
            · exact absurd rfl hru
          · have h0 : r (hsPack5Equiv ⟨Sum.inl b', u'⟩) = 0 := by simp [r, basisVec, hbb]
            exact absurd h0 hru
        | inr j' =>
          have h0 : r (hsPack5Equiv ⟨Sum.inr j', u'⟩) = 0 := by simp [r, basisVec]
          exact absurd h0 hru
    | inr j =>
      refine ⟨basisVec (Sum.inr j), Submodule.subset_span ⟨Sum.inr j, rfl⟩, ?_, ?_⟩
      · simp [basisVec]
      · intro u hru
        obtain ⟨q, rfl⟩ := hsPack5Equiv.surjective u
        rcases q with ⟨i', u'⟩
        cases i' with
        | inl b' => simp [basisVec] at hru
        | inr j' =>
          by_cases hjj : j = j'
          · subst hjj
            by_cases huw : u' = w
            · subst huw; exact Or.inl rfl
            · exact Or.inr (hsPack5Equiv_adj (Sum.inr j) w u' (Ne.symm huw))
          · simp [basisVec, hjj] at hru
  obtain ⟨hQ, hU, hUniv⟩ := selfOrthogonalCSS_isQuantumEntropy R hso
  have hC := selfOrthogonalCSS_isQuantumStorageCode hsGraph R hso hclosed
  refine ⟨cssEntropy R, hQ, hU, hC, ?_⟩
  rw [hUniv, Fintype.card_fin, hdim]
  norm_num

end HigmanSimsRecord60

/-! ## Section 4: Clebsch Equality Completion (`|C| ≥ q^10 - q^5`) & Full Runner-Up Classification -/

section ClebschEqualityAndRunnerUp

/-- Local copy of the Clebsch residual slice entropy inequality (using the public certificate
`clebsch_residual_entropy_certificate` from `StorageCodeRigidity.lean`). -/
private lemma clebsch_res_slice_ent
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (C : Finset (Fin 16 → S))
    (hrec : ∀ v : Fin 16, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
      (∀ u : Fin 16, clebschAdj u v → c₁ u = c₂ u) → c₁ v = c₂ v)
    (v u : Fin 16) (huv : clebschAdj u v)
    (F : Finset (Fin 16 → S)) (hFC : F ⊆ C)
    (hfix : ∀ c₁ ∈ F, ∀ c₂ ∈ F, c₁ v = c₂ v ∧ ∀ w : Fin 16, clebschAdj w v → w ≠ u → c₁ w = c₂ w)
    (P : FinDist {c // c ∈ F}) :
    2 * P.ent ≤ 2 * Real.log (((Fintype.card S) ^ 5 : ℕ) : ℝ) + P.H (fun c => c.1 u) := by
  classical
  rcases (clebschAdj_iff_exists_step v u).mp huv with ⟨k, hvk⟩
  let φ : Fin 11 → Fin 16 := fun i => clebschAut (v, k) (res11Verts i)
  have hφ0 : φ 0 = u := by
    have h1 : ∀ (v : Fin 16) (k : Fin 5), clebschAut (v, k) (res11Verts 0) = xor16 v (clebschStep k) := by
      decide
    dsimp only [φ]; rw [h1 v k, hvk]
  have hφ_cover : ∀ w : Fin 16,
      w = v ∨ (clebschAdj w v ∧ w ≠ u) ∨ ∃ i : Fin 11, φ i = w := by
    have hbase : ∀ (v : Fin 16) (k : Fin 5) (w : Fin 16),
        w = v ∨ (clebschAdj w v ∧ w ≠ xor16 v (clebschStep k)) ∨
          ∃ i : Fin 11, clebschAut (v, k) (res11Verts i) = w := by decide
    rw [← hvk]; exact hbase v k
  let X11 : ∀ _ : Fin 11, {c // c ∈ F} → S := fun i c => c.1 (φ i)
  let h : Finset (Fin 11) → ℝ := fun A => P.H (restrictX X11 A)
  obtain ⟨hh_poly, _, _, hh_sing⟩ := rvRestrictEntropy_isPolymatroid P X11
  have hh_loc : ∀ (x : Fin 11) (A : Finset (Fin 11)),
      (∀ y : Fin 11, res11Adj y x → y ∈ A) → h (insert x A) = h A := by
    refine rvRestrictEntropy_local_recovery res11Adj P X11 (fun x c1 c2 _ _ hnbr => ?_)
    refine hrec (φ x) c1.1 (hFC c1.2) c2.1 (hFC c2.2) (fun w hw => ?_)
    rcases hφ_cover w with rfl | ⟨hwv, hwu⟩ | ⟨y, rfl⟩
    · exact (hfix c1.1 c1.2 c2.1 c2.2).1
    · exact (hfix c1.1 c1.2 c2.1 c2.2).2 w hwv hwu
    · have hyx : res11Adj y x := (clebschAut_adj (v, k) (res11Verts y) (res11Verts x)).mp hw
      exact hnbr y hyx
  have hcert := clebsch_residual_entropy_certificate h hh_poly hh_loc
  have hinj11 : Function.Injective (restrictX X11 Finset.univ) := by
    intro c1 c2 heq
    apply Subtype.ext; funext w
    rcases hφ_cover w with rfl | ⟨hwv, hwu⟩ | ⟨i, rfl⟩
    · exact (hfix c1.1 c1.2 c2.1 c2.2).1
    · exact (hfix c1.1 c1.2 c2.1 c2.2).2 w hwv hwu
    · exact congrFun heq ⟨i, Finset.mem_univ i⟩
  have hfull : h Finset.univ = P.ent := by
    dsimp only [h]
    have hcomp : restrictX X11 Finset.univ = restrictX X11 Finset.univ ∘ id := rfl
    rw [hcomp, FinDist.H_comp_injective P id _ hinj11]
    unfold FinDist.H FinDist.ent
    refine Finset.sum_congr rfl (fun ω _ => congrArg Real.negMulLog ?_)
    simp [FinDist.map]
  have hsum_bound : ∑ i : Fin 11, h {i} ≤
      10 * Real.log (Fintype.card S : ℝ) + P.H (fun c => c.1 u) := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => h {i}) (Finset.mem_univ (0 : Fin 11))]
    have h0 : h {0} = P.H (fun c => c.1 u) :=
      (hh_sing 0).trans (by simp only [X11, hφ0])
    have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin 11), h {i} ≤
        10 * Real.log (Fintype.card S : ℝ) := by
      calc ∑ i ∈ Finset.univ.erase (0 : Fin 11), h {i}
          = ∑ i ∈ Finset.univ.erase (0 : Fin 11), P.H (X11 i) :=
            Finset.sum_congr rfl (fun i _ => hh_sing i)
        _ ≤ ∑ _i ∈ Finset.univ.erase (0 : Fin 11), Real.log (Fintype.card S : ℝ) :=
            Finset.sum_le_sum (fun i _ => H_le_log_card P (X11 i))
        _ = 10 * Real.log (Fintype.card S : ℝ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num
    linarith
  have hlog5 : 2 * Real.log (((Fintype.card S) ^ 5 : ℕ) : ℝ) = 10 * Real.log (Fintype.card S : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; ring
  linarith

/-- Two distinct Latin squares on a finite alphabet `S` differ in at least TWO positions. -/
private lemma latin_square_diff_ge_two
    {S : Type*} [Fintype S] [DecidableEq S]
    (L1 L2 : S → S → S)
    (h1r : ∀ a : S, Function.Bijective (fun b => L1 a b))
    (h2r : ∀ a : S, Function.Bijective (fun b => L2 a b))
    (hne : ∃ a b : S, L1 a b ≠ L2 a b) :
    ∃ p1 p2 : S × S, p1 ≠ p2 ∧ L1 p1.1 p1.2 ≠ L2 p1.1 p1.2 ∧ L1 p2.1 p2.2 ≠ L2 p2.1 p2.2 := by
  rcases hne with ⟨a, b, hab⟩
  obtain ⟨b', hb'⟩ := (h2r a).2 (L1 a b)
  have hbb' : b' ≠ b := fun h => hab (h ▸ hb'.symm)
  have hab' : L1 a b' ≠ L2 a b' := by
    dsimp only at hb'
    rw [hb']
    exact fun h => hbb' ((h1r a).1 h)
  exact ⟨(a, b), (a, b'), fun h => hbb' (Prod.mk.inj h).2.symm, hab, hab'⟩

/-- **Unique Discrepancy Cell of a 1-Cell Perturbation of a Latin Square (`clebsch.tex` §4.3):**
If `sq : S → S → S` is NOT a Latin square, yet agrees with a Latin square `L` everywhere except at
`(a0, b0)`, then `a0` is the UNIQUE non-injective row of `sq` and `b0` is the UNIQUE non-injective
column of `sq`. -/
private lemma nonlatin_one_cell_unique_row_col
    {S : Type*} [Fintype S] [DecidableEq S]
    (sq L : S → S → S)
    (hLr : ∀ a : S, Function.Bijective (fun b => L a b))
    (hLc : ∀ b : S, Function.Bijective (fun a => L a b))
    (hnot : ¬ ((∀ a : S, Function.Bijective (fun b => sq a b)) ∧
               (∀ b : S, Function.Bijective (fun a => sq a b))))
    (a0 b0 : S)
    (hagree : ∀ a b : S, (a, b) ≠ (a0, b0) → sq a b = L a b) :
    (¬ Function.Injective (fun b => sq a0 b) ∧
      ∀ a : S, a ≠ a0 → Function.Injective (fun b => sq a b)) ∧
    (¬ Function.Injective (fun a => sq a b0) ∧
      ∀ b : S, b ≠ b0 → Function.Injective (fun a => sq a b)) := by
  have hdiff : sq a0 b0 ≠ L a0 b0 := by
    intro heq
    apply hnot
    have hall : sq = L := by
      funext a b
      by_cases h : (a, b) = (a0, b0)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact heq
      · exact hagree a b h
    rw [hall]; exact ⟨hLr, hLc⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hinj
    have hsurj := Finite.injective_iff_surjective.mp hinj
    obtain ⟨b, hb⟩ := hsurj (L a0 b0)
    by_cases hbb0 : b = b0
    · subst hbb0; exact hdiff hb
    · have h1 := hagree a0 b (fun h => hbb0 (Prod.mk.inj h).2)
      dsimp only at hb
      rw [h1] at hb
      exact hbb0 ((hLr a0).1 hb)
  · intro a ha b1 b2 h
    dsimp only at h
    rw [hagree a b1 (fun h' => ha (Prod.mk.inj h').1),
        hagree a b2 (fun h' => ha (Prod.mk.inj h').1)] at h
    exact (hLr a).1 h
  · intro hinj
    have hsurj := Finite.injective_iff_surjective.mp hinj
    obtain ⟨a, ha⟩ := hsurj (L a0 b0)
    by_cases haa0 : a = a0
    · subst haa0; exact hdiff ha
    · have h1 := hagree a b0 (fun h => haa0 (Prod.mk.inj h).1)
      dsimp only at ha
      rw [h1] at ha
      exact haa0 ((hLc b0).1 ha)
  · intro b hb a1 a2 h
    dsimp only at h
    rw [hagree a1 b (fun h' => hb (Prod.mk.inj h').2),
        hagree a2 b (fun h' => hb (Prod.mk.inj h').2)] at h
    exact (hLc b).1 h

/-- Frame-10 injectivity requiring `IsQuasigroupOp` ONLY at `J0 = clebschFrame10 O p 1`
(not at all 16 vertices!), used to eliminate defective vertices at equality `t = q^5`. -/
private lemma clebsch_frame_free10_injective_of_J0
    {S : Type*} [Fintype S] [DecidableEq S]
    (C : Finset (Fin 16 → S))
    (hrec : ∀ x : Fin 16, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
      (∀ y : Fin 16, clebschAdj y x → c₁ y = c₂ y) → c₁ x = c₂ x)
    (O : Fin 16) (p : Equiv.Perm (Fin 5))
    (fJ0 : (Fin 5 → S) → S)
    (hfJ0_q : IsQuasigroupOp fJ0)
    (hfJ0_rec : ∀ c ∈ C, fJ0 (fun k => c (xor16 (clebschFrame10 O p 1) (clebschStep k))) =
      c (clebschFrame10 O p 1)) :
    Function.Injective (fun c : {c // c ∈ C} => fun i : Fin 10 => c.1 (clebschFrame10 O p i)) := by
  intro c1 c2 hproj
  have hf10 : ∀ i : Fin 10, c1.1 (clebschFrame10 O p i) = c2.1 (clebschFrame10 O p i) :=
    fun i => congrFun hproj i
  let s : Fin 5 → Fin 16 := fun k => clebschStep (p k)
  let T0 := xor16 O (s 0)
  let T1 := xor16 O (s 1)
  let T2 := xor16 O (s 2)
  let P := xor16 (xor16 O (s 3)) (s 4)
  let D := xor16 O (s 3)
  let E := xor16 O (s 4)
  let J0 := clebschFrame10 O p 1
  have h123 := clebsch_three_eq_two p O
  have hrec_p : ∀ v : Fin 16,
      (∀ r : Fin 5, c1.1 (xor16 v (s r)) = c2.1 (xor16 v (s r))) → c1.1 v = c2.1 v := by
    intro v hnbr
    refine hrec v c1.1 c1.2 c2.1 c2.2 (fun y hy => ?_)
    rcases (clebschAdj_iff_exists_step v y).mp hy with ⟨k, rfl⟩
    have h := hnbr (p.symm k)
    simpa [s] using h
  have hT0 : c1.1 T0 = c2.1 T0 := by
    refine hrec_p T0 (fun r => ?_)
    fin_cases r
    · change c1.1 (xor16 T0 (s 0)) = c2.1 (xor16 T0 (s 0))
      rw [show xor16 T0 (s 0) = O from xor16_cancel_right O (s 0)]; exact hf10 0
    · exact hf10 3
    · exact hf10 2
    · exact hf10 4
    · exact hf10 5
  have hT1 : c1.1 T1 = c2.1 T1 := by
    refine hrec_p T1 (fun r => ?_)
    fin_cases r
    · change c1.1 (xor16 T1 (s 0)) = c2.1 (xor16 T1 (s 0))
      have heq : xor16 T1 (s 0) = clebschFrame10 O p 3 := by dsimp only [T1, clebschFrame10, s]; ac_rfl
      rw [heq]; exact hf10 3
    · change c1.1 (xor16 T1 (s 1)) = c2.1 (xor16 T1 (s 1))
      rw [show xor16 T1 (s 1) = O from xor16_cancel_right O (s 1)]; exact hf10 0
    · exact hf10 1
    · exact hf10 6
    · exact hf10 7
  have hT2 : c1.1 T2 = c2.1 T2 := by
    refine hrec_p T2 (fun r => ?_)
    fin_cases r
    · change c1.1 (xor16 T2 (s 0)) = c2.1 (xor16 T2 (s 0))
      have heq : xor16 T2 (s 0) = clebschFrame10 O p 2 := by dsimp only [T2, clebschFrame10, s]; ac_rfl
      rw [heq]; exact hf10 2
    · change c1.1 (xor16 T2 (s 1)) = c2.1 (xor16 T2 (s 1))
      have heq : xor16 T2 (s 1) = clebschFrame10 O p 1 := by dsimp only [T2, clebschFrame10, s]; ac_rfl
      rw [heq]; exact hf10 1
    · change c1.1 (xor16 T2 (s 2)) = c2.1 (xor16 T2 (s 2))
      rw [show xor16 T2 (s 2) = O from xor16_cancel_right O (s 2)]; exact hf10 0
    · exact hf10 8
    · exact hf10 9
  have hP : c1.1 P = c2.1 P := by
    have hJ0_eq : fJ0 (fun k => c1.1 (xor16 J0 (clebschStep k))) =
        fJ0 (fun k => c2.1 (xor16 J0 (clebschStep k))) := by
      rw [hfJ0_rec c1.1 c1.2, hfJ0_rec c2.1 c2.2]; exact hf10 1
    have hJ0_p0 : xor16 J0 (clebschStep (p 0)) = P := h123.1
    have hother : ∀ k : Fin 5, k ≠ p 0 →
        c1.1 (xor16 J0 (clebschStep k)) = c2.1 (xor16 J0 (clebschStep k)) := by
      intro k hk
      have hkeq : k = p (p.symm k) := (p.apply_symm_apply k).symm
      rw [hkeq]
      generalize hr : p.symm k = r
      have hr0 : r ≠ 0 := fun h => hk (by rw [hkeq, hr, h])
      fin_cases r
      · exact absurd rfl hr0
      · change c1.1 (xor16 J0 (s 1)) = c2.1 (xor16 J0 (s 1))
        have heq : xor16 J0 (s 1) = T2 := by
          dsimp only [J0, T2, clebschFrame10, s]
          calc xor16 (xor16 (xor16 O (clebschStep (p 1))) (clebschStep (p 2))) (clebschStep (p 1))
              = xor16 (xor16 (xor16 O (clebschStep (p 2))) (clebschStep (p 1))) (clebschStep (p 1)) := by ac_rfl
            _ = xor16 O (clebschStep (p 2)) := xor16_cancel_right _ _
        rw [heq]; exact hT2
      · change c1.1 (xor16 J0 (s 2)) = c2.1 (xor16 J0 (s 2))
        rw [show xor16 J0 (s 2) = T1 from xor16_cancel_right _ _]; exact hT1
      · change c1.1 (xor16 J0 (s 3)) = c2.1 (xor16 J0 (s 3))
        rw [show xor16 J0 (s 3) = clebschFrame10 O p 5 from h123.2.1]; exact hf10 5
      · change c1.1 (xor16 J0 (s 4)) = c2.1 (xor16 J0 (s 4))
        rw [show xor16 J0 (s 4) = clebschFrame10 O p 4 from h123.2.2.1]; exact hf10 4
    have hupd : (fun k => c2.1 (xor16 J0 (clebschStep k))) =
        Function.update (fun k => c1.1 (xor16 J0 (clebschStep k))) (p 0) (c2.1 P) := by
      funext k; by_cases hk : k = p 0
      · subst hk; simp [hJ0_p0]
      · simp [hk, hother k hk]
    have hupd1 : (fun k => c1.1 (xor16 J0 (clebschStep k))) =
        Function.update (fun k => c1.1 (xor16 J0 (clebschStep k))) (p 0) (c1.1 P) := by
      funext k; by_cases hk : k = p 0
      · subst hk; simp [hJ0_p0]
      · simp [hk]
    conv_lhs at hJ0_eq => rw [hupd1]
    conv_rhs at hJ0_eq => rw [hupd]
    exact (hfJ0_q (p 0) _).1 hJ0_eq
  have hD : c1.1 D = c2.1 D := by
    refine hrec_p D (fun r => ?_)
    fin_cases r
    · change c1.1 (xor16 D (s 0)) = c2.1 (xor16 D (s 0))
      have heq : xor16 D (s 0) = clebschFrame10 O p 4 := by dsimp only [D, clebschFrame10, s]; ac_rfl
      rw [heq]; exact hf10 4
    · change c1.1 (xor16 D (s 1)) = c2.1 (xor16 D (s 1))
      have heq : xor16 D (s 1) = clebschFrame10 O p 6 := by dsimp only [D, clebschFrame10, s]; ac_rfl
      rw [heq]; exact hf10 6
    · change c1.1 (xor16 D (s 2)) = c2.1 (xor16 D (s 2))
      have heq : xor16 D (s 2) = clebschFrame10 O p 8 := by dsimp only [D, clebschFrame10, s]; ac_rfl
      rw [heq]; exact hf10 8
    · change c1.1 (xor16 D (s 3)) = c2.1 (xor16 D (s 3))
      rw [show xor16 D (s 3) = O from xor16_cancel_right O (s 3)]; exact hf10 0
    · exact hP
  have hE : c1.1 E = c2.1 E := by
    refine hrec_p E (fun r => ?_)
    fin_cases r
    · change c1.1 (xor16 E (s 0)) = c2.1 (xor16 E (s 0))
      have heq : xor16 E (s 0) = clebschFrame10 O p 5 := by dsimp only [E, clebschFrame10, s]; ac_rfl
      rw [heq]; exact hf10 5
    · change c1.1 (xor16 E (s 1)) = c2.1 (xor16 E (s 1))
      have heq : xor16 E (s 1) = clebschFrame10 O p 7 := by dsimp only [E, clebschFrame10, s]; ac_rfl
      rw [heq]; exact hf10 7
    · change c1.1 (xor16 E (s 2)) = c2.1 (xor16 E (s 2))
      have heq : xor16 E (s 2) = clebschFrame10 O p 9 := by dsimp only [E, clebschFrame10, s]; ac_rfl
      rw [heq]; exact hf10 9
    · change c1.1 (xor16 E (s 3)) = c2.1 (xor16 E (s 3))
      have heq : xor16 E (s 3) = P := by dsimp only [E, P, s]; ac_rfl
      rw [heq]; exact hP
    · change c1.1 (xor16 E (s 4)) = c2.1 (xor16 E (s 4))
      rw [show xor16 E (s 4) = O from xor16_cancel_right O (s 4)]; exact hf10 0
  apply Subtype.ext; funext v
  rcases clebsch_frame_cover O p v with ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hf10 i
  · exact hT0
  · exact hT1
  · exact hT2
  · exact hP
  · exact hD
  · exact hE

/-- Helper: in `K_{N, N}`, any non-constant labeling of left and right vertices has at least `N`
disagreeing edges. -/
private lemma complete_bipartite_disagree_ge'
    {L R α : Type*} [Fintype L] [Fintype R] [DecidableEq α]
    (hcard : Fintype.card L = Fintype.card R)
    (cL : L → α) (cR : R → α)
    (hneq : ∃ l : L, ∃ r : R, cL l ≠ cR r) :
    Fintype.card L ≤
      (Finset.univ.filter (fun p : L × R => cL p.1 ≠ cR p.2)).card := by
  classical
  rcases hneq with ⟨l0, r0, hl0r0⟩
  by_cases hall : ∀ r : R, cL l0 ≠ cR r
  · have hsub : (Finset.univ : Finset R).image (fun r => (l0, r)) ⊆
        Finset.univ.filter (fun p : L × R => cL p.1 ≠ cR p.2) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall r⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_univ, ← hcard] at hle
    exact hle
  · push Not at hall
    rcases hall with ⟨r1, hr1⟩
    have hpick : ∀ l : L, ∃ r : R, cL l ≠ cR r := fun l => by
      by_cases h : cL l = cR r0
      · exact ⟨r1, by rw [h, ← hr1]; exact hl0r0.symm⟩
      · exact ⟨r0, h⟩
    let φ : L → L × R := fun l => (l, (hpick l).choose)
    have hsub : (Finset.univ : Finset L).image φ ⊆
        Finset.univ.filter (fun p : L × R => cL p.1 ≠ cR p.2) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨l, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpick l).choose_spec⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ] at hle
    exact hle

/-- Local copy of the 5-cube cocycle alignment lemma (reusing public `quasigroup_fiber_to_abelian`,
`shared_pair_cocycle_commutes`, `hypercube_cocycle_exact_same_carrier`, `cubeDoubleCover_bijective`
from `StorageCodeRigidity.lean`). -/
private lemma clebsch_cocycle_align'
    {S : Type*} [Fintype S] [DecidableEq S]
    (f : Fin 16 → (Fin 5 → S) → S)
    (hf_q : ∀ v : Fin 16, IsQuasigroupOp (f v))
    (z0 : Fin 16 → S)
    (hz0 : ∀ v : Fin 16, f v (fun k => z0 (xor16 v (clebschStep k))) = z0 v)
    (hshared_fib : ∀ (v : Fin 16) (k1 k2 : Fin 5), k1 ≠ k2 →
      let w := xor16 (xor16 v (clebschStep k1)) (clebschStep k2)
      (∀ (ctx1 ctx2 : Fin 5 → S) (a b a' b' : S),
        f v (Function.update (Function.update ctx1 k1 a) k2 b) =
          f v (Function.update (Function.update ctx1 k1 a') k2 b') →
        f v (Function.update (Function.update ctx2 k1 a) k2 b) =
          f v (Function.update (Function.update ctx2 k1 a') k2 b')) ∧
      (∀ (ctxv ctxw : Fin 5 → S) (a b a' b' : S),
        f v (Function.update (Function.update ctxv k1 a) k2 b) =
          f v (Function.update (Function.update ctxv k1 a') k2 b') →
        f w (Function.update (Function.update ctxw k2 a) k1 b) =
          f w (Function.update (Function.update ctxw k2 a') k1 b'))) :
    ∃ (instG : AddCommGroup S) (π Φ : Fin 16 → (S ≃ S)),
      (∀ v : Fin 16, Φ v (@Zero.zero S instG.toZero) = @Zero.zero S instG.toZero) ∧
      (∀ (v : Fin 16) (x : Fin 5 → S),
        Φ v (π v (f v x)) =
          @Finset.sum (Fin 5) S instG.toAddCommMonoid Finset.univ
            (fun k => π (xor16 v (clebschStep k)) (x k))) := by
  classical
  have hloc_grp : ∀ v : Fin 16,
      ∃ (inst : AddCommGroup S),
        @Zero.zero S inst.toZero = z0 v ∧
        (∀ k : Fin 5, Function.Bijective (fun x : S =>
          f v (Function.update (fun j => z0 (xor16 v (clebschStep j))) k x))) ∧
        (∀ k : Fin 5,
          f v (Function.update (fun j => z0 (xor16 v (clebschStep j))) k (z0 (xor16 v (clebschStep k)))) =
            @Zero.zero S inst.toZero) ∧
        (∀ x : Fin 5 → S,
          f v x = @Finset.sum (Fin 5) S inst.toAddCommMonoid Finset.univ (fun k =>
            f v (Function.update (fun j => z0 (xor16 v (clebschStep j))) k (x k)))) := by
    intro v
    have hfib_v : HasConstPairFibers (f v) := fun i j hij => (hshared_fib v i j hij).1
    have h := quasigroup_fiber_to_abelian (show 3 ≤ Fintype.card (Fin 5) by decide)
      (f v) (hf_q v) hfib_v (fun j => z0 (xor16 v (clebschStep j)))
    have hfz0 : f v (fun j => z0 (xor16 v (clebschStep j))) = z0 v := hz0 v
    simpa only [hfz0] using h
  let instRow : Fin 16 → AddCommGroup S := fun v => (hloc_grp v).choose
  have hRow_zero : ∀ v : Fin 16, @Zero.zero S (instRow v).toZero = z0 v :=
    fun v => (hloc_grp v).choose_spec.1
  let B : Fin 16 → Fin 5 → (S ≃ S) := fun v k =>
    Equiv.ofBijective (fun x : S => f v (Function.update (fun j => z0 (xor16 v (clebschStep j))) k x))
      ((hloc_grp v).choose_spec.2.1 k)
  have hB_zero : ∀ v k, B v k (z0 (xor16 v (clebschStep k))) = @Zero.zero S (instRow v).toZero :=
    fun v k => (hloc_grp v).choose_spec.2.2.1 k
  have hRow_sum : ∀ v x,
      f v x = @Finset.sum (Fin 5) S (instRow v).toAddCommMonoid Finset.univ (fun k => B v k (x k)) :=
    fun v x => (hloc_grp v).choose_spec.2.2.2 x
  have hcocycle : ∀ (v : Fin 16) (k1 k2 : Fin 5), k1 ≠ k2 →
      let w := xor16 (xor16 v (clebschStep k1)) (clebschStep k2)
      (∀ a : S, B w k2 ((B v k1).symm a) = B w k1 ((B v k2).symm a)) ∧
      (∀ a b : S,
        B w k2 ((B v k1).symm (@HAdd.hAdd S S S (@instHAdd S (instRow v).toAdd) a b)) =
          @HAdd.hAdd S S S (@instHAdd S (instRow w).toAdd)
            (B w k2 ((B v k1).symm a)) (B w k2 ((B v k1).symm b))) := by
    intro v k1 k2 hk12
    let w := xor16 (xor16 v (clebschStep k1)) (clebschStep k2)
    have hw_k2 : xor16 w (clebschStep k2) = xor16 v (clebschStep k1) := xor16_cancel_right _ _
    have hw_k1 : xor16 w (clebschStep k1) = xor16 v (clebschStep k2) := by
      dsimp only [w]
      calc xor16 (xor16 (xor16 v (clebschStep k1)) (clebschStep k2)) (clebschStep k1)
          = xor16 (xor16 (xor16 v (clebschStep k2)) (clebschStep k1)) (clebschStep k1) := by ac_rfl
        _ = xor16 v (clebschStep k2) := xor16_cancel_right _ _
    have hpair_eq : ∀ a b a' b' : S,
        @HAdd.hAdd S S S (@instHAdd S (instRow v).toAdd) (B v k1 a) (B v k2 b) =
          @HAdd.hAdd S S S (@instHAdd S (instRow v).toAdd) (B v k1 a') (B v k2 b') →
        @HAdd.hAdd S S S (@instHAdd S (instRow w).toAdd) (B w k2 a) (B w k1 b) =
          @HAdd.hAdd S S S (@instHAdd S (instRow w).toAdd) (B w k2 a') (B w k1 b') := by
      intro a b a' b' hsum_v
      let ctxv : Fin 5 → S := fun j => z0 (xor16 v (clebschStep j))
      let ctxw : Fin 5 → S := fun j => z0 (xor16 w (clebschStep j))
      have heval_v : ∀ u1 u2 : S,
          f v (Function.update (Function.update ctxv k1 u1) k2 u2) =
            @HAdd.hAdd S S S (@instHAdd S (instRow v).toAdd) (B v k1 u1) (B v k2 u2) := by
        intro u1 u2
        rw [hRow_sum v]
        let _ : AddCommGroup S := instRow v
        have hk2_mem : k2 ∈ (Finset.univ.erase k1 : Finset (Fin 5)) :=
          Finset.mem_erase.mpr ⟨hk12.symm, Finset.mem_univ k2⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k1),
            ← Finset.add_sum_erase (Finset.univ.erase k1) _ hk2_mem]
        have hrest : ∑ j ∈ (Finset.univ.erase k1).erase k2,
            B v j (Function.update (Function.update ctxv k1 u1) k2 u2 j) = 0 := by
          refine Finset.sum_eq_zero (fun j hj => ?_)
          have hj2 : j ≠ k2 := (Finset.mem_erase.mp hj).1
          have hj1 : j ≠ k1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp only [Function.update_of_ne hj2, Function.update_of_ne hj1, ctxv]
          exact hB_zero v j
        rw [hrest, add_zero]
        simp [hk12]
      have heval_w : ∀ u1 u2 : S,
          f w (Function.update (Function.update ctxw k2 u1) k1 u2) =
            @HAdd.hAdd S S S (@instHAdd S (instRow w).toAdd) (B w k2 u1) (B w k1 u2) := by
        intro u1 u2
        rw [hRow_sum w]
        let _ : AddCommGroup S := instRow w
        have hk1_mem : k1 ∈ (Finset.univ.erase k2 : Finset (Fin 5)) :=
          Finset.mem_erase.mpr ⟨hk12, Finset.mem_univ k1⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k2),
            ← Finset.add_sum_erase (Finset.univ.erase k2) _ hk1_mem]
        have hrest : ∑ j ∈ (Finset.univ.erase k2).erase k1,
            B w j (Function.update (Function.update ctxw k2 u1) k1 u2 j) = 0 := by
          refine Finset.sum_eq_zero (fun j hj => ?_)
          have hj1 : j ≠ k1 := (Finset.mem_erase.mp hj).1
          have hj2 : j ≠ k2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp only [Function.update_of_ne hj1, Function.update_of_ne hj2, ctxw]
          exact hB_zero w j
        rw [hrest, add_zero]
        simp [hk12.symm]
      have hfv_eq : f v (Function.update (Function.update ctxv k1 a) k2 b) =
          f v (Function.update (Function.update ctxv k1 a') k2 b') := by
        rw [heval_v a b, heval_v a' b', hsum_v]
      have hfw_eq := (hshared_fib v k1 k2 hk12).2 ctxv ctxw a b a' b' hfv_eq
      rwa [heval_w a b, heval_w a' b'] at hfw_eq
    have hsp := @shared_pair_cocycle_commutes S S S (instRow v) (instRow w)
      (B v k1) (B v k2) (B w k2) (B w k1)
      (z0 (xor16 v (clebschStep k1))) (z0 (xor16 v (clebschStep k2)))
      (hB_zero v k1) (hB_zero v k2)
      (by rw [← hw_k2]; exact hB_zero w k2)
      (by rw [← hw_k1]; exact hB_zero w k1)
      hpair_eq
    rcases hsp with ⟨hαβ, ⟨φ, hφ⟩⟩
    dsimp only at hφ
    refine ⟨fun a => congrFun hαβ a, fun a b => ?_⟩
    change B w k2 ((B v k1).symm (@HAdd.hAdd S S S (@instHAdd S (instRow v).toAdd) a b)) =
      @HAdd.hAdd S S S (@instHAdd S (instRow w).toAdd)
        (B w k2 ((B v k1).symm a)) (B w k2 ((B v k1).symm b))
    rw [← hφ, ← hφ, ← hφ]
    exact @AddEquiv.map_add S S (instRow v).toAdd (instRow w).toAdd φ a b
  let r0 : Fin 16 → Fin 16 := fun u => xor16 u (clebschStep 0)
  let Ccol : Fin 16 → (S ≃ S) := fun u => B (r0 u) 0
  let instCube : (Fin 5 → Bool) → AddCommGroup S := fun x =>
    if cubeParity x = false then instRow (cubeToClebsch x) else instRow (r0 (cubeToClebsch x))
  have hinstCube_false : ∀ x, cubeParity x = false → instCube x = instRow (cubeToClebsch x) :=
    fun x hp => by simp [instCube, hp]
  have hinstCube_true : ∀ x, cubeParity x = true → instCube x = instRow (r0 (cubeToClebsch x)) :=
    fun x hp => by simp [instCube, hp]
  let E : (Fin 5 → Bool) → Fin 5 → (S ≃ S) := fun x k =>
    if cubeParity x = false then
      (B (cubeToClebsch x) k).symm.trans (Ccol (xor16 (cubeToClebsch x) (clebschStep k)))
    else
      (Ccol (cubeToClebsch x)).symm.trans (B (xor16 (cubeToClebsch x) (clebschStep k)) k)
  have hcol_to_row_add : ∀ (u : Fin 16) (k : Fin 5) (a b : S),
      B (xor16 u (clebschStep k)) k
          ((Ccol u).symm (@HAdd.hAdd S S S (@instHAdd S (instRow (r0 u)).toAdd) a b)) =
        @HAdd.hAdd S S S (@instHAdd S (instRow (xor16 u (clebschStep k))).toAdd)
          (B (xor16 u (clebschStep k)) k ((Ccol u).symm a))
          (B (xor16 u (clebschStep k)) k ((Ccol u).symm b)) := by
    intro u k a b
    by_cases hk0 : k = 0
    · subst hk0; simp [Ccol, r0]
    · have hw_eq : xor16 (xor16 (r0 u) (clebschStep 0)) (clebschStep k) = xor16 u (clebschStep k) := by
        dsimp only [r0]; rw [xor16_cancel_right]
      have h := (hcocycle (r0 u) 0 k (Ne.symm hk0)).2 a b
      revert h; rw [hw_eq]; intro h; exact h
  have hE_add : ∀ (x : Fin 5 → Bool) (k : Fin 5) (a b : S),
      E x k (@HAdd.hAdd S S S (@instHAdd S (instCube x).toAdd) a b) =
        @HAdd.hAdd S S S (@instHAdd S (instCube (toggleBit x k)).toAdd) (E x k a) (E x k b) := by
    intro x k a b
    have hpar := cubeParity_toggleBit x k
    have hcl := cubeToClebsch_toggleBit x k
    by_cases hp : cubeParity x = false
    · have hp' : cubeParity (toggleBit x k) = true := by rw [hpar, hp]; rfl
      rw [hinstCube_false x hp, hinstCube_true (toggleBit x k) hp', hcl]
      simp only [E, hp, ↓reduceIte, Equiv.trans_apply]
      let u := xor16 (cubeToClebsch x) (clebschStep k)
      have hv_eq : xor16 u (clebschStep k) = cubeToClebsch x := xor16_cancel_right _ _
      have h1 := hcol_to_row_add u k (Ccol u ((B (cubeToClebsch x) k).symm a))
        (Ccol u ((B (cubeToClebsch x) k).symm b))
      revert h1; rw [hv_eq]; intro h1
      simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h1
      have h2 : B (cubeToClebsch x) k ((Ccol u).symm
            (Ccol u ((B (cubeToClebsch x) k).symm (@HAdd.hAdd S S S (@instHAdd S (instRow (cubeToClebsch x)).toAdd) a b)))) =
          B (cubeToClebsch x) k ((Ccol u).symm
            (@HAdd.hAdd S S S (@instHAdd S (instRow (r0 u)).toAdd)
              (Ccol u ((B (cubeToClebsch x) k).symm a))
              (Ccol u ((B (cubeToClebsch x) k).symm b)))) := by
        rw [h1, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      exact (Ccol u).symm.injective ((B (cubeToClebsch x) k).injective h2)
    · have hpt : cubeParity x = true := by cases h : cubeParity x <;> simp_all
      have hp' : cubeParity (toggleBit x k) = false := by rw [hpar, hpt]; rfl
      rw [hinstCube_true x hpt, hinstCube_false (toggleBit x k) hp', hcl]
      simp only [E, hpt, Bool.true_eq_false, ↓reduceIte, Equiv.trans_apply]
      exact hcol_to_row_add (cubeToClebsch x) k a b
  have hE_symm : ∀ (x : Fin 5 → Bool) (k : Fin 5) (a : S), E (toggleBit x k) k (E x k a) = a := by
    intro x k a
    have hpar := cubeParity_toggleBit x k
    have hcl := cubeToClebsch_toggleBit x k
    have hback : xor16 (xor16 (cubeToClebsch x) (clebschStep k)) (clebschStep k) = cubeToClebsch x :=
      xor16_cancel_right _ _
    by_cases hp : cubeParity x = false
    · have hp' : cubeParity (toggleBit x k) = true := by rw [hpar, hp]; rfl
      simp only [E, hp, hp', ↓reduceIte, Bool.true_eq_false, hcl, hback, Equiv.trans_apply,
        Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    · have hpt : cubeParity x = true := by cases h : cubeParity x <;> simp_all
      have hp' : cubeParity (toggleBit x k) = false := by rw [hpar, hpt]; rfl
      simp only [E, hpt, hp', ↓reduceIte, Bool.true_eq_false, hcl, hback, Equiv.trans_apply,
        Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have hE_sq : ∀ (x : Fin 5 → Bool) (j k : Fin 5), j ≠ k → ∀ a : S,
      E (toggleBit x j) k (E x j a) = E (toggleBit x k) j (E x k a) := by
    intro x j k hjk a
    have hparj := cubeParity_toggleBit x j
    have hpark := cubeParity_toggleBit x k
    have hclj := cubeToClebsch_toggleBit x j
    have hclk := cubeToClebsch_toggleBit x k
    let v := cubeToClebsch x
    have hcomm : xor16 (xor16 v (clebschStep k)) (clebschStep j) =
        xor16 (xor16 v (clebschStep j)) (clebschStep k) := by ac_rfl
    by_cases hp : cubeParity x = false
    · have hpj : cubeParity (toggleBit x j) = true := by rw [hparj, hp]; rfl
      have hpk : cubeParity (toggleBit x k) = true := by rw [hpark, hp]; rfl
      simp only [E, hp, hpj, hpk, ↓reduceIte, Bool.true_eq_false, hclj, hclk, Equiv.trans_apply,
        Equiv.symm_apply_apply]
      change B (xor16 (xor16 v (clebschStep j)) (clebschStep k)) k ((B v j).symm a) =
        B (xor16 (xor16 v (clebschStep k)) (clebschStep j)) j ((B v k).symm a)
      rw [hcomm]
      exact (hcocycle v j k hjk).1 a
    · have hpt : cubeParity x = true := by cases h : cubeParity x <;> simp_all
      have hpj : cubeParity (toggleBit x j) = false := by rw [hparj, hpt]; rfl
      have hpk : cubeParity (toggleBit x k) = false := by rw [hpark, hpt]; rfl
      simp only [E, hpt, hpj, hpk, ↓reduceIte, Bool.true_eq_false, hclj, hclk, Equiv.trans_apply]
      change Ccol (xor16 (xor16 v (clebschStep j)) (clebschStep k))
          ((B (xor16 v (clebschStep j)) k).symm (B (xor16 v (clebschStep j)) j ((Ccol v).symm a))) =
        Ccol (xor16 (xor16 v (clebschStep k)) (clebschStep j))
          ((B (xor16 v (clebschStep k)) j).symm (B (xor16 v (clebschStep k)) k ((Ccol v).symm a)))
      rw [hcomm]
      congr 1
      let v1 := xor16 v (clebschStep j)
      let v2 := xor16 v (clebschStep k)
      have hv2_eq : xor16 (xor16 v1 (clebschStep j)) (clebschStep k) = v2 := by
        dsimp only [v1, v2]; rw [xor16_cancel_right]
      have hcoc := (hcocycle v1 j k hjk).1 (B v1 j ((Ccol v).symm a))
      rw [hv2_eq, Equiv.symm_apply_apply] at hcoc
      apply (B v2 j).injective
      rw [Equiv.apply_symm_apply]
      exact hcoc.symm
  obtain ⟨T, hT_add, hT_edge⟩ := hypercube_cocycle_exact_same_carrier instCube E hE_add hE_symm hE_sq
  let instG : AddCommGroup S := instCube (fun _ => false)
  let _ : AddCommGroup S := instG
  let eDC : (Fin 5 → Bool) ≃ (Bool × Fin 16) := Equiv.ofBijective _ cubeDoubleCover_bijective
  let rowCube : Fin 16 → (Fin 5 → Bool) := fun v => eDC.symm (false, v)
  let colCube : Fin 16 → (Fin 5 → Bool) := fun u => eDC.symm (true, u)
  have hrow_par : ∀ v, cubeParity (rowCube v) = false := fun v =>
    congrArg Prod.fst (eDC.apply_symm_apply (false, v))
  have hrow_cl : ∀ v, cubeToClebsch (rowCube v) = v := fun v =>
    congrArg Prod.snd (eDC.apply_symm_apply (false, v))
  have hcol_par : ∀ u, cubeParity (colCube u) = true := fun u =>
    congrArg Prod.fst (eDC.apply_symm_apply (true, u))
  have hcol_cl : ∀ u, cubeToClebsch (colCube u) = u := fun u =>
    congrArg Prod.snd (eDC.apply_symm_apply (true, u))
  have htoggle_col : ∀ (u : Fin 16) (k : Fin 5),
      toggleBit (colCube u) k = rowCube (xor16 u (clebschStep k)) := by
    intro u k
    apply eDC.injective
    dsimp only [rowCube]
    rw [eDC.apply_symm_apply]
    apply Prod.ext
    · change cubeParity (toggleBit (colCube u) k) = false
      rw [cubeParity_toggleBit, hcol_par u]; rfl
    · change cubeToClebsch (toggleBit (colCube u) k) = xor16 u (clebschStep k)
      rw [cubeToClebsch_toggleBit, hcol_cl u]
  let R : Fin 16 → (S ≃ S) := fun v => T (rowCube v)
  let Q : Fin 16 → (S ≃ S) := fun u => T (colCube u)
  let π : Fin 16 → (S ≃ S) := fun u => (Ccol u).trans (Q u)
  let Φ : Fin 16 → (S ≃ S) := fun v => (π v).symm.trans (R v)
  have hR_add : ∀ (v : Fin 16) (a b : S),
      R v (@HAdd.hAdd S S S (@instHAdd S (instRow v).toAdd) a b) = R v a + R v b := by
    intro v a b
    have h := hT_add (rowCube v) a b
    rw [hinstCube_false (rowCube v) (hrow_par v), hrow_cl v] at h
    exact h
  have hR_zero : ∀ v : Fin 16, R v (z0 v) = 0 := by
    intro v
    have h0 : @HAdd.hAdd S S S (@instHAdd S (instRow v).toAdd) (z0 v) (z0 v) = z0 v := by
      rw [← hRow_zero v]; let _ := instRow v; exact add_zero 0
    have h1 := hR_add v (z0 v) (z0 v)
    rw [h0] at h1
    exact add_left_cancel (a := R v (z0 v)) (h1.symm.trans (add_zero (R v (z0 v))).symm)
  have hR_B : ∀ (v : Fin 16) (k : Fin 5) (s : S),
      R v (B v k s) = π (xor16 v (clebschStep k)) s := by
    intro v k s
    let u := xor16 v (clebschStep k)
    have hv_eq : xor16 u (clebschStep k) = v := xor16_cancel_right v (clebschStep k)
    have h := hT_edge (colCube u) k (Ccol u s)
    rw [htoggle_col u k, hv_eq] at h
    have hE_eval : E (colCube u) k (Ccol u s) = B v k s := by
      simp only [E, hcol_par u, hcol_cl u, Bool.true_eq_false, ↓reduceIte, hv_eq,
        Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [hE_eval] at h
    exact h
  have hπ_zero : ∀ u : Fin 16, π u (z0 u) = 0 := by
    intro u
    let v := xor16 u (clebschStep 0)
    have hu_eq : xor16 v (clebschStep 0) = u := xor16_cancel_right u (clebschStep 0)
    rw [← hu_eq, ← hR_B v 0, hB_zero v 0, hRow_zero v, hR_zero v]
  have hΦ_zero : ∀ v : Fin 16, Φ v 0 = 0 := by
    intro v
    dsimp only [Φ, Equiv.trans_apply]
    have h1 : (π v).symm 0 = z0 v := by rw [Equiv.symm_apply_eq]; exact (hπ_zero v).symm
    rw [h1, hR_zero v]
  refine ⟨instG, π, Φ, hΦ_zero, fun v x => ?_⟩
  have h1 : Φ v (π v (f v x)) = R v (f v x) := by simp [Φ]
  rw [h1, hRow_sum v]
  have hR_sum5 : ∀ g : Fin 5 → S,
      R v (@Finset.sum (Fin 5) S (instRow v).toAddCommMonoid Finset.univ g) =
        ∑ k : Fin 5, R v (g k) := by
    intro g
    have h5 : ∀ (A : Finset (Fin 5)),
        R v (@Finset.sum (Fin 5) S (instRow v).toAddCommMonoid A g) = ∑ k ∈ A, R v (g k) := by
      intro A
      induction A using Finset.induction_on with
      | empty =>
        change R v (@Zero.zero S (instRow v).toZero) = 0
        rw [hRow_zero v, hR_zero v]
      | @insert a A ha ih =>
        have hins : @Finset.sum (Fin 5) S (instRow v).toAddCommMonoid (insert a A) g =
            @HAdd.hAdd S S S (@instHAdd S (instRow v).toAdd) (g a)
              (@Finset.sum (Fin 5) S (instRow v).toAddCommMonoid A g) := by
          let _ := instRow v
          exact Finset.sum_insert ha
        rw [hins, Finset.sum_insert ha, hR_add v, ih]
    exact h5 Finset.univ
  rw [hR_sum5]
  simp_rw [hR_B v]

/-- **Lemma D3 (`clebsch.tex` §4.3) — No Defective Vertex at Equality (`|C| = q^10 - q^5`):**
Given completed local tables `f` where missing-input vertices are quasigroups, balanced full-support
vertices are quasigroups, and defective vertices form an independent set, NO vertex can be defective! -/
private lemma clebsch_eq_no_defective_vertex
    {S : Type*} [Fintype S] [DecidableEq S]
    (hS2 : 2 ≤ Fintype.card S)
    (C : Finset (Fin 16 → S))
    (hrec : ∀ x : Fin 16, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
      (∀ y : Fin 16, clebschAdj y x → c₁ y = c₂ y) → c₁ x = c₂ x)
    (hcard : C.card = (Fintype.card S) ^ 10 - (Fintype.card S) ^ 5)
    (f : Fin 16 → (Fin 5 → S) → S)
    (hf_rec : ∀ c ∈ C, ∀ v : Fin 16, f v (fun k => c (xor16 v (clebschStep k))) = c v)
    (hf_missing_q : ∀ v : Fin 16,
      (∃ x0 : Fin 5 → S, C.filter (fun c => ∀ k : Fin 5, c (xor16 v (clebschStep k)) = x0 k) = ∅) →
      IsQuasigroupOp (f v))
    (hbalanced_is_q : ∀ v : Fin 16,
      (∀ x : Fin 5 → S, (C.filter (fun c => ∀ k : Fin 5, c (xor16 v (clebschStep k)) = x k)).Nonempty) →
      (∀ a : S, (Finset.univ.filter (fun x : Fin 5 → S => f v x = a)).card = (Fintype.card S) ^ 4) →
      IsQuasigroupOp (f v))
    (hdef_indep : ∀ v u : Fin 16, clebschAdj u v → ¬ IsQuasigroupOp (f v) → IsQuasigroupOp (f u)) :
    ∀ v : Fin 16, IsQuasigroupOp (f v) := by
  classical
  let q := Fintype.card S
  have hq_pos : 1 ≤ q := by omega
  have hq5_le_q10 : q ^ 5 ≤ q ^ 10 := Nat.pow_le_pow_right hq_pos (by omega)
  have hcard_fin5 : Fintype.card (Fin 5 → S) = q ^ 5 := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let fib : Fin 16 → (Fin 5 → S) → Finset (Fin 16 → S) := fun v x =>
    C.filter (fun c => ∀ k : Fin 5, c (xor16 v (clebschStep k)) = x k)
  intro v
  by_contra hv_def
  have hv_full : ∀ x : Fin 5 → S, (fib v x).Nonempty := fun x => by
    by_contra hemp
    exact hv_def (hf_missing_q v ⟨x, Finset.not_nonempty_iff_eq_empty.mp hemp⟩)
  let w1 := xor16 (xor16 v (clebschStep 3)) (clebschStep 4)
  let w2 := xor16 (xor16 v (clebschStep 1)) (clebschStep 2)
  have hw12_adj : clebschAdj w1 w2 := by
    have h : ∀ x : Fin 16, clebschAdj (xor16 (xor16 x (clebschStep 3)) (clebschStep 4))
        (xor16 (xor16 x (clebschStep 1)) (clebschStep 2)) := by decide
    exact h v
  have hex_p : ∃ p : Equiv.Perm (Fin 5),
      IsQuasigroupOp (f (xor16 (xor16 v (clebschStep (p 3))) (clebschStep (p 4)))) := by
    by_cases h1 : IsQuasigroupOp (f w1)
    · exact ⟨Equiv.refl (Fin 5), h1⟩
    · have h2 : IsQuasigroupOp (f w2) := hdef_indep w1 w2 (by exact clebschSimpleGraph.adj_symm hw12_adj) h1
      let fn : Fin 5 → Fin 5 := fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 1 | _ => 2
      have hfn_inj : Function.Injective fn := by decide
      exact ⟨Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hfn_inj), h2⟩
  rcases hex_p with ⟨p, hJ0_q'⟩
  let O := xor16 v (clebschStep (p 0))
  let s : Fin 5 → Fin 16 := fun r => clebschStep (p r)
  have hT0_eq : xor16 O (s 0) = v := xor16_cancel_right v (clebschStep (p 0))
  let J0 := clebschFrame10 O p 1
  let J1 := clebschFrame10 O p 2
  let T1 := xor16 O (s 1)
  let T2 := xor16 O (s 2)
  let P := xor16 (xor16 O (s 3)) (s 4)
  have h123 := clebsch_three_eq_two p O
  have hJ0_eq : J0 = xor16 (xor16 v (clebschStep (p 3))) (clebschStep (p 4)) := by
    dsimp only [J0, clebschFrame10]
    calc xor16 (xor16 O (clebschStep (p 1))) (clebschStep (p 2))
        = xor16 (xor16 (xor16 (xor16 O (clebschStep (p 1))) (clebschStep (p 2)))
            (clebschStep (p 0))) (clebschStep (p 0)) := (xor16_cancel_right _ _).symm
      _ = xor16 (xor16 (xor16 O (clebschStep (p 3))) (clebschStep (p 4))) (clebschStep (p 0)) := by
            rw [h123.1]
      _ = xor16 (xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 3))) (clebschStep (p 4)) := by ac_rfl
      _ = xor16 (xor16 v (clebschStep (p 3))) (clebschStep (p 4)) := by rw [hT0_eq]
  have hJ0_q : IsQuasigroupOp (f J0) := by rw [hJ0_eq]; exact hJ0_q'
  have hJ1_adj : clebschAdj J1 v := by
    refine (clebschAdj_iff_exists_step v J1).mpr ⟨p 2, ?_⟩
    change xor16 v (clebschStep (p 2)) = xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 2))
    rw [← hT0_eq]
  have hJ1_q : IsQuasigroupOp (f J1) := hdef_indep v J1 hJ1_adj hv_def
  let mkVctx : S → S → S → Fin 5 → S := fun vO vJ2 vJ1 k => match (p.symm k).val with
    | 0 => vO | 1 => vJ2 | 2 => vJ1 | _ => vO
  let sqL_of : S → S → S → S → S → S := fun vO vJ2 vJ1 a b =>
    f v (Function.update (Function.update (mkVctx vO vJ2 vJ1) (p 3) a) (p 4) b)
  have hex_nonlatin : ∃ vO vJ2 vJ1 : S,
      ¬ ((∀ a : S, Function.Bijective (fun b => sqL_of vO vJ2 vJ1 a b)) ∧
         (∀ b : S, Function.Bijective (fun a => sqL_of vO vJ2 vJ1 a b))) := by
    by_contra hall_lat; push Not at hall_lat
    have hline_bij : ∀ ctx : Fin 5 → S, Function.Bijective (fun a : S => f v (Function.update ctx (p 3) a)) := by
      intro ctx
      have hctx_eq : ∀ a : S, Function.update ctx (p 3) a =
          Function.update (Function.update (mkVctx (ctx (p 0)) (ctx (p 1)) (ctx (p 2))) (p 3) a) (p 4) (ctx (p 4)) := by
        intro a; funext k
        have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
        rw [hk]; generalize p.symm k = r
        have hp03 : p 0 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
        have hp04 : p 0 ≠ p 4 := fun h => absurd (p.injective h) (by decide)
        have hp13 : p 1 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
        have hp14 : p 1 ≠ p 4 := fun h => absurd (p.injective h) (by decide)
        have hp23 : p 2 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
        have hp24 : p 2 ≠ p 4 := fun h => absurd (p.injective h) (by decide)
        have hp34 : p 3 ≠ p 4 := fun h => absurd (p.injective h) (by decide)
        fin_cases r
        · simp [mkVctx, hp03, hp04]
        · simp [mkVctx, hp13, hp14]
        · simp [mkVctx, hp23, hp24]
        · simp [hp34]
        · simp [hp34.symm]
      simpa only [hctx_eq] using (hall_lat (ctx (p 0)) (ctx (p 1)) (ctx (p 2))).2 (ctx (p 4))
    apply hv_def
    refine hbalanced_is_q v hv_full (fun a => ?_)
    let Base := ∀ _ : ((Finset.univ : Finset (Fin 5)).erase (p 3)), S
    let mkL : Base → S → (Fin 5 → S) := fun b x k =>
      if hk : k = p 3 then x else b ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
    let e : (Fin 5 → S) ≃ Base × S :=
      { toFun := fun x => (fun ⟨k, _⟩ => x k, x (p 3))
        invFun := fun y => mkL y.1 y.2
        left_inv := fun x => by funext k; by_cases hk : k = p 3 <;> simp [mkL, hk]
        right_inv := fun ⟨b, x⟩ => by
          apply Prod.ext
          · funext ⟨k, hk⟩; simp [mkL, (Finset.mem_erase.mp hk).1]
          · simp [mkL] }
    have hBase_card : Fintype.card Base = q ^ 4 := by
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        Finset.card_erase_of_mem (Finset.mem_univ (p 3)), Finset.card_univ, Fintype.card_fin]
    have h1 : (Finset.univ.filter (fun x : Fin 5 → S => f v x = a)).card =
        ∑ b : Base, (Finset.univ.filter (fun x : S => f v (mkL b x) = a)).card := by
      have hbij : (Finset.univ.filter (fun x : Fin 5 → S => f v x = a)).card =
          (Finset.univ.filter (fun y : Base × S => f v (mkL y.1 y.2) = a)).card := by
        refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
        · intro x hx
          have hinv : mkL (e x).1 (e x).2 = x := e.left_inv x
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hinv]; exact (Finset.mem_filter.mp hx).2⟩
        · intro y hy
          exact ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, e.apply_symm_apply y⟩
      rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl (fun b _ => (Finset.card_filter _ _).symm)
    rw [h1]
    have hline1 : ∀ b : Base, (Finset.univ.filter (fun x : S => f v (mkL b x) = a)).card = 1 := by
      intro b
      have hmk : ∀ x : S, mkL b x = Function.update (mkL b a) (p 3) x := fun x => by
        funext k; by_cases hk : k = p 3 <;> simp [mkL, hk]
      have hbij := hline_bij (mkL b a)
      obtain ⟨sa, hsa⟩ := hbij.2 a
      have hsing : Finset.univ.filter (fun x : S => f v (mkL b x) = a) = {sa} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [hmk x]
        exact ⟨fun h => hbij.1 (h.trans hsa.symm), fun h => h ▸ hsa⟩
      rw [hsing, Finset.card_singleton]
    simp_rw [hline1]
    rw [Finset.sum_const, Finset.card_univ, hBase_card, smul_eq_mul, mul_one]
  rcases hex_nonlatin with ⟨vO, vJ2, vJ1, hsqL_nonlatin⟩
  let sqL : S → S → S := sqL_of vO vJ2 vJ1
  let proj : {c // c ∈ C} → (Fin 10 → S) := fun c i => c.1 (clebschFrame10 O p i)
  have hproj_inj := clebsch_frame_free10_injective_of_J0 C hrec O p (f J0) hJ0_q (fun c hc => hf_rec c hc J0)
  let present : Finset (Fin 10 → S) := Finset.univ.image proj
  let holes : Finset (Fin 10 → S) := Finset.univ \ present
  have hholes_card : holes.card = q ^ 5 := by
    have hpres : present.card = C.card := by
      rw [Finset.card_image_of_injective _ hproj_inj, Finset.card_univ, Fintype.card_coe]
    have htot : (Finset.univ : Finset (Fin 10 → S)).card = q ^ 10 := by
      rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), htot, hpres, hcard]
    have hle : q ^ 5 ≤ q ^ 10 := hq5_le_q10
    change q ^ 10 - (q ^ 10 - q ^ 5) = q ^ 5
    omega
  let mk10 : (Fin 5 → S) → S → S → (Fin 10 → S) := fun r a b i => match i.val with
    | 0 => vO | 1 => r 0 | 2 => vJ1 | 3 => vJ2 | 4 => a | 5 => b
    | 6 => r 1 | 7 => r 2 | 8 => r 3 | _ => r 4
  have hslice_latin : ∀ r : Fin 5 → S,
      ∃ sqR : S → S → S,
        (∀ a : S, Function.Bijective (fun b => sqR a b)) ∧
        (∀ b : S, Function.Bijective (fun a => sqR a b)) ∧
        ∀ a b : S, mk10 r a b ∈ present → sqL a b = sqR a b := by
    intro r
    let j0 := r 0; let vx1 := r 1; let vy1 := r 2; let vx2 := r 3; let vy2 := r 4
    let t1 := f T1 (fun k => match (p.symm k).val with
      | 0 => vJ2 | 1 => vO | 2 => j0 | 3 => vx1 | _ => vy1)
    let t2 := f T2 (fun k => match (p.symm k).val with
      | 0 => vJ1 | 1 => j0 | 2 => vO | 3 => vx2 | _ => vy2)
    let mkJ0 : S → S → S → Fin 5 → S := fun a b z k => match (p.symm k).val with
      | 0 => z | 1 => t2 | 2 => t1 | 3 => b | _ => a
    let invP : S → S → S := fun a b =>
      (Equiv.ofBijective (fun z => f J0 (Function.update (mkJ0 a b vO) (p 0) z)) (hJ0_q (p 0) _)).symm j0
    have hinvP_spec : ∀ a b : S, f J0 (mkJ0 a b (invP a b)) = j0 := by
      intro a b
      have heq : mkJ0 a b (invP a b) = Function.update (mkJ0 a b vO) (p 0) (invP a b) := by
        funext k
        have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
        rw [hk]; generalize p.symm k = idx
        fin_cases idx
        · simp [mkJ0]
        · have hne : p 1 ≠ p 0 := fun h => absurd (p.injective h) (by decide); simp [mkJ0, hne]
        · have hne : p 2 ≠ p 0 := fun h => absurd (p.injective h) (by decide); simp [mkJ0, hne]
        · have hne : p 3 ≠ p 0 := fun h => absurd (p.injective h) (by decide); simp [mkJ0, hne]
        · have hne : p 4 ≠ p 0 := fun h => absurd (p.injective h) (by decide); simp [mkJ0, hne]
      rw [heq]; exact (Equiv.ofBijective _ (hJ0_q (p 0) _)).apply_symm_apply j0
    have hinvP_row : ∀ a : S, Function.Bijective (fun b => invP a b) := fun a =>
      Finite.injective_iff_bijective.mp (fun b1 b2 heq => by
        have h1 := hinvP_spec a b1; have h2 := hinvP_spec a b2; rw [heq] at h1
        have hupd : ∀ b, mkJ0 a b (invP a b2) = Function.update (mkJ0 a b2 (invP a b2)) (p 3) b := fun b => by
          funext k
          have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
          rw [hk]; generalize p.symm k = idx
          fin_cases idx
          · have hne : p 0 ≠ p 3 := fun h => absurd (p.injective h) (by decide); simp [mkJ0, hne]
          · have hne : p 1 ≠ p 3 := fun h => absurd (p.injective h) (by decide); simp [mkJ0, hne]
          · have hne : p 2 ≠ p 3 := fun h => absurd (p.injective h) (by decide); simp [mkJ0, hne]
          · simp [mkJ0]
          · have hne : p 4 ≠ p 3 := fun h => absurd (p.injective h) (by decide); simp [mkJ0, hne]
        rw [hupd b1] at h1; rw [hupd b2] at h2
        exact (hJ0_q (p 3) _).1 (h1.trans h2.symm))
    have hinvP_col : ∀ b : S, Function.Bijective (fun a => invP a b) := fun b =>
      Finite.injective_iff_bijective.mp (fun a1 a2 heq => by
        have h1 := hinvP_spec a1 b; have h2 := hinvP_spec a2 b; rw [heq] at h1
        have hupd : ∀ a, mkJ0 a b (invP a2 b) = Function.update (mkJ0 a2 b (invP a2 b)) (p 4) a := fun a => by
          funext k
          have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
          rw [hk]; generalize p.symm k = idx
          fin_cases idx
          · have hne : p 0 ≠ p 4 := fun h => absurd (p.injective h) (by decide); simp [mkJ0, hne]
          · have hne : p 1 ≠ p 4 := fun h => absurd (p.injective h) (by decide); simp [mkJ0, hne]
          · have hne : p 2 ≠ p 4 := fun h => absurd (p.injective h) (by decide); simp [mkJ0, hne]
          · have hne : p 3 ≠ p 4 := fun h => absurd (p.injective h) (by decide); simp [mkJ0, hne]
          · simp [mkJ0]
        rw [hupd a1] at h1; rw [hupd a2] at h2
        exact (hJ0_q (p 4) _).1 (h1.trans h2.symm))
    let mkJ1 : S → S → Fin 5 → S := fun cP tv k => match (p.symm k).val with
      | 0 => t2 | 1 => cP | 2 => tv | 3 => vy1 | _ => vx1
    let solveV : S → S := fun cP =>
      (Equiv.ofBijective (fun tv => f J1 (Function.update (mkJ1 cP vO) (p 2) tv)) (hJ1_q (p 2) _)).symm vJ1
    have hsolveV_spec : ∀ cP : S, f J1 (mkJ1 cP (solveV cP)) = vJ1 := by
      intro cP
      have heq : mkJ1 cP (solveV cP) = Function.update (mkJ1 cP vO) (p 2) (solveV cP) := by
        funext k
        have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
        rw [hk]; generalize p.symm k = idx
        fin_cases idx
        · have hne : p 0 ≠ p 2 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
        · have hne : p 1 ≠ p 2 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
        · simp [mkJ1]
        · have hne : p 3 ≠ p 2 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
        · have hne : p 4 ≠ p 2 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
      rw [heq]; exact (Equiv.ofBijective _ (hJ1_q (p 2) _)).apply_symm_apply vJ1
    have hsolveV_bij : Function.Bijective solveV :=
      Finite.injective_iff_bijective.mp (fun cP1 cP2 heq => by
        have h1 := hsolveV_spec cP1; have h2 := hsolveV_spec cP2; rw [heq] at h1
        have hupd : ∀ cP, mkJ1 cP (solveV cP2) = Function.update (mkJ1 cP2 (solveV cP2)) (p 1) cP := fun cP => by
          funext k
          have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
          rw [hk]; generalize p.symm k = idx
          fin_cases idx
          · have hne : p 0 ≠ p 1 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
          · simp [mkJ1]
          · have hne : p 2 ≠ p 1 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
          · have hne : p 3 ≠ p 1 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
          · have hne : p 4 ≠ p 1 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
        rw [hupd cP1] at h1; rw [hupd cP2] at h2
        exact (hJ1_q (p 1) _).1 (h1.trans h2.symm))
    refine ⟨fun a b => solveV (invP a b),
      fun a => hsolveV_bij.comp (hinvP_row a),
      fun b => hsolveV_bij.comp (hinvP_col b), ?_⟩
    intro a b hpres
    rcases Finset.mem_image.mp hpres with ⟨⟨cw, hcw⟩, _, hcw10⟩
    have hcw_at : ∀ i : Fin 10, cw (clebschFrame10 O p i) = mk10 r a b i := fun i => congrFun hcw10 i
    have hcw_v : cw v = sqL a b := by
      rw [← hf_rec cw hcw v]; dsimp only [sqL, sqL_of]; congr 1; funext k
      have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
      rw [hk]; generalize p.symm k = idx
      have hp34 : p 3 ≠ p 4 := fun h => absurd (p.injective h) (by decide)
      fin_cases idx
      · have h03 : p 0 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
        have h04 : p 0 ≠ p 4 := fun h => absurd (p.injective h) (by decide)
        change cw (xor16 v (clebschStep (p 0))) = _
        rw [show xor16 v (clebschStep (p 0)) = clebschFrame10 O p 0 from rfl, hcw_at 0]
        simp [mk10, mkVctx, h03, h04]
      · have h13 : p 1 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
        have h14 : p 1 ≠ p 4 := fun h => absurd (p.injective h) (by decide)
        change cw (xor16 v (clebschStep (p 1))) = _
        have heq : xor16 v (clebschStep (p 1)) = clebschFrame10 O p 3 := by
          dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
        rw [heq, hcw_at 3]; simp [mk10, mkVctx, h13, h14]
      · have h23 : p 2 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
        have h24 : p 2 ≠ p 4 := fun h => absurd (p.injective h) (by decide)
        change cw (xor16 v (clebschStep (p 2))) = _
        have heq : xor16 v (clebschStep (p 2)) = clebschFrame10 O p 2 := by
          dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
        rw [heq, hcw_at 2]; simp [mk10, mkVctx, h23, h24]
      · change cw (xor16 v (clebschStep (p 3))) = _
        have heq : xor16 v (clebschStep (p 3)) = clebschFrame10 O p 4 := by
          dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
        rw [heq, hcw_at 4]; simp [mk10, hp34]
      · change cw (xor16 v (clebschStep (p 4))) = _
        have heq : xor16 v (clebschStep (p 4)) = clebschFrame10 O p 5 := by
          dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
        rw [heq, hcw_at 5]; simp [mk10]
    have hcw_T1 : cw T1 = t1 := by
      rw [← hf_rec cw hcw T1]; dsimp only [t1]; congr 1; funext k
      have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
      rw [hk]; generalize p.symm k = idx
      fin_cases idx
      · change cw (xor16 T1 (clebschStep (p 0))) = _
        have heq : xor16 T1 (clebschStep (p 0)) = clebschFrame10 O p 3 := by dsimp only [T1, clebschFrame10, s]; ac_rfl
        rw [heq, hcw_at 3]; simp [mk10]
      · change cw (xor16 T1 (clebschStep (p 1))) = _
        rw [show xor16 T1 (clebschStep (p 1)) = clebschFrame10 O p 0 from xor16_cancel_right _ _, hcw_at 0]; simp [mk10]
      · change cw (xor16 T1 (clebschStep (p 2))) = _
        rw [show xor16 T1 (clebschStep (p 2)) = clebschFrame10 O p 1 from rfl, hcw_at 1]; simp [mk10, j0]
      · change cw (xor16 T1 (clebschStep (p 3))) = _
        rw [show xor16 T1 (clebschStep (p 3)) = clebschFrame10 O p 6 from rfl, hcw_at 6]; simp [mk10, vx1]
      · change cw (xor16 T1 (clebschStep (p 4))) = _
        rw [show xor16 T1 (clebschStep (p 4)) = clebschFrame10 O p 7 from rfl, hcw_at 7]; simp [mk10, vy1]
    have hcw_T2 : cw T2 = t2 := by
      rw [← hf_rec cw hcw T2]; dsimp only [t2]; congr 1; funext k
      have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
      rw [hk]; generalize p.symm k = idx
      fin_cases idx
      · change cw (xor16 T2 (clebschStep (p 0))) = _
        have heq : xor16 T2 (clebschStep (p 0)) = clebschFrame10 O p 2 := by dsimp only [T2, clebschFrame10, s]; ac_rfl
        rw [heq, hcw_at 2]; simp [mk10]
      · change cw (xor16 T2 (clebschStep (p 1))) = _
        have heq : xor16 T2 (clebschStep (p 1)) = clebschFrame10 O p 1 := by dsimp only [T2, clebschFrame10, s]; ac_rfl
        rw [heq, hcw_at 1]; simp [mk10, j0]
      · change cw (xor16 T2 (clebschStep (p 2))) = _
        rw [show xor16 T2 (clebschStep (p 2)) = clebschFrame10 O p 0 from xor16_cancel_right _ _, hcw_at 0]; simp [mk10]
      · change cw (xor16 T2 (clebschStep (p 3))) = _
        rw [show xor16 T2 (clebschStep (p 3)) = clebschFrame10 O p 8 from rfl, hcw_at 8]; simp [mk10, vx2]
      · change cw (xor16 T2 (clebschStep (p 4))) = _
        rw [show xor16 T2 (clebschStep (p 4)) = clebschFrame10 O p 9 from rfl, hcw_at 9]; simp [mk10, vy2]
    have hcw_P : cw P = invP a b := by
      have hJ0_c : f J0 (mkJ0 a b (cw P)) = j0 := by
        have harg : mkJ0 a b (cw P) = fun k => cw (xor16 J0 (clebschStep k)) := by
          funext k
          have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
          rw [hk]; generalize p.symm k = idx
          fin_cases idx
          · simp only [mkJ0, Equiv.symm_apply_apply]; change cw P = cw (xor16 J0 (clebschStep (p 0)))
            rw [show xor16 J0 (clebschStep (p 0)) = P from h123.1]
          · simp only [mkJ0, Equiv.symm_apply_apply]; change t2 = cw (xor16 J0 (clebschStep (p 1)))
            have heq : xor16 J0 (clebschStep (p 1)) = T2 := by
              dsimp only [J0, T2, clebschFrame10, s]
              calc xor16 (xor16 (xor16 O (clebschStep (p 1))) (clebschStep (p 2))) (clebschStep (p 1))
                  = xor16 (xor16 (xor16 O (clebschStep (p 2))) (clebschStep (p 1))) (clebschStep (p 1)) := by ac_rfl
                _ = xor16 O (clebschStep (p 2)) := xor16_cancel_right _ _
            rw [heq, hcw_T2]
          · simp only [mkJ0, Equiv.symm_apply_apply]; change t1 = cw (xor16 J0 (clebschStep (p 2)))
            rw [show xor16 J0 (clebschStep (p 2)) = T1 from xor16_cancel_right _ _, hcw_T1]
          · simp only [mkJ0, Equiv.symm_apply_apply]; change b = cw (xor16 J0 (clebschStep (p 3)))
            rw [show xor16 J0 (clebschStep (p 3)) = clebschFrame10 O p 5 from h123.2.1, hcw_at 5]; rfl
          · simp only [mkJ0, Equiv.symm_apply_apply]; change a = cw (xor16 J0 (clebschStep (p 4)))
            rw [show xor16 J0 (clebschStep (p 4)) = clebschFrame10 O p 4 from h123.2.2.1, hcw_at 4]; rfl
        rw [harg, hf_rec cw hcw J0]
        exact hcw_at 1
      have hupd : ∀ z, mkJ0 a b z = Function.update (mkJ0 a b vO) (p 0) z := fun z => by
        funext k
        have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
        rw [hk]; generalize p.symm k = idx
        fin_cases idx
        · simp [mkJ0]
        · have hne : p 1 ≠ p 0 := fun h => absurd (p.injective h) (by decide); simp [mkJ0, hne]
        · have hne : p 2 ≠ p 0 := fun h => absurd (p.injective h) (by decide); simp [mkJ0, hne]
        · have hne : p 3 ≠ p 0 := fun h => absurd (p.injective h) (by decide); simp [mkJ0, hne]
        · have hne : p 4 ≠ p 0 := fun h => absurd (p.injective h) (by decide); simp [mkJ0, hne]
      have hspec := hinvP_spec a b
      rw [hupd (cw P)] at hJ0_c; rw [hupd (invP a b)] at hspec
      exact (hJ0_q (p 0) _).1 (hJ0_c.trans hspec.symm)
    have hJ1_c : f J1 (mkJ1 (invP a b) (cw v)) = vJ1 := by
      have harg : mkJ1 (invP a b) (cw v) = fun k => cw (xor16 J1 (clebschStep k)) := by
        funext k
        have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
        rw [hk]; generalize p.symm k = idx
        fin_cases idx
        · simp only [mkJ1, Equiv.symm_apply_apply]; change t2 = cw (xor16 J1 (clebschStep (p 0)))
          have heq : xor16 J1 (clebschStep (p 0)) = T2 := by
            dsimp only [J1, T2, clebschFrame10, s]
            calc xor16 (xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 2))) (clebschStep (p 0))
                = xor16 (xor16 (xor16 O (clebschStep (p 2))) (clebschStep (p 0))) (clebschStep (p 0)) := by ac_rfl
              _ = xor16 O (clebschStep (p 2)) := xor16_cancel_right _ _
          rw [heq, hcw_T2]
        · simp only [mkJ1, Equiv.symm_apply_apply]; change invP a b = cw (xor16 J1 (clebschStep (p 1)))
          rw [show xor16 J1 (clebschStep (p 1)) = P from h123.2.2.2.1, hcw_P]
        · simp only [mkJ1, Equiv.symm_apply_apply]; change cw v = cw (xor16 J1 (clebschStep (p 2)))
          have heq : xor16 J1 (clebschStep (p 2)) = v := by
            change xor16 (xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 2))) (clebschStep (p 2)) = v
            rw [xor16_cancel_right, hT0_eq]
          rw [heq]
        · simp only [mkJ1, Equiv.symm_apply_apply]; change vy1 = cw (xor16 J1 (clebschStep (p 3)))
          rw [show xor16 J1 (clebschStep (p 3)) = clebschFrame10 O p 7 from h123.2.2.2.2.1, hcw_at 7]; rfl
        · simp only [mkJ1, Equiv.symm_apply_apply]; change vx1 = cw (xor16 J1 (clebschStep (p 4)))
          rw [show xor16 J1 (clebschStep (p 4)) = clebschFrame10 O p 6 from h123.2.2.2.2.2, hcw_at 6]; rfl
      rw [harg, hf_rec cw hcw J1]; exact hcw_at 2
    have hupd : ∀ tv, mkJ1 (invP a b) tv = Function.update (mkJ1 (invP a b) vO) (p 2) tv := fun tv => by
      funext k
      have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
      rw [hk]; generalize p.symm k = idx
      fin_cases idx
      · have hne : p 0 ≠ p 2 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
      · have hne : p 1 ≠ p 2 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
      · simp [mkJ1]
      · have hne : p 3 ≠ p 2 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
      · have hne : p 4 ≠ p 2 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
    have hspec := hsolveV_spec (invP a b)
    rw [hupd (cw v)] at hJ1_c; rw [hupd (solveV (invP a b))] at hspec
    rw [← hcw_v]
    exact (hJ1_q (p 2) _).1 (hJ1_c.trans hspec.symm)
  let sliceHoles : (Fin 5 → S) → Finset (S × S) := fun r =>
    Finset.univ.filter (fun ab : S × S => mk10 r ab.1 ab.2 ∈ holes)
  have hslice_pos : ∀ r : Fin 5 → S, 1 ≤ (sliceHoles r).card := by
    intro r
    obtain ⟨sqR, hRr, hRc, hagree⟩ := hslice_latin r
    by_contra h0
    have hemp : sliceHoles r = ∅ := Finset.card_eq_zero.mp (by omega)
    have hall_eq : sqL_of vO vJ2 vJ1 = sqR := by
      funext a b
      have hnotH : mk10 r a b ∉ holes := fun hh => by
        have : (a, b) ∈ sliceHoles r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      have hpres : mk10 r a b ∈ present := by
        by_contra hnp; exact hnotH (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnp⟩)
      exact hagree a b hpres
    exact hsqL_nonlatin (by rw [hall_eq]; exact ⟨hRr, hRc⟩)
  have hsum_slices_le : ∑ r : Fin 5 → S, (sliceHoles r).card ≤ q ^ 5 := by
    let S_all : Finset ((Fin 5 → S) × (S × S)) :=
      Finset.univ.filter (fun p => mk10 p.1 p.2.1 p.2.2 ∈ holes)
    have hsum_eq : ∑ r : Fin 5 → S, (sliceHoles r).card = S_all.card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl (fun r _ => Finset.card_filter _ _)
    have hinj_mk : Function.Injective (fun p : (Fin 5 → S) × (S × S) => mk10 p.1 p.2.1 p.2.2) := by
      rintro ⟨r1, a1, b1⟩ ⟨r2, a2, b2⟩ heq
      apply Prod.ext
      · funext i; fin_cases i
        · exact congrFun heq 1
        · exact congrFun heq 6
        · exact congrFun heq 7
        · exact congrFun heq 8
        · exact congrFun heq 9
      · exact Prod.ext (congrFun heq 4) (congrFun heq 5)
    have hsub : S_all.image (fun p => mk10 p.1 p.2.1 p.2.2) ⊆ holes := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      exact (Finset.mem_filter.mp hp).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj_mk, hholes_card] at hle
    omega
  have hslice_eq1 : ∀ r : Fin 5 → S, (sliceHoles r).card = 1 := by
    intro r
    by_contra hne
    have hgt1 : 1 < (sliceHoles r).card := lt_of_le_of_ne (hslice_pos r) (Ne.symm hne)
    have hgt : ∑ _r : Fin 5 → S, 1 < ∑ r' : Fin 5 → S, (sliceHoles r').card :=
      Finset.sum_lt_sum (fun r' _ => hslice_pos r') ⟨r, Finset.mem_univ r, hgt1⟩
    rw [Finset.sum_const, Finset.card_univ, hcard_fin5, smul_eq_mul, mul_one] at hgt
    omega
  let r0 : Fin 5 → S := fun _ => vO
  obtain ⟨⟨a_star, b_star⟩, hstar_eq⟩ := Finset.card_eq_one.mp (hslice_eq1 r0)
  have hall_star_hole : ∀ r : Fin 5 → S, mk10 r a_star b_star ∈ holes := by
    intro r
    obtain ⟨⟨ar, br⟩, hr_eq⟩ := Finset.card_eq_one.mp (hslice_eq1 r)
    obtain ⟨sqR0, hRr0, hRc0, hagree0⟩ := hslice_latin r0
    obtain ⟨sqRr, hRrr, hRcr, hagreer⟩ := hslice_latin r
    have h0_cell := nonlatin_one_cell_unique_row_col sqL sqR0 hRr0 hRc0 hsqL_nonlatin a_star b_star (by
      intro a b hne
      have hnotH : mk10 r0 a b ∉ holes := fun hh => by
        have : (a, b) ∈ sliceHoles r0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩
        rw [hstar_eq, Finset.mem_singleton] at this; exact hne this
      exact hagree0 a b (by by_contra hnp; exact hnotH (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnp⟩)))
    have hr_cell := nonlatin_one_cell_unique_row_col sqL sqRr hRrr hRcr hsqL_nonlatin ar br (by
      intro a b hne
      have hnotH : mk10 r a b ∉ holes := fun hh => by
        have : (a, b) ∈ sliceHoles r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩
        rw [hr_eq, Finset.mem_singleton] at this; exact hne this
      exact hagreer a b (by by_contra hnp; exact hnotH (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnp⟩)))
    have har : ar = a_star := by
      by_contra hne; exact hr_cell.1.1 (h0_cell.1.2 ar hne)
    have hbr : br = b_star := by
      by_contra hne; exact hr_cell.2.1 (h0_cell.2.2 br hne)
    subst har; subst hbr
    have hmem : (ar, br) ∈ sliceHoles r := by rw [hr_eq]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp hmem).2
  let x_star := Function.update (Function.update (mkVctx vO vJ2 vJ1) (p 3) a_star) (p 4) b_star
  obtain ⟨cw, hcw_fib⟩ := hv_full x_star
  have hcwC := (Finset.mem_filter.mp hcw_fib).1
  have hcwN := (Finset.mem_filter.mp hcw_fib).2
  let rcw : Fin 5 → S := fun i => match i.val with
    | 0 => cw (clebschFrame10 O p 1)
    | 1 => cw (clebschFrame10 O p 6)
    | 2 => cw (clebschFrame10 O p 7)
    | 3 => cw (clebschFrame10 O p 8)
    | _ => cw (clebschFrame10 O p 9)
  have hproj_eq : proj ⟨cw, hcwC⟩ = mk10 rcw a_star b_star := by
    funext i
    have hp34 : p 3 ≠ p 4 := fun h => absurd (p.injective h) (by decide)
    fin_cases i
    · have h03 : p 0 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
      have h04 : p 0 ≠ p 4 := fun h => absurd (p.injective h) (by decide)
      have h := hcwN (p 0)
      change cw (clebschFrame10 O p 0) = vO
      rw [show clebschFrame10 O p 0 = xor16 v (clebschStep (p 0)) from rfl, h]
      simp [x_star, mkVctx, h03, h04]
    · rfl
    · have h23 : p 2 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
      have h24 : p 2 ≠ p 4 := fun h => absurd (p.injective h) (by decide)
      have h := hcwN (p 2)
      change cw (clebschFrame10 O p 2) = vJ1
      have heq : clebschFrame10 O p 2 = xor16 v (clebschStep (p 2)) := by
        change xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 2)) = xor16 v (clebschStep (p 2))
        rw [← hT0_eq]
      rw [heq, h]; simp [x_star, mkVctx, h23, h24]
    · have h13 : p 1 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
      have h14 : p 1 ≠ p 4 := fun h => absurd (p.injective h) (by decide)
      have h := hcwN (p 1)
      change cw (clebschFrame10 O p 3) = vJ2
      have heq : clebschFrame10 O p 3 = xor16 v (clebschStep (p 1)) := by
        change xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 1)) = xor16 v (clebschStep (p 1))
        rw [← hT0_eq]
      rw [heq, h]; simp [x_star, mkVctx, h13, h14]
    · have h := hcwN (p 3)
      change cw (clebschFrame10 O p 4) = a_star
      have heq : clebschFrame10 O p 4 = xor16 v (clebschStep (p 3)) := by
        change xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 3)) = xor16 v (clebschStep (p 3))
        rw [← hT0_eq]
      rw [heq, h]; simp [x_star, hp34]
    · have h := hcwN (p 4)
      change cw (clebschFrame10 O p 5) = b_star
      have heq : clebschFrame10 O p 5 = xor16 v (clebschStep (p 4)) := by
        change xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 4)) = xor16 v (clebschStep (p 4))
        rw [← hT0_eq]
      rw [heq, h]; simp [x_star]
    · rfl
    · rfl
    · rfl
    · rfl
  have hmem_pres : mk10 rcw a_star b_star ∈ present := by
    rw [← hproj_eq]; exact Finset.mem_image.mpr ⟨⟨cw, hcwC⟩, Finset.mem_univ _, rfl⟩
  exact (Finset.mem_sdiff.mp (hall_star_hole rcw)).2 hmem_pres

/-- **Core Equality-Case Local Table Completion (`clebsch.tex` §§4.2–4.3):**
For ANY recoverable code `C` on Clebsch over a finite alphabet `S` (`2 ≤ |S|`) with exact
cardinality `|S|^10 - |S|^5` (`t = m = |S|^5`), the occupied entries of EVERY vertex's local table
extend uniquely to a 5-ary quasigroup `f v : (Fin 5 → S) → S`! -/
private lemma clebsch_equality_local_quasigroups
    {S : Type*} [Fintype S] [DecidableEq S]
    (hS2 : 2 ≤ Fintype.card S)
    (C : Finset (Fin 16 → S))
    (hrec : ∀ x : Fin 16, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
      (∀ y : Fin 16, clebschAdj y x → c₁ y = c₂ y) → c₁ x = c₂ x)
    (hcard : C.card = (Fintype.card S) ^ 10 - (Fintype.card S) ^ 5) :
    ∃ f : Fin 16 → (Fin 5 → S) → S,
      (∀ c ∈ C, ∀ v : Fin 16, f v (fun k => c (xor16 v (clebschStep k))) = c v) ∧
      (∀ v : Fin 16, IsQuasigroupOp (f v)) ∧
      (∀ (f' : Fin 16 → (Fin 5 → S) → S),
        (∀ c ∈ C, ∀ v : Fin 16, f' v (fun k => c (xor16 v (clebschStep k))) = c v) →
        (∀ v : Fin 16, IsQuasigroupOp (f' v)) → f' = f) := by
  classical
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  let q := Fintype.card S
  let m := q ^ 5
  have hq_pos : 1 ≤ q := by omega
  have hm_pos : 1 ≤ m := Nat.one_le_pow 5 q hq_pos
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hpow10 : m * q ^ 5 = q ^ 10 := by dsimp only [m]; ring
  have hpow5 : q * q ^ 4 = q ^ 5 := by ring
  have hq5_le_q10 : q ^ 5 ≤ q ^ 10 := Nat.pow_le_pow_right hq_pos (by omega)
  -- Fibers indexed directly by `Fin 5 → S` (`k ↦ xor16 v (clebschStep k)`).
  let fib : Fin 16 → (Fin 5 → S) → Finset (Fin 16 → S) := fun v x =>
    C.filter (fun c => ∀ k : Fin 5, c (xor16 v (clebschStep k)) = x k)
  -- Helper: weighted fiber-square bound on any slice fixing `v` and `4` neighbors of `v`!
  have hline_sq : ∀ (v : Fin 16) (k0 : Fin 5) (ctx : Fin 5 → S) (a : S),
      ∑ x : S, (( (fib v (Function.update ctx k0 x)).filter (fun c => c v = a) ).card : ℝ) ^ 2 ≤
        (m : ℝ) ^ 2 := by
    intro v k0 ctx a
    let u := xor16 v (clebschStep k0)
    have huv : clebschAdj u v := (clebschAdj_iff_exists_step v u).mpr ⟨k0, rfl⟩
    let F := C.filter (fun c => c v = a ∧ ∀ k : Fin 5, k ≠ k0 → c (xor16 v (clebschStep k)) = ctx k)
    have hFC : F ⊆ C := Finset.filter_subset _ C
    have hfix : ∀ c₁ ∈ F, ∀ c₂ ∈ F, c₁ v = c₂ v ∧ ∀ w : Fin 16, clebschAdj w v → w ≠ u → c₁ w = c₂ w := by
      intro c₁ hc₁ c₂ hc₂
      have h1 := (Finset.mem_filter.mp hc₁).2
      have h2 := (Finset.mem_filter.mp hc₂).2
      refine ⟨h1.1.trans h2.1.symm, fun w hw hwu => ?_⟩
      rcases (clebschAdj_iff_exists_step v w).mp hw with ⟨k, rfl⟩
      have hk : k ≠ k0 := fun h => hwu (by rw [h])
      rw [h1.2 k hk, h2.2 k hk]
    have hsq := weighted_fiber_sq_le (Ω := {c // c ∈ F}) (fun c => c.1 u) (m : ℝ) hm_real_pos
      (clebsch_res_slice_ent C hrec v u huv F hFC hfix)
    have hterm_eq : ∀ x : S,
        (Finset.univ.filter (fun c : {c // c ∈ F} => c.1 u = x)).card =
          ((fib v (Function.update ctx k0 x)).filter (fun c => c v = a)).card := by
      intro x
      refine Finset.card_bij (fun c _ => c.1) ?_ ?_ ?_
      · intro c hc
        have hcx : c.1 u = x := (Finset.mem_filter.mp hc).2
        have hcF := Finset.mem_filter.mp c.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hcF.1, fun k => ?_⟩, hcF.2.1⟩
        by_cases hk : k = k0
        · subst hk; simp [u] at hcx; simpa using hcx
        · simp [hk, hcF.2.2 k hk]
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro c hc
        have hc1 := Finset.mem_filter.mp hc
        have hc2 := Finset.mem_filter.mp hc1.1
        have hcF : c ∈ F := Finset.mem_filter.mpr ⟨hc2.1, hc1.2, fun k hk => by
          simpa [hk] using hc2.2 k⟩
        refine ⟨⟨c, hcF⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simpa [u] using hc2.2 k0
    simpa only [hterm_eq] using hsq
  -- Every fiber has size `≤ m`!
  have hfib_le : ∀ (v : Fin 16) (x : Fin 5 → S), (fib v x).card ≤ m := by
    intro v x
    by_cases hemp : fib v x = ∅
    · rw [hemp]; simp
    · obtain ⟨c0, hc0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hall_a : (fib v x).filter (fun c => c v = c0 v) = fib v x := by
        refine Finset.filter_true_of_mem (fun c hc => ?_)
        refine hrec v c (Finset.mem_filter.mp hc).1 c0 (Finset.mem_filter.mp hc0).1 (fun y hy => ?_)
        rcases (clebschAdj_iff_exists_step v y).mp hy with ⟨k, rfl⟩
        rw [(Finset.mem_filter.mp hc).2 k, (Finset.mem_filter.mp hc0).2 k]
      have hsq := hline_sq v 0 x (c0 v)
      have hsingle := Finset.single_le_sum
        (f := fun y : S => (((fib v (Function.update x 0 y)).filter (fun c => c v = c0 v)).card : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (x 0))
      have hupd : Function.update x 0 (x 0) = x := Function.update_eq_self 0 x
      rw [hupd, hall_a] at hsingle
      have hsq' : ((fib v x).card : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := hsingle.trans hsq
      have hreal : ((fib v x).card : ℝ) ≤ (m : ℝ) := by nlinarith
      exact_mod_cast hreal
  -- Sum of fiber sizes = `|C|`, so sum of deficits = `m`!
  have hcard_fin5 : Fintype.card (Fin 5 → S) = q ^ 5 := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum_fib : ∀ v : Fin 16, ∑ x : Fin 5 → S, (fib v x).card = C.card := by
    intro v
    have h1 := Finset.card_eq_sum_card_fiberwise (s := C) (t := (Finset.univ : Finset (Fin 5 → S)))
      (f := fun c (k : Fin 5) => c (xor16 v (clebschStep k))) (fun _ _ => Finset.mem_univ _)
    rw [h1]
    refine Finset.sum_congr rfl (fun x _ => congrArg Finset.card (by
      ext c; simp only [fib, Finset.mem_filter, funext_iff]))
  have hsum_def : ∀ v : Fin 16, ∑ x : Fin 5 → S, (m - (fib v x).card) = m := by
    intro v
    have hadd : (∑ x : Fin 5 → S, (m - (fib v x).card)) + (∑ x : Fin 5 → S, (fib v x).card) =
        q ^ 10 := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ x : Fin 5 → S, (m - (fib v x).card) + (fib v x).card = m :=
        fun x => Nat.sub_add_cancel (hfib_le v x)
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, hcard_fin5, smul_eq_mul, mul_comm, hpow10]
    rw [hsum_fib v, hcard] at hadd
    have hle510 : m ≤ q ^ 10 := hq5_le_q10
    change (∑ x : Fin 5 → S, (m - (fib v x).card)) + (q ^ 10 - m) = q ^ 10 at hadd
    omega
  -- Helper: on any occupied tuple `x` (`(fib v x).Nonempty`), output `occVal v x` is unique!
  have hocc_unique : ∀ (v : Fin 16) (x : Fin 5 → S) (c₁ c₂ : Fin 16 → S),
      c₁ ∈ fib v x → c₂ ∈ fib v x → c₁ v = c₂ v := by
    intro v x c₁ c₂ h1 h2
    refine hrec v c₁ (Finset.mem_filter.mp h1).1 c₂ (Finset.mem_filter.mp h2).1 (fun y hy => ?_)
    rcases (clebschAdj_iff_exists_step v y).mp hy with ⟨k, rfl⟩
    rw [(Finset.mem_filter.mp h1).2 k, (Finset.mem_filter.mp h2).2 k]
  -- Helper: for any occupied tuple `x`, filter `(fib v x).filter (c v = a)` is `fib v x` iff `occVal = a`!
  -- Now define the completed table `f v : (Fin 5 → S) → S` at EACH vertex `v`!
  -- First prove Case A: if `v` has a missing input `x0`, then `x0` is unique, all other fibers have size `m`,
  -- and there is a UNIQUE 5-ary quasigroup agreeing with `C` at `v`!
  have hmissing_case : ∀ (v : Fin 16) (x0 : Fin 5 → S), fib v x0 = ∅ →
      (∀ x : Fin 5 → S, x ≠ x0 → (fib v x).card = m) ∧
      ∃ g : (Fin 5 → S) → S,
        (∀ c ∈ C, g (fun k => c (xor16 v (clebschStep k))) = c v) ∧
        IsQuasigroupOp g ∧
        (∀ g' : (Fin 5 → S) → S,
          (∀ c ∈ C, g' (fun k => c (xor16 v (clebschStep k))) = c v) →
          IsQuasigroupOp g' → g' = g) := by
    intro v x0 hx0
    have hall_full : ∀ x : Fin 5 → S, x ≠ x0 → (fib v x).card = m := by
      intro x hne
      have hsplit := hsum_def v
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0), hx0, Finset.card_empty,
        Nat.sub_zero] at hsplit
      have hrest0 : ∑ y ∈ Finset.univ.erase x0, (m - (fib v y).card) = 0 := by omega
      have hzero := Finset.sum_eq_zero_iff.mp hrest0 x (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩)
      have hle := hfib_le v x
      omega
    have hocc_ne : ∀ x : Fin 5 → S, x ≠ x0 → (fib v x).Nonempty := fun x hne =>
      Finset.card_pos.mp (by rw [hall_full x hne]; omega)
    let f0 : (Fin 5 → S) → S := fun x =>
      if h : (fib v x).Nonempty then h.choose v else Classical.arbitrary S
    have hf0_rec : ∀ c ∈ C, f0 (fun k => c (xor16 v (clebschStep k))) = c v := by
      intro c hc
      have hmem : c ∈ fib v (fun k => c (xor16 v (clebschStep k))) :=
        Finset.mem_filter.mpr ⟨hc, fun _ => rfl⟩
      have hne : (fib v (fun k => c (xor16 v (clebschStep k)))).Nonempty := ⟨c, hmem⟩
      simp only [f0, hne, ↓reduceDIte]
      exact hocc_unique v _ hne.choose c hne.choose_spec hmem
    -- On ANY line, no two distinct occupied entries (`≠ x0`) can have the same `f0` value (else `2 m^2 ≤ m^2`)!
    have hocc_line_inj : ∀ (k0 : Fin 5) (ctx : Fin 5 → S) (s1 s2 : S),
        Function.update ctx k0 s1 ≠ x0 → Function.update ctx k0 s2 ≠ x0 →
        f0 (Function.update ctx k0 s1) = f0 (Function.update ctx k0 s2) → s1 = s2 := by
      intro k0 ctx s1 s2 h1 h2 heq
      by_contra hne12
      let a := f0 (Function.update ctx k0 s1)
      have hsq := hline_sq v k0 ctx a
      have hpair_sub : ({s1, s2} : Finset S) ⊆ Finset.univ := Finset.subset_univ _
      have hpair_le : ∑ s ∈ ({s1, s2} : Finset S),
            (((fib v (Function.update ctx k0 s)).filter (fun c => c v = a)).card : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (fun _ _ _ => sq_nonneg _)).trans hsq
      rw [Finset.sum_pair hne12] at hpair_le
      have hfilt_full : ∀ s : S, Function.update ctx k0 s ≠ x0 →
          f0 (Function.update ctx k0 s) = a →
          ((fib v (Function.update ctx k0 s)).filter (fun c => c v = a)).card = m := by
        intro s hs hfs
        have hfl : (fib v (Function.update ctx k0 s)).filter (fun c => c v = a) =
            fib v (Function.update ctx k0 s) := by
          refine Finset.filter_true_of_mem (fun c hc => ?_)
          have hcf := Finset.mem_filter.mp hc
          have hfun : (fun k => c (xor16 v (clebschStep k))) = Function.update ctx k0 s := funext hcf.2
          rw [← hfs, ← hfun, hf0_rec c hcf.1]
        rw [hfl, hall_full _ hs]
      rw [hfilt_full s1 h1 rfl, hfilt_full s2 h2 heq.symm] at hpair_le
      nlinarith [sq_pos_of_pos hm_real_pos]
    -- Count occurrences of each symbol `a : S` among `univ.erase x0` along ANY fixed direction `k0`:
    -- Every line NOT passing through `x0` is a bijection (contributes 1 to every `a`);
    -- the line THROUGH `x0` has `q - 1` distinct outputs (misses a unique `z_k0`)!
    have hmiss_k : ∀ k0 : Fin 5, ∃ z : S,
        (∀ s : S, s ≠ x0 k0 → f0 (Function.update x0 k0 s) ≠ z) ∧
        (Finset.univ.filter (fun x : Fin 5 → S => x ≠ x0 ∧ f0 x = z)).card = q ^ 4 - 1 ∧
        ∀ a : S, a ≠ z → (Finset.univ.filter (fun x : Fin 5 → S => x ≠ x0 ∧ f0 x = a)).card = q ^ 4 := by
      intro k0
      let img := (Finset.univ.erase (x0 k0)).image (fun s => f0 (Function.update x0 k0 s))
      have himg_inj : Set.InjOn (fun s => f0 (Function.update x0 k0 s)) (Finset.univ.erase (x0 k0)) := by
        intro s1 hs1 s2 hs2 heq
        have h1 : Function.update x0 k0 s1 ≠ x0 := fun h =>
          (Finset.mem_erase.mp hs1).1 (by have := congrFun h k0; simpa using this)
        have h2 : Function.update x0 k0 s2 ≠ x0 := fun h =>
          (Finset.mem_erase.mp hs2).1 (by have := congrFun h k0; simpa using this)
        exact hocc_line_inj k0 x0 s1 s2 h1 h2 heq
      have himg_card : img.card = q - 1 := by
        rw [Finset.card_image_of_injOn himg_inj, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ]
      have hlt_univ : img.card < (Finset.univ : Finset S).card := by
        rw [himg_card, Finset.card_univ]; omega
      obtain ⟨z, _, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
      have hz_ne : ∀ s : S, s ≠ x0 k0 → f0 (Function.update x0 k0 s) ≠ z := fun s hs h =>
        hz_not (Finset.mem_image.mpr ⟨s, Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩, h⟩)
      -- Every `a ≠ z` IS in `img` (since `img ⊆ univ.erase z` and both have card `q - 1`)!
      have himg_eq : img = Finset.univ.erase z := by
        refine Finset.eq_of_subset_of_card_le (fun a ha => Finset.mem_erase.mpr ⟨fun h => hz_not (h ▸ ha), Finset.mem_univ a⟩) ?_
        rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, himg_card]
      -- Count occurrences of any symbol `a : S` in `univ.erase x0` by summing over the `q^4` lines in direction `k0`!
      let Base := (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k0), S)
      let mkL : Base → S → (Fin 5 → S) := fun b s k =>
        if hk : k = k0 then s else b ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
      let b0 : Base := fun ⟨k, _⟩ => x0 k
      have hmkL_b0 : ∀ s : S, mkL b0 s = Function.update x0 k0 s := by
        intro s; funext k; by_cases hk : k = k0
        · subst hk; simp [mkL]
        · simp [mkL, b0, hk]
      let hmkL_equiv : (Fin 5 → S) ≃ Base × S :=
        { toFun := fun x => (fun ⟨k, _⟩ => x k, x k0)
          invFun := fun p => mkL p.1 p.2
          left_inv := fun x => by funext k; by_cases hk : k = k0 <;> simp [mkL, hk]
          right_inv := fun ⟨b, s⟩ => by
            apply Prod.ext
            · funext ⟨k, hk⟩; simp [mkL, (Finset.mem_erase.mp hk).1]
            · simp [mkL] }
      have hBase_card : Fintype.card Base = q ^ 4 := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
          Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_univ, Fintype.card_fin]
      have hcnt_a : ∀ a : S,
          (Finset.univ.filter (fun x : Fin 5 → S => x ≠ x0 ∧ f0 x = a)).card =
            if a = z then q ^ 4 - 1 else q ^ 4 := by
        intro a
        have hsum_lines : (Finset.univ.filter (fun x : Fin 5 → S => x ≠ x0 ∧ f0 x = a)).card =
            ∑ b : Base, (Finset.univ.filter (fun s : S => mkL b s ≠ x0 ∧ f0 (mkL b s) = a)).card := by
          have hbij_card : (Finset.univ.filter (fun x : Fin 5 → S => x ≠ x0 ∧ f0 x = a)).card =
              (Finset.univ.filter (fun p : Base × S => mkL p.1 p.2 ≠ x0 ∧ f0 (mkL p.1 p.2) = a)).card := by
            refine Finset.card_bij (fun x _ => hmkL_equiv x) ?_ (fun _ _ _ _ h => hmkL_equiv.injective h) ?_
            · intro x hx
              have hx' := (Finset.mem_filter.mp hx).2
              have hinv : mkL (hmkL_equiv x).1 (hmkL_equiv x).2 = x := hmkL_equiv.left_inv x
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hinv]⟩
            · intro p hp
              exact ⟨hmkL_equiv.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
                hmkL_equiv.apply_symm_apply p⟩
          rw [hbij_card, Finset.card_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun b _ => (Finset.card_filter _ _).symm)
        rw [hsum_lines, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b0)]
        -- Every line `b ≠ b0` avoids `x0` and is bijective, contributing `1`!
        have hother1 : ∀ b ∈ Finset.univ.erase b0,
            (Finset.univ.filter (fun s : S => mkL b s ≠ x0 ∧ f0 (mkL b s) = a)).card = 1 := by
          intro b hb
          have hbb0 : b ≠ b0 := (Finset.mem_erase.mp hb).1
          have hne_all : ∀ s : S, mkL b s ≠ x0 := by
            intro s heq
            apply hbb0; funext ⟨k, hk⟩
            have h1 := congrFun heq k
            have hkk0 : k ≠ k0 := (Finset.mem_erase.mp hk).1
            simpa [mkL, b0, hkk0] using h1
          have hinj : Function.Injective (fun s : S => f0 (mkL b s)) := by
            intro s1 s2 heq
            dsimp only at heq
            have hmk : ∀ s : S, mkL b s = Function.update (mkL b s1) k0 s := fun s => by
              funext k; by_cases hk : k = k0 <;> simp [mkL, hk]
            rw [hmk s1, hmk s2] at heq
            exact hocc_line_inj k0 (mkL b s1) s1 s2 (by rw [← hmk]; exact hne_all s1)
              (by rw [← hmk]; exact hne_all s2) heq
          obtain ⟨sa, hsa⟩ := (Finite.injective_iff_surjective.mp hinj) a
          have hsing : Finset.univ.filter (fun s : S => mkL b s ≠ x0 ∧ f0 (mkL b s) = a) = {sa} := by
            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => hinj (h.2.trans hsa.symm), fun h => ⟨hne_all s, h ▸ hsa⟩⟩
          rw [hsing, Finset.card_singleton]
        have hsum_other : ∑ b ∈ Finset.univ.erase b0,
            (Finset.univ.filter (fun s : S => mkL b s ≠ x0 ∧ f0 (mkL b s) = a)).card = q ^ 4 - 1 := by
          rw [Finset.sum_congr rfl hother1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b0),
            Finset.card_univ, hBase_card, smul_eq_mul, mul_one]
        rw [hsum_other]
        have hb0_card : (Finset.univ.filter (fun s : S => mkL b0 s ≠ x0 ∧ f0 (mkL b0 s) = a)).card =
            if a = z then 0 else 1 := by
          by_cases haz : a = z
          · subst haz; simp only [↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro s _ ⟨hne, hf⟩
            rw [hmkL_b0 s] at hne hf
            have hs0 : s ≠ x0 k0 := fun h => hne (by rw [h, Function.update_eq_self])
            exact hz_ne s hs0 hf
          · simp only [haz, ↓reduceIte]
            have ha_img : a ∈ img := by rw [himg_eq]; exact Finset.mem_erase.mpr ⟨haz, Finset.mem_univ a⟩
            rcases Finset.mem_image.mp ha_img with ⟨sa, hsa_mem, hsa_eq⟩
            have hsa_ne : sa ≠ x0 k0 := (Finset.mem_erase.mp hsa_mem).1
            have hsing : Finset.univ.filter (fun s : S => mkL b0 s ≠ x0 ∧ f0 (mkL b0 s) = a) = {sa} := by
              ext s
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hmkL_b0]
              constructor
              · rintro ⟨hne, hf⟩
                have hs0 : s ≠ x0 k0 := fun h => hne (by rw [h, Function.update_eq_self])
                exact himg_inj (Finset.mem_erase.mpr ⟨hs0, Finset.mem_univ _⟩) hsa_mem (hf.trans hsa_eq.symm)
              · rintro rfl
                exact ⟨fun h => hsa_ne (by have := congrFun h k0; simpa using this), hsa_eq⟩
            rw [hsing, Finset.card_singleton]
        rw [hb0_card]
        split_ifs
        · omega
        · have hq4_pos : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q hq_pos
          omega
      refine ⟨z, hz_ne, ?_, fun a ha => ?_⟩
      · simpa using hcnt_a z
      · simpa [ha] using hcnt_a a
    -- Pick `z0` from direction `0`; by the occurrence counts, EVERY direction `k` has the EXACT SAME `z = z0`!
    obtain ⟨z0, hz0_ne, hz0_cnt, hz0_other⟩ := hmiss_k 0
    let g : (Fin 5 → S) → S := fun x => if x = x0 then z0 else f0 x
    have hg_rec : ∀ c ∈ C, g (fun k => c (xor16 v (clebschStep k))) = c v := by
      intro c hc
      have hne0 : (fun k => c (xor16 v (clebschStep k))) ≠ x0 := by
        intro heq
        have hmem : c ∈ fib v x0 := Finset.mem_filter.mpr ⟨hc, fun k => congrFun heq k⟩
        rw [hx0] at hmem; exact Finset.notMem_empty c hmem
      simp only [g, hne0, ↓reduceIte]
      exact hf0_rec c hc
    have hg_q : IsQuasigroupOp g := by
      intro k0 ctx
      refine Finite.injective_iff_bijective.mp (fun s1 s2 heq => ?_)
      obtain ⟨zk, hzk_ne, hzk_cnt, _⟩ := hmiss_k k0
      have hzk_eq : zk = z0 := by
        by_contra hne
        have h1 := hz0_other zk hne
        have hq4_pos : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q hq_pos
        omega
      subst hzk_eq
      by_cases h1 : Function.update ctx k0 s1 = x0
      · by_cases h2 : Function.update ctx k0 s2 = x0
        · have := congrFun (h1.trans h2.symm) k0; simpa using this
        · simp only [g, h1, h2, ↓reduceIte] at heq
          have hupd2 : Function.update ctx k0 s2 = Function.update x0 k0 s2 := by
            rw [← h1, Function.update_idem]
          have hs2_ne : s2 ≠ x0 k0 := fun h => h2 (by rw [hupd2, h, Function.update_eq_self])
          rw [hupd2] at heq
          exact absurd heq.symm (hzk_ne s2 hs2_ne)
      · by_cases h2 : Function.update ctx k0 s2 = x0
        · simp only [g, h1, h2, ↓reduceIte] at heq
          have hupd1 : Function.update ctx k0 s1 = Function.update x0 k0 s1 := by
            rw [← h2, Function.update_idem]
          have hs1_ne : s1 ≠ x0 k0 := fun h => h1 (by rw [hupd1, h, Function.update_eq_self])
          rw [hupd1] at heq
          exact absurd heq (hzk_ne s1 hs1_ne)
        · simp only [g, h1, h2, ↓reduceIte] at heq
          exact hocc_line_inj k0 ctx s1 s2 h1 h2 heq
    have hg_uniq : ∀ g' : (Fin 5 → S) → S,
        (∀ c ∈ C, g' (fun k => c (xor16 v (clebschStep k))) = c v) →
        IsQuasigroupOp g' → g' = g := by
      intro g' hg'_rec hg'_q
      have hagree : ∀ x : Fin 5 → S, x ≠ x0 → g' x = g x := by
        intro x hne
        obtain ⟨c, hc⟩ := hocc_ne x hne
        have hcC := (Finset.mem_filter.mp hc).1
        have hcn : (fun k => c (xor16 v (clebschStep k))) = x := funext (Finset.mem_filter.mp hc).2
        rw [← hcn, hg'_rec c hcC, hg_rec c hcC]
      funext x
      by_cases hx : x = x0
      · rw [hx]
        -- On line `Function.update x0 0`, both `g'` and `g` are bijections agreeing at all `s ≠ x0 0`!
        by_contra hne_val
        obtain ⟨s, hs⟩ := (hg'_q 0 x0).2 (g x0)
        dsimp only at hs
        have hs_ne : s ≠ x0 0 := fun h => hne_val (by rw [← hs, h, Function.update_eq_self])
        have hupd_ne : Function.update x0 0 s ≠ x0 := fun h =>
          hs_ne (by have := congrFun h 0; simpa using this)
        rw [hagree _ hupd_ne] at hs
        have := (hg_q 0 x0).1 (show g (Function.update x0 0 s) = g (Function.update x0 0 (x0 0)) by
          rwa [Function.update_eq_self])
        exact hs_ne this
      · exact hagree x hx
    exact ⟨hall_full, g, hg_rec, hg_q, hg_uniq⟩
  -- Define our candidate table `f : Fin 16 → (Fin 5 → S) → S` at every vertex `v`:
  -- Use Case A's completed quasigroup if `∃ x0, fib v x0 = ∅`, else the unique occupied value!
  let f : Fin 16 → (Fin 5 → S) → S := fun v =>
    if h : ∃ x0 : Fin 5 → S, fib v x0 = ∅ then
      (hmissing_case v h.choose h.choose_spec).2.choose
    else
      fun x =>
        have hne : (fib v x).Nonempty := by
          by_contra hemp
          exact h ⟨x, Finset.not_nonempty_iff_eq_empty.mp hemp⟩
        hne.choose v
  have hf_rec : ∀ c ∈ C, ∀ v : Fin 16, f v (fun k => c (xor16 v (clebschStep k))) = c v := by
    intro c hc v
    dsimp only [f]
    split_ifs with h
    · exact (hmissing_case v h.choose h.choose_spec).2.choose_spec.1 c hc
    · have hmem : c ∈ fib v (fun k => c (xor16 v (clebschStep k))) :=
        Finset.mem_filter.mpr ⟨hc, fun _ => rfl⟩
      have hne : (fib v (fun k => c (xor16 v (clebschStep k)))).Nonempty := ⟨c, hmem⟩
      exact hocc_unique v _ hne.choose c hne.choose_spec hmem
  have hf_missing_q : ∀ v : Fin 16, (∃ x0, fib v x0 = ∅) → IsQuasigroupOp (f v) := by
    intro v h
    dsimp only [f]; simp only [h, ↓reduceDIte]
    exact (hmissing_case v h.choose h.choose_spec).2.choose_spec.2.1
  -- Lemma D1 (Balanced ⇒ Quasigroup, even at `t = m` because each non-injective line has deficit `> m / 2`!):
  have hline_def_gt : ∀ (v : Fin 16) (k0 : Fin 5) (ctx : Fin 5 → S),
      (∀ x : Fin 5 → S, (fib v x).Nonempty) →
      ¬ Function.Injective (fun s : S => f v (Function.update ctx k0 s)) →
      (m : ℝ) / 2 < ∑ s : S, ((m - (fib v (Function.update ctx k0 s)).card : ℕ) : ℝ) := by
    intro v k0 ctx _ hnotinj
    rw [Function.Injective] at hnotinj; push Not at hnotinj
    rcases hnotinj with ⟨s1, s2, hfeq, hs12⟩
    let a := f v (Function.update ctx k0 s1)
    let K := Finset.univ.filter (fun s : S => f v (Function.update ctx k0 s) = a)
    have hK_ge2 : 2 ≤ K.card := by
      have hsub : ({s1, s2} : Finset S) ⊆ K := by
        intro s hs; rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · rw [Finset.mem_singleton.mp hs']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeq.symm⟩
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hs12] at this
    have hsq := hline_sq v k0 ctx a
    have hfilt_eq : ∀ s ∈ K,
        ((fib v (Function.update ctx k0 s)).filter (fun c => c v = a)).card =
          (fib v (Function.update ctx k0 s)).card := by
      intro s hs
      have hfs : f v (Function.update ctx k0 s) = a := (Finset.mem_filter.mp hs).2
      congr 1
      refine Finset.filter_true_of_mem (fun c hc => ?_)
      have hc' := Finset.mem_filter.mp hc
      have hfun : (fun k => c (xor16 v (clebschStep k))) = Function.update ctx k0 s := funext hc'.2
      rw [← hfs, ← hfun, hf_rec c hc'.1 v]
    have hsum_sq_le : ∑ s ∈ K, ((fib v (Function.update ctx k0 s)).card : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
      calc ∑ s ∈ K, ((fib v (Function.update ctx k0 s)).card : ℝ) ^ 2
          = ∑ s ∈ K, (((fib v (Function.update ctx k0 s)).filter (fun c => c v = a)).card : ℝ) ^ 2 :=
            Finset.sum_congr rfl (fun s hs => by rw [hfilt_eq s hs])
        _ ≤ ∑ s : S, (((fib v (Function.update ctx k0 s)).filter (fun c => c v = a)).card : ℝ) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
        _ ≤ (m : ℝ) ^ 2 := hsq
    let S1 : ℝ := ∑ s ∈ K, ((fib v (Function.update ctx k0 s)).card : ℝ)
    have hcs : S1 ^ 2 ≤ (K.card : ℝ) * ∑ s ∈ K, ((fib v (Function.update ctx k0 s)).card : ℝ) ^ 2 := by
      simpa [S1] using Finset.sum_mul_sq_le_sq_mul_sq K (fun _ => (1 : ℝ))
        (fun s => ((fib v (Function.update ctx k0 s)).card : ℝ))
    have hS1_sq : S1 ^ 2 ≤ (K.card : ℝ) * (m : ℝ) ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_left hsum_sq_le (Nat.cast_nonneg _))
    have hK_real : (2 : ℝ) ≤ (K.card : ℝ) := by exact_mod_cast hK_ge2
    have hdef_K : (m : ℝ) / 2 < (K.card : ℝ) * (m : ℝ) - S1 := by
      by_contra hle; push Not at hle
      have hge : ((K.card : ℝ) - 1 / 2) * (m : ℝ) ≤ S1 := by linarith
      have hpos_k : 0 ≤ ((K.card : ℝ) - 1 / 2) * (m : ℝ) := by nlinarith
      have hsq_ge : (((K.card : ℝ) - 1 / 2) * (m : ℝ)) ^ 2 ≤ S1 ^ 2 := by nlinarith
      nlinarith [sq_nonneg ((K.card : ℝ) - 1), hS1_sq]
    have hdef_eq : ∑ s ∈ K, ((m - (fib v (Function.update ctx k0 s)).card : ℕ) : ℝ) =
        (K.card : ℝ) * (m : ℝ) - S1 := by
      have hcast : ∀ s ∈ K,
          ((m - (fib v (Function.update ctx k0 s)).card : ℕ) : ℝ) =
            (m : ℝ) - ((fib v (Function.update ctx k0 s)).card : ℝ) :=
        fun s _ => Nat.cast_sub (hfib_le v _)
      rw [Finset.sum_congr rfl hcast, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    calc (m : ℝ) / 2
        < ∑ s ∈ K, ((m - (fib v (Function.update ctx k0 s)).card : ℕ) : ℝ) := by rw [hdef_eq]; exact hdef_K
      _ ≤ ∑ s : S, ((m - (fib v (Function.update ctx k0 s)).card : ℕ) : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
  have hbalanced_is_q : ∀ v : Fin 16,
      (∀ x : Fin 5 → S, (fib v x).Nonempty) →
      (∀ a : S, (Finset.univ.filter (fun x : Fin 5 → S => f v x = a)).card = q ^ 4) →
      IsQuasigroupOp (f v) := by
    intro v hfull hbal k0 ctx0
    refine Finite.injective_iff_bijective.mp ?_
    by_contra hnotinj
    have hnotinj' := hnotinj
    rw [Function.Injective] at hnotinj'; push Not at hnotinj'
    rcases hnotinj' with ⟨s1, s2, hfa, hs12⟩
    let a := f v (Function.update ctx0 k0 s1)
    let Base := ∀ _ : ((Finset.univ : Finset (Fin 5)).erase k0), S
    let mkL : Base → S → (Fin 5 → S) := fun b s k =>
      if hk : k = k0 then s else b ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
    let b0 : Base := fun ⟨k, _⟩ => ctx0 k
    have hmk0 : ∀ s : S, mkL b0 s = Function.update ctx0 k0 s := fun s => by
      funext k; by_cases hk : k = k0 <;> simp [mkL, b0, hk]
    let cnt : Base → ℕ := fun b => (Finset.univ.filter (fun s : S => f v (mkL b s) = a)).card
    have hBase_card : Fintype.card Base = q ^ 4 := by
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_univ, Fintype.card_fin]
    have hsum_cnt : ∑ b : Base, cnt b = q ^ 4 := by
      rw [← hbal a]
      let e : (Fin 5 → S) ≃ Base × S :=
        { toFun := fun x => (fun ⟨k, _⟩ => x k, x k0)
          invFun := fun p => mkL p.1 p.2
          left_inv := fun x => by funext k; by_cases hk : k = k0 <;> simp [mkL, hk]
          right_inv := fun ⟨b, s⟩ => by
            apply Prod.ext
            · funext ⟨k, hk⟩; simp [mkL, (Finset.mem_erase.mp hk).1]
            · simp [mkL] }
      have h1 : (Finset.univ.filter (fun x : Fin 5 → S => f v x = a)).card =
          (Finset.univ.filter (fun p : Base × S => f v (mkL p.1 p.2) = a)).card := by
        refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
        · intro x hx
          have hinv : mkL (e x).1 (e x).2 = x := e.left_inv x
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hinv]; exact (Finset.mem_filter.mp hx).2⟩
        · intro p hp
          exact ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, e.apply_symm_apply p⟩
      rw [h1, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun b _ => by dsimp only [cnt]; exact Finset.card_filter _ _)
    have hcnt0 : 2 ≤ cnt b0 := by
      have hsub : ({s1, s2} : Finset S) ⊆ Finset.univ.filter (fun s : S => f v (mkL b0 s) = a) := by
        intro s hs; rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmk0]⟩
        · rw [Finset.mem_singleton.mp hs']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmk0]; exact hfa.symm⟩
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hs12] at this
    have hex_b1 : ∃ b1 : Base, b1 ≠ b0 ∧ cnt b1 = 0 := by
      by_contra hall; push Not at hall
      have hge1 : ∀ b, b ≠ b0 → 1 ≤ cnt b := fun b hb => Nat.pos_of_ne_zero (hall b hb)
      have hgt : Fintype.card Base < ∑ b : Base, cnt b := by
        rw [← Finset.add_sum_erase Finset.univ cnt (Finset.mem_univ b0)]
        have hrest : (Finset.univ.erase b0).card ≤ ∑ b ∈ Finset.univ.erase b0, cnt b := by
          calc (Finset.univ.erase b0).card = ∑ _b ∈ Finset.univ.erase b0, 1 := by simp
            _ ≤ ∑ b ∈ Finset.univ.erase b0, cnt b :=
                Finset.sum_le_sum (fun b hb => hge1 b (Finset.mem_erase.mp hb).1)
        rw [Finset.card_erase_of_mem (Finset.mem_univ b0), Finset.card_univ] at hrest
        have hpos_b : 1 ≤ Fintype.card Base := Fintype.card_pos_iff.mpr ⟨b0⟩
        omega
      omega
    rcases hex_b1 with ⟨b1, hne10, hcnt1⟩
    let ctx1 : Fin 5 → S := mkL b1 s1
    have hmk1 : ∀ s : S, mkL b1 s = Function.update ctx1 k0 s := fun s => by
      funext k; by_cases hk : k = k0 <;> simp [mkL, ctx1, hk]
    have hnotinj1 : ¬ Function.Injective (fun s : S => f v (Function.update ctx1 k0 s)) := by
      intro hinj1
      obtain ⟨s, hs⟩ := (Finite.injective_iff_surjective.mp hinj1) a
      have hpos : 0 < cnt b1 := Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmk1]; exact hs⟩⟩
      omega
    have hd0 := hline_def_gt v k0 ctx0 hfull hnotinj
    have hd1 := hline_def_gt v k0 ctx1 hfull hnotinj1
    let A0 := Finset.univ.image (mkL b0)
    let A1 := Finset.univ.image (mkL b1)
    have hdisj : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]; intro x hx0 hx1
      rcases Finset.mem_image.mp hx0 with ⟨y0, _, rfl⟩
      rcases Finset.mem_image.mp hx1 with ⟨y1, _, heq⟩
      apply hne10; funext ⟨k, hk⟩
      have h1 := congrFun heq k
      have hkk0 : k ≠ k0 := (Finset.mem_erase.mp hk).1
      simpa [mkL, hkk0] using h1
    have hmk_inj : ∀ b : Base, Function.Injective (mkL b) := fun b y1 y2 h => by
      have := congrFun h k0; simpa [mkL] using this
    have hsum_A0 : ∑ x ∈ A0, ((m - (fib v x).card : ℕ) : ℝ) =
        ∑ s : S, ((m - (fib v (Function.update ctx0 k0 s)).card : ℕ) : ℝ) := by
      rw [Finset.sum_image (fun _ _ _ _ h => hmk_inj b0 h)]
      exact Finset.sum_congr rfl (fun s _ => by rw [hmk0 s])
    have hsum_A1 : ∑ x ∈ A1, ((m - (fib v x).card : ℕ) : ℝ) =
        ∑ s : S, ((m - (fib v (Function.update ctx1 k0 s)).card : ℕ) : ℝ) := by
      rw [Finset.sum_image (fun _ _ _ _ h => hmk_inj b1 h)]
      exact Finset.sum_congr rfl (fun s _ => by rw [hmk1 s])
    have hsum_le : (∑ x ∈ A0, ((m - (fib v x).card : ℕ) : ℝ)) +
        (∑ x ∈ A1, ((m - (fib v x).card : ℕ) : ℝ)) ≤ (m : ℝ) := by
      rw [← Finset.sum_union hdisj]
      have hle := Finset.sum_le_univ_sum_of_nonneg (s := A0 ∪ A1)
        (f := fun x : Fin 5 → S => ((m - (fib v x).card : ℕ) : ℝ)) (fun _ => Nat.cast_nonneg _)
      have htot : ∑ x : Fin 5 → S, ((m - (fib v x).card : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast hsum_def v
      rwa [htot] at hle
    linarith
  -- Helper: counting words with `c v = a` via a neighbor `u ~ v` gives `|(C.filter (c v = a))| ≤ q^4 * m`!
  have hCv_le : ∀ (v : Fin 16) (a : S) (k : Fin 5),
      let u := xor16 v (clebschStep k)
      let Tu := Finset.univ.filter (fun x : Fin 5 → S => x k = a)
      (C.filter (fun c => c v = a)).card = ∑ x ∈ Tu, (fib u x).card ∧
      Tu.card = q ^ 4 ∧
      (C.filter (fun c => c v = a)).card ≤ q ^ 4 * m := by
    intro v a k
    let u := xor16 v (clebschStep k)
    let Tu := Finset.univ.filter (fun x : Fin 5 → S => x k = a)
    have huk : xor16 u (clebschStep k) = v := xor16_cancel_right v (clebschStep k)
    have hCa_eq : (C.filter (fun c => c v = a)).card = ∑ x ∈ Tu, (fib u x).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise (s := C.filter (fun c => c v = a)) (t := Tu)
        (f := fun c (j : Fin 5) => c (xor16 u (clebschStep j))) (fun c hc => by
          simp only [Finset.mem_coe, Tu, Finset.mem_filter, Finset.mem_univ, true_and, huk]
          exact (Finset.mem_filter.mp hc).2)
      rw [h1]
      refine Finset.sum_congr rfl (fun x hx => congrArg Finset.card (by
        ext c; simp only [fib, Finset.mem_filter, funext_iff]
        constructor
        · rintro ⟨⟨hcC, _⟩, hcn⟩; exact ⟨hcC, hcn⟩
        · rintro ⟨hcC, hcn⟩
          have hva : c v = a := by rw [← huk]; exact (hcn k).trans (Finset.mem_filter.mp hx).2
          exact ⟨⟨hcC, hva⟩, hcn⟩))
    have hTu_card : Tu.card = q ^ 4 := by
      let e : {x : Fin 5 → S // x k = a} ≃ (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S) :=
        { toFun := fun p ⟨j, _⟩ => p.1 j
          invFun := fun g => ⟨fun j => if hj : j = k then a else g ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩, by simp⟩
          left_inv := fun ⟨x, hx⟩ => by apply Subtype.ext; funext j; by_cases hj : j = k <;> simp [hj, hx]
          right_inv := fun g => by funext ⟨j, hj⟩; simp [(Finset.mem_erase.mp hj).1] }
      rw [show Tu.card = Fintype.card {x : Fin 5 → S // x k = a} from (Fintype.card_subtype _).symm,
        Fintype.card_congr e, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    have hle : (C.filter (fun c => c v = a)).card ≤ q ^ 4 * m := by
      rw [hCa_eq]
      calc ∑ x ∈ Tu, (fib u x).card ≤ ∑ _x ∈ Tu, m := Finset.sum_le_sum (fun x _ => hfib_le u x)
        _ = q ^ 4 * m := by rw [Finset.sum_const, hTu_card, smul_eq_mul]
    exact ⟨hCa_eq, hTu_card, hle⟩
  -- Lemma D2 (Defective vertices are independent! `clebsch.tex` §4.2):
  have hdef_indep : ∀ v u : Fin 16, clebschAdj u v → ¬ IsQuasigroupOp (f v) → IsQuasigroupOp (f u) := by
    intro v u huv hv_def
    have hv_full : ∀ x : Fin 5 → S, (fib v x).Nonempty := by
      intro x; by_contra hemp
      exact hv_def (hf_missing_q v ⟨x, Finset.not_nonempty_iff_eq_empty.mp hemp⟩)
    -- If `u` has a missing input, `f u` is already a quasigroup!
    by_cases hu_miss : ∃ x0 : Fin 5 → S, fib u x0 = ∅
    · exact hf_missing_q u hu_miss
    have hu_full : ∀ x : Fin 5 → S, (fib u x).Nonempty := fun x =>
      Finset.nonempty_iff_ne_empty.mpr (fun h => hu_miss ⟨x, h⟩)
    -- At `v`, `Ba := {x | f v x = a}` satisfies `Ba.card ≤ q^4 + 1` for every `a : S`!
    let Ba : S → Finset (Fin 5 → S) := fun a => Finset.univ.filter (fun x => f v x = a)
    have hCa_eq_v : ∀ a : S, (C.filter (fun c => c v = a)).card = ∑ x ∈ Ba a, (fib v x).card := by
      intro a
      have h1 := Finset.card_eq_sum_card_fiberwise (s := C.filter (fun c => c v = a)) (t := Ba a)
        (f := fun c (k : Fin 5) => c (xor16 v (clebschStep k))) (fun c hc => by
          simp only [Finset.mem_coe, Ba, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hf_rec c (Finset.mem_filter.mp hc).1 v]; exact (Finset.mem_filter.mp hc).2)
      rw [h1]
      refine Finset.sum_congr rfl (fun x hx => congrArg Finset.card (by
        ext c; simp only [fib, Finset.mem_filter, funext_iff]
        constructor
        · rintro ⟨⟨hcC, _⟩, hcn⟩; exact ⟨hcC, hcn⟩
        · rintro ⟨hcC, hcn⟩
          have hfv : c v = a := by
            rw [← hf_rec c hcC v, show (fun k => c (xor16 v (clebschStep k))) = x from funext hcn]
            exact (Finset.mem_filter.mp hx).2
          exact ⟨⟨hcC, hfv⟩, hcn⟩))
    have hadd_Ba : ∀ a : S, (∑ x ∈ Ba a, (m - (fib v x).card)) + (C.filter (fun c => c v = a)).card =
        (Ba a).card * m := by
      intro a
      rw [hCa_eq_v a, ← Finset.sum_add_distrib]
      have h1 : ∀ x ∈ Ba a, (m - (fib v x).card) + (fib v x).card = m :=
        fun x _ => Nat.sub_add_cancel (hfib_le v x)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    have hBa_le : ∀ a : S, (Ba a).card ≤ q ^ 4 + 1 := by
      intro a
      have hdef_le : ∑ x ∈ Ba a, (m - (fib v x).card) ≤ m :=
        (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq (hsum_def v)
      have hCv := (hCv_le v a 0).2.2
      have hmul : (Ba a).card * m ≤ (q ^ 4 + 1) * m := by
        have := hadd_Ba a; nlinarith
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    -- Since `v` is defective, `f v` is NOT balanced, so some `a_hi` has `(Ba a_hi).card = q^4 + 1`!
    have hsum_Ba : ∑ a : S, (Ba a).card = q ^ 5 := by
      have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin 5 → S)))
        (t := (Finset.univ : Finset S)) (f := f v) (fun _ _ => Finset.mem_univ _)
      rw [← h1, Finset.card_univ, hcard_fin5]
    have hex_hi : ∃ a_hi : S, (Ba a_hi).card = q ^ 4 + 1 := by
      by_contra hnone; push Not at hnone
      have hle4 : ∀ a : S, (Ba a).card ≤ q ^ 4 := fun a => by
        have := hBa_le a; have := hnone a; omega
      have hbal : ∀ a : S, (Ba a).card = q ^ 4 := by
        intro a; by_contra hne
        have hlt : (Ba a).card < q ^ 4 := lt_of_le_of_ne (hle4 a) hne
        have hsum_lt : ∑ b : S, (Ba b).card < ∑ _b : S, q ^ 4 :=
          Finset.sum_lt_sum (fun b _ => hle4 b) ⟨a, Finset.mem_univ a, hlt⟩
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hpow5] at hsum_lt
        omega
      exact hv_def (hbalanced_is_q v hv_full hbal)
    rcases hex_hi with ⟨a_hi, ha_hi⟩
    -- At `a_hi`, ALL deficit `m` sits in `Ba a_hi`, AND `|C_{a_hi}| = q^4 * m`!
    have hdef_hi : ∑ x ∈ Ba a_hi, (m - (fib v x).card) = m ∧
        (C.filter (fun c => c v = a_hi)).card = q ^ 4 * m := by
      have hdef_le : ∑ x ∈ Ba a_hi, (m - (fib v x).card) ≤ m :=
        (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq (hsum_def v)
      have hCv := (hCv_le v a_hi 0).2.2
      have hadd := hadd_Ba a_hi; rw [ha_hi] at hadd
      have h1 : (q ^ 4 + 1) * m = q ^ 4 * m + m := by ring
      omega
    -- Every `b ≠ a_hi` has ZERO deficit on `Ba b`, hence `|C_b| = |Ba b| * m`, hence `|Ba b| ≤ q^4`!
    have hdef_out : ∀ x : Fin 5 → S, x ∉ Ba a_hi → (fib v x).card = m := by
      intro x hx
      have hsplit : (∑ y ∈ Ba a_hi, (m - (fib v y).card)) +
          (∑ y ∈ Finset.univ \ Ba a_hi, (m - (fib v y).card)) = m := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        exact hsum_def v
      rw [hdef_hi.1] at hsplit
      have h0 : ∑ y ∈ Finset.univ \ Ba a_hi, (m - (fib v y).card) = 0 := by omega
      have hxz := Finset.sum_eq_zero_iff.mp h0 x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
      have hle := hfib_le v x
      omega
    have hCb_eq : ∀ b : S, b ≠ a_hi → (C.filter (fun c => c v = b)).card = (Ba b).card * m := by
      intro b hb
      have h0 : ∑ x ∈ Ba b, (m - (fib v x).card) = 0 := by
        refine Finset.sum_eq_zero (fun x hx => ?_)
        have hxnot : x ∉ Ba a_hi := fun h => hb ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp h).2)
        rw [hdef_out x hxnot, Nat.sub_self]
      have hadd := hadd_Ba b; omega
    have hBb_le4 : ∀ b : S, b ≠ a_hi → (Ba b).card ≤ q ^ 4 := by
      intro b hb
      have hle := (hCv_le v b 0).2.2
      rw [hCb_eq b hb] at hle
      exact Nat.le_of_mul_le_mul_right hle (by omega)
    -- Since `∑ b ≠ a_hi, (q^4 - |Ba b|) = 1`, there is a UNIQUE `z ≠ a_hi` with `|Ba z| = q^4 - 1`,
    -- and EVERY `b ≠ z` has `|C_b| = q^4 * m`!
    have hsum_drop : ∑ b ∈ Finset.univ.erase a_hi, (q ^ 4 - (Ba b).card) = 1 := by
      have hadd : (∑ b ∈ Finset.univ.erase a_hi, (q ^ 4 - (Ba b).card)) +
          (∑ b ∈ Finset.univ.erase a_hi, (Ba b).card) = (q - 1) * q ^ 4 := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ b ∈ Finset.univ.erase a_hi, (q ^ 4 - (Ba b).card) + (Ba b).card = q ^ 4 :=
          fun b hb => Nat.sub_add_cancel (hBb_le4 b (Finset.mem_erase.mp hb).1)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a_hi),
          Finset.card_univ, smul_eq_mul]
      have hrest : (Ba a_hi).card + ∑ b ∈ Finset.univ.erase a_hi, (Ba b).card = q ^ 5 := by
        rw [Finset.add_sum_erase Finset.univ (fun b => (Ba b).card) (Finset.mem_univ a_hi), hsum_Ba]
      rw [ha_hi] at hrest
      have hmul : (q - 1) * q ^ 4 + q ^ 4 = q ^ 5 := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hq_pos, hpow5]
      omega
    have hex_z : ∃ z ∈ Finset.univ.erase a_hi, q ^ 4 - (Ba z).card = 1 := by
      by_contra hnone; push Not at hnone
      have hall0 : ∀ b ∈ Finset.univ.erase a_hi, q ^ 4 - (Ba b).card = 0 := by
        intro b hb
        have hle1 : q ^ 4 - (Ba b).card ≤ 1 := by
          rw [← hsum_drop]
          exact Finset.single_le_sum (f := fun b => q ^ 4 - (Ba b).card) (fun _ _ => Nat.zero_le _) hb
        have hne1 := hnone b hb; omega
      rw [Finset.sum_eq_zero hall0] at hsum_drop; omega
    rcases hex_z with ⟨z, hz_mem, hz_drop⟩
    have hC_full_ne_z : ∀ b : S, b ≠ z → (C.filter (fun c => c v = b)).card = q ^ 4 * m := by
      intro b hbz
      by_cases hba : b = a_hi
      · subst hba; exact hdef_hi.2
      · have hb_mem : b ∈ Finset.univ.erase a_hi := Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩
        have hdrop0 : q ^ 4 - (Ba b).card = 0 := by
          have hsplit := hsum_drop
          rw [← Finset.add_sum_erase _ _ hz_mem, hz_drop] at hsplit
          have hrest0 : ∑ y ∈ (Finset.univ.erase a_hi).erase z, (q ^ 4 - (Ba y).card) = 0 := by omega
          exact Finset.sum_eq_zero_iff.mp hrest0 b (Finset.mem_erase.mpr ⟨hbz, hb_mem⟩)
        have hBb_eq : (Ba b).card = q ^ 4 := by have := hBb_le4 b hba; omega
        rw [hCb_eq b hba, hBb_eq]
    -- Now look at neighbor `u = xor16 v (clebschStep ku)`!
    rcases (clebschAdj_iff_exists_step v u).mp huv with ⟨ku, hvu⟩
    -- Every fiber at `u` with `x ku ≠ z` has FULL size `m`!
    have hu_fib_full : ∀ x : Fin 5 → S, x ku ≠ z → (fib u x).card = m := by
      intro x hxne
      have hCv_u := hCv_le v (x ku) ku
      have hsum_u : ∑ y ∈ Finset.univ.filter (fun y : Fin 5 → S => y ku = x ku), (fib u y).card = q ^ 4 * m := by
        rw [← hvu]; rw [← hCv_u.1]; exact hC_full_ne_z (x ku) hxne
      have hdef_u : ∑ y ∈ Finset.univ.filter (fun y : Fin 5 → S => y ku = x ku), (m - (fib u y).card) = 0 := by
        have hadd : (∑ y ∈ Finset.univ.filter (fun y : Fin 5 → S => y ku = x ku), (m - (fib u y).card)) +
            (∑ y ∈ Finset.univ.filter (fun y : Fin 5 → S => y ku = x ku), (fib u y).card) = q ^ 4 * m := by
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ y ∈ Finset.univ.filter (fun y : Fin 5 → S => y ku = x ku),
              (m - (fib u y).card) + (fib u y).card = m := fun y _ => Nat.sub_add_cancel (hfib_le u y)
          rw [Finset.sum_congr rfl h1, Finset.sum_const, hCv_u.2.1, smul_eq_mul]
        omega
      have hxz := Finset.sum_eq_zero_iff.mp hdef_u x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      have hle := hfib_le u x; omega
    -- Hence EVERY line at `u` in direction `ku` is injective (since any collision has `m^2 + 1^2 > m^2`)!
    have hu_ku_inj : ∀ ctx : Fin 5 → S, Function.Injective (fun s : S => f u (Function.update ctx ku s)) := by
      intro ctx s1 s2 heq
      by_contra hne12
      let a := f u (Function.update ctx ku s1)
      have hsq := hline_sq u ku ctx a
      have hpair_u : ∑ s ∈ ({s1, s2} : Finset S),
            (((fib u (Function.update ctx ku s)).filter (fun c => c u = a)).card : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)).trans hsq
      rw [Finset.sum_pair hne12] at hpair_u
      have hfilt_u : ∀ s : S, f u (Function.update ctx ku s) = a →
          ((fib u (Function.update ctx ku s)).filter (fun c => c u = a)).card =
            (fib u (Function.update ctx ku s)).card := by
        intro s hfs; congr 1
        refine Finset.filter_true_of_mem (fun c hc => ?_)
        have hc' := Finset.mem_filter.mp hc
        have hfun : (fun k => c (xor16 u (clebschStep k))) = Function.update ctx ku s := funext hc'.2
        rw [← hfs, ← hfun, hf_rec c hc'.1 u]
      rw [hfilt_u s1 rfl, hfilt_u s2 heq.symm] at hpair_u
      have hpos1 : 1 ≤ (fib u (Function.update ctx ku s1)).card := (hu_full _).card_pos
      have hpos2 : 1 ≤ (fib u (Function.update ctx ku s2)).card := (hu_full _).card_pos
      have hor : (fib u (Function.update ctx ku s1)).card = m ∨
          (fib u (Function.update ctx ku s2)).card = m := by
        by_cases hs1z : s1 = z
        · right; exact hu_fib_full _ (by rw [Function.update_self]; exact fun h => hne12 (hs1z.trans h.symm))
        · left; exact hu_fib_full _ (by rw [Function.update_self]; exact hs1z)
      rcases hor with hm1 | hm2
      · rw [hm1] at hpair_u
        have h2r : (1 : ℝ) ≤ ((fib u (Function.update ctx ku s2)).card : ℝ) := by exact_mod_cast hpos2
        nlinarith
      · rw [hm2] at hpair_u
        have h1r : (1 : ℝ) ≤ ((fib u (Function.update ctx ku s1)).card : ℝ) := by exact_mod_cast hpos1
        nlinarith
    -- Every `ku`-line at `u` is bijective ⇒ `f u` is balanced ⇒ `f u` is a quasigroup!
    refine hbalanced_is_q u hu_full (fun a => ?_)
    let Base := ∀ _ : ((Finset.univ : Finset (Fin 5)).erase ku), S
    let mkL : Base → S → (Fin 5 → S) := fun b s k =>
      if hk : k = ku then s else b ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
    let e : (Fin 5 → S) ≃ Base × S :=
      { toFun := fun x => (fun ⟨k, _⟩ => x k, x ku)
        invFun := fun p => mkL p.1 p.2
        left_inv := fun x => by funext k; by_cases hk : k = ku <;> simp [mkL, hk]
        right_inv := fun ⟨b, s⟩ => by
          apply Prod.ext
          · funext ⟨k, hk⟩; simp [mkL, (Finset.mem_erase.mp hk).1]
          · simp [mkL] }
    have hBase_card : Fintype.card Base = q ^ 4 := by
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        Finset.card_erase_of_mem (Finset.mem_univ ku), Finset.card_univ, Fintype.card_fin]
    have h1 : (Finset.univ.filter (fun x : Fin 5 → S => f u x = a)).card =
        ∑ b : Base, (Finset.univ.filter (fun s : S => f u (mkL b s) = a)).card := by
      have hbij : (Finset.univ.filter (fun x : Fin 5 → S => f u x = a)).card =
          (Finset.univ.filter (fun p : Base × S => f u (mkL p.1 p.2) = a)).card := by
        refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
        · intro x hx
          have hinv : mkL (e x).1 (e x).2 = x := e.left_inv x
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hinv]; exact (Finset.mem_filter.mp hx).2⟩
        · intro p hp
          exact ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, e.apply_symm_apply p⟩
      rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl (fun b _ => (Finset.card_filter _ _).symm)
    rw [h1]
    have hline1 : ∀ b : Base, (Finset.univ.filter (fun s : S => f u (mkL b s) = a)).card = 1 := by
      intro b
      have hmk : ∀ s : S, mkL b s = Function.update (mkL b a) ku s := fun s => by
        funext k; by_cases hk : k = ku <;> simp [mkL, hk]
      have hinj : Function.Injective (fun s : S => f u (mkL b s)) := by
        intro s1 s2 heq
        dsimp only at heq
        rw [hmk s1, hmk s2] at heq
        exact hu_ku_inj (mkL b a) heq
      obtain ⟨sa, hsa⟩ := (Finite.injective_iff_surjective.mp hinj) a
      have hsing : Finset.univ.filter (fun s : S => f u (mkL b s) = a) = {sa} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => hinj (h.trans hsa.symm), fun h => h ▸ hsa⟩
      rw [hsing, Finset.card_singleton]
    simp_rw [hline1]
    rw [Finset.sum_const, Finset.card_univ, hBase_card, smul_eq_mul, mul_one]
  -- Lemma D3 (No vertex is defective! `clebsch.tex` §4.3):
  have hf_q : ∀ v : Fin 16, IsQuasigroupOp (f v) :=
    clebsch_eq_no_defective_vertex hS2 C hrec hcard f hf_rec hf_missing_q hbalanced_is_q hdef_indep
  -- Uniqueness of `f` among quasigroup completions agreeing with `C`!
  have hf_uniq : ∀ (f' : Fin 16 → (Fin 5 → S) → S),
      (∀ c ∈ C, ∀ v : Fin 16, f' v (fun k => c (xor16 v (clebschStep k))) = c v) →
      (∀ v : Fin 16, IsQuasigroupOp (f' v)) → f' = f := by
    intro f' hf'_rec hf'_q
    funext v
    by_cases hmiss : ∃ x0 : Fin 5 → S, fib v x0 = ∅
    · dsimp only [f]; simp only [hmiss, ↓reduceDIte]
      exact (hmissing_case v hmiss.choose hmiss.choose_spec).2.choose_spec.2.2 (f' v)
        (fun c hc => hf'_rec c hc v) (hf'_q v)
    · funext x
      have hne : (fib v x).Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => hmiss ⟨x, h⟩)
      obtain ⟨c, hc⟩ := hne
      have hcC := (Finset.mem_filter.mp hc).1
      have hcn : (fun k => c (xor16 v (clebschStep k))) = x := funext (Finset.mem_filter.mp hc).2
      rw [← hcn, hf'_rec c hcC v, hf_rec c hcC v]
  exact ⟨f, hf_rec, hf_q, hf_uniq⟩

/-- Step 2 of `clebsch_completion_at_equality`: Shared-pair fiber compatibility at equality
`|C| = q^10 - q^5` via the 2-discrepancy Latin square lemma (`2 * q^5 > q^5`). -/
private lemma clebsch_eq_shared_pair_fibers
    {S : Type*} [Fintype S] [DecidableEq S]
    (hS2 : 2 ≤ Fintype.card S)
    (C : Finset (Fin 16 → S))
    (hcard : C.card = (Fintype.card S) ^ 10 - (Fintype.card S) ^ 5)
    (f : Fin 16 → (Fin 5 → S) → S)
    (hf_rec : ∀ c ∈ C, ∀ v : Fin 16, f v (fun k => c (xor16 v (clebschStep k))) = c v)
    (hf_q : ∀ v : Fin 16, IsQuasigroupOp (f v)) :
    ∀ (v : Fin 16) (k1 k2 : Fin 5), k1 ≠ k2 →
      let w := xor16 (xor16 v (clebschStep k1)) (clebschStep k2)
      (∀ (ctx1 ctx2 : Fin 5 → S) (a b a' b' : S),
        f v (Function.update (Function.update ctx1 k1 a) k2 b) =
          f v (Function.update (Function.update ctx1 k1 a') k2 b') →
        f v (Function.update (Function.update ctx2 k1 a) k2 b) =
          f v (Function.update (Function.update ctx2 k1 a') k2 b')) ∧
      (∀ (ctxv ctxw : Fin 5 → S) (a b a' b' : S),
        f v (Function.update (Function.update ctxv k1 a) k2 b) =
          f v (Function.update (Function.update ctxv k1 a') k2 b') →
        f w (Function.update (Function.update ctxw k2 a) k1 b) =
          f w (Function.update (Function.update ctxw k2 a') k1 b')) := by
  intro v k1 k2 hk12
  have hex_p : ∃ p : Equiv.Perm (Fin 5), p 3 = k1 ∧ p 4 = k2 := by
    have hfin : ∃ a b c : Fin 5,
        a ≠ b ∧ a ≠ c ∧ a ≠ k1 ∧ a ≠ k2 ∧ b ≠ c ∧ b ≠ k1 ∧ b ≠ k2 ∧ c ≠ k1 ∧ c ≠ k2 := by
      revert k1 k2 hk12; decide
    rcases hfin with ⟨a, b, c, hab, hac, hak1, hak2, hbc, hbk1, hbk2, hck1, hck2⟩
    let fn : Fin 5 → Fin 5 := fun i => match i.val with
      | 0 => a | 1 => b | 2 => c | 3 => k1 | _ => k2
    have hfn_inj : Function.Injective fn := by
      intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; grind)
    exact ⟨Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hfn_inj), rfl, rfl⟩
  rcases hex_p with ⟨p, hp3, hp4⟩
  let O := xor16 v (clebschStep (p 0))
  let s : Fin 5 → Fin 16 := fun r => clebschStep (p r)
  have hT0_eq : xor16 O (s 0) = v := xor16_cancel_right v (clebschStep (p 0))
  let w := xor16 (xor16 v (clebschStep k1)) (clebschStep k2)
  have h123 := clebsch_three_eq_two p O
  have hJ0_eq : clebschFrame10 O p 1 = w := by
    show xor16 (xor16 O (clebschStep (p 1))) (clebschStep (p 2)) = w
    calc xor16 (xor16 O (clebschStep (p 1))) (clebschStep (p 2))
        = xor16 (xor16 (xor16 (xor16 O (clebschStep (p 1))) (clebschStep (p 2)))
            (clebschStep (p 0))) (clebschStep (p 0)) := (xor16_cancel_right _ _).symm
      _ = xor16 (xor16 (xor16 O (clebschStep (p 3))) (clebschStep (p 4))) (clebschStep (p 0)) := by rw [h123.1]
      _ = xor16 (xor16 (xor16 O (clebschStep (p 0))) (clebschStep k1)) (clebschStep k2) := by rw [hp3, hp4]; ac_rfl
      _ = w := by rw [hT0_eq]
  let T1 := xor16 O (s 1); let T2 := xor16 O (s 2)
  let P := xor16 (xor16 O (s 3)) (s 4); let J1 := clebschFrame10 O p 2
  let proj : {c // c ∈ C} → (Fin 10 → S) := fun c i => c.1 (clebschFrame10 O p i)
  have hproj_inj := clebsch_frame_free10_injective C f hf_q hf_rec O p
  let present : Finset (Fin 10 → S) := Finset.univ.image proj
  let holes : Finset (Fin 10 → S) := Finset.univ \ present
  have hholes_eq : holes.card = (Fintype.card S) ^ 5 := by
    have hpres : present.card = C.card := by
      rw [Finset.card_image_of_injective _ hproj_inj, Finset.card_univ, Fintype.card_coe]
    have htot : (Finset.univ : Finset (Fin 10 → S)).card = (Fintype.card S) ^ 10 := by
      rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), htot, hpres, hcard]
    have h510 : (Fintype.card S) ^ 5 ≤ (Fintype.card S) ^ 10 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let mkVctx : (S × S × S) → Fin 5 → S := fun ⟨vO, vJ2, vJ1⟩ k => match (p.symm k).val with
    | 0 => vO | 1 => vJ2 | 2 => vJ1 | _ => vO
  let mkWctx : (S × S × S) → Fin 5 → S := fun ⟨t1, t2, _⟩ k => match (p.symm k).val with
    | 0 => t1 | 1 => t2 | 2 => t1 | _ => t1
  let invP : (S × S × S) → S → S → S := fun ⟨t1, t2, j0⟩ a b =>
    let base := Function.update (Function.update (mkWctx (t1, t2, j0)) k2 a) k1 b
    (Equiv.ofBijective (fun z => f w (Function.update base (p 0) z)) (hf_q w (p 0) base)).symm j0
  let partL : (S × S × S) → ((S × S) × (S × S) → Bool) := fun l q =>
    decide (f v (Function.update (Function.update (mkVctx l) k1 q.1.1) k2 q.1.2) =
      f v (Function.update (Function.update (mkVctx l) k1 q.2.1) k2 q.2.2))
  let partR : (S × S × S) → ((S × S) × (S × S) → Bool) := fun r q =>
    decide (invP r q.1.1 q.1.2 = invP r q.2.1 q.2.2)
  have hpart_all_eq : ∀ (l r : S × S × S), partL l = partR r := by
    by_contra hnot; push Not at hnot
    have hdis_ge := complete_bipartite_disagree_ge' (L := S × S × S) (R := S × S × S) rfl
      partL partR hnot
    let Dis := Finset.univ.filter (fun lr : (S × S × S) × (S × S × S) => partL lr.1 ≠ partR lr.2)
    have htwo_holes : ∀ (l r : S × S × S), partL l ≠ partR r → ∀ (vy1 vy2 : S),
        ∃ p1 p2 : S × S, p1 ≠ p2 ∧
          let vO := l.1; let vJ2 := l.2.1; let vJ1 := l.2.2
          let t1 := r.1; let t2 := r.2.1; let j0 := r.2.2
          let baseT1 : Fin 5 → S := fun k => match (p.symm k).val with
            | 0 => vJ2 | 1 => vO | 2 => j0 | 3 => vO | _ => vy1
          let vx1 := (Equiv.ofBijective _ (hf_q T1 (p 3) baseT1)).symm t1
          let baseT2 : Fin 5 → S := fun k => match (p.symm k).val with
            | 0 => vJ1 | 1 => j0 | 2 => vO | 3 => vO | _ => vy2
          let vx2 := (Equiv.ofBijective _ (hf_q T2 (p 3) baseT2)).symm t2
          (fun i : Fin 10 => match i.val with
            | 0 => vO | 1 => j0 | 2 => vJ1 | 3 => vJ2 | 4 => p1.1 | 5 => p1.2
            | 6 => vx1 | 7 => vy1 | 8 => vx2 | _ => vy2) ∈ holes ∧
          (fun i : Fin 10 => match i.val with
            | 0 => vO | 1 => j0 | 2 => vJ1 | 3 => vJ2 | 4 => p2.1 | 5 => p2.2
            | 6 => vx1 | 7 => vy1 | 8 => vx2 | _ => vy2) ∈ holes := by
      intro ⟨vO, vJ2, vJ1⟩ ⟨t1, t2, j0⟩ hdis vy1 vy2
      let baseT1 : Fin 5 → S := fun k => match (p.symm k).val with
        | 0 => vJ2 | 1 => vO | 2 => j0 | 3 => vO | _ => vy1
      let vx1 := (Equiv.ofBijective _ (hf_q T1 (p 3) baseT1)).symm t1
      have hvx1 : f T1 (Function.update baseT1 (p 3) vx1) = t1 :=
        (Equiv.ofBijective _ (hf_q T1 (p 3) baseT1)).apply_symm_apply t1
      let baseT2 : Fin 5 → S := fun k => match (p.symm k).val with
        | 0 => vJ1 | 1 => j0 | 2 => vO | 3 => vO | _ => vy2
      let vx2 := (Equiv.ofBijective _ (hf_q T2 (p 3) baseT2)).symm t2
      have hvx2 : f T2 (Function.update baseT2 (p 3) vx2) = t2 :=
        (Equiv.ofBijective _ (hf_q T2 (p 3) baseT2)).apply_symm_apply t2
      let mk10 : S → S → (Fin 10 → S) := fun u1 u2 i => match i.val with
        | 0 => vO | 1 => j0 | 2 => vJ1 | 3 => vJ2 | 4 => u1 | 5 => u2
        | 6 => vx1 | 7 => vy1 | 8 => vx2 | _ => vy2
      let L1 : S → S → S := fun a b =>
        f v (Function.update (Function.update (mkVctx (vO, vJ2, vJ1)) k1 a) k2 b)
      let mkJ1 : S → S → Fin 5 → S := fun cP tv k => match (p.symm k).val with
        | 0 => t2 | 1 => cP | 2 => tv | 3 => vy1 | _ => vx1
      let solveV : S → S := fun cP =>
        (Equiv.ofBijective (fun tv => f J1 (Function.update (mkJ1 cP vO) (p 2) tv)) (hf_q J1 (p 2) _)).symm vJ1
      have hsolveV_spec : ∀ cP : S, f J1 (mkJ1 cP (solveV cP)) = vJ1 := by
        intro cP
        have heq : mkJ1 cP (solveV cP) = Function.update (mkJ1 cP vO) (p 2) (solveV cP) := by
          funext k; have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
          rw [hk]; generalize p.symm k = idx; fin_cases idx
          · have hne : p 0 ≠ p 2 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
          · have hne : p 1 ≠ p 2 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
          · simp [mkJ1]
          · have hne : p 3 ≠ p 2 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
          · have hne : p 4 ≠ p 2 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
        rw [heq]; exact (Equiv.ofBijective _ (hf_q J1 (p 2) _)).apply_symm_apply vJ1
      have hsolveV_bij : Function.Bijective solveV :=
        Finite.injective_iff_bijective.mp (fun cP1 cP2 heq => by
          have h1 := hsolveV_spec cP1; have h2 := hsolveV_spec cP2; rw [heq] at h1
          have hupd : ∀ cP, mkJ1 cP (solveV cP2) = Function.update (mkJ1 cP2 (solveV cP2)) (p 1) cP := fun cP => by
            funext k; have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
            rw [hk]; generalize p.symm k = idx; fin_cases idx
            · have hne : p 0 ≠ p 1 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
            · simp [mkJ1]
            · have hne : p 2 ≠ p 1 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
            · have hne : p 3 ≠ p 1 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
            · have hne : p 4 ≠ p 1 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
          rw [hupd cP1] at h1; rw [hupd cP2] at h2
          exact (hf_q J1 (p 1) _).1 (h1.trans h2.symm))
      let L2 : S → S → S := fun a b => solveV (invP (t1, t2, j0) a b)
      have hL1r : ∀ a : S, Function.Bijective (fun b => L1 a b) := fun a => hf_q v k2 _
      have hinvPr : ∀ a : S, Function.Bijective (fun b => invP (t1, t2, j0) a b) := fun a =>
        Finite.injective_iff_bijective.mp (fun b1 b2 heq => by
          let base1 := Function.update (Function.update (mkWctx (t1, t2, j0)) k2 a) k1 b1
          let base2 := Function.update (Function.update (mkWctx (t1, t2, j0)) k2 a) k1 b2
          have h1 : f w (Function.update base1 (p 0) (invP (t1, t2, j0) a b1)) = j0 :=
            (Equiv.ofBijective _ (hf_q w (p 0) base1)).apply_symm_apply j0
          have h2 : f w (Function.update base2 (p 0) (invP (t1, t2, j0) a b2)) = j0 :=
            (Equiv.ofBijective _ (hf_q w (p 0) base2)).apply_symm_apply j0
          rw [heq] at h1
          have hp01 : p 0 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
          have hswap : ∀ b, Function.update (Function.update (Function.update (mkWctx (t1, t2, j0)) k2 a) k1 b) (p 0) (invP (t1, t2, j0) a b2) =
              Function.update (Function.update (Function.update (mkWctx (t1, t2, j0)) k2 a) (p 0) (invP (t1, t2, j0) a b2)) k1 b := fun b => by
            funext k; by_cases hk1 : k = k1
            · subst hk1; simp [hp01.symm]
            · by_cases hk0 : k = p 0
              · subst hk0; simp [hp01]
              · simp [hk1, hk0]
          dsimp only [base1, base2] at h1 h2
          rw [hswap b1] at h1; rw [hswap b2] at h2
          exact (hf_q w k1 _).1 (h1.trans h2.symm))
      have hL2r : ∀ a : S, Function.Bijective (fun b => L2 a b) := fun a => hsolveV_bij.comp (hinvPr a)
      have hL12_ne : ∃ a b : S, L1 a b ≠ L2 a b := by
        by_contra hall; push Not at hall
        apply hdis; funext ⟨⟨a, b⟩, ⟨a', b'⟩⟩
        simp only [partL, partR, decide_eq_decide]
        change L1 a b = L1 a' b' ↔ invP (t1, t2, j0) a b = invP (t1, t2, j0) a' b'
        rw [hall a b, hall a' b']
        exact ⟨fun h => hsolveV_bij.1 h, fun h => congrArg solveV h⟩
      have hdiff_is_hole : ∀ a b : S, L1 a b ≠ L2 a b → mk10 a b ∈ holes := by
        intro a b hne_ab
        by_contra hnotH
        have hpres : mk10 a b ∈ present := by
          by_contra hnp; exact hnotH (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnp⟩)
        rcases Finset.mem_image.mp hpres with ⟨⟨cw, hcw⟩, _, hcw10⟩
        have hcw_at : ∀ i : Fin 10, cw (clebschFrame10 O p i) = mk10 a b i := fun i => congrFun hcw10 i
        have hcv : cw v = L1 a b := by
          rw [← hf_rec cw hcw v]; dsimp only [L1]; congr 1; funext k
          have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
          rw [hk]; generalize p.symm k = r'
          fin_cases r'
          · have hne1 : p 0 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
            have hne2 : p 0 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
            change cw (xor16 v (clebschStep (p 0))) = _
            rw [show xor16 v (clebschStep (p 0)) = clebschFrame10 O p 0 from rfl, hcw_at 0]
            simp [mk10, mkVctx, hne1, hne2]
          · have hne1 : p 1 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
            have hne2 : p 1 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
            change cw (xor16 v (clebschStep (p 1))) = _
            have heq : xor16 v (clebschStep (p 1)) = clebschFrame10 O p 3 := by dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
            rw [heq, hcw_at 3]; simp [mk10, mkVctx, hne1, hne2]
          · have hne1 : p 2 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
            have hne2 : p 2 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
            change cw (xor16 v (clebschStep (p 2))) = _
            have heq : xor16 v (clebschStep (p 2)) = clebschFrame10 O p 2 := by dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
            rw [heq, hcw_at 2]; simp [mk10, mkVctx, hne1, hne2]
          · change cw (xor16 v (clebschStep (p 3))) = Function.update (Function.update (mkVctx (vO, vJ2, vJ1)) k1 a) k2 b (p 3)
            have heq : xor16 v (clebschStep (p 3)) = clebschFrame10 O p 4 := by dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
            rw [heq, hcw_at 4, hp3]; simp [mk10, hk12]
          · change cw (xor16 v (clebschStep (p 4))) = Function.update (Function.update (mkVctx (vO, vJ2, vJ1)) k1 a) k2 b (p 4)
            have heq : xor16 v (clebschStep (p 4)) = clebschFrame10 O p 5 := by dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
            rw [heq, hcw_at 5, hp4]; simp [mk10]
        have hcT1 : cw T1 = t1 := by
          rw [← hf_rec cw hcw T1, ← hvx1]; congr 1; funext k
          have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
          rw [hk]; generalize p.symm k = r'
          fin_cases r'
          · have hne : p 0 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
            have heq : xor16 T1 (clebschStep (p 0)) = clebschFrame10 O p 3 := by dsimp only [T1, clebschFrame10, s]; ac_rfl
            change cw (xor16 T1 (clebschStep (p 0))) = _; rw [heq, hcw_at 3]; simp [mk10, baseT1, hne]
          · have hne : p 1 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
            change cw (xor16 T1 (clebschStep (p 1))) = _
            rw [show xor16 T1 (clebschStep (p 1)) = clebschFrame10 O p 0 from xor16_cancel_right _ _, hcw_at 0]
            simp [mk10, baseT1, hne]
          · have hne : p 2 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
            change cw (xor16 T1 (clebschStep (p 2))) = _
            rw [show xor16 T1 (clebschStep (p 2)) = clebschFrame10 O p 1 from rfl, hcw_at 1]; simp [mk10, baseT1, hne]
          · change cw (xor16 T1 (clebschStep (p 3))) = _
            rw [show xor16 T1 (clebschStep (p 3)) = clebschFrame10 O p 6 from rfl, hcw_at 6]; simp [mk10]
          · have hne : p 4 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
            change cw (xor16 T1 (clebschStep (p 4))) = _
            rw [show xor16 T1 (clebschStep (p 4)) = clebschFrame10 O p 7 from rfl, hcw_at 7]; simp [mk10, baseT1, hne]
        have hcT2 : cw T2 = t2 := by
          rw [← hf_rec cw hcw T2, ← hvx2]; congr 1; funext k
          have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
          rw [hk]; generalize p.symm k = r'
          fin_cases r'
          · have hne : p 0 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
            have heq : xor16 T2 (clebschStep (p 0)) = clebschFrame10 O p 2 := by dsimp only [T2, clebschFrame10, s]; ac_rfl
            change cw (xor16 T2 (clebschStep (p 0))) = _; rw [heq, hcw_at 2]; simp [mk10, baseT2, hne]
          · have hne : p 1 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
            have heq : xor16 T2 (clebschStep (p 1)) = clebschFrame10 O p 1 := by dsimp only [T2, clebschFrame10, s]; ac_rfl
            change cw (xor16 T2 (clebschStep (p 1))) = _; rw [heq, hcw_at 1]; simp [mk10, baseT2, hne]
          · have hne : p 2 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
            change cw (xor16 T2 (clebschStep (p 2))) = _
            rw [show xor16 T2 (clebschStep (p 2)) = clebschFrame10 O p 0 from xor16_cancel_right _ _, hcw_at 0]
            simp [mk10, baseT2, hne]
          · change cw (xor16 T2 (clebschStep (p 3))) = _
            rw [show xor16 T2 (clebschStep (p 3)) = clebschFrame10 O p 8 from rfl, hcw_at 8]; simp [mk10]
          · have hne : p 4 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
            change cw (xor16 T2 (clebschStep (p 4))) = _
            rw [show xor16 T2 (clebschStep (p 4)) = clebschFrame10 O p 9 from rfl, hcw_at 9]; simp [mk10, baseT2, hne]
        have hcP : cw P = invP (t1, t2, j0) a b := by
          dsimp only [invP]; symm; rw [Equiv.symm_apply_eq]; symm
          have hcw_j0 : cw w = j0 := by rw [← hJ0_eq, hcw_at 1]; rfl
          let baseW := Function.update (Function.update (mkWctx (t1, t2, j0)) k2 a) k1 b
          change f w (Function.update baseW (p 0) (cw P)) = j0
          rw [← hcw_j0, ← hf_rec cw hcw w]
          suffices harg : Function.update baseW (p 0) (cw P) = (fun k => cw (xor16 w (clebschStep k))) by rw [harg]
          funext k; have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
          rw [hk]; generalize p.symm k = r'
          have hp01 : p 0 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
          have hp02 : p 0 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
          have hp10 : p 1 ≠ p 0 := fun h => absurd (p.injective h) (by decide)
          have hp11 : p 1 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
          have hp12 : p 1 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
          have hp20 : p 2 ≠ p 0 := fun h => absurd (p.injective h) (by decide)
          have hp21 : p 2 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
          have hp22 : p 2 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
          fin_cases r'
          · change Function.update baseW (p 0) (cw P) (p 0) = cw (xor16 w (clebschStep (p 0)))
            rw [show xor16 w (clebschStep (p 0)) = P from by rw [← hJ0_eq]; exact h123.1]; simp
          · change Function.update baseW (p 0) (cw P) (p 1) = cw (xor16 w (clebschStep (p 1)))
            have heq : xor16 w (clebschStep (p 1)) = T2 := by
              rw [← hJ0_eq]; dsimp only [T2, clebschFrame10, s]
              calc xor16 (xor16 (xor16 O (clebschStep (p 1))) (clebschStep (p 2))) (clebschStep (p 1))
                  = xor16 (xor16 (xor16 O (clebschStep (p 2))) (clebschStep (p 1))) (clebschStep (p 1)) := by ac_rfl
                _ = xor16 O (clebschStep (p 2)) := xor16_cancel_right _ _
            rw [heq, hcT2]; simp [baseW, mkWctx, hp10, hp11, hp12]
          · change Function.update baseW (p 0) (cw P) (p 2) = cw (xor16 w (clebschStep (p 2)))
            rw [show xor16 w (clebschStep (p 2)) = T1 from by rw [← hJ0_eq]; exact xor16_cancel_right _ _, hcT1]
            simp [baseW, mkWctx, hp20, hp21, hp22]
          · change Function.update baseW (p 0) (cw P) (p 3) = cw (xor16 w (clebschStep (p 3)))
            rw [show xor16 w (clebschStep (p 3)) = clebschFrame10 O p 5 from by rw [← hJ0_eq]; exact h123.2.1,
              hcw_at 5]; simp [baseW, mk10, hp3, hp01.symm]
          · change Function.update baseW (p 0) (cw P) (p 4) = cw (xor16 w (clebschStep (p 4)))
            rw [show xor16 w (clebschStep (p 4)) = clebschFrame10 O p 4 from by rw [← hJ0_eq]; exact h123.2.2.1,
              hcw_at 4]; simp [baseW, mk10, hp4, hp02.symm, hk12.symm]
        have hJ1_c : f J1 (mkJ1 (invP (t1, t2, j0) a b) (cw v)) = vJ1 := by
          have harg : mkJ1 (invP (t1, t2, j0) a b) (cw v) = fun k => cw (xor16 J1 (clebschStep k)) := by
            funext k; have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
            rw [hk]; generalize p.symm k = idx; fin_cases idx
            · simp only [mkJ1, Equiv.symm_apply_apply]; change t2 = cw (xor16 J1 (clebschStep (p 0)))
              have heq : xor16 J1 (clebschStep (p 0)) = T2 := by
                dsimp only [J1, T2, clebschFrame10, s]
                calc xor16 (xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 2))) (clebschStep (p 0))
                    = xor16 (xor16 (xor16 O (clebschStep (p 2))) (clebschStep (p 0))) (clebschStep (p 0)) := by ac_rfl
                  _ = xor16 O (clebschStep (p 2)) := xor16_cancel_right _ _
              rw [heq, hcT2]
            · simp only [mkJ1, Equiv.symm_apply_apply]; change invP (t1, t2, j0) a b = cw (xor16 J1 (clebschStep (p 1)))
              rw [show xor16 J1 (clebschStep (p 1)) = P from h123.2.2.2.1, hcP]
            · simp only [mkJ1, Equiv.symm_apply_apply]; change cw v = cw (xor16 J1 (clebschStep (p 2)))
              have heq : xor16 J1 (clebschStep (p 2)) = v := by
                change xor16 (xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 2))) (clebschStep (p 2)) = v
                rw [xor16_cancel_right, hT0_eq]
              rw [heq]
            · simp only [mkJ1, Equiv.symm_apply_apply]; change vy1 = cw (xor16 J1 (clebschStep (p 3)))
              rw [show xor16 J1 (clebschStep (p 3)) = clebschFrame10 O p 7 from h123.2.2.2.2.1, hcw_at 7]; rfl
            · simp only [mkJ1, Equiv.symm_apply_apply]; change vx1 = cw (xor16 J1 (clebschStep (p 4)))
              rw [show xor16 J1 (clebschStep (p 4)) = clebschFrame10 O p 6 from h123.2.2.2.2.2, hcw_at 6]; rfl
          rw [harg, hf_rec cw hcw J1]; exact hcw_at 2
        have hupd : ∀ tv, mkJ1 (invP (t1, t2, j0) a b) tv = Function.update (mkJ1 (invP (t1, t2, j0) a b) vO) (p 2) tv := fun tv => by
          funext k; have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
          rw [hk]; generalize p.symm k = idx; fin_cases idx
          · have hne : p 0 ≠ p 2 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
          · have hne : p 1 ≠ p 2 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
          · simp [mkJ1]
          · have hne : p 3 ≠ p 2 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
          · have hne : p 4 ≠ p 2 := fun h => absurd (p.injective h) (by decide); simp [mkJ1, hne]
        have hspec := hsolveV_spec (invP (t1, t2, j0) a b)
        rw [hupd (cw v)] at hJ1_c; rw [hupd (L2 a b)] at hspec
        exact hne_ab (hcv.symm.trans ((hf_q J1 (p 2) _).1 (hJ1_c.trans hspec.symm)))
      obtain ⟨p1, p2, hp12, hd1, hd2⟩ := latin_square_diff_ge_two L1 L2 hL1r hL2r hL12_ne
      exact ⟨p1, p2, hp12, hdiff_is_hole p1.1 p1.2 hd1, hdiff_is_hole p2.1 p2.2 hd2⟩
    let mkHole2 : {lr // lr ∈ Dis} × (S × S) × Fin 2 → (Fin 10 → S) :=
      fun ⟨⟨⟨l, r⟩, hlr⟩, ⟨vy1, vy2⟩, bit⟩ =>
        let hdis := (Finset.mem_filter.mp hlr).2
        let hpair := htwo_holes l r hdis vy1 vy2
        let ab := if bit = 0 then hpair.choose else hpair.choose_spec.choose
        let baseT1 : Fin 5 → S := fun k => match (p.symm k).val with
          | 0 => l.2.1 | 1 => l.1 | 2 => r.2.2 | 3 => l.1 | _ => vy1
        let vx1 := (Equiv.ofBijective _ (hf_q T1 (p 3) baseT1)).symm r.1
        let baseT2 : Fin 5 → S := fun k => match (p.symm k).val with
          | 0 => l.2.2 | 1 => r.2.2 | 2 => l.1 | 3 => l.1 | _ => vy2
        let vx2 := (Equiv.ofBijective _ (hf_q T2 (p 3) baseT2)).symm r.2.1
        fun i : Fin 10 => match i.val with
          | 0 => l.1 | 1 => r.2.2 | 2 => l.2.2 | 3 => l.2.1 | 4 => ab.1 | 5 => ab.2
          | 6 => vx1 | 7 => vy1 | 8 => vx2 | _ => vy2
    have hmkHole2_inj : Function.Injective mkHole2 := by
      rintro ⟨⟨⟨⟨vO1, vJ2_1, vJ1_1⟩, ⟨t1_1, t2_1, j0_1⟩⟩, hlr1⟩, ⟨vy1_1, vy2_1⟩, b1⟩
             ⟨⟨⟨⟨vO2, vJ2_2, vJ1_2⟩, ⟨t1_2, t2_2, j0_2⟩⟩, hlr2⟩, ⟨vy1_2, vy2_2⟩, b2⟩ heq
      have h0 : vO1 = vO2 := congrFun heq 0
      have h1 : j0_1 = j0_2 := congrFun heq 1
      have h2 : vJ1_1 = vJ1_2 := congrFun heq 2
      have h3 : vJ2_1 = vJ2_2 := congrFun heq 3
      have h6 : (Equiv.ofBijective _ (hf_q T1 (p 3) _)).symm t1_1 =
          (Equiv.ofBijective _ (hf_q T1 (p 3) _)).symm t1_2 := congrFun heq 6
      have h7 : vy1_1 = vy1_2 := congrFun heq 7
      have h8 : (Equiv.ofBijective _ (hf_q T2 (p 3) _)).symm t2_1 =
          (Equiv.ofBijective _ (hf_q T2 (p 3) _)).symm t2_2 := congrFun heq 8
      have h9 : vy2_1 = vy2_2 := congrFun heq 9
      subst h0; subst h1; subst h2; subst h3; subst h7; subst h9
      have ht1 : t1_1 = t1_2 := (Equiv.ofBijective _ (hf_q T1 (p 3) _)).symm.injective h6
      have ht2 : t2_1 = t2_2 := (Equiv.ofBijective _ (hf_q T2 (p 3) _)).symm.injective h8
      subst ht1; subst ht2
      have h4 : (if b1 = 0 then (htwo_holes (vO1, vJ2_1, vJ1_1) (t1_1, t2_1, j0_1) (Finset.mem_filter.mp hlr1).2 vy1_1 vy2_1).choose
          else (htwo_holes (vO1, vJ2_1, vJ1_1) (t1_1, t2_1, j0_1) (Finset.mem_filter.mp hlr1).2 vy1_1 vy2_1).choose_spec.choose).1 =
          (if b2 = 0 then (htwo_holes (vO1, vJ2_1, vJ1_1) (t1_1, t2_1, j0_1) (Finset.mem_filter.mp hlr2).2 vy1_1 vy2_1).choose
          else (htwo_holes (vO1, vJ2_1, vJ1_1) (t1_1, t2_1, j0_1) (Finset.mem_filter.mp hlr2).2 vy1_1 vy2_1).choose_spec.choose).1 :=
        congrFun heq 4
      have h5 : (if b1 = 0 then (htwo_holes (vO1, vJ2_1, vJ1_1) (t1_1, t2_1, j0_1) (Finset.mem_filter.mp hlr1).2 vy1_1 vy2_1).choose
          else (htwo_holes (vO1, vJ2_1, vJ1_1) (t1_1, t2_1, j0_1) (Finset.mem_filter.mp hlr1).2 vy1_1 vy2_1).choose_spec.choose).2 =
          (if b2 = 0 then (htwo_holes (vO1, vJ2_1, vJ1_1) (t1_1, t2_1, j0_1) (Finset.mem_filter.mp hlr2).2 vy1_1 vy2_1).choose
          else (htwo_holes (vO1, vJ2_1, vJ1_1) (t1_1, t2_1, j0_1) (Finset.mem_filter.mp hlr2).2 vy1_1 vy2_1).choose_spec.choose).2 :=
        congrFun heq 5
      have hpair_eq := Prod.ext h4 h5
      have hne_p := (htwo_holes (vO1, vJ2_1, vJ1_1) (t1_1, t2_1, j0_1) (Finset.mem_filter.mp hlr1).2 vy1_1 vy2_1).choose_spec.choose_spec.1
      have hb : b1 = b2 := by
        by_cases hb1 : b1 = 0
        · by_cases hb2 : b2 = 0
          · exact hb1.trans hb2.symm
          · simp only [hb1, hb2, ↓reduceIte] at hpair_eq
            exact absurd hpair_eq hne_p
        · by_cases hb2 : b2 = 0
          · simp only [hb1, hb2, ↓reduceIte] at hpair_eq
            exact absurd hpair_eq.symm hne_p
          · fin_cases b1
            · exact absurd rfl hb1
            · fin_cases b2
              · exact absurd rfl hb2
              · rfl
      subst hb; rfl
    have hsub_holes : Finset.univ.image mkHole2 ⊆ holes := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨⟨⟨l, r⟩, hlr⟩, ⟨vy1, vy2⟩, bit⟩, _, rfl⟩
      have hsp := (htwo_holes l r (Finset.mem_filter.mp hlr).2 vy1 vy2).choose_spec.choose_spec
      fin_cases bit
      · simpa [mkHole2] using hsp.2.1
      · simpa [mkHole2] using hsp.2.2
    have hcard_le := Finset.card_le_card hsub_holes
    rw [Finset.card_image_of_injective _ hmkHole2_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, hholes_eq] at hcard_le
    have hcardL : Fintype.card (S × S × S) = (Fintype.card S) ^ 3 := by simp [Fintype.card_prod]; ring
    have hDis_ge : (Fintype.card S) ^ 3 ≤ Dis.card := by rwa [hcardL] at hdis_ge
    have hprod_ge : 2 * (Fintype.card S) ^ 5 ≤ Dis.card * (Fintype.card S * Fintype.card S * 2) := by
      have hmul : (Fintype.card S) ^ 3 * (Fintype.card S * Fintype.card S * 2) ≤
          Dis.card * (Fintype.card S * Fintype.card S * 2) := Nat.mul_le_mul_right _ hDis_ge
      have hring : (Fintype.card S) ^ 3 * (Fintype.card S * Fintype.card S * 2) = 2 * (Fintype.card S) ^ 5 := by ring
      omega
    have hq5_pos : 1 ≤ (Fintype.card S) ^ 5 := Nat.one_le_pow 5 _ (by omega)
    omega
  have hVctx_eq : ∀ (ctx : Fin 5 → S) (a b : S),
      Function.update (Function.update ctx k1 a) k2 b =
        Function.update (Function.update (mkVctx (ctx (p 0), ctx (p 1), ctx (p 2))) k1 a) k2 b := by
    intro ctx a b; funext k
    have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
    rw [hk]; generalize p.symm k = r
    fin_cases r
    · have hne1 : p 0 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
      have hne2 : p 0 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
      simp [mkVctx, hne1, hne2]
    · have hne1 : p 1 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
      have hne2 : p 1 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
      simp [mkVctx, hne1, hne2]
    · have hne1 : p 2 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
      have hne2 : p 2 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
      simp [mkVctx, hne1, hne2]
    · change Function.update (Function.update ctx k1 a) k2 b (p 3) =
        Function.update (Function.update (mkVctx (ctx (p 0), ctx (p 1), ctx (p 2))) k1 a) k2 b (p 3)
      rw [hp3]; simp [hk12]
    · change Function.update (Function.update ctx k1 a) k2 b (p 4) =
        Function.update (Function.update (mkVctx (ctx (p 0), ctx (p 1), ctx (p 2))) k1 a) k2 b (p 4)
      rw [hp4]; simp
  refine ⟨?_, ?_⟩
  · intro ctx1 ctx2 a b a' b' h1
    let l1 := (ctx1 (p 0), ctx1 (p 1), ctx1 (p 2))
    let l2 := (ctx2 (p 0), ctx2 (p 1), ctx2 (p 2))
    have heq := (hpart_all_eq l1 l1).trans (hpart_all_eq l2 l1).symm
    have hq := congrFun heq ((a, b), (a', b'))
    simp only [partL, decide_eq_decide] at hq
    rw [hVctx_eq ctx1 a b, hVctx_eq ctx1 a' b'] at h1
    rw [hVctx_eq ctx2 a b, hVctx_eq ctx2 a' b']
    exact hq.mp h1
  · intro ctxv ctxw a b a' b' h1
    let l := (ctxv (p 0), ctxv (p 1), ctxv (p 2))
    let j0 := f w (Function.update (Function.update ctxw k2 a) k1 b)
    let r := (ctxw (p 2), ctxw (p 1), j0)
    have hq := congrFun (hpart_all_eq l r) ((a, b), (a', b'))
    simp only [partL, partR, decide_eq_decide] at hq
    rw [hVctx_eq ctxv a b, hVctx_eq ctxv a' b'] at h1
    have hinv_eq : invP r a b = invP r a' b' := hq.mp h1
    have hWctx_eq : ∀ (u1 u2 z : S),
        Function.update (Function.update (Function.update (mkWctx r) k2 u1) k1 u2) (p 0) z =
          Function.update (Function.update (Function.update ctxw k2 u1) k1 u2) (p 0) z := by
      intro u1 u2 z; funext k
      have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
      rw [hk]; generalize p.symm k = r'
      have hp10 : p 1 ≠ p 0 := fun h => absurd (p.injective h) (by decide)
      have hp11 : p 1 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
      have hp12 : p 1 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
      have hp20 : p 2 ≠ p 0 := fun h => absurd (p.injective h) (by decide)
      have hp21 : p 2 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
      have hp22 : p 2 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
      fin_cases r'
      · simp
      · simp [mkWctx, r, hp10, hp11, hp12]
      · simp [mkWctx, r, hp20, hp21, hp22]
      · have hne : k1 ≠ p 0 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
        change Function.update (Function.update (Function.update (mkWctx r) k2 u1) k1 u2) (p 0) z (p 3) =
          Function.update (Function.update (Function.update ctxw k2 u1) k1 u2) (p 0) z (p 3)
        rw [hp3]; simp [hne]
      · have hne : k2 ≠ p 0 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
        change Function.update (Function.update (Function.update (mkWctx r) k2 u1) k1 u2) (p 0) z (p 4) =
          Function.update (Function.update (Function.update ctxw k2 u1) k1 u2) (p 0) z (p 4)
        rw [hp4]; simp [hne, hk12.symm]
    have hself : ∀ (u1 u2 : S),
        Function.update (Function.update (Function.update ctxw k2 u1) k1 u2) (p 0) (ctxw (p 0)) =
          Function.update (Function.update ctxw k2 u1) k1 u2 := by
      intro u1 u2; funext k
      have hp01 : p 0 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
      have hp02 : p 0 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
      by_cases hk : k = p 0
      · subst hk; simp [hp01, hp02]
      · simp [hk]
    have hinv_ab : invP r a b = ctxw (p 0) := by
      dsimp only [invP]; rw [Equiv.symm_apply_eq]
      change j0 = f w (Function.update (Function.update (Function.update (mkWctx r) k2 a) k1 b) (p 0) (ctxw (p 0)))
      rw [hWctx_eq a b (ctxw (p 0)), hself a b]
    have hinv_a'b' : f w (Function.update (Function.update (Function.update (mkWctx r) k2 a') k1 b') (p 0) (invP r a' b')) = j0 :=
      (Equiv.ofBijective _ (hf_q w (p 0) _)).apply_symm_apply j0
    rw [← hinv_eq, hinv_ab, hWctx_eq a' b' (ctxw (p 0)), hself a' b'] at hinv_a'b'
    exact hinv_a'b'.symm

/-- Step 4 of `clebsch_completion_at_equality`: Eliminate output reparameterizations `Φ v = id`
using one complete coordinate line among `q^9` parallel lines (`t = q^5 < q^9`). -/
private lemma clebsch_eq_phi_id
    {S : Type*} [Fintype S] [DecidableEq S]
    (hS2 : 2 ≤ Fintype.card S)
    (C : Finset (Fin 16 → S))
    (hcard : C.card = (Fintype.card S) ^ 10 - (Fintype.card S) ^ 5)
    (f : Fin 16 → (Fin 5 → S) → S)
    (hf_rec : ∀ c ∈ C, ∀ v : Fin 16, f v (fun k => c (xor16 v (clebschStep k))) = c v)
    (hf_q : ∀ v : Fin 16, IsQuasigroupOp (f v))
    (z0 : Fin 16 → S)
    (instG : AddCommGroup S)
    (π Φ : Fin 16 → (S ≃ S))
    (hΦ_zero : ∀ v : Fin 16, Φ v (@Zero.zero S instG.toZero) = @Zero.zero S instG.toZero)
    (hΦ_eq : ∀ (v : Fin 16) (x : Fin 5 → S),
      Φ v (π v (f v x)) = @Finset.sum (Fin 5) S instG.toAddCommMonoid Finset.univ
        (fun k => π (xor16 v (clebschStep k)) (x k))) :
    ∀ (v : Fin 16) (t : S), Φ v t = t := by
  let _ : AddCommGroup S := instG
  have hΦ_zero' : ∀ u : Fin 16, Φ u 0 = 0 := hΦ_zero
  intro v
  let O := xor16 v (clebschStep 0)
  have hT0_eq : xor16 O (clebschStep 0) = v := xor16_cancel_right v (clebschStep 0)
  let proj : {c // c ∈ C} → (Fin 10 → S) := fun c i => c.1 (clebschFrame10 O (Equiv.refl (Fin 5)) i)
  have hproj_inj := clebsch_frame_free10_injective C f hf_q hf_rec O (Equiv.refl (Fin 5))
  let present : Finset (Fin 10 → S) := Finset.univ.image proj
  let Bases := Finset.univ.filter (fun b : Fin 10 → S => b 4 = z0 (clebschFrame10 O (Equiv.refl (Fin 5)) 4))
  have hBases_card : Bases.card = (Fintype.card S) ^ 9 := by
    let e : {b : Fin 10 → S // b 4 = z0 (clebschFrame10 O (Equiv.refl (Fin 5)) 4)} ≃
        (∀ _ : ((Finset.univ : Finset (Fin 10)).erase 4), S) :=
      { toFun := fun b ⟨i, _⟩ => b.1 i
        invFun := fun g => ⟨fun i =>
          if hi : i = 4 then z0 (clebschFrame10 O (Equiv.refl (Fin 5)) 4)
          else g ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩, by simp⟩
        left_inv := fun ⟨b, hb⟩ => by apply Subtype.ext; funext i; by_cases hi : i = 4 <;> simp [hi, hb]
        right_inv := fun g => by funext ⟨i, hi⟩; simp [(Finset.mem_erase.mp hi).1] }
    rw [show Bases.card = Fintype.card {b : Fin 10 → S // b 4 = z0 (clebschFrame10 O (Equiv.refl (Fin 5)) 4)} from
      (Fintype.card_subtype _).symm, Fintype.card_congr e, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ 4),
      Finset.card_univ, Fintype.card_fin]
  have hex_line : ∃ b ∈ Bases, ∀ x : S, Function.update b 4 x ∈ present := by
    by_contra hnone; push Not at hnone
    let holeOf : {b // b ∈ Bases} → (Fin 10 → S) := fun b =>
      Function.update b.1 4 (hnone b.1 b.2).choose
    have hhole_inj : Function.Injective holeOf := by
      intro b1 b2 h; apply Subtype.ext; funext i; by_cases hi : i = 4
      · subst hi; rw [(Finset.mem_filter.mp b1.2).2, (Finset.mem_filter.mp b2.2).2]
      · simpa [holeOf, hi] using congrFun h i
    have hsub : Finset.univ.image holeOf ⊆ Finset.univ \ present := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hnone b.1 b.2).choose_spec⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hhole_inj, Finset.card_univ, Fintype.card_coe, hBases_card,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injective _ hproj_inj,
      Finset.card_univ, Fintype.card_coe, hcard] at hle
    have hlt59 : (Fintype.card S) ^ 5 < (Fintype.card S) ^ 9 :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    have hle510 : (Fintype.card S) ^ 5 ≤ (Fintype.card S) ^ 10 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rcases hex_line with ⟨b0, _, hb0_full⟩
  let cw : S → Fin 16 → S := fun x => (Finset.mem_image.mp (hb0_full x)).choose.1
  have hcw_mem : ∀ x : S, cw x ∈ C := fun x => (Finset.mem_image.mp (hb0_full x)).choose.2
  have hcw_at : ∀ (x : S) (i : Fin 10),
      cw x (clebschFrame10 O (Equiv.refl (Fin 5)) i) = Function.update b0 4 x i := fun x i =>
    congrFun (Finset.mem_image.mp (hb0_full x)).choose_spec.2 i
  let z : S → Fin 16 → S := fun x u => π u (cw x u)
  have hzeq : ∀ (x : S) (u : Fin 16), Φ u (z x u) =
      z x (xor16 u (clebschStep 0)) + z x (xor16 u (clebschStep 1)) +
      z x (xor16 u (clebschStep 2)) + z x (xor16 u (clebschStep 3)) + z x (xor16 u (clebschStep 4)) := by
    intro x u; dsimp only [z]
    rw [← hf_rec (cw x) (hcw_mem x) u]
    exact (hΦ_eq u (fun k => cw x (xor16 u (clebschStep k)))).trans (Fin.sum_univ_five _)
  let T1 := xor16 O (clebschStep 1); let T2 := xor16 O (clebschStep 2)
  let J0 := clebschFrame10 O (Equiv.refl (Fin 5)) 1; let J1 := clebschFrame10 O (Equiv.refl (Fin 5)) 2
  let P := xor16 (xor16 O (clebschStep 3)) (clebschStep 4)
  have h123 := clebsch_three_eq_two (Equiv.refl (Fin 5)) O
  have hzT1_const : ∀ x y : S, z x T1 = z y T1 := by
    intro x y; apply (Φ T1).injective; rw [hzeq x T1, hzeq y T1]
    have h0 : xor16 T1 (clebschStep 0) = clebschFrame10 O (Equiv.refl (Fin 5)) 3 := by dsimp only [T1, clebschFrame10]; ac_rfl
    have h1 : xor16 T1 (clebschStep 1) = clebschFrame10 O (Equiv.refl (Fin 5)) 0 := xor16_cancel_right _ _
    dsimp only [z]; rw [h0, h1, show xor16 T1 (clebschStep 2) = clebschFrame10 O (Equiv.refl (Fin 5)) 1 from rfl,
      show xor16 T1 (clebschStep 3) = clebschFrame10 O (Equiv.refl (Fin 5)) 6 from rfl,
      show xor16 T1 (clebschStep 4) = clebschFrame10 O (Equiv.refl (Fin 5)) 7 from rfl,
      hcw_at x 3, hcw_at y 3, hcw_at x 0, hcw_at y 0, hcw_at x 1, hcw_at y 1, hcw_at x 6, hcw_at y 6,
      hcw_at x 7, hcw_at y 7]; simp
  have hzT2_const : ∀ x y : S, z x T2 = z y T2 := by
    intro x y; apply (Φ T2).injective; rw [hzeq x T2, hzeq y T2]
    have h0 : xor16 T2 (clebschStep 0) = clebschFrame10 O (Equiv.refl (Fin 5)) 2 := by dsimp only [T2, clebschFrame10]; ac_rfl
    have h1 : xor16 T2 (clebschStep 1) = clebschFrame10 O (Equiv.refl (Fin 5)) 1 := by dsimp only [T2, clebschFrame10]; ac_rfl
    have h2 : xor16 T2 (clebschStep 2) = clebschFrame10 O (Equiv.refl (Fin 5)) 0 := xor16_cancel_right _ _
    dsimp only [z]; rw [h0, h1, h2, show xor16 T2 (clebschStep 3) = clebschFrame10 O (Equiv.refl (Fin 5)) 8 from rfl,
      show xor16 T2 (clebschStep 4) = clebschFrame10 O (Equiv.refl (Fin 5)) 9 from rfl,
      hcw_at x 2, hcw_at y 2, hcw_at x 1, hcw_at y 1, hcw_at x 0, hcw_at y 0, hcw_at x 8, hcw_at y 8,
      hcw_at x 9, hcw_at y 9]; simp
  let x0 := clebschFrame10 O (Equiv.refl (Fin 5)) 4
  have hJ0_const : ∀ x y : S, z x P + π x0 x = z y P + π x0 y := by
    intro x y
    have hJ0_eq : Φ J0 (z x J0) = Φ J0 (z y J0) := by dsimp only [z]; rw [hcw_at x 1, hcw_at y 1]; simp
    rw [hzeq x J0, hzeq y J0] at hJ0_eq
    have h1 : xor16 J0 (clebschStep 1) = T2 := by
      dsimp only [J0, T2, clebschFrame10]
      calc xor16 (xor16 (xor16 O (clebschStep 1)) (clebschStep 2)) (clebschStep 1)
          = xor16 (xor16 (xor16 O (clebschStep 2)) (clebschStep 1)) (clebschStep 1) := by ac_rfl
        _ = xor16 O (clebschStep 2) := xor16_cancel_right _ _
    rw [show xor16 J0 (clebschStep 0) = P from h123.1, h1,
      show xor16 J0 (clebschStep 2) = T1 from xor16_cancel_right _ _,
      show xor16 J0 (clebschStep 3) = clebschFrame10 O (Equiv.refl (Fin 5)) 5 from h123.2.1,
      show xor16 J0 (clebschStep 4) = x0 from h123.2.2.1, hzT2_const x y, hzT1_const x y] at hJ0_eq
    have h5 : z x (clebschFrame10 O (Equiv.refl (Fin 5)) 5) = z y (clebschFrame10 O (Equiv.refl (Fin 5)) 5) := by
      dsimp only [z]; rw [hcw_at x 5, hcw_at y 5]; simp
    have hx0_val : ∀ u : S, z u x0 = π x0 u := fun u => by dsimp only [z, x0]; rw [hcw_at u 4]; simp
    rw [h5, hx0_val x, hx0_val y] at hJ0_eq
    have hre : (z x P + π x0 x) + (z y T2 + z y T1 + z y (clebschFrame10 O (Equiv.refl (Fin 5)) 5)) =
        (z y P + π x0 y) + (z y T2 + z y T1 + z y (clebschFrame10 O (Equiv.refl (Fin 5)) 5)) := by
      calc _ = z x P + z y T2 + z y T1 + z y (clebschFrame10 O (Equiv.refl (Fin 5)) 5) + π x0 x := by abel
        _ = z y P + z y T2 + z y T1 + z y (clebschFrame10 O (Equiv.refl (Fin 5)) 5) + π x0 y := hJ0_eq
        _ = _ := by abel
    exact add_right_cancel hre
  have hJ1_const : ∀ x y : S, z x P + z x v = z y P + z y v := by
    intro x y
    have hJ1_eq : Φ J1 (z x J1) = Φ J1 (z y J1) := by dsimp only [z]; rw [hcw_at x 2, hcw_at y 2]; simp
    rw [hzeq x J1, hzeq y J1] at hJ1_eq
    have h0 : xor16 J1 (clebschStep 0) = T2 := by
      dsimp only [J1, T2, clebschFrame10]
      calc xor16 (xor16 (xor16 O (clebschStep 0)) (clebschStep 2)) (clebschStep 0)
          = xor16 (xor16 (xor16 O (clebschStep 2)) (clebschStep 0)) (clebschStep 0) := by ac_rfl
        _ = xor16 O (clebschStep 2) := xor16_cancel_right _ _
    have h2 : xor16 J1 (clebschStep 2) = v := by
      change xor16 (xor16 (xor16 O (clebschStep 0)) (clebschStep 2)) (clebschStep 2) = v
      rw [xor16_cancel_right, hT0_eq]
    rw [h0, show xor16 J1 (clebschStep 1) = P from h123.2.2.2.1, h2,
      show xor16 J1 (clebschStep 3) = clebschFrame10 O (Equiv.refl (Fin 5)) 7 from h123.2.2.2.2.1,
      show xor16 J1 (clebschStep 4) = clebschFrame10 O (Equiv.refl (Fin 5)) 6 from h123.2.2.2.2.2,
      hzT2_const x y] at hJ1_eq
    have h7 : z x (clebschFrame10 O (Equiv.refl (Fin 5)) 7) = z y (clebschFrame10 O (Equiv.refl (Fin 5)) 7) := by
      dsimp only [z]; rw [hcw_at x 7, hcw_at y 7]; simp
    have h6 : z x (clebschFrame10 O (Equiv.refl (Fin 5)) 6) = z y (clebschFrame10 O (Equiv.refl (Fin 5)) 6) := by
      dsimp only [z]; rw [hcw_at x 6, hcw_at y 6]; simp
    rw [h7, h6] at hJ1_eq
    have hre : (z x P + z x v) + (z y T2 + z y (clebschFrame10 O (Equiv.refl (Fin 5)) 7) +
          z y (clebschFrame10 O (Equiv.refl (Fin 5)) 6)) =
        (z y P + z y v) + (z y T2 + z y (clebschFrame10 O (Equiv.refl (Fin 5)) 7) +
          z y (clebschFrame10 O (Equiv.refl (Fin 5)) 6)) := by
      calc _ = z y T2 + z x P + z x v + z y (clebschFrame10 O (Equiv.refl (Fin 5)) 7) +
            z y (clebschFrame10 O (Equiv.refl (Fin 5)) 6) := by abel
        _ = z y T2 + z y P + z y v + z y (clebschFrame10 O (Equiv.refl (Fin 5)) 7) +
            z y (clebschFrame10 O (Equiv.refl (Fin 5)) 6) := hJ1_eq
        _ = _ := by abel
    exact add_right_cancel hre
  have hdiff_zv : ∀ x y : S, z x v - π x0 x = z y v - π x0 y := by
    intro x y
    have h3 : z x P + z x v - (z x P + π x0 x) = z y P + z y v - (z y P + π x0 y) := by
      rw [hJ0_const x y, hJ1_const x y]
    calc z x v - π x0 x = z x P + z x v - (z x P + π x0 x) := by abel
      _ = z y P + z y v - (z y P + π x0 y) := h3
      _ = z y v - π x0 y := by abel
  have hdiff_Φ : ∀ x y : S, Φ v (z x v) - π x0 x = Φ v (z y v) - π x0 y := by
    intro x y
    have hx_eq := hzeq x v; have hy_eq := hzeq y v
    rw [show xor16 v (clebschStep 0) = clebschFrame10 O (Equiv.refl (Fin 5)) 0 from rfl,
      show xor16 v (clebschStep 1) = clebschFrame10 O (Equiv.refl (Fin 5)) 3 from by
        change xor16 v (clebschStep 1) = xor16 (xor16 O (clebschStep 0)) (clebschStep 1); rw [hT0_eq],
      show xor16 v (clebschStep 2) = clebschFrame10 O (Equiv.refl (Fin 5)) 2 from by
        change xor16 v (clebschStep 2) = xor16 (xor16 O (clebschStep 0)) (clebschStep 2); rw [hT0_eq],
      show xor16 v (clebschStep 3) = x0 from by
        change xor16 v (clebschStep 3) = xor16 (xor16 O (clebschStep 0)) (clebschStep 3); rw [hT0_eq],
      show xor16 v (clebschStep 4) = clebschFrame10 O (Equiv.refl (Fin 5)) 5 from by
        change xor16 v (clebschStep 4) = xor16 (xor16 O (clebschStep 0)) (clebschStep 4); rw [hT0_eq]] at hx_eq hy_eq
    have hf0 : z x (clebschFrame10 O (Equiv.refl (Fin 5)) 0) = z y (clebschFrame10 O (Equiv.refl (Fin 5)) 0) := by
      dsimp only [z]; rw [hcw_at x 0, hcw_at y 0]; simp
    have hf3 : z x (clebschFrame10 O (Equiv.refl (Fin 5)) 3) = z y (clebschFrame10 O (Equiv.refl (Fin 5)) 3) := by
      dsimp only [z]; rw [hcw_at x 3, hcw_at y 3]; simp
    have hf2 : z x (clebschFrame10 O (Equiv.refl (Fin 5)) 2) = z y (clebschFrame10 O (Equiv.refl (Fin 5)) 2) := by
      dsimp only [z]; rw [hcw_at x 2, hcw_at y 2]; simp
    have hf5 : z x (clebschFrame10 O (Equiv.refl (Fin 5)) 5) = z y (clebschFrame10 O (Equiv.refl (Fin 5)) 5) := by
      dsimp only [z]; rw [hcw_at x 5, hcw_at y 5]; simp
    have hx0_val : ∀ u : S, z u x0 = π x0 u := fun u => by dsimp only [z, x0]; rw [hcw_at u 4]; simp
    rw [hx_eq, hy_eq, hf0, hf3, hf2, hf5, hx0_val x, hx0_val y]; abel
  let x_base : S := (π x0).symm 0
  let c0 : S := z x_base v - π x0 x_base
  have hzv_surj : ∀ g : S, ∃ x : S, z x v = g := by
    intro g; refine ⟨(π x0).symm (g - c0), ?_⟩
    have h := hdiff_zv ((π x0).symm (g - c0)) x_base; simp only [Equiv.apply_symm_apply] at h
    calc z ((π x0).symm (g - c0)) v = (z ((π x0).symm (g - c0)) v - (g - c0)) + (g - c0) := by abel
      _ = c0 + (g - c0) := by rw [h]
      _ = g := by abel
  intro t
  obtain ⟨xt, hxt⟩ := hzv_surj t; obtain ⟨x_zero, hx_zero⟩ := hzv_surj 0
  have h1 := hdiff_zv xt x_zero; have h2 := hdiff_Φ xt x_zero
  rw [hxt, hx_zero] at h1 h2; rw [hΦ_zero' v] at h2
  calc Φ v t = (Φ v t - π x0 xt) - (t - π x0 xt) + t := by abel
    _ = (0 - π x0 x_zero) - (0 - π x0 x_zero) + t := by rw [h2, h1]
    _ = t := by abel

/-- **Paper Theorem 4.1 (`thm:clebsch-completion`) — Unique Completion at Equality (`|C| ≥ q^10 - q^5`):**
Closes the strict-inequality formalization gap in `StorageCodeRigidity.lean`!
For ANY finite alphabet `S` and ANY recoverable storage code `C ⊆ (Fin 16 → S)` on the Clebsch
graph with `(Fintype.card S) ^ 10 - (Fintype.card S) ^ 5 ≤ C.card` (including exact equality
`|C| = |S|^10 - |S|^5`!):
1. There exist an abelian group structure `inst : AddCommGroup S` and coordinate relabelings
   `π : Fin 16 → (S ≃ S)` whose optimal code `C_opt` satisfies `C ⊆ C_opt` and
   `C_opt.card = (Fintype.card S) ^ 10`;
2. **Unique optimal completion:** EVERY optimal Clebsch storage code `C'` with `C ⊆ C'` and
   `C'.card = (Fintype.card S) ^ 10` equals `C_opt`. -/
theorem clebsch_completion_at_equality
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (C : Finset (Fin 16 → S))
    (hrec : ∀ x : Fin 16, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
      (∀ y : Fin 16, clebschAdj y x → c₁ y = c₂ y) → c₁ x = c₂ x)
    (hbig : (Fintype.card S) ^ 10 - (Fintype.card S) ^ 5 ≤ C.card) :
    ∃ (inst : AddCommGroup S) (π : Fin 16 → (S ≃ S)),
      let C_opt : Finset (Fin 16 → S) :=
        Finset.univ.filter (fun c => (fun v => π v (c v)) ∈ @clebschGroupCode S inst _ _)
      C ⊆ C_opt ∧
      C_opt.card = (Fintype.card S) ^ 10 ∧
      (∀ C' : Finset (Fin 16 → S), C ⊆ C' →
        (∀ x : Fin 16, ∀ c₁ ∈ C', ∀ c₂ ∈ C',
          (∀ y : Fin 16, clebschAdj y x → c₁ y = c₂ y) → c₁ x = c₂ x) →
        C'.card = (Fintype.card S) ^ 10 → C' = C_opt) := by
  classical
  -- Degenerate case `|S| = 1`: unique codeword `univ` is trivially the unique optimal code!
  by_cases hS1 : Fintype.card S = 1
  · obtain ⟨o⟩ := ‹Nonempty S›
    have hsubsing : ∀ x : S, x = o := fun x =>
      Fintype.card_le_one_iff.mp (le_of_eq hS1) x o
    let inst1 : AddCommGroup S :=
      { add := fun _ _ => o
        add_assoc := fun _ _ _ => rfl
        zero := o
        zero_add := fun a => (hsubsing a).symm
        add_zero := fun a => (hsubsing a).symm
        nsmul := fun _ _ => o
        nsmul_zero := fun _ => rfl
        nsmul_succ := fun _ _ => rfl
        neg := fun _ => o
        sub_eq_add_neg := fun _ _ => rfl
        zsmul := fun _ _ => o
        zsmul_zero' := fun _ => rfl
        zsmul_succ' := fun _ _ => rfl
        zsmul_neg' := fun _ _ => rfl
        neg_add_cancel := fun _ => rfl
        add_comm := fun _ _ => rfl }
    have huniv_eq : Finset.univ.filter (fun c : Fin 16 → S =>
        (fun v => (fun _ : Fin 16 => Equiv.refl S) v (c v)) ∈ @clebschGroupCode S inst1 _ _) = Finset.univ := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [clebschGroupCode, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun v => (hsubsing _).trans (hsubsing _).symm⟩
    refine ⟨inst1, fun _ => Equiv.refl S, ?_, ?_, ?_⟩
    · intro c _; rw [huniv_eq]; exact Finset.mem_univ c
    · rw [huniv_eq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hS1]; norm_num
    · intro C' _ _ hopt'
      rw [huniv_eq]
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ C') ?_
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hopt', hS1]; norm_num
  -- Nontrivial case `2 ≤ |S|`: split `<` (already proved in `StorageCodeRigidity.lean`) vs `=`!
  have hS2 : 2 ≤ Fintype.card S := by have := Fintype.card_pos (α := S); omega
  rcases lt_or_eq_of_le hbig with hlt | heq
  · obtain ⟨inst, π, hsub, hcard, huniq, _⟩ := clebsch_sharp_gap_unique_completion C hrec hlt
    exact ⟨inst, π, hsub, hcard, huniq⟩
  -- Exact equality case: `C.card = q^10 - q^5`!
  have hcard : C.card = (Fintype.card S) ^ 10 - (Fintype.card S) ^ 5 := heq.symm
  obtain ⟨f, hf_rec, hf_q, hf_uniq⟩ := clebsch_equality_local_quasigroups hS2 C hrec hcard
  have hshared_fib := clebsch_eq_shared_pair_fibers hS2 C hcard f hf_rec hf_q
  have hC_pos : 0 < C.card := by
    rw [hcard]
    have hlt5 : (Fintype.card S) ^ 5 < (Fintype.card S) ^ 10 :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  obtain ⟨z0, hz0⟩ := Finset.card_pos.mp hC_pos
  obtain ⟨instG, π, Φ, hΦ_zero, hΦ_eq⟩ :=
    clebsch_cocycle_align' f hf_q z0 (hf_rec z0 hz0) hshared_fib
  let _ : AddCommGroup S := instG
  have hΦ_id := clebsch_eq_phi_id hS2 C hcard f hf_rec hf_q z0 instG π Φ hΦ_zero hΦ_eq
  -- Step 5: Assemble `C_opt`, cardinality `q^10`, and uniqueness of optimal completion via `hf_uniq`!
  let relab : (Fin 16 → S) ≃ (Fin 16 → S) :=
    { toFun := fun c v => π v (c v)
      invFun := fun d v => (π v).symm (d v)
      left_inv := fun c => by funext v; simp
      right_inv := fun d => by funext v; simp }
  have hopt_card : (Finset.univ.filter (fun c : Fin 16 → S => (fun v => π v (c v)) ∈ @clebschGroupCode S instG _ _)).card =
      (Fintype.card S) ^ 10 := by
    have hcard_eq : (Finset.univ.filter (fun c : Fin 16 → S => relab c ∈ @clebschGroupCode S instG _ _)).card =
        (@clebschGroupCode S instG _ _).card := by
      refine Finset.card_bij (fun c _ => relab c)
        (fun c hc => (Finset.mem_filter.mp hc).2)
        (fun _ _ _ _ h => relab.injective h)
        (fun d hd => ⟨relab.symm d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [relab.apply_symm_apply]⟩,
          relab.apply_symm_apply d⟩)
    simpa [relab] using hcard_eq.trans (clebschGroupCode_card_exact S)
  refine ⟨instG, π, ?_, hopt_card, ?_⟩
  · intro c hc
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rw [clebschGroupCode, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun v => ?_⟩
    have h := hΦ_eq v (fun k => c (xor16 v (clebschStep k)))
    rw [hf_rec c hc v, hΦ_id v, Fin.sum_univ_five] at h
    rw [sum_clebsch_nbrs, ← clebschStep_xor_val0 v, ← clebschStep_xor_val1 v,
      ← clebschStep_xor_val2 v, ← clebschStep_xor_val3 v, ← clebschStep_xor_val4 v]
    exact h
  · intro C' hCC' hrec' hopt'
    obtain ⟨f', hf'_q, hf'_rec, _⟩ := clebsch_optimal_code_is_quasigroup C' hrec' hopt'
    have hf'_eq : f' = f := hf_uniq f' (fun c hc v => hf'_rec c (hCC' hc) v) hf'_q
    have hsub' : C' ⊆ Finset.univ.filter (fun c => (fun v => π v (c v)) ∈ @clebschGroupCode S instG _ _) := by
      intro c hc'
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rw [clebschGroupCode, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun v => ?_⟩
      have h := hΦ_eq v (fun k => c (xor16 v (clebschStep k)))
      have hcv : f v (fun k => c (xor16 v (clebschStep k))) = c v := by
        rw [← hf'_eq]; exact hf'_rec c hc' v
      rw [hcv, hΦ_id v, Fin.sum_univ_five] at h
      rw [sum_clebsch_nbrs, ← clebschStep_xor_val0 v, ← clebschStep_xor_val1 v,
        ← clebschStep_xor_val2 v, ← clebschStep_xor_val3 v, ← clebschStep_xor_val4 v]
      exact h
    exact Finset.eq_of_subset_of_card_le hsub' (by rw [hopt_card, hopt'])

/-- Winning set of a local deterministic hat-guessing strategy `g : Fin 16 → (Fin 5 → S) → S`
on the Clebsch graph, where player `v` observes its 5 neighbors `(c (v ⊕ clebschStep k))_{k : Fin 5}`
and predicts `c v`. -/
def clebschWinSet {S : Type*} [Fintype S] [DecidableEq S]
    (g : Fin 16 → (Fin 5 → S) → S) : Finset (Fin 16 → S) :=
  Finset.univ.filter (fun c => ∀ v : Fin 16, g v (fun k => c (xor16 v (clebschStep k))) = c v)

/-- Helper: over ANY abelian group `G`, the 15 Clebsch neighbor-sum equations at `x ≠ 0`
automatically force the neighbor-sum equation at `x = 0`. -/
private lemma clebsch_fifteen_forces_origin'
    {G : Type*} [AddCommGroup G]
    (c : Fin 16 → G)
    (h15 : ∀ x : Fin 16, x ≠ 0 → c x = ∑ k : Fin 5, c (xor16 x (clebschStep k))) :
    c 0 = ∑ k : Fin 5, c (xor16 0 (clebschStep k)) := by
  have heq : ∀ x : Fin 16, x ≠ 0 → c x =
      c (xor16 x (clebschStep 0)) + c (xor16 x (clebschStep 1)) +
      c (xor16 x (clebschStep 2)) + c (xor16 x (clebschStep 3)) +
      c (xor16 x (clebschStep 4)) := fun x hx => (h15 x hx).trans (Fin.sum_univ_five _)
  have e1 : c 1 = c 0 + c 3 + c 5 + c 9 + c 14 := heq 1 (by decide)
  have e2 : c 2 = c 3 + c 0 + c 6 + c 10 + c 13 := heq 2 (by decide)
  have e4 : c 4 = c 5 + c 6 + c 0 + c 12 + c 11 := heq 4 (by decide)
  have e8 : c 8 = c 9 + c 10 + c 12 + c 0 + c 7 := heq 8 (by decide)
  have e15 : c 15 = c 14 + c 13 + c 11 + c 7 + c 0 := heq 15 (by decide)
  have e3 : c 3 = c 2 + c 1 + c 7 + c 11 + c 12 := heq 3 (by decide)
  rw [Fin.sum_univ_five]
  have h2S : c 0 + c 0 + (c 3 + c 5 + c 6 + c 7 + c 9 + c 10 + c 11 + c 12 + c 13 + c 14) = 0 := by
    have h4 : c 3 + 0 = c 3 + (c 0 + c 0 + (c 3 + c 5 + c 6 + c 7 + c 9 + c 10 + c 11 + c 12 + c 13 + c 14)) := by
      calc c 3 + 0 = c 3 := by abel
        _ = c 2 + c 1 + c 7 + c 11 + c 12 := e3
        _ = (c 3 + c 0 + c 6 + c 10 + c 13) + (c 0 + c 3 + c 5 + c 9 + c 14) + c 7 + c 11 + c 12 := by
            rw [e1, e2]
        _ = _ := by abel
    exact (add_left_cancel h4).symm
  have hsum5 : c 1 + c 2 + c 4 + c 8 + c 15 =
      c 0 + 2 • (c 0 + c 0 + (c 3 + c 5 + c 6 + c 7 + c 9 + c 10 + c 11 + c 12 + c 13 + c 14)) := by
    rw [e1, e2, e4, e8, e15]; abel
  rw [h2S, smul_zero, add_zero] at hsum5
  exact hsum5.symm

/-- Vertex-transitive version: over ANY abelian group `G`, the 15 Clebsch neighbor-sum equations
at `x ≠ v0` force the equation at `v0` (via XOR-translation `x ↦ xor16 v0 x`). -/
private lemma clebsch_fifteen_forces_v0
    {G : Type*} [AddCommGroup G]
    (v0 : Fin 16) (c : Fin 16 → G)
    (h15 : ∀ x : Fin 16, x ≠ v0 → c x = ∑ k : Fin 5, c (xor16 x (clebschStep k))) :
    c v0 = ∑ k : Fin 5, c (xor16 v0 (clebschStep k)) := by
  have h0_id : ∀ a : Fin 16, xor16 a 0 = a := by decide
  have h0_left : ∀ a : Fin 16, xor16 0 a = a := by decide
  have hassoc : ∀ a b d : Fin 16, xor16 (xor16 a b) d = xor16 a (xor16 b d) := by decide
  have hne_shift : ∀ a x : Fin 16, x ≠ 0 → xor16 a x ≠ a := by decide
  let c' : Fin 16 → G := fun x => c (xor16 v0 x)
  have h15' : ∀ x : Fin 16, x ≠ 0 → c' x = ∑ k : Fin 5, c' (xor16 x (clebschStep k)) := by
    intro x hx
    dsimp only [c']
    rw [h15 (xor16 v0 x) (hne_shift v0 x hx)]
    exact Finset.sum_congr rfl (fun k _ => by rw [hassoc])
  have h0 := clebsch_fifteen_forces_origin' c' h15'
  dsimp only [c'] at h0
  rw [h0_id v0] at h0
  exact h0.trans (Finset.sum_congr rfl (fun k _ => by rw [h0_left]))

/-- Explicit kernel-reducible involution swapping `0` and `r` in `Fin 5`. -/
private def swap0Fin5 (r : Fin 5) (i : Fin 5) : Fin 5 :=
  if i = 0 then r else if i = r then 0 else i

private def swap0Perm (r : Fin 5) : Equiv.Perm (Fin 5) :=
  { toFun := swap0Fin5 r
    invFun := swap0Fin5 r
    left_inv := by revert r; decide
    right_inv := by revert r; decide }

private def clebschNbrIdx : Fin 5 → Fin 10 := fun k => match k.val with
  | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 4 | _ => 5

private def clebschFreeIdx : Fin 5 → Fin 10 := fun k => match k.val with
  | 0 => 1 | 1 => 6 | 2 => 7 | 3 => 8 | _ => 9

/-- Frame-10 bijection for `clebschGroupCode G` at any basepoint `(O, p)`. -/
private lemma clebschGroupCode_frame_bijective
    (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (O : Fin 16) (p : Equiv.Perm (Fin 5)) :
    Function.Bijective (fun (c : {c // c ∈ clebschGroupCode G}) (i : Fin 10) =>
      c.1 (clebschFrame10 O p i)) := by
  let fG : Fin 16 → (Fin 5 → G) → G := fun _ x => ∑ k : Fin 5, x k
  have hfG_q : ∀ v : Fin 16, IsQuasigroupOp (fG v) := by
    intro _ k0 ctx
    refine Finite.injective_iff_bijective.mp (fun s1 s2 heq => ?_)
    dsimp only [fG] at heq
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0),
        Function.update_self, Function.update_self] at heq
    have hrest : ∑ k ∈ Finset.univ.erase k0, Function.update ctx k0 s1 k =
        ∑ k ∈ Finset.univ.erase k0, Function.update ctx k0 s2 k :=
      Finset.sum_congr rfl (fun k hk => by
        have hne := (Finset.mem_erase.mp hk).1
        simp [hne])
    rw [hrest] at heq
    exact add_right_cancel heq
  have hfG_rec : ∀ c ∈ clebschGroupCode G, ∀ v : Fin 16,
      fG v (fun k => c (xor16 v (clebschStep k))) = c v := by
    intro c hc v
    have hv := (Finset.mem_filter.mp hc).2 v
    dsimp only [fG]
    rw [hv, sum_clebsch_nbrs, Fin.sum_univ_five, ← clebschStep_xor_val0 v, ← clebschStep_xor_val1 v,
      ← clebschStep_xor_val2 v, ← clebschStep_xor_val3 v, ← clebschStep_xor_val4 v]
  exact clebsch_frame_free10 (clebschGroupCode G) fG hfG_q hfG_rec (clebschGroupCode_card_exact G) O p

/-- Every neighborhood fiber `{c ∈ clebschGroupCode G | ∀ k, c (v0 ⊕ step k) = x0 k}` has exact
cardinality `|G|^5`. -/
private lemma clebsch_group_fiber_card
    (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (v0 : Fin 16) (x0 : Fin 5 → G) :
    ((clebschGroupCode G).filter (fun c => ∀ k : Fin 5, c (xor16 v0 (clebschStep k)) = x0 k)).card =
      (Fintype.card G) ^ 5 := by
  let O := xor16 v0 (clebschStep 0)
  have hfree := clebschGroupCode_frame_bijective G O (Equiv.refl (Fin 5))
  let Fib := (clebschGroupCode G).filter (fun c => ∀ k : Fin 5, c (xor16 v0 (clebschStep k)) = x0 k)
  have hnbr_eq : ∀ u : Fin 16, ∀ k : Fin 5,
      clebschFrame10 (xor16 u (clebschStep 0)) (Equiv.refl (Fin 5)) (clebschNbrIdx k) =
        xor16 u (clebschStep k) := by decide
  let φ : {c // c ∈ Fib} → (Fin 5 → G) := fun c k =>
    c.1 (clebschFrame10 O (Equiv.refl (Fin 5)) (clebschFreeIdx k))
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro ⟨c1, hc1⟩ ⟨c2, hc2⟩ h
      have hc1G := (Finset.mem_filter.mp hc1).1
      have hc2G := (Finset.mem_filter.mp hc2).1
      have hn1 := (Finset.mem_filter.mp hc1).2
      have hn2 := (Finset.mem_filter.mp hc2).2
      have heq10 : (fun i : Fin 10 => c1 (clebschFrame10 O (Equiv.refl (Fin 5)) i)) =
          (fun i : Fin 10 => c2 (clebschFrame10 O (Equiv.refl (Fin 5)) i)) := by
        funext i
        fin_cases i
        · change c1 (clebschFrame10 O (Equiv.refl (Fin 5)) (clebschNbrIdx 0)) =
            c2 (clebschFrame10 O (Equiv.refl (Fin 5)) (clebschNbrIdx 0))
          rw [hnbr_eq v0 0, hn1 0, hn2 0]
        · exact congrFun h 0
        · change c1 (clebschFrame10 O (Equiv.refl (Fin 5)) (clebschNbrIdx 2)) =
            c2 (clebschFrame10 O (Equiv.refl (Fin 5)) (clebschNbrIdx 2))
          rw [hnbr_eq v0 2, hn1 2, hn2 2]
        · change c1 (clebschFrame10 O (Equiv.refl (Fin 5)) (clebschNbrIdx 1)) =
            c2 (clebschFrame10 O (Equiv.refl (Fin 5)) (clebschNbrIdx 1))
          rw [hnbr_eq v0 1, hn1 1, hn2 1]
        · change c1 (clebschFrame10 O (Equiv.refl (Fin 5)) (clebschNbrIdx 3)) =
            c2 (clebschFrame10 O (Equiv.refl (Fin 5)) (clebschNbrIdx 3))
          rw [hnbr_eq v0 3, hn1 3, hn2 3]
        · change c1 (clebschFrame10 O (Equiv.refl (Fin 5)) (clebschNbrIdx 4)) =
            c2 (clebschFrame10 O (Equiv.refl (Fin 5)) (clebschNbrIdx 4))
          rw [hnbr_eq v0 4, hn1 4, hn2 4]
        · exact congrFun h 1
        · exact congrFun h 2
        · exact congrFun h 3
        · exact congrFun h 4
      have hsub_eq : (⟨c1, hc1G⟩ : {c // c ∈ clebschGroupCode G}) = ⟨c2, hc2G⟩ := hfree.1 heq10
      exact Subtype.ext (Subtype.mk.inj hsub_eq)
    · intro u
      let t : Fin 10 → G := fun i => match i.val with
        | 0 => x0 0 | 1 => u 0 | 2 => x0 2 | 3 => x0 1 | 4 => x0 3 | 5 => x0 4
        | 6 => u 1 | 7 => u 2 | 8 => u 3 | _ => u 4
      obtain ⟨⟨c, hcG⟩, hc_eq⟩ := hfree.2 t
      have hspec : ∀ i : Fin 10, c (clebschFrame10 O (Equiv.refl (Fin 5)) i) = t i :=
        fun i => congrFun hc_eq i
      have hmem : c ∈ Fib := Finset.mem_filter.mpr ⟨hcG, fun k => by
        rw [← hnbr_eq v0 k, hspec (clebschNbrIdx k)]
        fin_cases k <;> rfl⟩
      refine ⟨⟨c, hmem⟩, ?_⟩
      funext k
      dsimp only [φ]
      rw [hspec (clebschFreeIdx k)]
      fin_cases k <;> rfl
  rw [← Fintype.card_coe, Fintype.card_of_bijective hφ_bij, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- For ANY finite abelian group `G` (`2 ≤ |G|`), two fibers at DISTINCT vertices `v0 ≠ v1` of
`clebschGroupCode G` can NEVER be equal! -/
private lemma clebsch_distinct_fibers_ne
    (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G)
    (v0 v1 : Fin 16) (hv01 : v0 ≠ v1) (x0 x1 : Fin 5 → G) :
    (clebschGroupCode G).filter (fun c => ∀ k : Fin 5, c (xor16 v0 (clebschStep k)) = x0 k) ≠
    (clebschGroupCode G).filter (fun c => ∀ k : Fin 5, c (xor16 v1 (clebschStep k)) = x1 k) := by
  have hex_free_adj : ∀ a b : Fin 16, a ≠ b → ∃ r : Fin 5, ∃ j : Fin 5,
      clebschAdj (clebschFrame10 (xor16 a (clebschStep r)) (swap0Perm r) (clebschFreeIdx j)) b := by
    decide
  have hnbr_swap : ∀ a : Fin 16, ∀ r k : Fin 5,
      clebschFrame10 (xor16 a (clebschStep r)) (swap0Perm r) (clebschNbrIdx k) =
        xor16 a (clebschStep (swap0Fin5 r k)) := by decide
  have hswap_invol : ∀ r k : Fin 5, swap0Fin5 r (swap0Fin5 r k) = k := by decide
  obtain ⟨r, j, hadj⟩ := hex_free_adj v0 v1 hv01
  let O := xor16 v0 (clebschStep r)
  let p := swap0Perm r
  let u := clebschFrame10 O p (clebschFreeIdx j)
  rcases (clebschAdj_iff_exists_step v1 u).mp hadj with ⟨k1, hu_eq⟩
  let e10 : {c // c ∈ clebschGroupCode G} ≃ (Fin 10 → G) :=
    Equiv.ofBijective _ (clebschGroupCode_frame_bijective G O p)
  have hex_ne : ∃ a b : G, a ≠ b := Fintype.one_lt_card_iff.mp (by omega)
  rcases hex_ne with ⟨a, b, hab⟩
  let mkT : G → (Fin 10 → G) := fun val i =>
    if i = clebschFreeIdx j then val
    else match i.val with
      | 0 => x0 (swap0Fin5 r 0) | 2 => x0 (swap0Fin5 r 2) | 3 => x0 (swap0Fin5 r 1)
      | 4 => x0 (swap0Fin5 r 3) | 5 => x0 (swap0Fin5 r 4) | _ => a
  have hfree_ne_nbr : ∀ j' k : Fin 5, clebschFreeIdx j' ≠ clebschNbrIdx k := by decide
  have hmem_fib0 : ∀ val : G,
      (e10.symm (mkT val)).1 ∈
        (clebschGroupCode G).filter (fun c => ∀ k : Fin 5, c (xor16 v0 (clebschStep k)) = x0 k) := by
    intro val
    refine Finset.mem_filter.mpr ⟨(e10.symm (mkT val)).2, fun k => ?_⟩
    have hk_eq : xor16 v0 (clebschStep k) =
        clebschFrame10 O p (clebschNbrIdx (swap0Fin5 r k)) := by
      rw [hnbr_swap v0 r (swap0Fin5 r k), hswap_invol r k]
    rw [hk_eq]
    have hsp := congrFun (e10.apply_symm_apply (mkT val)) (clebschNbrIdx (swap0Fin5 r k))
    change (e10.symm (mkT val)).1 (clebschFrame10 O p (clebschNbrIdx (swap0Fin5 r k))) =
      mkT val (clebschNbrIdx (swap0Fin5 r k)) at hsp
    rw [hsp]
    dsimp only [mkT]
    simp only [(hfree_ne_nbr j (swap0Fin5 r k)).symm, ↓reduceIte]
    conv_rhs => rw [← hswap_invol r k]
    generalize swap0Fin5 r k = m
    fin_cases m <;> rfl
  intro hfib_eq
  have h1 : (e10.symm (mkT a)).1 ∈
      (clebschGroupCode G).filter (fun c => ∀ k : Fin 5, c (xor16 v1 (clebschStep k)) = x1 k) := by
    rw [← hfib_eq]; exact hmem_fib0 a
  have h2 : (e10.symm (mkT b)).1 ∈
      (clebschGroupCode G).filter (fun c => ∀ k : Fin 5, c (xor16 v1 (clebschStep k)) = x1 k) := by
    rw [← hfib_eq]; exact hmem_fib0 b
  have hu1 : (e10.symm (mkT a)).1 u = x1 k1 := by rw [← hu_eq]; exact (Finset.mem_filter.mp h1).2 k1
  have hu2 : (e10.symm (mkT b)).1 u = x1 k1 := by rw [← hu_eq]; exact (Finset.mem_filter.mp h2).2 k1
  have hsp1 : (e10.symm (mkT a)).1 u = a := by
    have h := congrFun (e10.apply_symm_apply (mkT a)) (clebschFreeIdx j)
    change (e10.symm (mkT a)).1 u = mkT a (clebschFreeIdx j) at h
    rw [h]; simp [mkT]
  have hsp2 : (e10.symm (mkT b)).1 u = b := by
    have h := congrFun (e10.apply_symm_apply (mkT b)) (clebschFreeIdx j)
    change (e10.symm (mkT b)).1 u = mkT b (clebschFreeIdx j) at h
    rw [h]; simp [mkT]
  exact hab (hsp1.symm.trans (hu1.trans (hu2.symm.trans hsp2)))

/-- Helper: winning set of ANY strategy on Clebsch is a recoverable storage code. -/
private lemma clebschWinSet_recoverable
    {S : Type*} [Fintype S] [DecidableEq S]
    (h : Fin 16 → (Fin 5 → S) → S) (x : Fin 16) :
    ∀ c₁ ∈ clebschWinSet h, ∀ c₂ ∈ clebschWinSet h,
      (∀ y : Fin 16, clebschAdj y x → c₁ y = c₂ y) → c₁ x = c₂ x := by
  intro c₁ hc₁ c₂ hc₂ hnbr
  have h1 := (Finset.mem_filter.mp hc₁).2 x
  have h2 := (Finset.mem_filter.mp hc₂).2 x
  have harg : (fun k : Fin 5 => c₁ (xor16 x (clebschStep k))) =
      (fun k : Fin 5 => c₂ (xor16 x (clebschStep k))) :=
    funext (fun k => hnbr (xor16 x (clebschStep k)) ((clebschAdj_iff_exists_step x _).mpr ⟨k, rfl⟩))
  rw [← h1, ← h2, harg]

/-- Helper: every neighborhood fiber of a coordinate-relabeled abelian Clebsch group code has size `|S|^5`. -/
private lemma clebsch_relab_fib_card
    {S : Type*} [Fintype S] [DecidableEq S]
    (inst : AddCommGroup S) (π : Fin 16 → (S ≃ S)) (v : Fin 16) (x : Fin 5 → S) :
    ((Finset.univ.filter (fun c : Fin 16 → S => (fun u => π u (c u)) ∈ @clebschGroupCode S inst _ _)).filter
      (fun c => ∀ k : Fin 5, c (xor16 v (clebschStep k)) = x k)).card = (Fintype.card S) ^ 5 := by
  let relab : (Fin 16 → S) ≃ (Fin 16 → S) :=
    { toFun := fun c u => π u (c u)
      invFun := fun d u => (π u).symm (d u)
      left_inv := fun c => by funext u; simp
      right_inv := fun d => by funext u; simp }
  let x' : Fin 5 → S := fun k => π (xor16 v (clebschStep k)) (x k)
  have hbij : ((Finset.univ.filter (fun c : Fin 16 → S => (fun u => π u (c u)) ∈ @clebschGroupCode S inst _ _)).filter
        (fun c => ∀ k : Fin 5, c (xor16 v (clebschStep k)) = x k)).card =
      ((@clebschGroupCode S inst _ _).filter (fun d => ∀ k : Fin 5, d (xor16 v (clebschStep k)) = x' k)).card := by
    refine Finset.card_bij (fun c _ => relab c) ?_ (fun _ _ _ _ h => relab.injective h) ?_
    · intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hcopt, hcn⟩
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hcopt).2, fun k => ?_⟩
      change π (xor16 v (clebschStep k)) (c (xor16 v (clebschStep k))) =
        π (xor16 v (clebschStep k)) (x k)
      rw [hcn k]
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdG, hdn⟩
      refine ⟨relab.symm d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fun k => ?_⟩,
        relab.apply_symm_apply d⟩
      · simpa [relab] using hdG
      · change (π (xor16 v (clebschStep k))).symm (d (xor16 v (clebschStep k))) = x k
        rw [hdn k]; exact (π _).symm_apply_apply _
  rw [hbij]
  exact @clebsch_group_fiber_card S inst _ _ v x'

/-- Helper: canonical neighbor-sum strategy for `(inst, π)` has winning set equal to the relabeled
Clebsch abelian group code. -/
private lemma clebsch_canon_win_eq
    {S : Type*} [Fintype S] [DecidableEq S]
    (inst : AddCommGroup S) (π : Fin 16 → (S ≃ S)) :
    clebschWinSet (fun v x =>
        (π v).symm (@Finset.sum (Fin 5) S inst.toAddCommMonoid Finset.univ
          (fun k => π (xor16 v (clebschStep k)) (x k)))) =
      Finset.univ.filter (fun c => (fun u => π u (c u)) ∈ @clebschGroupCode S inst _ _) := by
  let _ : AddCommGroup S := inst
  ext c
  simp only [clebschWinSet, clebschGroupCode, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h v
    have hv := h v
    rw [Equiv.symm_apply_eq] at hv
    rw [← hv, sum_clebsch_nbrs, Fin.sum_univ_five, ← clebschStep_xor_val0 v, ← clebschStep_xor_val1 v,
      ← clebschStep_xor_val2 v, ← clebschStep_xor_val3 v, ← clebschStep_xor_val4 v]
  · intro h v
    rw [Equiv.symm_apply_eq, h v, sum_clebsch_nbrs, Fin.sum_univ_five, ← clebschStep_xor_val0 v,
      ← clebschStep_xor_val1 v, ← clebschStep_xor_val2 v, ← clebschStep_xor_val3 v,
      ← clebschStep_xor_val4 v]

/-- Helper: every optimal strategy `h` (`(clebschWinSet h).card = |S|^10`) equals the neighbor-sum
decoder of an abelian group structure `(inst, π)` on `S`. -/
private lemma clebsch_opt_strategy_group
    {S : Type*} [Fintype S] [DecidableEq S]
    (hS : 2 ≤ Fintype.card S)
    (h : Fin 16 → (Fin 5 → S) → S)
    (hcard : (clebschWinSet h).card = (Fintype.card S) ^ 10) :
    ∃ (inst : AddCommGroup S) (π : Fin 16 → (S ≃ S)),
      clebschWinSet h = Finset.univ.filter (fun c => (fun u => π u (c u)) ∈ @clebschGroupCode S inst _ _) ∧
      ∀ (v : Fin 16) (x : Fin 5 → S),
        h v x = (π v).symm (@Finset.sum (Fin 5) S inst.toAddCommMonoid Finset.univ
          (fun k => π (xor16 v (clebschStep k)) (x k))) := by
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨inst, π, hC_eq⟩ :=
    clebsch_optimal_code_abelian_rigidity (clebschWinSet h) (clebschWinSet_recoverable h) hcard
  have hC_fin : clebschWinSet h =
      Finset.univ.filter (fun c => (fun u => π u (c u)) ∈ @clebschGroupCode S inst _ _) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hC_eq c
  have hq5_pos : 1 ≤ (Fintype.card S) ^ 5 := Nat.one_le_pow 5 _ (by omega)
  refine ⟨inst, π, hC_fin, fun v x => ?_⟩
  have hfib_pos : 0 < ((Finset.univ.filter (fun c : Fin 16 → S =>
      (fun u => π u (c u)) ∈ @clebschGroupCode S inst _ _)).filter
      (fun c => ∀ k : Fin 5, c (xor16 v (clebschStep k)) = x k)).card := by
    rw [clebsch_relab_fib_card inst π v x]; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hfib_pos
  rcases Finset.mem_filter.mp hc with ⟨hc_opt, hcn⟩
  have hc_win : c ∈ clebschWinSet h := by rwa [hC_fin]
  have hhv : h v x = c v := by
    have h1 := (Finset.mem_filter.mp hc_win).2 v
    rw [show (fun k => c (xor16 v (clebschStep k))) = x from funext hcn] at h1
    exact h1
  have hcG := (Finset.mem_filter.mp (Finset.mem_filter.mp hc_opt).2).2 v
  let _ : AddCommGroup S := inst
  have hsum : π v (c v) = ∑ k : Fin 5, π (xor16 v (clebschStep k)) (x k) := by
    dsimp only at hcG
    rw [hcG, sum_clebsch_nbrs, Fin.sum_univ_five, ← clebschStep_xor_val0 v, ← clebschStep_xor_val1 v,
      ← clebschStep_xor_val2 v, ← clebschStep_xor_val3 v, ← clebschStep_xor_val4 v]
    simp_rw [hcn]
  rw [hhv, ← hsum, Equiv.symm_apply_apply]

/-- **Paper Corollary 4.4 (`cor:clebsch-gap`) — Complete Runner-Up Classification for Clebsch
Hat-Guessing Strategies:**
For ANY finite alphabet `S` (`2 ≤ |S|`) and ANY local deterministic strategy
`g : Fin 16 → (Fin 5 → S) → S` on the Clebsch graph whose winning set has size `< |S|^10`:
1. **Sharp second-best upper bound:** `(clebschWinSet g).card ≤ |S|^10 - |S|^5`;
2. **Exact runner-up classification:** `(clebschWinSet g).card = |S|^10 - |S|^5` **if and only if**
   there exists a **unique** optimal strategy `g_opt` (`(clebschWinSet g_opt).card = |S|^10`)
   from which `g` is obtained by modifying the output at **exactly one** input tuple `x0 : Fin 5 → S`
   of **exactly one** vertex `v0 : Fin 16`. -/
theorem clebsch_runner_up_classification
    {S : Type*} [Fintype S] [DecidableEq S]
    (hS : 2 ≤ Fintype.card S)
    (g : Fin 16 → (Fin 5 → S) → S)
    (hsubopt : (clebschWinSet g).card < (Fintype.card S) ^ 10) :
    (clebschWinSet g).card ≤ (Fintype.card S) ^ 10 - (Fintype.card S) ^ 5 ∧
    ((clebschWinSet g).card = (Fintype.card S) ^ 10 - (Fintype.card S) ^ 5 ↔
      ∃! g_opt : Fin 16 → (Fin 5 → S) → S,
        (clebschWinSet g_opt).card = (Fintype.card S) ^ 10 ∧
        ∃ v0 : Fin 16, ∃ x0 : Fin 5 → S,
          g v0 x0 ≠ g_opt v0 x0 ∧
          ∀ (v : Fin 16) (x : Fin 5 → S), (v ≠ v0 ∨ x ≠ x0) → g v x = g_opt v x) := by
  classical
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  have hq5_pos : 1 ≤ (Fintype.card S) ^ 5 := Nat.one_le_pow 5 _ (by omega)
  have hq5_le_q10 : (Fintype.card S) ^ 5 ≤ (Fintype.card S) ^ 10 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  -- Part 1: `(clebschWinSet g).card ≤ q^10 - q^5`!
  have hpart1 : (clebschWinSet g).card ≤ (Fintype.card S) ^ 10 - (Fintype.card S) ^ 5 := by
    by_contra hgt; push Not at hgt
    obtain ⟨inst, π, hsub, hcard_opt, _, _⟩ :=
      clebsch_sharp_gap_unique_completion (clebschWinSet g) (clebschWinSet_recoverable g) hgt
    let C_opt := Finset.univ.filter (fun c : Fin 16 → S => (fun u => π u (c u)) ∈ @clebschGroupCode S inst _ _)
    let g_opt : Fin 16 → (Fin 5 → S) → S := fun v x =>
      (π v).symm (@Finset.sum (Fin 5) S inst.toAddCommMonoid Finset.univ
        (fun k => π (xor16 v (clebschStep k)) (x k)))
    have hwin_opt : clebschWinSet g_opt = C_opt := clebsch_canon_win_eq inst π
    have hg_eq : g = g_opt := by
      funext v x
      let F := C_opt.filter (fun c => ∀ k : Fin 5, c (xor16 v (clebschStep k)) = x k)
      have hF_card : F.card = (Fintype.card S) ^ 5 := clebsch_relab_fib_card inst π v x
      have hmiss_lt : (C_opt \ clebschWinSet g).card < F.card := by
        rw [Finset.card_sdiff_of_subset hsub, hcard_opt, hF_card]; omega
      have hex_hit : ∃ c ∈ F, c ∈ clebschWinSet g := by
        by_contra hnone; push Not at hnone
        have hF_sub : F ⊆ C_opt \ clebschWinSet g := fun c hc =>
          Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hc).1, hnone c hc⟩
        have := Finset.card_le_card hF_sub; omega
      rcases hex_hit with ⟨c, hcF, hcW⟩
      have hcOpt : c ∈ C_opt := (Finset.mem_filter.mp hcF).1
      have hcn : (fun k => c (xor16 v (clebschStep k))) = x := funext (Finset.mem_filter.mp hcF).2
      have h1 := (Finset.mem_filter.mp hcW).2 v
      have hcOptW : c ∈ clebschWinSet g_opt := by rw [hwin_opt]; exact hcOpt
      have h2 := (Finset.mem_filter.mp hcOptW).2 v
      rw [hcn] at h1 h2
      exact h1.trans h2.symm
    rw [hg_eq, hwin_opt, hcard_opt] at hsubopt
    exact lt_irrefl _ hsubopt
  refine ⟨hpart1, ⟨?_, ?_⟩⟩
  · -- Part 2 (⇒): `|clebschWinSet g| = q^10 - q^5` ⇒ unique `g_opt` differing at a single `(v0, x0)`!
    intro hcard_eq
    obtain ⟨inst, π, hsub, hcard_opt, huniq_opt⟩ :=
      clebsch_completion_at_equality (clebschWinSet g) (clebschWinSet_recoverable g) (le_of_eq hcard_eq.symm)
    let C_opt := Finset.univ.filter (fun c : Fin 16 → S => (fun u => π u (c u)) ∈ @clebschGroupCode S inst _ _)
    let g_opt : Fin 16 → (Fin 5 → S) → S := fun v x =>
      (π v).symm (@Finset.sum (Fin 5) S inst.toAddCommMonoid Finset.univ
        (fun k => π (xor16 v (clebschStep k)) (x k)))
    have hwin_opt : clebschWinSet g_opt = C_opt := clebsch_canon_win_eq inst π
    have hdiff_card : (C_opt \ clebschWinSet g).card = (Fintype.card S) ^ 5 := by
      rw [Finset.card_sdiff_of_subset hsub, hcard_opt, hcard_eq]; omega
    obtain ⟨c_bad, hc_bad⟩ := Finset.card_pos.mp (by rw [hdiff_card]; omega)
    rcases Finset.mem_sdiff.mp hc_bad with ⟨hc_bad_opt, hc_bad_notW⟩
    have hex_v0 : ∃ v0 : Fin 16, g v0 (fun k => c_bad (xor16 v0 (clebschStep k))) ≠ c_bad v0 := by
      by_contra hall; push Not at hall
      exact hc_bad_notW (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
    rcases hex_v0 with ⟨v0, hv0_ne⟩
    let x0 : Fin 5 → S := fun k => c_bad (xor16 v0 (clebschStep k))
    have hv0_diff : g v0 x0 ≠ g_opt v0 x0 := by
      have hc_bad_w : c_bad ∈ clebschWinSet g_opt := by rw [hwin_opt]; exact hc_bad_opt
      have hopt_val := (Finset.mem_filter.mp hc_bad_w).2 v0
      rwa [hopt_val]
    have hfib_eq_diff : ∀ (v : Fin 16) (x : Fin 5 → S), g v x ≠ g_opt v x →
        C_opt.filter (fun c => ∀ k : Fin 5, c (xor16 v (clebschStep k)) = x k) = C_opt \ clebschWinSet g := by
      intro v x hne
      have hsub_d : C_opt.filter (fun c => ∀ k : Fin 5, c (xor16 v (clebschStep k)) = x k) ⊆
          C_opt \ clebschWinSet g := by
        intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hcO, hcn⟩
        refine Finset.mem_sdiff.mpr ⟨hcO, fun hcW => ?_⟩
        have h1 := (Finset.mem_filter.mp hcW).2 v
        have hcOw : c ∈ clebschWinSet g_opt := by rw [hwin_opt]; exact hcO
        have h2 := (Finset.mem_filter.mp hcOw).2 v
        rw [show (fun k => c (xor16 v (clebschStep k))) = x from funext hcn] at h1 h2
        exact hne (h1.trans h2.symm)
      exact Finset.eq_of_subset_of_card_le hsub_d (by rw [hdiff_card, clebsch_relab_fib_card inst π v x])
    have hagree_else : ∀ (v : Fin 16) (x : Fin 5 → S), (v ≠ v0 ∨ x ≠ x0) → g v x = g_opt v x := by
      intro v x hne_pair
      by_contra hdiff_vx
      have heq_fibs : C_opt.filter (fun c => ∀ k : Fin 5, c (xor16 v (clebschStep k)) = x k) =
          C_opt.filter (fun c => ∀ k : Fin 5, c (xor16 v0 (clebschStep k)) = x0 k) :=
        (hfib_eq_diff v x hdiff_vx).trans (hfib_eq_diff v0 x0 hv0_diff).symm
      by_cases hvv0 : v = v0
      · subst hvv0
        have hxx0 : x ≠ x0 := hne_pair.resolve_left (not_not.mpr rfl)
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [clebsch_relab_fib_card inst π v x]; omega)
        have hc0 : c ∈ C_opt.filter (fun c => ∀ k : Fin 5, c (xor16 v (clebschStep k)) = x0 k) :=
          heq_fibs ▸ hc
        exact hxx0 (funext (fun k => ((Finset.mem_filter.mp hc).2 k).symm.trans ((Finset.mem_filter.mp hc0).2 k)))
      · let x' : Fin 5 → S := fun k => π (xor16 v (clebschStep k)) (x k)
        let x0' : Fin 5 → S := fun k => π (xor16 v0 (clebschStep k)) (x0 k)
        have hG_eq : (@clebschGroupCode S inst _ _).filter (fun d => ∀ k : Fin 5, d (xor16 v (clebschStep k)) = x' k) =
            (@clebschGroupCode S inst _ _).filter (fun d => ∀ k : Fin 5, d (xor16 v0 (clebschStep k)) = x0' k) := by
          ext d
          let c : Fin 16 → S := fun u => (π u).symm (d u)
          have hc_rel : (fun u => π u (c u)) = d := funext (fun u => (π u).apply_symm_apply (d u))
          have hmem_iff : c ∈ C_opt.filter (fun c => ∀ k : Fin 5, c (xor16 v (clebschStep k)) = x k) ↔
              c ∈ C_opt.filter (fun c => ∀ k : Fin 5, c (xor16 v0 (clebschStep k)) = x0 k) := by
            rw [heq_fibs]
          simp only [Finset.mem_filter, C_opt, Finset.mem_univ, true_and, hc_rel] at hmem_iff ⊢
          constructor
          · rintro ⟨hdG, hdn⟩
            have hc_n : ∀ k : Fin 5, c (xor16 v (clebschStep k)) = x k := fun k => by
              dsimp only [c]; rw [hdn k]; simp [x']
            have h2 := (hmem_iff.mp ⟨hdG, hc_n⟩).2
            exact ⟨hdG, fun k => by dsimp only [x0']; rw [← h2 k]; simp [c]⟩
          · rintro ⟨hdG, hdn⟩
            have hc_n : ∀ k : Fin 5, c (xor16 v0 (clebschStep k)) = x0 k := fun k => by
              dsimp only [c]; rw [hdn k]; simp [x0']
            have h2 := (hmem_iff.mpr ⟨hdG, hc_n⟩).2
            exact ⟨hdG, fun k => by dsimp only [x']; rw [← h2 k]; simp [c]⟩
        exact @clebsch_distinct_fibers_ne S inst _ _ hS v v0 hvv0 x' x0' hG_eq
    refine ⟨g_opt, ⟨by rw [hwin_opt, hcard_opt], v0, x0, hv0_diff, hagree_else⟩, ?_⟩
    rintro g' ⟨hcard_g', v1, x1, _, hagree_g'⟩
    obtain ⟨inst', π', hwin_g', hg'_formula⟩ := clebsch_opt_strategy_group hS g' hcard_g'
    have hW_sub' : clebschWinSet g ⊆ clebschWinSet g' := by
      intro c hcW
      rw [hwin_g', Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rw [clebschGroupCode, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      let _ : AddCommGroup S := inst'
      have h15 : ∀ u : Fin 16, u ≠ v1 →
          π' u (c u) = ∑ k : Fin 5, π' (xor16 u (clebschStep k)) (c (xor16 u (clebschStep k))) := by
        intro u hu
        have hgu := (Finset.mem_filter.mp hcW).2 u
        rw [hagree_g' u _ (Or.inl hu), hg'_formula u] at hgu
        exact ((Equiv.symm_apply_eq (π' u)).mp hgu).symm
      have hv1 := clebsch_fifteen_forces_v0 v1 (fun u => π' u (c u)) h15
      intro u
      have hu_eq : π' u (c u) = ∑ k : Fin 5, π' (xor16 u (clebschStep k)) (c (xor16 u (clebschStep k))) :=
        if hu : u = v1 then hu ▸ hv1 else h15 u hu
      dsimp only
      rw [hu_eq, sum_clebsch_nbrs, Fin.sum_univ_five, ← clebschStep_xor_val0 u, ← clebschStep_xor_val1 u,
        ← clebschStep_xor_val2 u, ← clebschStep_xor_val3 u, ← clebschStep_xor_val4 u]
    have hwin_eq' : clebschWinSet g' = C_opt :=
      huniq_opt (clebschWinSet g') hW_sub' (clebschWinSet_recoverable g') hcard_g'
    funext v x
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [clebsch_relab_fib_card inst π v x]; omega)
    rcases Finset.mem_filter.mp hc with ⟨hcO, hcn⟩
    have hc1 : c ∈ clebschWinSet g' := hwin_eq'.symm ▸ hcO
    have hc2 : c ∈ clebschWinSet g_opt := hwin_opt.symm ▸ hcO
    have h1 := (Finset.mem_filter.mp hc1).2 v
    have h2 := (Finset.mem_filter.mp hc2).2 v
    rw [show (fun k => c (xor16 v (clebschStep k))) = x from funext hcn] at h1 h2
    exact h1.trans h2.symm
  · -- Part 2 (⇐): single-entry perturbation of an optimal strategy has win count `q^10 - q^5`!
    rintro ⟨g_opt, ⟨hcard_opt, v0, x0, hdiff, hagree⟩, _⟩
    obtain ⟨inst, π, hwin_opt, hg_formula⟩ := clebsch_opt_strategy_group hS g_opt hcard_opt
    let C_opt := Finset.univ.filter (fun c : Fin 16 → S => (fun u => π u (c u)) ∈ @clebschGroupCode S inst _ _)
    let Fib0 := C_opt.filter (fun c => ∀ k : Fin 5, c (xor16 v0 (clebschStep k)) = x0 k)
    have hW_eq : clebschWinSet g = C_opt \ Fib0 := by
      ext c
      constructor
      · intro hcW
        have hcO : c ∈ C_opt := by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rw [clebschGroupCode, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          let _ : AddCommGroup S := inst
          have h15 : ∀ u : Fin 16, u ≠ v0 →
              π u (c u) = ∑ k : Fin 5, π (xor16 u (clebschStep k)) (c (xor16 u (clebschStep k))) := by
            intro u hu
            have hgu := (Finset.mem_filter.mp hcW).2 u
            rw [hagree u _ (Or.inl hu), hg_formula u] at hgu
            exact ((Equiv.symm_apply_eq (π u)).mp hgu).symm
          have hv0 := clebsch_fifteen_forces_v0 v0 (fun u => π u (c u)) h15
          intro u
          have hu_eq : π u (c u) = ∑ k : Fin 5, π (xor16 u (clebschStep k)) (c (xor16 u (clebschStep k))) :=
            if hu : u = v0 then hu ▸ hv0 else h15 u hu
          dsimp only
          rw [hu_eq, sum_clebsch_nbrs, Fin.sum_univ_five, ← clebschStep_xor_val0 u, ← clebschStep_xor_val1 u,
            ← clebschStep_xor_val2 u, ← clebschStep_xor_val3 u, ← clebschStep_xor_val4 u]
        refine Finset.mem_sdiff.mpr ⟨hcO, fun hcF => ?_⟩
        have h1 := (Finset.mem_filter.mp hcW).2 v0
        have hcOw : c ∈ clebschWinSet g_opt := by rw [hwin_opt]; exact hcO
        have h2 := (Finset.mem_filter.mp hcOw).2 v0
        rw [show (fun k => c (xor16 v0 (clebschStep k))) = x0 from funext (Finset.mem_filter.mp hcF).2] at h1 h2
        exact hdiff (h1.trans h2.symm)
      · intro hc
        rcases Finset.mem_sdiff.mp hc with ⟨hcO, hcnotF⟩
        have hcOpt : c ∈ clebschWinSet g_opt := by rw [hwin_opt]; exact hcO
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => ?_⟩
        by_cases hv : v = v0
        · subst hv
          have hne_x : (fun k => c (xor16 v (clebschStep k))) ≠ x0 := fun heq =>
            hcnotF (Finset.mem_filter.mpr ⟨hcO, fun k => congrFun heq k⟩)
          rw [hagree v _ (Or.inr hne_x)]
          exact (Finset.mem_filter.mp hcOpt).2 v
        · rw [hagree v _ (Or.inl hv)]
          exact (Finset.mem_filter.mp hcOpt).2 v
    rw [hW_eq, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    dsimp only [Fib0, C_opt]
    rw [clebsch_relab_fib_card inst π v0 x0, ← hwin_opt, hcard_opt]

end ClebschEqualityAndRunnerUp

end MathDiscovery.MinimizingPairAndGammaFamily
