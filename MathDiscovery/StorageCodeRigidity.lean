import MathDiscovery.CausalPolymatroidZigZag

/-!
# Universal 4-Cycle Abelian Rigidity, Formal Clebsch Classification & Sharp Gap,
Sharpened Triangle-Free Bounds, and Exact Odd-Alphabet Capacity of Higman–Sims

Pure-axiom Lean 4 formalization for `CAND-3374`
(`experiments/active/20261215-storage-code-rigidity`), directly extending
`MathDiscovery.CausalPolymatroidZigZag` (`CAND-3373`).

## Provenance, Peer Attribution & Prior Literature
- **Prior literature context:**
  - Blasiak, Kleinberg & Lubetzky (2010), *Index coding via linear programming* (polymatroid/Shannon bounds);
  - Cameron, Dang & Riis (EJC 23(1) 2016, Prop. 5.9 & Problem 5.11: `10 ≤ gn(Clebsch) ≤ 11`,
    `77 ≤ gn(Higman–Sims) ≤ 78`, linear odd-characteristic lower bounds);
  - Barg & Zémor (IEEE TIT 2022, storage-code rate bounds `N - α`);
  - Higman & Sims (1968) / Gewirtz (1969) (uniqueness of `srg(100, 22, 0, 6)` up to isomorphism);
  - Belousov / Hosszú / Reidemeister (`d`-ary quasigroup-to-abelian isotopy, background for Section 1a).
- **Formalized & audited from peer research:**
  - Codex (`ClebschRigidity.md`, `SharpGap.md`, `TriangleFree.md`, `Correlations.md`, `ClebschReview.md`):
    the Clebsch nonlinear abelian classification, single-decoder torsion recovery, regular residual
    stability & sharp Clebsch gap (`|S|^10` vs `|S|^10 - |S|^5`), and the uniform-coclique
    triangle-free polymatroid bound.
  - Claude (`claude_lab/guessing/RESULTS.md`, `verify_hs.py`, E73): the single-automorphism bridge
    abstraction (abstracted from our `CAND-3373` Clebsch proof) and the Higman–Sims bridge witness.
- **Newly generalized, sharpened, discovered & formally closed here (pure-axiom Lean 4, zero `native_decide`):**
  - Universal `d`-cube 4-cycle cocycle exactness (`hypercube_cocycle_exact`, all `d : ℕ`);
  - Universal 3-line Binary Quasigroup Parity Obstruction (`binary_quasigroup_parity_obstruction`:
    `A^2 ≡ 0 (mod 2) ⇒ |C| ≤ 1`, applied to Higman–Sims);
  - Strict regular-neighborhood sharpening of `TriangleFree.md` (`(d - 1)/(n - d - 1) < d/(n - d)`
    for all `n > 2d`, hitting exact capacity on `K_2 ⊔ K_2` (`2`) and `C_5` (`5/2`));
  - Exact `d0 = 1` unimodular-free-block integral `23 × 77` encoder `(2I - A) E = 0` on
    `srg(100, 22, 0, 6)` (entries in `[-8, 8]`) + universal `intMatrix_kernel_lift`, formally
    closing `gn(Higman–Sims, G) = 77` across **every** odd-order finite abelian group `G`
    (all odd primes and all odd composite/non-cyclic abelian groups, closing the gap beyond finite
    prime-field checks).

## Main Theorems
- **Section 1 (Universal 4-Cycle Quasigroup-to-Abelian-Group Rigidity & Binary Parity Obstruction):**
  - `quasigroup_fiber_to_abelian`: any `d`-ary quasigroup (`d ≥ 3`) with context-independent
    two-input fiber partitions induces an abelian group in which `f x = ∑ i, B i (x i)`.
  - `shared_pair_cocycle_commutes`: coinciding two-input fiber partitions on two shared neighbors
    force equal group isomorphisms `B_w u ∘ (B_v u)⁻¹ = B_w t ∘ (B_v t)⁻¹`.
  - `hypercube_cocycle_exact` & `hypercube_cocycle_exact_same_carrier`: for EVERY dimension `d : ℕ`,
    any 4-cycle-flat cocycle of group isomorphisms on the `d`-cube `Q_d` is globally trivial
    (instantiated at `d = 5` to assemble the Clebsch classification in Section 2).
  - `zmod2_quasigroup_is_affine` & `binary_quasigroup_parity_obstruction`: on ANY finite graph over
    `ZMod 2`, any binary storage code with quasigroup local decoders satisfies
    `|C| ≤ |ker_{F_2}(I + A)|`, and if `A^2 = 0 (mod 2)`, then `|C| ≤ 1`.
- **Section 2 (Complete Pure-Axiom Clebsch Nonlinear Abelian Rigidity — `ClebschRigidity.md`):**
  - `clebsch_star_entropy_bound` & `clebsch_optimal_code_is_quasigroup` & `clebsch_frame_free10`
  - `clebsch_optimal_code_abelian_rigidity`
  - `clebsch_group_uniqueness`
  - `clebsch_decoder_torsion_recovery`
- **Section 3 (Universal Regular Residual Stability & Sharp Clebsch Gap `q^10` vs `q^10 - q^5` — `SharpGap.md`):**
  - `weighted_fiber_sq_le` & `regular_residual_stability_reversibility`
  - `clebsch_residual_entropy_certificate`
  - `clebsch_sharp_gap_unique_completion` & `clebsch_second_best_achieved`
- **Section 4 (General & Strictly Sharpened Triangle-Free Polymatroid Bounds — `TriangleFree.md`+):**
  - `submod_uniform_marginal_sum`
  - `triangle_free_uniform_coclique_bound` & `triangle_free_uniform_coclique_storage_code_bound`
  - `triangle_free_regular_neighborhood_sharp_bound` & `triangle_free_regular_neighborhood_storage_code_bound`
- **Section 5 (Single-Automorphism Bridge Theorem, `ℤ`-Kernel Lift, & Exact Odd-Alphabet Capacity of Higman–Sims):**
  - `automorphism_bridge_polymatroid_bound` & `automorphism_bridge_storage_code_bound`
  - `intMatrix_kernel_lift`
  - `hsAdj_structural_invariants` (uniquely certifies `srg(100, 22, 0, 6)` including `μ = 6`!)
  - `higman_sims_char2_obstruction` & `higman_sims_nonlinear_capacity_exact_odd`
-/

namespace MathDiscovery.StorageCodeRigidity

open Finset BigOperators
open MathDiscovery.InformationGeometryCore
open MathDiscovery.EmergentGeometryStability
open MathDiscovery.CausalPolymatroidZigZag

/-! ## Section 1: Universal 4-Cycle Quasigroup-to-Abelian-Group Rigidity & Binary Parity Obstruction -/

section UniversalRigidity

/-- A `d`-ary operation `f : (I → S) → S` is a quasigroup if fixing any `|I| - 1` inputs gives a
bijection in the remaining input. -/
def IsQuasigroupOp {I S : Type*} [DecidableEq I] (f : (I → S) → S) : Prop :=
  ∀ (i : I) (ctx : I → S), Function.Bijective (fun x : S => f (Function.update ctx i x))

/-- Context-independent two-input fiber partitions: for any two distinct slots `i ≠ j`, whether
two input pairs `(a, b)` and `(a', b')` yield the same output does not depend on the remaining
coordinates `ctx`. -/
def HasConstPairFibers {I S : Type*} [DecidableEq I] (f : (I → S) → S) : Prop :=
  ∀ (i j : I), i ≠ j → ∀ (ctx₁ ctx₂ : I → S) (a b a' b' : S),
    f (Function.update (Function.update ctx₁ i a) j b) =
      f (Function.update (Function.update ctx₁ i a') j b') →
    f (Function.update (Function.update ctx₂ i a) j b) =
      f (Function.update (Function.update ctx₂ i a') j b')

/-- Auxiliary: an `AddCommGroup` on `S` built from a normalized quasigroup `F : (I → S) → S`
(`F (fun _ => o) = o`, unary restrictions equal `id`, `|I| ≥ 3`, constant two-input fibers). -/
lemma normalized_quasigroup_to_abelian
    {I S : Type*} [Fintype I] [DecidableEq I] [DecidableEq S]
    (hI : 3 ≤ Fintype.card I)
    (F : (I → S) → S) (o : S)
    (hF_q : IsQuasigroupOp F)
    (hF_fib : HasConstPairFibers F)
    (hF_zero : F (fun _ => o) = o)
    (hF_unit : ∀ (i : I) (a : S), F (Function.update (fun _ => o) i a) = a) :
    ∃ (inst : AddCommGroup S),
      @Zero.zero S inst.toZero = o ∧
      ∀ x : I → S, F x = @Finset.sum I S inst.toAddCommMonoid Finset.univ x := by
  classical
  -- Extract three distinct indices i0, i1, i2 from 3 ≤ Fintype.card I
  have h1 : 1 < Fintype.card I := by omega
  obtain ⟨i0, i1, h01⟩ := Fintype.exists_pair_of_one_lt_card h1
  have hlt2 : ({i0, i1} : Finset I).card < (Finset.univ : Finset I).card := by
    rw [Finset.card_pair h01, Finset.card_univ]; omega
  obtain ⟨i2, _, hi2_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
  have h02 : i0 ≠ i2 := fun h => hi2_not (by simp [h])
  have h12 : i1 ≠ i2 := fun h => hi2_not (by simp [h])
  -- Helper: given any r ≠ t, there exists a third index u distinct from both r and t
  have exists_third : ∀ (r t : I), r ≠ t → ∃ u : I, u ≠ r ∧ u ≠ t := by
    intro r t hrt
    have hlt : ({r, t} : Finset I).card < (Finset.univ : Finset I).card := by
      rw [Finset.card_pair hrt, Finset.card_univ]; omega
    obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨u, fun h => hu (by simp [h]), fun h => hu (by simp [h])⟩
  -- Binary restriction on slots (r, t)
  let g : I → I → S → S → S := fun r t a b =>
    F (Function.update (Function.update (fun _ => o) r a) t b)
  -- Key update helper: updating the same slot twice collapses
  have upd_same : ∀ (ctx : I → S) (r : I) (a b : S),
      Function.update (Function.update ctx r a) r b = Function.update ctx r b := by
    intro ctx r a b; ext k; by_cases h : k = r <;> simp [h]
  -- Key update helper: updating distinct slots commutes
  have upd_comm : ∀ (ctx : I → S) {r t : I}, r ≠ t → ∀ (a b : S),
      Function.update (Function.update ctx r a) t b =
        Function.update (Function.update ctx t b) r a := by
    intro ctx r t hrt a b; ext k
    by_cases hr : k = r <;> by_cases ht : k = t
    · exact absurd (hr.symm.trans ht) hrt
    · subst hr; simp [hrt]
    · subst ht; simp [hrt.symm]
    · simp [hr, ht]
  -- Base identities for g r t (r ≠ t)
  have hg_right_zero : ∀ {r t : I}, r ≠ t → ∀ a : S, g r t a o = a := by
    intro r t hrt a
    dsimp only [g]
    have h1' : Function.update (Function.update (fun _ : I => o) r a) t o =
        Function.update (fun _ : I => o) r a := by
      ext k; by_cases ht : k = t
      · subst ht; simp [hrt.symm]
      · simp [ht]
    rw [h1', hF_unit r a]
  have hg_left_zero : ∀ {r t : I}, r ≠ t → ∀ b : S, g r t o b = b := by
    intro r t hrt b
    dsimp only [g]
    have h1' : Function.update (Function.update (fun _ : I => o) r o) t b =
        Function.update (fun _ : I => o) t b := by
      ext k; by_cases ht : k = t
      · subst ht; simp
      · by_cases hr : k = r <;> simp [ht, hr]
    rw [h1', hF_unit t b]
  -- Merging two slots (r, t) into r or into t in ANY context ctx!
  have merge_left : ∀ {r t : I}, r ≠ t → ∀ (ctx : I → S) (a b : S),
      F (Function.update (Function.update ctx r a) t b) =
        F (Function.update (Function.update ctx r (g r t a b)) t o) := by
    intro r t hrt ctx a b
    exact hF_fib r t hrt (fun _ => o) ctx a b (g r t a b) o (hg_right_zero hrt (g r t a b)).symm
  have merge_right : ∀ {r t : I}, r ≠ t → ∀ (ctx : I → S) (a b : S),
      F (Function.update (Function.update ctx r a) t b) =
        F (Function.update (Function.update ctx r o) t (g r t a b)) := by
    intro r t hrt ctx a b
    exact hF_fib r t hrt (fun _ => o) ctx a b o (g r t a b) (hg_left_zero hrt (g r t a b)).symm
  -- Moving a symbol from slot r to an empty slot t in any context ctx!
  have move_slot : ∀ {r t : I}, r ≠ t → ∀ (ctx : I → S) (a : S),
      F (Function.update (Function.update ctx r a) t o) =
        F (Function.update (Function.update ctx r o) t a) := by
    intro r t hrt ctx a
    rw [merge_right hrt ctx a o, hg_right_zero hrt a]
  -- Commutativity of g r t for every r ≠ t!
  have hg_comm : ∀ {r t : I}, r ≠ t → ∀ a b : S, g r t a b = g r t b a := by
    intro r t hrt a b
    obtain ⟨u, hur, hut⟩ := exists_third r t hrt
    -- Start at (r ↦ a, t ↦ b, u ↦ o), move a from r -> u, move b from t -> r, move a from u -> t!
    have hstep0 : g r t a b =
        F (Function.update (Function.update (Function.update (fun _ : I => o) t b) r a) u o) := by
      dsimp only [g]
      congr 1; ext k
      simp only [Function.update_apply]
      split_ifs <;> first | rfl | (exfalso; grind)
    have hstep1 :
        F (Function.update (Function.update (Function.update (fun _ : I => o) t b) r a) u o) =
        F (Function.update (Function.update (Function.update (fun _ : I => o) t b) r o) u a) :=
      move_slot hur.symm _ a
    have hstep2 :
        F (Function.update (Function.update (Function.update (fun _ : I => o) t b) r o) u a) =
        F (Function.update (Function.update (Function.update (fun _ : I => o) u a) t o) r b) := by
      have heq :
          Function.update (Function.update (Function.update (fun _ : I => o) t b) r o) u a =
          Function.update (Function.update (Function.update (fun _ : I => o) u a) t b) r o := by
        ext k; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exfalso; grind)
      rw [heq]
      exact move_slot hrt.symm _ b
    have hstep3 :
        F (Function.update (Function.update (Function.update (fun _ : I => o) u a) t o) r b) =
        F (Function.update (Function.update (Function.update (fun _ : I => o) r b) u o) t a) := by
      have heq :
          Function.update (Function.update (Function.update (fun _ : I => o) u a) t o) r b =
          Function.update (Function.update (Function.update (fun _ : I => o) r b) u a) t o := by
        ext k; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exfalso; grind)
      rw [heq]
      exact move_slot hut _ a
    have hstep4 :
        F (Function.update (Function.update (Function.update (fun _ : I => o) r b) u o) t a) =
        g r t b a := by
      dsimp only [g]
      congr 1; ext k; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exfalso; grind)
    exact hstep0.trans (hstep1.trans (hstep2.trans (hstep3.trans hstep4)))
  -- Symmetry in slot arguments: g t r a b = g r t a b
  have hg_swap_slots : ∀ {r t : I}, r ≠ t → ∀ a b : S, g t r a b = g r t a b := by
    intro r t hrt a b
    calc g t r a b = g t r b a := hg_comm hrt.symm a b
      _ = g r t a b := by
        dsimp only [g]; rw [upd_comm _ hrt.symm]
  -- Changing one slot at a time: g r t = g r u (for distinct r, t, u)
  have hg_change_snd : ∀ {r t u : I}, r ≠ t → r ≠ u → t ≠ u → ∀ a b : S, g r t a b = g r u a b := by
    intro r t u hrt hru htu a b
    have h1' : g r t a b =
        F (Function.update (Function.update (Function.update (fun _ : I => o) r a) t b) u o) := by
      dsimp only [g]; congr 1; ext k
      simp only [Function.update_apply]; split_ifs <;> first | rfl | (exfalso; grind)
    have h2' := move_slot htu (Function.update (fun _ : I => o) r a) b
    have h3' :
        F (Function.update (Function.update (Function.update (fun _ : I => o) r a) t o) u b) =
        g r u a b := by
      dsimp only [g]; congr 1; ext k
      simp only [Function.update_apply]; split_ifs <;> first | rfl | (exfalso; grind)
    exact h1'.trans (h2'.trans h3')
  -- Full slot independence: g r t = g i0 i1 for EVERY r ≠ t!
  have hg_eq : ∀ {r t : I}, r ≠ t → ∀ a b : S, g r t a b = g i0 i1 a b := by
    intro r t hrt a b
    by_cases hr0 : r = i0
    · subst hr0
      by_cases ht1 : t = i1
      · subst ht1; rfl
      · exact hg_change_snd hrt h01 ht1 a b
    · by_cases ht0 : t = i0
      · subst ht0
        rw [hg_swap_slots hrt.symm]
        by_cases hr1 : r = i1
        · subst hr1; rfl
        · exact hg_change_snd hrt.symm h01 hr1 a b
      · -- Neither r nor t is i0!
        have hstep1 : g r t a b = g r i0 a b := hg_change_snd hrt hr0 ht0 a b
        have hstep2 : g r i0 a b = g i0 r a b := hg_swap_slots (Ne.symm hr0) a b
        have hstep3 : g i0 r a b = g i0 i1 a b := by
          by_cases hr1 : r = i1
          · subst hr1; rfl
          · exact hg_change_snd (Ne.symm hr0) h01 hr1 a b
        exact hstep1.trans (hstep2.trans hstep3)
  -- Define the abelian addition on S as add := g i0 i1
  let add : S → S → S := g i0 i1
  have hadd_comm : ∀ a b : S, add a b = add b a := hg_comm h01
  have hadd_zero : ∀ a : S, add a o = a := hg_right_zero h01
  have hzero_add : ∀ a : S, add o a = a := hg_left_zero h01
  -- Associativity via three distinct slots i0, i1, i2!
  have hadd_assoc : ∀ a b c : S, add (add a b) c = add a (add b c) := by
    intro a b c
    let v3 : I → S :=
      Function.update (Function.update (Function.update (fun _ : I => o) i0 a) i1 b) i2 c
    have hL : F v3 = add (add a b) c := by
      have hvL : v3 =
          Function.update (Function.update (Function.update (fun _ : I => o) i2 c) i0 a) i1 b := by
        ext k; simp only [v3, Function.update_apply]; split_ifs <;> first | rfl | (exfalso; grind)
      rw [hvL, merge_left h01]
      have hclean :
          Function.update (Function.update (Function.update (fun _ : I => o) i2 c) i0 (g i0 i1 a b)) i1 o =
          Function.update (Function.update (fun _ : I => o) i0 (add a b)) i2 c := by
        ext k; simp only [add, Function.update_apply]; split_ifs <;> first | rfl | (exfalso; grind)
      rw [hclean]
      exact hg_eq h02 (add a b) c
    have hR : F v3 = add a (add b c) := by
      have hvR : v3 =
          Function.update (Function.update (Function.update (fun _ : I => o) i0 a) i1 b) i2 c := rfl
      rw [hvR, merge_left h12]
      have hclean :
          Function.update (Function.update (Function.update (fun _ : I => o) i0 a) i1 (g i1 i2 b c)) i2 o =
          Function.update (Function.update (fun _ : I => o) i0 a) i1 (add b c) := by
        ext k; simp only [add, hg_eq h12, Function.update_apply]
        split_ifs <;> first | rfl | (exfalso; grind)
      rw [hclean]
    exact hL.symm.trans hR
  -- Existence of inverses via quasigroup bijectivity in slot i0!
  have hex_neg : ∀ a : S, ∃ b : S, add b a = o := by
    intro a
    obtain ⟨b, hb⟩ := (hF_q i0 (Function.update (fun _ : I => o) i1 a)).2 o
    refine ⟨b, ?_⟩
    dsimp only [add, g]
    rw [upd_comm _ h01]
    exact hb
  let neg : S → S := fun a => (hex_neg a).choose
  have hneg_add : ∀ a : S, add (neg a) a = o := fun a => (hex_neg a).choose_spec
  -- Package into AddCommGroup S!
  let instZero : Zero S := ⟨o⟩
  let instAdd : Add S := ⟨add⟩
  let instNeg : Neg S := ⟨neg⟩
  let inst : AddCommGroup S :=
    { add := add
      add_assoc := hadd_assoc
      zero := o
      zero_add := hzero_add
      add_zero := hadd_zero
      nsmul := @nsmulRec S instZero instAdd
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      neg := neg
      zsmul := @zsmulRec S instZero instAdd instNeg (@nsmulRec S instZero instAdd)
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      neg_add_cancel := hneg_add
      add_comm := hadd_comm }
  refine ⟨inst, rfl, ?_⟩
  let _ : AddCommGroup S := inst
  -- Prove F x = ∑ i : I, x i by induction on the number of non-o coordinates of x!
  have hsum : ∀ (k : ℕ) (x : I → S),
      (Finset.univ.filter (fun i : I => x i ≠ o)).card ≤ k →
      F x = ∑ i : I, x i := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have hemp : Finset.univ.filter (fun i : I => x i ≠ o) = ∅ :=
        Finset.card_eq_zero.mp (Nat.le_zero.mp hx)
      have hall : x = fun _ => o := by
        funext i
        by_contra hne
        have : i ∈ Finset.univ.filter (fun j : I => x j ≠ o) := by simp [hne]
        rw [hemp] at this
        exact Finset.notMem_empty i this
      rw [hall, hF_zero]
      symm
      exact Finset.sum_eq_zero (fun _ _ => rfl)
    | succ k ih =>
      intro x hx
      let supp := Finset.univ.filter (fun i : I => x i ≠ o)
      have hsupp_le : supp.card ≤ k + 1 := hx
      by_cases hle1 : supp.card ≤ 1
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1'
        · have hemp : supp = ∅ := Finset.card_eq_zero.mp h0
          have hall : x = fun _ => o := by
            funext i; by_contra hne
            have : i ∈ supp := by simp [supp, hne]
            rw [hemp] at this; exact Finset.notMem_empty i this
          rw [hall, hF_zero]
          symm
          exact Finset.sum_eq_zero (fun _ _ => rfl)
        · obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp h1'
          have hxr : x = Function.update (fun _ : I => o) r (x r) := by
            funext i
            by_cases hir : i = r
            · subst hir; simp
            · simp only [Function.update, hir, ↓reduceDIte]
              by_contra hne
              have : i ∈ supp := by simp [supp, hne]
              rw [hr_eq, Finset.mem_singleton] at this
              exact hir this
          rw [hxr, hF_unit r (x r)]
          symm
          rw [Finset.sum_eq_single r]
          · simp
          · intro j _ hj; simp [hj]; rfl
          · intro h; exact absurd (Finset.mem_univ r) h
      · have hgt1 : 1 < supp.card := by omega
        obtain ⟨r, hr, t, ht, hrt⟩ := Finset.one_lt_card.mp hgt1
        -- Merge slot t into slot r using merge_left!
        let x' : I → S := Function.update (Function.update x r (add (x r) (x t))) t o
        have hx_eq : x = Function.update (Function.update x r (x r)) t (x t) := by
          ext j; by_cases hjt : j = t
          · subst hjt; simp
          · by_cases hjr : j = r <;> simp [hjt, hjr]
        have hF_eq : F x = F x' := by
          conv_lhs => rw [hx_eq]
          rw [merge_left hrt x (x r) (x t), hg_eq hrt]
        have hsupp_sub : Finset.univ.filter (fun i : I => x' i ≠ o) ⊆ supp.erase t := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hjt : j ≠ t := by
            intro h; subst h; simp [x'] at hj
          rw [Finset.mem_erase]
          refine ⟨hjt, ?_⟩
          by_cases hjr : j = r
          · subst hjr; exact hr
          · simp only [x', Function.update, hjt, hjr, ↓reduceDIte] at hj
            simp [supp, hj]
        have hcard_le : (Finset.univ.filter (fun i : I => x' i ≠ o)).card ≤ k := by
          have hle_er := Finset.card_le_card hsupp_sub
          rw [Finset.card_erase_of_mem ht] at hle_er
          omega
        have hsum_eq : ∑ j : I, x' j = ∑ j : I, x j := by
          have hrt_mem : t ∈ (Finset.univ.erase r : Finset I) :=
            Finset.mem_erase.mpr ⟨hrt.symm, Finset.mem_univ t⟩
          rw [← Finset.add_sum_erase Finset.univ x' (Finset.mem_univ r),
              ← Finset.add_sum_erase Finset.univ x (Finset.mem_univ r),
              ← Finset.add_sum_erase (Finset.univ.erase r) x' hrt_mem,
              ← Finset.add_sum_erase (Finset.univ.erase r) x hrt_mem]
          have hrest :
              ∑ j ∈ (Finset.univ.erase r).erase t, x' j =
              ∑ j ∈ (Finset.univ.erase r).erase t, x j := by
            refine Finset.sum_congr rfl (fun j hj => ?_)
            have hjt : j ≠ t := (Finset.mem_erase.mp hj).1
            have hjr : j ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [x', hjt, hjr]
          have hx'r : x' r = x r + x t := by simp [x', hrt]; rfl
          have hx't : x' t = 0 := by simp [x']; rfl
          rw [hrest, hx'r, hx't, zero_add, add_assoc]
        rw [hF_eq, ih x' hcard_le, hsum_eq]
  intro x
  exact hsum (Fintype.card I) x (Finset.card_le_univ _)

/-- **Theorem 1a (Universal `d`-ary Quasigroup Fiber Rigidity, `d ≥ 3`):**
Any `d`-ary quasigroup `f : (I → S) → S` (`|I| ≥ 3`) with context-independent two-input fiber
partitions induces, for any chosen base tuple `z0 : I → S`, an abelian group `(S, +, f z0)`
(for arbitrary carrier `S`, not even requiring finiteness!) and input bijections
`B i x = f (update z0 i x)` (`B i (z0 i) = 0`) such that `f x = ∑ i : I, B i (x i)` for EVERY
input tuple `x : I → S`. -/
theorem quasigroup_fiber_to_abelian
    {I S : Type*} [Fintype I] [DecidableEq I] [DecidableEq S]
    (hI : 3 ≤ Fintype.card I)
    (f : (I → S) → S)
    (hf_q : IsQuasigroupOp f)
    (hf_fib : HasConstPairFibers f)
    (z0 : I → S) :
    let B : I → S → S := fun i x => f (Function.update z0 i x)
    ∃ (inst : AddCommGroup S),
      @Zero.zero S inst.toZero = f z0 ∧
      (∀ i : I, Function.Bijective (B i)) ∧
      (∀ i : I, B i (z0 i) = @Zero.zero S inst.toZero) ∧
      ∀ x : I → S, f x = @Finset.sum I S inst.toAddCommMonoid Finset.univ (fun i => B i (x i)) := by
  classical
  let B : I → S → S := fun i x => f (Function.update z0 i x)
  have hB_bij : ∀ i : I, Function.Bijective (B i) := fun i => hf_q i z0
  let e : I → Equiv.Perm S := fun i => Equiv.ofBijective (B i) (hB_bij i)
  have he_z0 : ∀ i : I, e i (z0 i) = f z0 := fun i => by
    simp [e, B]
  have he_symm_zero : ∀ i : I, (e i).symm (f z0) = z0 i := fun i => by
    rw [Equiv.symm_apply_eq]; exact (he_z0 i).symm
  let F : (I → S) → S := fun y => f (fun i => (e i).symm (y i))
  have hF_zero : F (fun _ => f z0) = f z0 := by
    dsimp only [F]
    congr 1; funext i; exact he_symm_zero i
  have hF_unit : ∀ (i : I) (a : S), F (Function.update (fun _ => f z0) i a) = a := by
    intro i a
    dsimp only [F]
    have hupd : (fun j => (e j).symm (Function.update (fun _ => f z0) i a j)) =
        Function.update z0 i ((e i).symm a) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, he_symm_zero j]
    rw [hupd]
    exact (e i).apply_symm_apply a
  have hF_q : IsQuasigroupOp F := by
    intro i ctx
    have hcomp : (fun x : S => F (Function.update ctx i x)) =
        (fun u : S => f (Function.update (fun j => (e j).symm (ctx j)) i u)) ∘ (e i).symm := by
      funext x
      dsimp only [F, Function.comp_apply]
      congr 1; funext j; by_cases hj : j = i <;> simp [hj]
    rw [hcomp]
    exact (hf_q i _).comp (e i).symm.bijective
  have hF_fib : HasConstPairFibers F := by
    intro i j hij ctx₁ ctx₂ a b a' b' h
    have hpull : ∀ (ctx : I → S) (u v : S),
        F (Function.update (Function.update ctx i u) j v) =
        f (Function.update (Function.update (fun k => (e k).symm (ctx k)) i ((e i).symm u))
          j ((e j).symm v)) := by
      intro ctx u v
      dsimp only [F]; congr 1; funext k
      by_cases hkj : k = j
      · subst hkj; simp
      · by_cases hki : k = i
        · subst hki; simp [hkj]
        · simp [hkj, hki]
    rw [hpull ctx₁ a b, hpull ctx₁ a' b'] at h
    rw [hpull ctx₂ a b, hpull ctx₂ a' b']
    exact hf_fib i j hij _ _ ((e i).symm a) ((e j).symm b) ((e i).symm a') ((e j).symm b') h
  obtain ⟨inst, hzero, hsum⟩ :=
    normalized_quasigroup_to_abelian hI F (f z0) hF_q hF_fib hF_zero hF_unit
  refine ⟨inst, hzero, hB_bij, ?_, ?_⟩
  · intro i; rw [hzero]; exact he_z0 i
  · intro x
    have h1 := hsum (fun i => B i (x i))
    have hFx : F (fun i => B i (x i)) = f x := by
      dsimp only [F]
      congr 1; funext i
      exact (e i).symm_apply_apply (x i)
    rw [← hFx]
    exact h1

/-- **Theorem 1b (4-Cycle Shared-Pair Cocycle Commutativity):**
Given two abelian group structures `G_v, G_w` on `S` and two bijective maps on each of two shared
neighbor slots `(u, t)` mapping base values to `0`, if equal sums in `G_v` imply equal sums in
`G_w`, then `B_wu ∘ B_vu⁻¹ = B_wt ∘ B_vt⁻¹` AND this common map is a group isomorphism `G_v ≃+ G_w`! -/
theorem shared_pair_cocycle_commutes
    {S Gv Gw : Type*} [AddCommGroup Gv] [AddCommGroup Gw]
    (Bvu Bvt : S ≃ Gv) (Bwu Bwt : S ≃ Gw) (zu zt : S)
    (hvu : Bvu zu = 0) (hvt : Bvt zt = 0) (hwu : Bwu zu = 0) (hwt : Bwt zt = 0)
    (hshared : ∀ a b a' b' : S,
      Bvu a + Bvt b = Bvu a' + Bvt b' → Bwu a + Bwt b = Bwu a' + Bwt b') :
    let α : Gv → Gw := fun p => Bwu (Bvu.symm p)
    let β : Gv → Gw := fun q => Bwt (Bvt.symm q)
    α = β ∧ ∃ φ : Gv ≃+ Gw, ∀ p : Gv, φ p = α p := by
  intro α β
  have hα0 : α 0 = 0 := by
    dsimp only [α]
    have : Bvu.symm 0 = zu := by rw [Equiv.symm_apply_eq]; exact hvu.symm
    rw [this, hwu]
  have hβ0 : β 0 = 0 := by
    dsimp only [β]
    have : Bvt.symm 0 = zt := by rw [Equiv.symm_apply_eq]; exact hvt.symm
    rw [this, hwt]
  have hadd_eq : ∀ p q : Gv, α p + β q = α (p + q) := by
    intro p q
    have h1 : Bvu (Bvu.symm p) + Bvt (Bvt.symm q) = Bvu (Bvu.symm (p + q)) + Bvt (Bvt.symm 0) := by
      simp
    have h2 := hshared (Bvu.symm p) (Bvt.symm q) (Bvu.symm (p + q)) (Bvt.symm 0) h1
    simpa only [α, β, hβ0, add_zero] using h2
  have hαβ : α = β := by
    funext q
    have h := hadd_eq 0 q
    rw [hα0, zero_add, zero_add] at h
    exact h.symm
  have hmap_add : ∀ p q : Gv, α (p + q) = α p + α q := by
    intro p q
    rw [← hadd_eq p q, hαβ]
  let e : Gv ≃ Gw := Bvu.symm.trans Bwu
  have he_eq : ∀ p, e p = α p := fun _ => rfl
  refine ⟨hαβ, ⟨{ toEquiv := e, map_add' := hmap_add }, he_eq⟩⟩

/-- Toggle bit `k` in a Boolean `d`-tuple `x : Fin d → Bool`. -/
def toggleBit {d : ℕ} (x : Fin d → Bool) (k : Fin d) : Fin d → Bool :=
  Function.update x k (!x k)

lemma toggleBit_self {d : ℕ} (x : Fin d → Bool) (k : Fin d) :
    toggleBit (toggleBit x k) k = x := by
  funext i
  by_cases h : i = k
  · subst h; simp [toggleBit]
  · simp [toggleBit, h]

lemma toggleBit_comm {d : ℕ} (x : Fin d → Bool) {j k : Fin d} (hjk : j ≠ k) :
    toggleBit (toggleBit x j) k = toggleBit (toggleBit x k) j := by
  funext i
  simp only [toggleBit, Function.update_apply]
  split_ifs <;> first | rfl | (exfalso; grind)

/-- Transport from `x : Fin d → Bool` to the vertex with bits `< m` cleared to `false` by toggling
off `true` bits in ascending order `0, 1, ..., m - 1`. -/
def clearPrefix {d : ℕ} (x : Fin d → Bool) (m : ℕ) : Fin d → Bool :=
  fun i => if i.val < m then false else x i

lemma clearPrefix_zero {d : ℕ} (x : Fin d → Bool) : clearPrefix x 0 = x := by
  funext i; simp [clearPrefix]

lemma clearPrefix_all {d : ℕ} (x : Fin d → Bool) :
    clearPrefix x d = fun _ => false := by
  funext i; simp [clearPrefix, i.isLt]

/-- Auxiliary: cast an `AddEquiv` along an equality of vertices in a dependent family of abelian
groups `G : (Fin d → Bool) → Type*`. -/
def depGroupCast {d : ℕ} {G : (Fin d → Bool) → Type*} [∀ x, AddCommGroup (G x)]
    {x y : Fin d → Bool} (h : x = y) : G x ≃+ G y :=
  h ▸ AddEquiv.refl _

lemma depGroupCast_refl {d : ℕ} {G : (Fin d → Bool) → Type*} [∀ x, AddCommGroup (G x)]
    (x : Fin d → Bool) (a : G x) : depGroupCast (G := G) (rfl : x = x) a = a := rfl

lemma depGroupCast_trans {d : ℕ} {G : (Fin d → Bool) → Type*} [∀ x, AddCommGroup (G x)]
    {x y z : Fin d → Bool} (h1 : x = y) (h2 : y = z) (a : G x) :
    depGroupCast (G := G) h2 (depGroupCast (G := G) h1 a) =
      depGroupCast (G := G) (h1.trans h2) a := by
  subst h1; subst h2; rfl

lemma clearPrefix_toggle_lt {d : ℕ} (x : Fin d → Bool) {m : ℕ} {k : Fin d} (hk : k.val < m) :
    clearPrefix (toggleBit x k) m = clearPrefix x m := by
  funext i
  by_cases hi : i.val < m
  · simp [clearPrefix, hi]
  · have hik : i ≠ k := fun h => hi (h ▸ hk)
    simp [clearPrefix, hi, toggleBit, hik]

lemma clearPrefix_toggle_ge {d : ℕ} (x : Fin d → Bool) {m : ℕ} {k : Fin d} (hk : m ≤ k.val) :
    clearPrefix (toggleBit x k) m = toggleBit (clearPrefix x m) k := by
  funext i
  by_cases hi : i.val < m
  · have hik : i ≠ k := fun h => by subst h; omega
    simp [clearPrefix, hi, toggleBit, hik]
  · by_cases hik : i = k
    · subst hik; simp [clearPrefix, hi, toggleBit]
    · simp [clearPrefix, hi, toggleBit, hik]

lemma clearPrefix_step_true {d : ℕ} (x : Fin d → Bool) {m : ℕ} (hm : m < d)
    (hbit : x ⟨m, hm⟩ = true) :
    clearPrefix (toggleBit x ⟨m, hm⟩) m = clearPrefix x (m + 1) := by
  funext i
  by_cases hi : i.val < m
  · have hi1 : i.val < m + 1 := by omega
    simp [clearPrefix, hi, hi1]
  · by_cases him : i.val = m
    · have hik : i = ⟨m, hm⟩ := Fin.ext him
      have hi1 : i.val < m + 1 := by omega
      simp [clearPrefix, hik, toggleBit, hbit]
    · have hi1 : ¬ i.val < m + 1 := by omega
      have hik : i ≠ ⟨m, hm⟩ := fun h => him (congrArg Fin.val h)
      simp [clearPrefix, hi, hi1, toggleBit, hik]

lemma clearPrefix_step_false {d : ℕ} (x : Fin d → Bool) {m : ℕ} (hm : m < d)
    (hbit : ¬ x ⟨m, hm⟩ = true) :
    clearPrefix x m = clearPrefix x (m + 1) := by
  funext i
  by_cases hi : i.val < m
  · have hi1 : i.val < m + 1 := by omega
    simp [clearPrefix, hi, hi1]
  · by_cases him : i.val = m
    · have hik : i = ⟨m, hm⟩ := Fin.ext him
      have hfalse : x ⟨m, hm⟩ = false := by cases h : x ⟨m, hm⟩ <;> simp_all
      simp [clearPrefix, hik, hfalse]
    · have hi1 : ¬ i.val < m + 1 := by omega
      simp [clearPrefix, hi, hi1]

lemma clearPrefix_step_ge {d : ℕ} (x : Fin d → Bool) {m : ℕ} (hm : ¬ m < d) :
    clearPrefix x m = clearPrefix x (m + 1) := by
  funext i
  have h1 : i.val < m ↔ i.val < m + 1 := by omega
  simp [clearPrefix, h1]

/-- Prefix-clearing transport along `Q_d`: clears `true` bits `0, 1, ..., m - 1` in order. -/
def clearPrefixTransport {d : ℕ}
    (G : (Fin d → Bool) → Type*) [∀ x, AddCommGroup (G x)]
    (E : ∀ (x : Fin d → Bool) (k : Fin d), G x ≃+ G (toggleBit x k)) :
    ∀ (m : ℕ) (x : Fin d → Bool), G x ≃+ G (clearPrefix x m)
  | 0, x => depGroupCast (G := G) (clearPrefix_zero x).symm
  | m + 1, x =>
    if hm : m < d then
      if hbit : x ⟨m, hm⟩ = true then
        (E x ⟨m, hm⟩).trans
          ((clearPrefixTransport G E m (toggleBit x ⟨m, hm⟩)).trans
            (depGroupCast (G := G) (clearPrefix_step_true x hm hbit)))
      else
        (clearPrefixTransport G E m x).trans
          (depGroupCast (G := G) (clearPrefix_step_false x hm hbit))
    else
      (clearPrefixTransport G E m x).trans
        (depGroupCast (G := G) (clearPrefix_step_ge x hm))

/-- **Theorem 1c (Universal `d`-Cube 4-Cycle Cocycle Triviality, ALL `d ≥ 1`):**
For ANY dimension `d`, ANY assignment of abelian groups `G x` to vertices `x : Fin d → Bool` of
the `d`-cube `Q_d`, and ANY family of edge group isomorphisms `E x k : G x ≃+ G (toggleBit x k)`
that are reciprocal on reversed edges and commute around every 4-cycle (`j ≠ k`), there exist
global group isomorphisms `T x : G x ≃+ G (fun _ => false)` such that
`T (toggleBit x k) (E x k a) = T x a` for EVERY vertex `x` and EVERY direction `k`! -/
theorem hypercube_cocycle_exact {d : ℕ}
    (G : (Fin d → Bool) → Type*) [∀ x, AddCommGroup (G x)]
    (E : ∀ (x : Fin d → Bool) (k : Fin d), G x ≃+ G (toggleBit x k))
    (hE_symm : ∀ (x : Fin d → Bool) (k : Fin d) (a : G x),
      E (toggleBit x k) k (E x k a) = depGroupCast (G := G) (toggleBit_self x k).symm a)
    (hE_sq : ∀ (x : Fin d → Bool) (j k : Fin d) (hjk : j ≠ k) (a : G x),
      E (toggleBit x j) k (E x j a) =
        depGroupCast (G := G) (toggleBit_comm x hjk).symm (E (toggleBit x k) j (E x k a))) :
    ∃ T : ∀ x : Fin d → Bool, G x ≃+ G (fun _ => false),
      ∀ (x : Fin d → Bool) (k : Fin d) (a : G x),
        T (toggleBit x k) (E x k a) = T x a := by
  have hE_cast : ∀ {x y : Fin d → Bool} (h : x = y) (k : Fin d) (a : G x),
      E y k (depGroupCast (G := G) h a) =
        depGroupCast (G := G) (congrArg (fun z => toggleBit z k) h) (E x k a) := by
    intro x y h k a; subst h; rfl
  have hP_cast : ∀ (m : ℕ) {x y : Fin d → Bool} (h : x = y) (a : G x),
      clearPrefixTransport G E m y (depGroupCast (G := G) h a) =
        depGroupCast (G := G) (congrArg (fun z => clearPrefix z m) h)
          (clearPrefixTransport G E m x a) := by
    intro m x y h a; subst h; rfl
  have hP_inv : ∀ (m : ℕ) (x : Fin d → Bool) (k : Fin d) (a : G x),
      (∀ hk : k.val < m,
        clearPrefixTransport G E m (toggleBit x k) (E x k a) =
          depGroupCast (G := G) (clearPrefix_toggle_lt x hk).symm
            (clearPrefixTransport G E m x a)) ∧
      (∀ hk : m ≤ k.val,
        clearPrefixTransport G E m (toggleBit x k) (E x k a) =
          depGroupCast (G := G) (clearPrefix_toggle_ge x hk).symm
            (E (clearPrefix x m) k (clearPrefixTransport G E m x a))) := by
    intro m
    induction m with
    | zero =>
      intro x k a
      refine ⟨fun hk => absurd hk (Nat.not_lt_zero _), fun _ => ?_⟩
      simp only [clearPrefixTransport]
      rw [hE_cast (clearPrefix_zero x).symm k a, depGroupCast_trans]
    | succ m ih =>
      intro x k a
      by_cases hm : m < d
      · let km : Fin d := ⟨m, hm⟩
        refine ⟨fun hk => ?_, fun hk => ?_⟩
        · by_cases hkm : k = km
          · subst hkm
            by_cases hbit : x km = true
            · have hbit' : toggleBit x km km = false := by simp [toggleBit, hbit]
              simp only [clearPrefixTransport, hm, ↓reduceDIte, hbit, hbit', Bool.false_eq_true,
                AddEquiv.trans_apply, km]
              rw [depGroupCast_trans]
            · have hfalse : x km = false := by cases h : x km <;> simp_all
              have hbit' : toggleBit x km km = true := by simp [toggleBit, hfalse]
              simp only [clearPrefixTransport, hm, ↓reduceDIte, hfalse, hbit', Bool.false_eq_true,
                AddEquiv.trans_apply, km]
              rw [hE_symm x km a, hP_cast m (toggleBit_self x km).symm a,
                depGroupCast_trans, depGroupCast_trans]
          · have hk_lt : k.val < m := by
              have : k.val ≠ m := fun h => hkm (Fin.ext h)
              omega
            have hbit_eq : toggleBit x k km = x km := by
              simp [toggleBit, Ne.symm hkm]
            by_cases hbit : x km = true
            · have hbit' : toggleBit x k km = true := hbit_eq.trans hbit
              simp only [clearPrefixTransport, hm, ↓reduceDIte, hbit, hbit',
                AddEquiv.trans_apply, km]
              rw [hE_sq x k km hkm a, hP_cast m (toggleBit_comm x hkm).symm _,
                (ih (toggleBit x km) k (E x km a)).1 hk_lt,
                depGroupCast_trans, depGroupCast_trans, depGroupCast_trans]
            · have hfalse : x km = false := by cases h : x km <;> simp_all
              have hbit' : toggleBit x k km = false := hbit_eq.trans hfalse
              simp only [clearPrefixTransport, hm, ↓reduceDIte, hfalse, hbit', Bool.false_eq_true,
                AddEquiv.trans_apply, km]
              rw [(ih x k a).1 hk_lt, depGroupCast_trans, depGroupCast_trans]
        · have hkm : k ≠ km := fun h => by
            have : k.val = m := congrArg Fin.val h
            omega
          have hk_ge : m ≤ k.val := by omega
          have hbit_eq : toggleBit x k km = x km := by
            simp [toggleBit, Ne.symm hkm]
          by_cases hbit : x km = true
          · have hbit' : toggleBit x k km = true := hbit_eq.trans hbit
            simp only [clearPrefixTransport, hm, ↓reduceDIte, hbit, hbit',
              AddEquiv.trans_apply, km]
            rw [hE_sq x k km hkm a, hP_cast m (toggleBit_comm x hkm).symm _,
              (ih (toggleBit x km) k (E x km a)).2 hk_ge,
              depGroupCast_trans, depGroupCast_trans, hE_cast _ k _, depGroupCast_trans]
          · have hfalse : x km = false := by cases h : x km <;> simp_all
            have hbit' : toggleBit x k km = false := hbit_eq.trans hfalse
            simp only [clearPrefixTransport, hm, ↓reduceDIte, hfalse, hbit', Bool.false_eq_true,
              AddEquiv.trans_apply, km]
            rw [(ih x k a).2 hk_ge, depGroupCast_trans, hE_cast _ k _, depGroupCast_trans]
      · have hk_lt : k.val < m := by omega
        refine ⟨fun _ => ?_, fun hk => absurd hk (by omega)⟩
        simp only [clearPrefixTransport, hm, ↓reduceDIte, AddEquiv.trans_apply]
        rw [(ih x k a).1 hk_lt, depGroupCast_trans, depGroupCast_trans]
  refine ⟨fun x => (clearPrefixTransport G E d x).trans (depGroupCast (G := G) (clearPrefix_all x)),
    fun x k a => ?_⟩
  simp only [AddEquiv.trans_apply]
  rw [(hP_inv d x k a).1 k.isLt, depGroupCast_trans]

/-- Vertex-tagged copy of a carrier `S`, used to attach vertex-dependent `AddCommGroup` instances
without dependent-type friction. -/
structure VertexCarrier {d : ℕ} (S : Type*) (_x : Fin d → Bool) where
  val : S

/-- Same-carrier corollary of `hypercube_cocycle_exact`: when every vertex `x` of `Q_d` equips the
SAME carrier `S` with an abelian group instance `inst x`, there are zero dependent casts! -/
theorem hypercube_cocycle_exact_same_carrier {d : ℕ} {S : Type*}
    (inst : (Fin d → Bool) → AddCommGroup S)
    (E : (Fin d → Bool) → Fin d → (S ≃ S))
    (hE_add : ∀ (x : Fin d → Bool) (k : Fin d) (a b : S),
      E x k (@HAdd.hAdd S S S (@instHAdd S (inst x).toAdd) a b) =
        @HAdd.hAdd S S S (@instHAdd S (inst (toggleBit x k)).toAdd) (E x k a) (E x k b))
    (hE_symm : ∀ (x : Fin d → Bool) (k : Fin d) (a : S), E (toggleBit x k) k (E x k a) = a)
    (hE_sq : ∀ (x : Fin d → Bool) (j k : Fin d), j ≠ k → ∀ a : S,
      E (toggleBit x j) k (E x j a) = E (toggleBit x k) j (E x k a)) :
    ∃ T : (Fin d → Bool) → (S ≃ S),
      (∀ (x : Fin d → Bool) (a b : S),
        T x (@HAdd.hAdd S S S (@instHAdd S (inst x).toAdd) a b) =
          @HAdd.hAdd S S S (@instHAdd S (inst (fun _ => false)).toAdd) (T x a) (T x b)) ∧
      (∀ (x : Fin d → Bool) (k : Fin d) (a : S), T (toggleBit x k) (E x k a) = T x a) := by
  let G' : (Fin d → Bool) → Type _ := fun x => VertexCarrier S x
  let instG' : ∀ x : Fin d → Bool, AddCommGroup (G' x) := fun x =>
    let _ : AddCommGroup S := inst x
    let z0 : Zero (G' x) := ⟨⟨0⟩⟩
    let a0 : Add (G' x) := ⟨fun p q => ⟨p.val + q.val⟩⟩
    let n0 : Neg (G' x) := ⟨fun p => ⟨-p.val⟩⟩
    { add := fun p q => ⟨p.val + q.val⟩
      add_assoc := fun a b c => congrArg VertexCarrier.mk (add_assoc a.val b.val c.val)
      zero := ⟨0⟩
      zero_add := fun a => congrArg VertexCarrier.mk (zero_add a.val)
      add_zero := fun a => congrArg VertexCarrier.mk (add_zero a.val)
      nsmul := @nsmulRec (G' x) z0 a0
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      neg := fun a => ⟨-a.val⟩
      zsmul := @zsmulRec (G' x) z0 a0 n0 (@nsmulRec (G' x) z0 a0)
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      neg_add_cancel := fun a => congrArg VertexCarrier.mk (neg_add_cancel a.val)
      add_comm := fun a b => congrArg VertexCarrier.mk (add_comm a.val b.val) }
  let _ : ∀ x, AddCommGroup (G' x) := instG'
  let E' : ∀ (x : Fin d → Bool) (k : Fin d), G' x ≃+ G' (toggleBit x k) := fun x k =>
    { toFun := fun p => ⟨E x k p.val⟩
      invFun := fun p => ⟨(E x k).symm p.val⟩
      left_inv := fun p => by cases p; simp
      right_inv := fun p => by cases p; simp
      map_add' := fun p q => congrArg VertexCarrier.mk (hE_add x k p.val q.val) }
  have hcast_val : ∀ {x y : Fin d → Bool} (h : x = y) (p : G' x),
      (depGroupCast (G := G') h p).val = p.val := by
    intro x y h p; subst h; rfl
  obtain ⟨T', hT'⟩ := hypercube_cocycle_exact G' E'
    (fun x k a => by
      cases h1 : depGroupCast (G := G') (toggleBit_self x k).symm a
      have hv := hcast_val (toggleBit_self x k).symm a
      rw [h1] at hv
      exact congrArg VertexCarrier.mk ((hE_symm x k a.val).trans hv.symm))
    (fun x j k hjk a => by
      cases h1 : depGroupCast (G := G') (toggleBit_comm x hjk).symm (E' (toggleBit x k) j (E' x k a))
      have hv := hcast_val (toggleBit_comm x hjk).symm (E' (toggleBit x k) j (E' x k a))
      rw [h1] at hv
      exact congrArg VertexCarrier.mk ((hE_sq x j k hjk a.val).trans hv.symm))
  let T : (Fin d → Bool) → (S ≃ S) := fun x =>
    { toFun := fun s => (T' x ⟨s⟩).val
      invFun := fun s => ((T' x).symm ⟨s⟩).val
      left_inv := fun s => congrArg VertexCarrier.val ((T' x).symm_apply_apply ⟨s⟩)
      right_inv := fun s => congrArg VertexCarrier.val ((T' x).apply_symm_apply ⟨s⟩) }
  refine ⟨T, fun x a b => ?_, fun x k a => ?_⟩
  · exact congrArg VertexCarrier.val ((T' x).map_add ⟨a⟩ ⟨b⟩)
  · exact congrArg VertexCarrier.val (hT' x k ⟨a⟩)

/-- **Theorem 1d (Universal 3-Line Binary Quasigroup Parity Obstruction):**
1. Over `ZMod 2`, any function `g : (V → ZMod 2) → ZMod 2` depending only on `N(v)` that flips
   value whenever any neighbor bit `u ∈ N(v)` flips is affine XOR: `g x = g 0 + ∑_{u ~ v} x u`.
2. Hence ANY binary storage code `C ⊆ (V → ZMod 2)` with quasigroup local decoders satisfies
   `C.card ≤ (Finset.univ.filter (fun x : V → ZMod 2 => ∀ v, x v = ∑ u ∈ N(v), x u)).card`.
3. In particular, whenever `A^2 = 0 (mod 2)` (true on Higman–Sims, `M_22`, and Gewirtz!),
   `(I + A)^2 = I (mod 2)` forces `C.card ≤ 1` (ZERO nontrivial binary quasigroup storage codes!). -/
lemma zmod2_quasigroup_is_affine
    {V : Type*} [Fintype V] [DecidableEq V]
    (N : Finset V) (g : (V → ZMod 2) → ZMod 2)
    (hlocal : ∀ x y : V → ZMod 2, (∀ u ∈ N, x u = y u) → g x = g y)
    (hflip : ∀ u ∈ N, ∀ x : V → ZMod 2, g (Function.update x u (x u + 1)) = g x + 1) :
    ∀ x : V → ZMod 2, g x = g 0 + ∑ u ∈ N, x u := by
  classical
  have hind : ∀ (k : ℕ) (x : V → ZMod 2),
      (N.filter (fun u => x u ≠ 0)).card ≤ k → g x = g 0 + ∑ u ∈ N, x u := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have hemp : N.filter (fun u => x u ≠ 0) = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hx)
      have hall0 : ∀ u ∈ N, x u = 0 := by
        intro u hu; by_contra hne
        have : u ∈ N.filter (fun v => x v ≠ 0) := Finset.mem_filter.mpr ⟨hu, hne⟩
        rw [hemp] at this; exact Finset.notMem_empty u this
      rw [hlocal x 0 hall0, Finset.sum_eq_zero hall0, add_zero]
    | succ k ih =>
      intro x hx
      by_cases h0 : (N.filter (fun u => x u ≠ 0)).card = 0
      · exact ih x (by omega)
      · obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        have huN : u ∈ N := (Finset.mem_filter.mp hu).1
        have hxu_ne : x u ≠ 0 := (Finset.mem_filter.mp hu).2
        have hxu1 : x u = 1 := by
          have : x u = 0 ∨ x u = 1 := by
            generalize hy : x u = y
            fin_cases y
            · left; rfl
            · right; rfl
          exact this.resolve_left hxu_ne
        let x' : V → ZMod 2 := Function.update x u 0
        have hupd : x = Function.update x' u (x' u + 1) := by
          funext w; by_cases hw : w = u
          · subst hw; simp [x', hxu1]
          · simp [x', hw]
        have hsub : N.filter (fun w => x' w ≠ 0) ⊆ (N.filter (fun w => x w ≠ 0)).erase u := by
          intro w hw
          have hwN : w ∈ N := (Finset.mem_filter.mp hw).1
          have hwx' : x' w ≠ 0 := (Finset.mem_filter.mp hw).2
          have hwu : w ≠ u := by intro h; subst h; simp [x'] at hwx'
          rw [Finset.mem_erase]
          refine ⟨hwu, Finset.mem_filter.mpr ⟨hwN, ?_⟩⟩
          simpa [x', hwu] using hwx'
        have hcard' : (N.filter (fun w => x' w ≠ 0)).card ≤ k := by
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hu] at hle
          omega
        have hgx' := ih x' hcard'
        have hsum_diff : ∑ w ∈ N, x w = (∑ w ∈ N, x' w) + 1 := by
          rw [← Finset.add_sum_erase N x huN, ← Finset.add_sum_erase N x' huN]
          have hrest : ∑ w ∈ N.erase u, x w = ∑ w ∈ N.erase u, x' w :=
            Finset.sum_congr rfl (fun w hw => by simp [x', (Finset.mem_erase.mp hw).1])
          rw [hrest, hxu1]
          simp [x']
          ring
        conv_lhs => rw [hupd]
        rw [hflip u huN x', hgx', hsum_diff]
        ring
  intro x
  exact hind N.card x (Finset.card_le_card (Finset.filter_subset _ N))

theorem binary_quasigroup_parity_obstruction
    {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (C : Finset (V → ZMod 2))
    (f : V → (V → ZMod 2) → ZMod 2)
    (hrec : ∀ c ∈ C, ∀ v : V, f v c = c v)
    (hlocal : ∀ v x y, (∀ u, adj u v → x u = y u) → f v x = f v y)
    (hflip : ∀ v u, adj u v → ∀ x, f v (Function.update x u (x u + 1)) = f v x + 1) :
    C.card ≤ (Finset.univ.filter (fun x : V → ZMod 2 =>
      ∀ v : V, x v = ∑ u ∈ Finset.univ.filter (fun u => adj u v), x u)).card ∧
    ((∀ v w : V,
        (∑ u : V, (if adj u v then (1 : ZMod 2) else 0) *
          (if adj w u then (1 : ZMod 2) else 0)) = 0) →
      C.card ≤ 1) := by
  classical
  let K := Finset.univ.filter (fun x : V → ZMod 2 =>
    ∀ v : V, x v = ∑ u ∈ Finset.univ.filter (fun u => adj u v), x u)
  have haff : ∀ v x, f v x = f v 0 + ∑ u ∈ Finset.univ.filter (fun u => adj u v), x u := by
    intro v
    exact zmod2_quasigroup_is_affine (Finset.univ.filter (fun u => adj u v)) (f v)
      (fun x y h => hlocal v x y (fun u hu => h u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)))
      (fun u hu => hflip v u (Finset.mem_filter.mp hu).2)
  have hcard_le : C.card ≤ K.card := by
    by_cases hC : C = ∅
    · simp [hC]
    · obtain ⟨c0, hc0⟩ := Finset.nonempty_iff_ne_empty.mpr hC
      let shift : (V → ZMod 2) → (V → ZMod 2) := fun c v => c v - c0 v
      have hinj : Function.Injective shift := by
        intro c1 c2 h
        funext v
        have hv := congrFun h v
        dsimp only [shift] at hv
        exact sub_left_inj.mp hv
      have hsub : C.image shift ⊆ K := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun v => ?_⟩
        have h1 : c v = f v 0 + ∑ u ∈ Finset.univ.filter (fun u => adj u v), c u := by
          rw [← hrec c hc v, haff v c]
        have h0 : c0 v = f v 0 + ∑ u ∈ Finset.univ.filter (fun u => adj u v), c0 u := by
          rw [← hrec c0 hc0 v, haff v c0]
        dsimp only [shift]
        rw [Finset.sum_sub_distrib, h1, h0]
        ring
      have himg : (C.image shift).card = C.card := Finset.card_image_of_injective C hinj
      rw [← himg]
      exact Finset.card_le_card hsub
  refine ⟨hcard_le, fun hAsq => ?_⟩
  have hK_sub : K ⊆ {0} := by
    intro x hx
    rw [Finset.mem_singleton]
    have hx_eq := (Finset.mem_filter.mp hx).2
    funext v
    have h1 : x v = ∑ u : V, (if adj u v then (1 : ZMod 2) else 0) * x u := by
      rw [hx_eq v, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun u _ => by split_ifs <;> ring)
    have h2 : ∀ u : V, x u = ∑ w : V, (if adj w u then (1 : ZMod 2) else 0) * x w := by
      intro u
      rw [hx_eq u, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun w _ => by split_ifs <;> ring)
    calc x v = ∑ u : V, (if adj u v then (1 : ZMod 2) else 0) *
          (∑ w : V, (if adj w u then (1 : ZMod 2) else 0) * x w) := by
          conv_lhs => rw [h1]
          refine Finset.sum_congr rfl (fun u _ => by rw [h2 u])
      _ = ∑ w : V, (∑ u : V, (if adj u v then (1 : ZMod 2) else 0) *
            (if adj w u then (1 : ZMod 2) else 0)) * x w := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun u _ => by ring))
      _ = ∑ w : V, 0 * x w := Finset.sum_congr rfl (fun w _ => by rw [hAsq v w])
      _ = 0 := by simp
  have hK_le : K.card ≤ 1 := by
    have := Finset.card_le_card hK_sub
    simpa using this
  omega

end UniversalRigidity

/-! ## Reusable Graph-Automorphism Polymatroid Averaging Engine -/

section GraphAutEngine

/-- Group of automorphisms of a finite directed/undirected graph `(V, adj)`, represented as a
subtype of `Equiv.Perm V` (automatically `Fintype` under `classical`, with zero explicit group
enumeration needed!). -/
def GraphAut {V : Type*} (adj : V → V → Prop) : Type _ :=
  { σ : Equiv.Perm V // ∀ x y : V, adj (σ x) (σ y) ↔ adj x y }

noncomputable instance {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop) :
    Fintype (GraphAut adj) := by
  classical
  exact Subtype.fintype _

instance {V : Type*} (adj : V → V → Prop) : Nonempty (GraphAut adj) :=
  ⟨⟨1, fun _ _ => Iff.rfl⟩⟩

/-- Right-multiplication by an automorphism `τ` is a permutation of `GraphAut adj`. -/
def graphAutMul {V : Type*} {adj : V → V → Prop} (σ τ : GraphAut adj) : GraphAut adj :=
  ⟨σ.1 * τ.1, fun x y => (σ.2 (τ.1 x) (τ.1 y)).trans (τ.2 x y)⟩

def graphAutInv {V : Type*} {adj : V → V → Prop} (σ : GraphAut adj) : GraphAut adj :=
  ⟨σ.1⁻¹, fun x y => by
    have h := σ.2 (σ.1⁻¹ x) (σ.1⁻¹ y)
    simpa using h.symm⟩

def graphAutMulRightEquiv {V : Type*} {adj : V → V → Prop} (τ : GraphAut adj) :
    GraphAut adj ≃ GraphAut adj where
  toFun σ := graphAutMul σ τ
  invFun σ := graphAutMul σ (graphAutInv τ)
  left_inv σ := Subtype.ext (by simp [graphAutMul, graphAutInv])
  right_inv σ := Subtype.ext (by simp [graphAutMul, graphAutInv])

/-- Construct a `GraphAut adj` directly from an injective adjacency-preserving function `f : V → V`. -/
noncomputable def mkGraphAut {V : Type*} [Finite V] {adj : V → V → Prop}
    (f : V → V) (hinj : Function.Injective f)
    (hadj : ∀ x y : V, adj (f x) (f y) ↔ adj x y) : GraphAut adj :=
  ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hadj⟩

/-- Automorphism-averaged set function `h_avg(A) = (1 / |Aut|) ∑_{σ ∈ Aut} h(σ '' A)`. -/
noncomputable def graphAutAvg {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (h : Finset V → ℝ) (A : Finset V) : ℝ :=
  (∑ σ : GraphAut adj, h (A.image σ.1)) / (Fintype.card (GraphAut adj) : ℝ)

lemma graphAut_card_pos {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop) :
    (0 : ℝ) < (Fintype.card (GraphAut adj) : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := GraphAut adj)

lemma graphAutAvg_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (h : Finset V → ℝ) (τ : GraphAut adj) (A : Finset V) :
    graphAutAvg adj h (A.image τ.1) = graphAutAvg adj h A := by
  unfold graphAutAvg
  congr 1
  refine Fintype.sum_equiv (graphAutMulRightEquiv τ) _ _ (fun σ => ?_)
  have himg : (A.image τ.1).image σ.1 = A.image (graphAutMul σ τ).1 := by
    ext v
    simp [Finset.mem_image, graphAutMul]
  rw [himg]
  rfl

lemma graphAutAvg_eq_of_map {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (h : Finset V → ℝ) (A B : Finset V) (f : V → V)
    (hinj : Function.Injective f)
    (hadj : ∀ x y : V, adj (f x) (f y) ↔ adj x y)
    (himg : A.image f = B) :
    graphAutAvg adj h A = graphAutAvg adj h B := by
  let τ := mkGraphAut (adj := adj) f hinj hadj
  have h1 : A.image τ.1 = B := by
    rw [← himg]
    refine Finset.image_congr (fun _ _ => rfl)
  rw [← h1]
  exact (graphAutAvg_invariant adj h τ A).symm

lemma graphAutAvg_empty {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (h : Finset V → ℝ) :
    graphAutAvg adj h ∅ = h ∅ := by
  unfold graphAutAvg
  have hpos : (Fintype.card (GraphAut adj) : ℝ) ≠ 0 := ne_of_gt (graphAut_card_pos adj)
  simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos]

lemma graphAutAvg_univ {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (h : Finset V → ℝ) :
    graphAutAvg adj h Finset.univ = h Finset.univ := by
  unfold graphAutAvg
  have hpos : (Fintype.card (GraphAut adj) : ℝ) ≠ 0 := ne_of_gt (graphAut_card_pos adj)
  have hu : ∀ σ : GraphAut adj, Finset.univ.image σ.1 = Finset.univ := fun σ => by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨σ.1⁻¹ v, by simp⟩
  simp_rw [hu]
  simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos]

lemma graphAutAvg_isPolymatroid {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) {h : Finset V → ℝ} (hh : IsPolymatroid h) :
    IsPolymatroid (graphAutAvg adj h) where
  empty_eq := by rw [graphAutAvg_empty, hh.empty_eq]
  mono := fun {A B} hAB => by
    unfold graphAutAvg
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (graphAut_card_pos adj))
    exact Finset.sum_le_sum (fun σ _ => hh.mono (Finset.image_subset_image hAB))
  submod := fun A B => by
    unfold graphAutAvg
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (graphAut_card_pos adj))
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun σ _ => ?_)
    rw [Finset.image_union, Finset.image_inter _ _ σ.1.injective]
    exact hh.submod (A.image σ.1) (B.image σ.1)

lemma graphAutAvg_unit_marginal {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) {h : Finset V → ℝ} {R : ℝ}
    (hunit : ∀ (x : V) (A : Finset V), h (insert x A) ≤ h A + R)
    (x : V) (A : Finset V) :
    graphAutAvg adj h (insert x A) ≤ graphAutAvg adj h A + R := by
  unfold graphAutAvg
  have hpos := graphAut_card_pos adj
  have hne : (Fintype.card (GraphAut adj) : ℝ) ≠ 0 := ne_of_gt hpos
  have hsum : ∑ σ : GraphAut adj, h ((insert x A).image σ.1) ≤
      (∑ σ : GraphAut adj, h (A.image σ.1)) + (Fintype.card (GraphAut adj) : ℝ) * R := by
    calc ∑ σ : GraphAut adj, h ((insert x A).image σ.1)
        = ∑ σ : GraphAut adj, h (insert (σ.1 x) (A.image σ.1)) := by
          refine Finset.sum_congr rfl (fun σ _ => by rw [Finset.image_insert])
      _ ≤ ∑ σ : GraphAut adj, (h (A.image σ.1) + R) :=
          Finset.sum_le_sum (fun σ _ => hunit (σ.1 x) (A.image σ.1))
      _ = (∑ σ : GraphAut adj, h (A.image σ.1)) + (Fintype.card (GraphAut adj) : ℝ) * R := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hne]
  linarith

lemma graphAutAvg_local_recovery {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) {h : Finset V → ℝ}
    (hloc : ∀ (x : V) (A : Finset V), (∀ y : V, adj y x → y ∈ A) → h (insert x A) = h A)
    (x : V) (A : Finset V) (hnbr : ∀ y : V, adj y x → y ∈ A) :
    graphAutAvg adj h (insert x A) = graphAutAvg adj h A := by
  unfold graphAutAvg
  congr 1
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Finset.image_insert]
  refine hloc (σ.1 x) (A.image σ.1) (fun z hz => ?_)
  have hpre : adj (σ.1⁻¹ z) x := by
    rw [← σ.2 (σ.1⁻¹ z) x]
    simpa using hz
  exact Finset.mem_image.mpr ⟨σ.1⁻¹ z, hnbr _ hpre, by simp⟩

lemma graphAutAvg_sum_singletons {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (h : Finset V → ℝ) :
    ∑ v : V, graphAutAvg adj h {v} = ∑ v : V, h {v} := by
  unfold graphAutAvg
  rw [← Finset.sum_div, Finset.sum_comm]
  have hinner : ∀ σ : GraphAut adj, ∑ v : V, h (({v} : Finset V).image σ.1) = ∑ v : V, h {v} := by
    intro σ
    have h1 : ∀ v : V, ({v} : Finset V).image σ.1 = {σ.1 v} := fun v => by simp
    simp_rw [h1]
    exact Fintype.sum_equiv σ.1 (fun v => h {σ.1 v}) (fun v => h {v}) (fun _ => rfl)
  simp_rw [hinner]
  have hne : (Fintype.card (GraphAut adj) : ℝ) ≠ 0 := ne_of_gt (graphAut_card_pos adj)
  simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]

lemma graphAutAvg_singleton_eq_of_map {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (h : Finset V → ℝ) {u v : V} (σ : GraphAut adj) (huv : σ.1 u = v) :
    graphAutAvg adj h {u} = graphAutAvg adj h {v} := by
  have h1 : ({u} : Finset V).image σ.1 = {v} := by simp [huv]
  rw [← h1]
  exact (graphAutAvg_invariant adj h σ {u}).symm

end GraphAutEngine

/-! ## Section 2: Complete Pure-Axiom Clebsch Nonlinear Abelian Rigidity (`ClebschRigidity.md`) -/

section ClebschRigidity

/-- Subset of `Fin 16` specified by a 16-bit natural number bitmask (using `Nat.div`/`Nat.mod`
for instantaneous pure-kernel `decide` evaluation). -/
def clebschMask (m : ℕ) : Finset (Fin 16) :=
  Finset.univ.filter (fun i : Fin 16 => (m / 2 ^ i.val) % 2 = 1)

/-- Affine map on `Fin 16` sending basis bits `1, 2, 4, 8` to `b0, b1, b2, b3` and shifting by `o`. -/
def clebschAffMap (o b0 b1 b2 b3 : Fin 16) (x : Fin 16) : Fin 16 :=
  xor16 o (xor16 (if x.val % 2 = 1 then b0 else 0)
    (xor16 (if (x.val / 2) % 2 = 1 then b1 else 0)
      (xor16 (if (x.val / 4) % 2 = 1 then b2 else 0)
        (if (x.val / 8) % 2 = 1 then b3 else 0))))

/-- **Theorem 2a (Codex's 18-Term Clebsch Star Entropy Certificate — Pure-Axiom Lean 4):**
For ANY polymatroid `h : Finset (Fin 16) → ℝ` with unit marginals `h (insert x A) ≤ h A + R`
and local neighbor recovery on the Clebsch graph (`N(x) ⊆ A → h (insert x A) = h A`),
`h Finset.univ ≤ 5 * R + graphAutAvg clebschAdj h {0, 1, 2, 4, 8}`! -/
theorem clebsch_star_entropy_bound
    (h : Finset (Fin 16) → ℝ) (R : ℝ)
    (hh : IsPolymatroid h)
    (hunit : ∀ (x : Fin 16) (A : Finset (Fin 16)), h (insert x A) ≤ h A + R)
    (hloc : ∀ (x : Fin 16) (A : Finset (Fin 16)),
      (∀ y : Fin 16, clebschAdj y x → y ∈ A) → h (insert x A) = h A) :
    h Finset.univ ≤ 5 * R + graphAutAvg clebschAdj h (clebschMask 0x0117) := by
  let ha := graphAutAvg clebschAdj h
  have hha_poly : IsPolymatroid ha := graphAutAvg_isPolymatroid clebschAdj hh
  have hha_unit : ∀ (x : Fin 16) (A : Finset (Fin 16)), ha (insert x A) ≤ ha A + R :=
    graphAutAvg_unit_marginal clebschAdj hunit
  have hha_loc : ∀ (x : Fin 16) (A : Finset (Fin 16)),
      (∀ y : Fin 16, clebschAdj y x → y ∈ A) → ha (insert x A) = ha A :=
    graphAutAvg_local_recovery clebschAdj hloc
  -- Helper for unit-marginal step between bitmasks
  have ustep : ∀ (m m' : ℕ) (x : Fin 16), insert x (clebschMask m) = clebschMask m' →
      ha (clebschMask m') ≤ ha (clebschMask m) + R := fun m m' x h => by
    rw [← h]; exact hha_unit x (clebschMask m)
  -- Helper for local-recovery step between bitmasks
  have lstep : ∀ (m m' : ℕ) (x : Fin 16), insert x (clebschMask m) = clebschMask m' →
      (∀ y : Fin 16, clebschAdj y x → y ∈ clebschMask m) →
      ha (clebschMask m') = ha (clebschMask m) := fun m m' x h hn => by
    rw [← h]; exact hha_loc x (clebschMask m) hn
  -- Helper for submodular diamond between bitmasks: h(S) + h(Sxy) ≤ h(Sx) + h(Sy)
  have sstep : ∀ (m mx my mxy : ℕ),
      clebschMask mx ∪ clebschMask my = clebschMask mxy →
      clebschMask mx ∩ clebschMask my = clebschMask m →
      ha (clebschMask mxy) + ha (clebschMask m) ≤ ha (clebschMask mx) + ha (clebschMask my) :=
    fun m mx my mxy hu hi => by
      rw [← hu, ← hi]; exact hha_poly.submod (clebschMask mx) (clebschMask my)
  -- Row 1: 5 unit-marginal inequalities
  have u1 := ustep 0x0117 0x0197 7 (by decide)
  have u2 := ustep 0x0197 0x0397 9 (by decide)
  have u3 := ustep 0x035e 0x835e 15 (by decide)
  have u4 := ustep 0x036b 0x076b 10 (by decide)
  have u5 := ustep 0x067f 0x867f 15 (by decide)
  -- Row 2: 6 local-recovery equalities
  have l1 := lstep 0x169b 0x179b 8 (by decide) (by decide)
  have l2 := lstep 0x16af 0x17af 8 (by decide) (by decide)
  have l3 := lstep 0x16bf 0x17bf 8 (by decide) (by decide)
  have l4 := lstep 0x6bff 0x6fff 10 (by decide) (by decide)
  have l5 := lstep 0x6fff 0x7fff 12 (by decide) (by decide)
  have l6 := lstep 0x7fff 0xffff 15 (by decide) (by decide)
  -- Row 3: 7 submodularity inequalities
  have s1 := sstep 0x035e 0x435e 0x235e 0x635e (by decide) (by decide)
  have s2 := sstep 0x067b 0x467b 0x077b 0x477b (by decide) (by decide)
  have s3 := sstep 0x067f 0x267f 0x077f 0x277f (by decide) (by decide)
  have s4 := sstep 0x077b 0x477b 0x07fb 0x47fb (by decide) (by decide)
  have s5 := sstep 0x077f 0x477f 0x277f 0x677f (by decide) (by decide)
  have s6 := sstep 0x07bf 0x17bf 0x07ff 0x17ff (by decide) (by decide)
  have s7 := sstep 0x07ff 0x87ff 0x17ff 0x97ff (by decide) (by decide)
  -- 12 explicit Clebsch automorphism orbit equalities
  have m1 : ha (clebschMask 0x0397) = ha (clebschMask 0x036b) :=
    graphAutAvg_eq_of_map clebschAdj h _ _ (clebschAffMap 1 1 2 4 8) (by decide) (by decide) (by decide)
  have m2 : ha (clebschMask 0x076b) = ha (clebschMask 0x435e) :=
    graphAutAvg_eq_of_map clebschAdj h _ _ (clebschAffMap 14 8 2 4 15) (by decide) (by decide) (by decide)
  have m3 : ha (clebschMask 0x067b) = ha (clebschMask 0x235e) :=
    graphAutAvg_eq_of_map clebschAdj h _ _ (clebschAffMap 13 4 1 15 8) (by decide) (by decide) (by decide)
  have m4 : ha (clebschMask 0x07bf) = ha (clebschMask 0x07fb) :=
    graphAutAvg_eq_of_map clebschAdj h _ _ (clebschAffMap 7 2 1 4 15) (by decide) (by decide) (by decide)
  have m5 : ha (clebschMask 0x835e) = ha (clebschMask 0x169b) :=
    graphAutAvg_eq_of_map clebschAdj h _ _ (clebschAffMap 8 4 8 1 15) (by decide) (by decide) (by decide)
  have m6 : ha (clebschMask 0x635e) = ha (clebschMask 0x16af) :=
    graphAutAvg_eq_of_map clebschAdj h _ _ (clebschAffMap 13 8 15 1 4) (by decide) (by decide) (by decide)
  have m7 : ha (clebschMask 0x867f) = ha (clebschMask 0x16bf) :=
    graphAutAvg_eq_of_map clebschAdj h _ _ (clebschAffMap 1 2 4 1 15) (by decide) (by decide) (by decide)
  have m8 : ha (clebschMask 0x179b) = ha (clebschMask 0x467b) :=
    graphAutAvg_eq_of_map clebschAdj h _ _ (clebschAffMap 5 1 2 15 4) (by decide) (by decide) (by decide)
  have m9 : ha (clebschMask 0x17af) = ha (clebschMask 0x267f) :=
    graphAutAvg_eq_of_map clebschAdj h _ _ (clebschAffMap 0 1 4 8 2) (by decide) (by decide) (by decide)
  have m10 : ha (clebschMask 0x47fb) = ha (clebschMask 0x477f) :=
    graphAutAvg_eq_of_map clebschAdj h _ _ (clebschAffMap 5 4 2 1 15) (by decide) (by decide) (by decide)
  have m11 : ha (clebschMask 0x677f) = ha (clebschMask 0x87ff) :=
    graphAutAvg_eq_of_map clebschAdj h _ _ (clebschAffMap 8 8 15 1 2) (by decide) (by decide) (by decide)
  have m12 : ha (clebschMask 0x97ff) = ha (clebschMask 0x6bff) :=
    graphAutAvg_eq_of_map clebschAdj h _ _ (clebschAffMap 1 1 2 4 8) (by decide) (by decide) (by decide)
  have huniv : clebschMask 0xffff = Finset.univ := by decide
  have hfull : ha (clebschMask 0xffff) = h Finset.univ := by
    rw [huniv]; exact graphAutAvg_univ clebschAdj h
  linarith

/-- General Shannon-entropy polymatroid lemma: for ANY finite distribution `P : FinDist Ω` and
any family of random variables `X : ∀ v : V, Ω → S`, the subset entropy
`A ↦ P.H (restrictX X A)` is a polymatroid satisfying unit-marginal and singleton-subadditivity
bounds. -/
lemma rvRestrictEntropy_isPolymatroid
    {V S Ω : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype Ω] [DecidableEq Ω]
    (P : FinDist Ω) (X : ∀ _ : V, Ω → S) :
    let h : Finset V → ℝ := fun A => P.H (restrictX X A)
    IsPolymatroid h ∧
    (∀ (x : V) (A : Finset V), h (insert x A) ≤ h A + P.H (X x)) ∧
    (∀ (x : V) (A : Finset V), h (insert x A) ≤ h A + Real.log (Fintype.card S : ℝ)) ∧
    (∀ (x : V), h {x} = P.H (X x)) := by
  classical
  let h : Finset V → ℝ := fun A => P.H (restrictX X A)
  have hempty : h ∅ = 0 := by
    dsimp only [h]
    have hle : P.H (restrictX X ∅) ≤ Real.log (Fintype.card (∀ _ : (∅ : Finset V), S) : ℝ) :=
      H_le_log_card P (restrictX X ∅)
    have hcard1 : Fintype.card (∀ _ : (∅ : Finset V), S) = 1 := by simp
    rw [hcard1] at hle
    simp only [Nat.cast_one, Real.log_one] at hle
    exact le_antisymm hle (FinDist.H_nonneg P _)
  have hmono : ∀ {A B : Finset V}, A ⊆ B → h A ≤ h B := fun {A B} hAB => by
    dsimp only [h]
    let proj : (∀ _ : B, S) → (∀ _ : A, S) := fun f ⟨v, hv⟩ => f ⟨v, hAB hv⟩
    have hcomp : restrictX X A = proj ∘ restrictX X B := rfl
    rw [hcomp]
    exact H_comp_le P (restrictX X B) proj
  have hsubmod : ∀ A B : Finset V, h (A ∪ B) + h (A ∩ B) ≤ h A + h B := fun A B => by
    dsimp only [h]
    have hcmi : 0 ≤ P.CMI (restrictX X (A \ B)) (restrictX X (B \ A)) (restrictX X (A ∩ B)) :=
      FinDist.CMI_nonneg P _ _ _
    unfold FinDist.CMI FinDist.H_cond at hcmi
    have hA_eq : P.H (fun ω => (restrictX X (A \ B) ω, restrictX X (A ∩ B) ω)) =
        P.H (restrictX X A) := by
      let eA : ((∀ _ : (A \ B : Finset V), S) × (∀ _ : (A ∩ B : Finset V), S)) ≃
          (∀ _ : A, S) :=
        { toFun := fun p ⟨v, hv⟩ =>
            if hB : v ∈ B then p.2 ⟨v, Finset.mem_inter.mpr ⟨hv, hB⟩⟩
            else p.1 ⟨v, Finset.mem_sdiff.mpr ⟨hv, hB⟩⟩
          invFun := fun f =>
            (fun ⟨v, hv⟩ => f ⟨v, (Finset.mem_sdiff.mp hv).1⟩,
             fun ⟨v, hv⟩ => f ⟨v, (Finset.mem_inter.mp hv).1⟩)
          left_inv := fun ⟨f1, f2⟩ => by
            apply Prod.ext
            · funext ⟨v, hv⟩; simp [(Finset.mem_sdiff.mp hv).2]
            · funext ⟨v, hv⟩; simp [(Finset.mem_inter.mp hv).2]
          right_inv := fun f => by
            funext ⟨v, hv⟩; by_cases hB : v ∈ B <;> simp [hB] }
      have hcomp : restrictX X A =
          eA ∘ (fun ω => (restrictX X (A \ B) ω, restrictX X (A ∩ B) ω)) := by
        funext ω ⟨v, hv⟩; by_cases hB : v ∈ B <;> simp [eA, restrictX, hB]
      rw [hcomp]; exact (FinDist.H_comp_injective P _ eA eA.injective).symm
    have hB_eq : P.H (fun ω => (restrictX X (B \ A) ω, restrictX X (A ∩ B) ω)) =
        P.H (restrictX X B) := by
      let eB : ((∀ _ : (B \ A : Finset V), S) × (∀ _ : (A ∩ B : Finset V), S)) ≃
          (∀ _ : B, S) :=
        { toFun := fun p ⟨v, hv⟩ =>
            if hA : v ∈ A then p.2 ⟨v, Finset.mem_inter.mpr ⟨hA, hv⟩⟩
            else p.1 ⟨v, Finset.mem_sdiff.mpr ⟨hv, hA⟩⟩
          invFun := fun f =>
            (fun ⟨v, hv⟩ => f ⟨v, (Finset.mem_sdiff.mp hv).1⟩,
             fun ⟨v, hv⟩ => f ⟨v, (Finset.mem_inter.mp hv).2⟩)
          left_inv := fun ⟨f1, f2⟩ => by
            apply Prod.ext
            · funext ⟨v, hv⟩; simp [(Finset.mem_sdiff.mp hv).2]
            · funext ⟨v, hv⟩; simp [(Finset.mem_inter.mp hv).1]
          right_inv := fun f => by
            funext ⟨v, hv⟩; by_cases hA : v ∈ A <;> simp [hA] }
      have hcomp : restrictX X B =
          eB ∘ (fun ω => (restrictX X (B \ A) ω, restrictX X (A ∩ B) ω)) := by
        funext ω ⟨v, hv⟩; by_cases hA : v ∈ A <;> simp [eB, restrictX, hA]
      rw [hcomp]; exact (FinDist.H_comp_injective P _ eB eB.injective).symm
    have hU_eq : P.H (fun ω => (restrictX X (A \ B) ω,
        (restrictX X (B \ A) ω, restrictX X (A ∩ B) ω))) =
        P.H (restrictX X (A ∪ B)) := by
      let eU : ((∀ _ : (A \ B : Finset V), S) ×
          ((∀ _ : (B \ A : Finset V), S) × (∀ _ : (A ∩ B : Finset V), S))) ≃
          (∀ _ : (A ∪ B : Finset V), S) :=
        { toFun := fun p ⟨v, hv⟩ =>
            if hA : v ∈ A then
              if hB : v ∈ B then p.2.2 ⟨v, Finset.mem_inter.mpr ⟨hA, hB⟩⟩
              else p.1 ⟨v, Finset.mem_sdiff.mpr ⟨hA, hB⟩⟩
            else p.2.1 ⟨v, Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hv).resolve_left hA, hA⟩⟩
          invFun := fun f =>
            (fun ⟨v, hv⟩ => f ⟨v, Finset.mem_union_left B (Finset.mem_sdiff.mp hv).1⟩,
             (fun ⟨v, hv⟩ => f ⟨v, Finset.mem_union_right A (Finset.mem_sdiff.mp hv).1⟩,
              fun ⟨v, hv⟩ => f ⟨v, Finset.mem_union_left B (Finset.mem_inter.mp hv).1⟩))
          left_inv := fun ⟨f1, ⟨f2, f3⟩⟩ => by
            apply Prod.ext
            · funext ⟨v, hv⟩; simp [(Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2]
            · apply Prod.ext
              · funext ⟨v, hv⟩; simp [(Finset.mem_sdiff.mp hv).2]
              · funext ⟨v, hv⟩; simp [(Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2]
          right_inv := fun f => by
            funext ⟨v, hv⟩; by_cases hA : v ∈ A <;> by_cases hB : v ∈ B <;> simp [hA, hB] }
      have hcomp : restrictX X (A ∪ B) =
          eU ∘ (fun ω => (restrictX X (A \ B) ω,
            (restrictX X (B \ A) ω, restrictX X (A ∩ B) ω))) := by
        funext ω ⟨v, hv⟩; by_cases hA : v ∈ A <;> by_cases hB : v ∈ B <;> simp [eU, restrictX, hA, hB]
      rw [hcomp]; exact (FinDist.H_comp_injective P _ eU eU.injective).symm
    linarith
  have hstep : ∀ (x : V) (A : Finset V), h (insert x A) ≤ h A + P.H (X x) := by
    intro x A
    dsimp only [h]
    let φ : S × (∀ _ : A, S) → (∀ _ : (insert x A : Finset V), S) := fun p ⟨v, hv⟩ =>
      if hvx : v = x then p.1
      else p.2 ⟨v, (Finset.mem_insert.mp hv).resolve_left hvx⟩
    have hcomp : restrictX X (insert x A) = φ ∘ (fun ω => (X x ω, restrictX X A ω)) := by
      funext ω ⟨v, hv⟩
      by_cases hvx : v = x
      · subst hvx; simp [φ, restrictX]
      · simp [φ, hvx, restrictX]
    have hcomp_le : P.H (restrictX X (insert x A)) ≤ P.H (fun ω => (X x ω, restrictX X A ω)) := by
      rw [hcomp]; exact H_comp_le P _ φ
    have hmi : 0 ≤ P.MI (X x) (restrictX X A) := FinDist.MI_nonneg P (X x) (restrictX X A)
    unfold FinDist.MI at hmi
    linarith
  have hunit : ∀ (x : V) (A : Finset V), h (insert x A) ≤ h A + Real.log (Fintype.card S : ℝ) := by
    intro x A
    have h1 := hstep x A
    have h2 : P.H (X x) ≤ Real.log (Fintype.card S : ℝ) := H_le_log_card P (X x)
    linarith
  have hsing : ∀ x : V, h {x} = P.H (X x) := by
    intro x
    dsimp only [h]
    let e : S ≃ (∀ _ : ({x} : Finset V), S) :=
      { toFun := fun s _ => s
        invFun := fun f => f ⟨x, Finset.mem_singleton_self x⟩
        left_inv := fun _ => rfl
        right_inv := fun f => by
          funext ⟨v, hv⟩
          have hvx : v = x := Finset.mem_singleton.mp hv
          subst hvx; rfl }
    have hcomp : restrictX X {x} = e ∘ X x := by
      funext ω ⟨v, hv⟩
      have hvx : v = x := Finset.mem_singleton.mp hv
      subst hvx; rfl
    rw [hcomp]
    exact FinDist.H_comp_injective P (X x) e e.injective
  exact ⟨⟨hempty, @hmono, hsubmod⟩, hstep, hunit, hsing⟩

/-- On the uniform distribution over a nonempty code `C ⊆ (V → S)`, `P.H (restrictX X univ) = log |C|`. -/
lemma uniformCode_entropy_univ
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (C : Finset (V → S)) [Nonempty {c // c ∈ C}] :
    let P : FinDist {c // c ∈ C} := uniformFinDist {c // c ∈ C}
    let X : ∀ _ : V, {c // c ∈ C} → S := fun v c => c.1 v
    P.H (restrictX X Finset.univ) = Real.log (C.card : ℝ) := by
  classical
  dsimp only
  let P : FinDist {c // c ∈ C} := uniformFinDist {c // c ∈ C}
  let X : ∀ _ : V, {c // c ∈ C} → S := fun v c => c.1 v
  have hinj : Function.Injective (restrictX X (Finset.univ : Finset V)) := by
    intro c1 c2 heq
    apply Subtype.ext; funext v
    exact congrFun heq ⟨v, Finset.mem_univ v⟩
  have hcomp : restrictX X (Finset.univ : Finset V) = restrictX X Finset.univ ∘ id := rfl
  have h1 : P.H (restrictX X Finset.univ) = P.H id := by
    rw [hcomp]
    exact FinDist.H_comp_injective P id (restrictX X Finset.univ) hinj
  have hid : P.H id = P.ent := by
    unfold FinDist.H FinDist.ent
    refine Finset.sum_congr rfl (fun ω _ => congrArg Real.negMulLog ?_)
    simp [FinDist.map]
  rw [h1, hid, ent_uniformFinDist, Fintype.card_coe]

/-- Local recovery of a coordinate from its neighbors forces zero conditional entropy under ANY
distribution `P : FinDist Ω` whose support satisfies the recovery property! -/
lemma rvRestrictEntropy_local_recovery
    {V S Ω : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype Ω] [DecidableEq Ω]
    (adj : V → V → Prop) (P : FinDist Ω) (X : ∀ _ : V, Ω → S)
    (hrec : ∀ x : V, ∀ ω₁ ω₂ : Ω, P.p ω₁ ≠ 0 → P.p ω₂ ≠ 0 →
      (∀ y : V, adj y x → X y ω₁ = X y ω₂) → X x ω₁ = X x ω₂) :
    ∀ (x : V) (A : Finset V), (∀ y : V, adj y x → y ∈ A) →
      P.H (restrictX X (insert x A)) = P.H (restrictX X A) := by
  classical
  intro x A hnbr
  let proj : (∀ _ : (insert x A : Finset V), S) → (∀ _ : A, S) :=
    fun f ⟨v, hv⟩ => f ⟨v, Finset.mem_insert_of_mem hv⟩
  have hge : P.H (restrictX X A) ≤ P.H (restrictX X (insert x A)) := by
    have hcomp : restrictX X A = proj ∘ restrictX X (insert x A) := rfl
    rw [hcomp]; exact H_comp_le P _ proj
  let dec : (∀ _ : A, S) → S := fun t =>
    if h : ∃ ω : Ω, P.p ω ≠ 0 ∧ restrictX X A ω = t then X x h.choose else Classical.arbitrary S
  let lift : (∀ _ : A, S) → (∀ _ : (insert x A : Finset V), S) := fun t ⟨v, hv⟩ =>
    if hvx : v = x then dec t else t ⟨v, (Finset.mem_insert.mp hv).resolve_left hvx⟩
  have hlift_supp : ∀ ω : Ω, P.p ω ≠ 0 →
      lift (restrictX X A ω) = restrictX X (insert x A) ω := by
    intro ω hω
    funext ⟨v, hv⟩
    by_cases hvx : v = x
    · subst hvx
      have hex : ∃ ω' : Ω, P.p ω' ≠ 0 ∧ restrictX X A ω' = restrictX X A ω := ⟨ω, hω, rfl⟩
      simp only [lift, dec, hex, ↓reduceDIte, restrictX]
      refine hrec v hex.choose ω hex.choose_spec.1 hω (fun y hy => ?_)
      exact congrFun hex.choose_spec.2 ⟨y, hnbr y hy⟩
    · simp [lift, hvx, restrictX]
  have heq : P.H (restrictX X (insert x A)) = P.H (lift ∘ restrictX X A) := by
    unfold FinDist.H FinDist.ent
    refine Finset.sum_congr rfl (fun t _ => congrArg Real.negMulLog ?_)
    simp only [FinDist.map]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    by_cases hω : P.p ω = 0
    · simp [hω]
    · simp [hlift_supp ω hω]
  have hle : P.H (restrictX X (insert x A)) ≤ P.H (restrictX X A) := by
    rw [heq]; exact H_comp_le P (restrictX X A) lift
  exact le_antisymm hle hge

/-- Key finite-entropy rigidity lemma: if `P.H (restrictX X A) = |A| * log |S|` (for ANY finite
distribution `P`), then `restrictX X A` is SURJECTIVE onto `A → S`! -/
lemma restrictX_surjective_of_H_eq_card_mul_log
    {V S Ω : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype Ω] [DecidableEq Ω]
    (P : FinDist Ω) (X : ∀ _ : V, Ω → S) (A : Finset V)
    (hH : P.H (restrictX X A) = (A.card : ℝ) * Real.log (Fintype.card S : ℝ)) :
    Function.Surjective (restrictX X A) := by
  classical
  let img := (Finset.univ : Finset Ω).image (restrictX X A)
  have hne_Ω : Nonempty Ω := by
    by_contra h
    have _ : IsEmpty Ω := not_nonempty_iff.mp h
    have h0 : ∑ ω : Ω, P.p ω = 0 := by simp
    linarith [P.sum_one]
  have hne_img : img.Nonempty := Finset.univ_nonempty.image _
  let Q := P.map (restrictX X A)
  have hQ_supp : ∀ y, y ∉ img → Q.p y = 0 := by
    intro y hy
    simp only [Q, FinDist.map]
    refine Finset.sum_eq_zero (fun ω _ => ?_)
    split_ifs with heq
    · exact absurd (Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, heq⟩) hy
    · rfl
  let Qsub : FinDist {y // y ∈ img} :=
    { p := fun y => Q.p y.1
      nonneg := fun y => Q.nonneg y.1
      sum_one := by
        have h1 : ∑ y : {y // y ∈ img}, Q.p y.1 = ∑ y ∈ img, Q.p y := Finset.sum_coe_sort img Q.p
        rw [h1]
        have h2 : ∑ y ∈ img, Q.p y = ∑ y : ∀ _ : A, S, Q.p y :=
          Finset.sum_subset (Finset.subset_univ img) (fun y _ hy => hQ_supp y hy)
        rw [h2, Q.sum_one] }
  have hH_eq : P.H (restrictX X A) = Qsub.ent := by
    change Q.ent = Qsub.ent
    unfold FinDist.ent
    have h1 : ∑ y : {y // y ∈ img}, Real.negMulLog (Q.p y.1) =
        ∑ y ∈ img, Real.negMulLog (Q.p y) :=
      Finset.sum_coe_sort img (fun y => Real.negMulLog (Q.p y))
    rw [h1]
    symm
    refine Finset.sum_subset (Finset.subset_univ img) (fun y _ hy => ?_)
    rw [hQ_supp y hy, Real.negMulLog_zero]
  let _ : Nonempty {y // y ∈ img} := ⟨⟨hne_img.choose, hne_img.choose_spec⟩⟩
  have hle_img : P.H (restrictX X A) ≤ Real.log (img.card : ℝ) := by
    rw [hH_eq]
    have := ent_le_log_card Qsub
    rwa [Fintype.card_coe] at this
  have hcard_eq : (Fintype.card (∀ _ : A, S) : ℝ) = (Fintype.card S : ℝ) ^ A.card := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    push_cast; rfl
  have hlog_full : (A.card : ℝ) * Real.log (Fintype.card S : ℝ) =
      Real.log (Fintype.card (∀ _ : A, S) : ℝ) := by
    rw [hcard_eq, Real.log_pow]
  have himg_pos : (0 : ℝ) < (img.card : ℝ) := by exact_mod_cast hne_img.card_pos
  have hfull_pos : (0 : ℝ) < (Fintype.card (∀ _ : A, S) : ℝ) := by
    rw [hcard_eq]
    have : (0 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos (α := S)
    positivity
  have hcard_ge : (Fintype.card (∀ _ : A, S) : ℝ) ≤ (img.card : ℝ) := by
    rw [← Real.log_le_log_iff hfull_pos himg_pos]
    linarith
  have hcard_ge_nat : Fintype.card (∀ _ : A, S) ≤ img.card := by exact_mod_cast hcard_ge
  have himg_eq_univ : img = Finset.univ :=
    Finset.eq_univ_of_card img (le_antisymm (Finset.card_le_univ img) hcard_ge_nat)
  intro y
  have hy : y ∈ img := by rw [himg_eq_univ]; exact Finset.mem_univ y
  rcases Finset.mem_image.mp hy with ⟨ω, _, hω⟩
  exact ⟨ω, hω⟩

lemma clebschStep_xor_inj (v : Fin 16) (j1 j2 : Fin 5)
    (h : xor16 v (clebschStep j1) = xor16 v (clebschStep j2)) : j1 = j2 := by
  revert v j1 j2 h; decide

lemma clebschStep_xor_ne (v : Fin 16) (j : Fin 5) : xor16 v (clebschStep j) ≠ v := by
  revert v j; decide

lemma clebschAdj_iff_exists_step (v y : Fin 16) :
    clebschAdj y v ↔ ∃ j : Fin 5, xor16 v (clebschStep j) = y := by
  revert v y; decide

lemma clebsch_star_orbit_img (v : Fin 16) (k : Fin 5) :
    (clebschMask 0x0117).image (clebschAut (v, ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩)) =
      insert v ((Finset.univ.erase k).image (fun j : Fin 5 => xor16 v (clebschStep j))) := by
  revert v k; decide

lemma clebsch_nbrs_card (v : Fin 16) :
    (Finset.univ.image (fun j : Fin 5 => xor16 v (clebschStep j))).card = 5 := by
  revert v; decide

lemma clebsch_star_sub_closedNbr (v : Fin 16) :
    (clebschMask 0x0117).image (clebschAut (v, 0)) ⊆
      insert v (Finset.univ.image (fun j : Fin 5 => xor16 v (clebschStep j))) := by
  revert v; decide

/-- **Theorem 2b (Optimal Clebsch Codes Force Exact 5-ary Quasigroup Local Decoders):**
For ANY finite alphabet `S` and ANY storage code `C ⊆ (Fin 16 → S)` achieving the optimal size
`C.card = (Fintype.card S) ^ 10`, there exists a family of 5-ary local decoders
`f : Fin 16 → (Fin 5 → S) → S` (uniquely determined on `C` by surjectivity onto every `N(v)`) such that:
1. `∀ c ∈ C, ∀ v, f v (fun k => c (xor16 v (clebschStep k))) = c v`;
2. Every `f v` is a 5-ary quasigroup (`IsQuasigroupOp (f v)`);
3. Every closed-star-minus-leaf `{v} ∪ (N(v) \ {u})` and every neighborhood `N(v)` realizes ALL
   `|S|^5` tuples in `C`! -/
theorem clebsch_optimal_code_is_quasigroup
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (C : Finset (Fin 16 → S))
    (hrec : ∀ x : Fin 16, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
      (∀ y : Fin 16, clebschAdj y x → c₁ y = c₂ y) → c₁ x = c₂ x)
    (hopt : C.card = (Fintype.card S) ^ 10) :
    ∃ f : Fin 16 → (Fin 5 → S) → S,
      (∀ v : Fin 16, IsQuasigroupOp (f v)) ∧
      (∀ c ∈ C, ∀ v : Fin 16, f v (fun k => c (xor16 v (clebschStep k))) = c v) ∧
      (∀ (v : Fin 16) (k : Fin 5) (val : S) (nbrs : Fin 5 → S),
        ∃ c ∈ C, c v = val ∧ ∀ j : Fin 5, j ≠ k → c (xor16 v (clebschStep j)) = nbrs j) := by
  classical
  have hS_pos : 0 < Fintype.card S := Fintype.card_pos
  have hC_pos : 0 < C.card := by rw [hopt]; positivity
  have hC_ne : C.Nonempty := Finset.card_pos.mp hC_pos
  let _ : Nonempty {c // c ∈ C} := ⟨⟨hC_ne.choose, hC_ne.choose_spec⟩⟩
  let P : FinDist {c // c ∈ C} := uniformFinDist {c // c ∈ C}
  let X : ∀ _ : Fin 16, {c // c ∈ C} → S := fun v c => c.1 v
  let h : Finset (Fin 16) → ℝ := fun A => P.H (restrictX X A)
  obtain ⟨hh_poly, _, hh_unit, _⟩ := rvRestrictEntropy_isPolymatroid P X
  have hh_univ : h Finset.univ = Real.log (C.card : ℝ) := uniformCode_entropy_univ C
  have hh_loc : ∀ (x : Fin 16) (A : Finset (Fin 16)),
      (∀ y : Fin 16, clebschAdj y x → y ∈ A) → h (insert x A) = h A :=
    rvRestrictEntropy_local_recovery clebschAdj P X
      (fun x c1 c2 _ _ hn => hrec x c1.1 c1.2 c2.1 c2.2 hn)
  have hstar := clebsch_star_entropy_bound h (Real.log (Fintype.card S : ℝ)) hh_poly hh_unit hh_loc
  have hfull : h Finset.univ = 10 * Real.log (Fintype.card S : ℝ) := by
    rw [hh_univ, hopt, Nat.cast_pow, Real.log_pow]
    norm_num
  have hcard_L : (clebschMask 0x0117).card = 5 := by decide
  have hterm_le : ∀ σ : GraphAut clebschAdj,
      h ((clebschMask 0x0117).image σ.1) ≤ 5 * Real.log (Fintype.card S : ℝ) := by
    intro σ
    have hcard_im : ((clebschMask 0x0117).image σ.1).card = 5 := by
      rw [Finset.card_image_of_injective _ σ.1.injective, hcard_L]
    have h1 := H_le_log_card P (restrictX X ((clebschMask 0x0117).image σ.1))
    have h2 : Fintype.card (∀ _ : ((clebschMask 0x0117).image σ.1), S) = (Fintype.card S) ^ 5 := by
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hcard_im]
    rw [h2, Nat.cast_pow, Real.log_pow] at h1
    simpa [h] using h1
  have havg_ge : 5 * Real.log (Fintype.card S : ℝ) ≤
      graphAutAvg clebschAdj h (clebschMask 0x0117) := by linarith
  have hsum_ge : (Fintype.card (GraphAut clebschAdj) : ℝ) * (5 * Real.log (Fintype.card S : ℝ)) ≤
      ∑ σ : GraphAut clebschAdj, h ((clebschMask 0x0117).image σ.1) := by
    unfold graphAutAvg at havg_ge
    rwa [le_div_iff₀ (graphAut_card_pos clebschAdj), mul_comm] at havg_ge
  have hterm_eq : ∀ σ : GraphAut clebschAdj,
      h ((clebschMask 0x0117).image σ.1) = 5 * Real.log (Fintype.card S : ℝ) := by
    intro σ
    by_contra hne
    have hlt : h ((clebschMask 0x0117).image σ.1) < 5 * Real.log (Fintype.card S : ℝ) :=
      lt_of_le_of_ne (hterm_le σ) hne
    have hsum_lt : ∑ τ : GraphAut clebschAdj, h ((clebschMask 0x0117).image τ.1) <
        ∑ _τ : GraphAut clebschAdj, (5 * Real.log (Fintype.card S : ℝ)) :=
      Finset.sum_lt_sum (fun τ _ => hterm_le τ) ⟨σ, Finset.mem_univ σ, hlt⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
    linarith
  have hstar_surj : ∀ (v : Fin 16) (k : Fin 5) (val : S) (nbrs : Fin 5 → S),
      ∃ c ∈ C, c v = val ∧ ∀ j : Fin 5, j ≠ k → c (xor16 v (clebschStep j)) = nbrs j := by
    intro v k val nbrs
    let k' : Fin 5 := ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
    let σ : GraphAut clebschAdj :=
      mkGraphAut (clebschAut (v, k')) (clebschAut_bijective (v, k')).1 (clebschAut_adj (v, k'))
    have hσ_im : (clebschMask 0x0117).image σ.1 =
        insert v ((Finset.univ.erase k).image (fun j : Fin 5 => xor16 v (clebschStep j))) := by
      have h1 : (clebschMask 0x0117).image σ.1 = (clebschMask 0x0117).image (clebschAut (v, k')) :=
        Finset.image_congr (fun _ _ => rfl)
      rw [h1]
      exact clebsch_star_orbit_img v k
    have hH5 : P.H (restrictX X ((clebschMask 0x0117).image σ.1)) =
        (((clebschMask 0x0117).image σ.1).card : ℝ) * Real.log (Fintype.card S : ℝ) := by
      rw [Finset.card_image_of_injective _ σ.1.injective, hcard_L]
      simpa [h] using hterm_eq σ
    have hsurj := restrictX_surjective_of_H_eq_card_mul_log P X _ hH5
    let A := (clebschMask 0x0117).image σ.1
    let target : ∀ _ : A, S := fun ⟨w, _⟩ =>
      if _h1 : w = v then val
      else if h2 : ∃ j : Fin 5, xor16 v (clebschStep j) = w then nbrs h2.choose else val
    obtain ⟨c, hc⟩ := hsurj target
    refine ⟨c.1, c.2, ?_, ?_⟩
    · have hvA : v ∈ A := by dsimp only [A]; rw [hσ_im]; exact Finset.mem_insert_self v _
      have h1 := congrFun hc ⟨v, hvA⟩
      simpa [restrictX, X, target] using h1
    · intro j hjk
      have hjA : xor16 v (clebschStep j) ∈ A := by
        dsimp only [A]; rw [hσ_im]
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩, rfl⟩)
      have h1 := congrFun hc ⟨xor16 v (clebschStep j), hjA⟩
      have hex : ∃ j' : Fin 5, xor16 v (clebschStep j') = xor16 v (clebschStep j) := ⟨j, rfl⟩
      have hch : hex.choose = j := clebschStep_xor_inj v hex.choose j hex.choose_spec
      simp only [restrictX, X, target, clebschStep_xor_ne v j, ↓reduceDIte, hex, hch] at h1
      exact h1
  have hnbr_surj : ∀ (v : Fin 16) (nbrs : Fin 5 → S),
      ∃ c ∈ C, ∀ j : Fin 5, c (xor16 v (clebschStep j)) = nbrs j := by
    intro v nbrs
    let Nv : Finset (Fin 16) := Finset.univ.image (fun j : Fin 5 => xor16 v (clebschStep j))
    have hNv_card : Nv.card = 5 := clebsch_nbrs_card v
    have hL_sub : (clebschMask 0x0117).image (clebschAut (v, 0)) ⊆ insert v Nv :=
      clebsch_star_sub_closedNbr v
    have hNv_rec : h (insert v Nv) = h Nv := by
      refine hh_loc v Nv (fun y hy => ?_)
      rcases (clebschAdj_iff_exists_step v y).mp hy with ⟨j, rfl⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    let σ0 : GraphAut clebschAdj :=
      mkGraphAut (clebschAut (v, 0)) (clebschAut_bijective (v, 0)).1 (clebschAut_adj (v, 0))
    have hσ0_im : (clebschMask 0x0117).image σ0.1 = (clebschMask 0x0117).image (clebschAut (v, 0)) :=
      Finset.image_congr (fun _ _ => rfl)
    have hge5 : 5 * Real.log (Fintype.card S : ℝ) ≤ h Nv := by
      rw [← hNv_rec, ← hterm_eq σ0, hσ0_im]
      exact hh_poly.mono hL_sub
    have hle5 : h Nv ≤ 5 * Real.log (Fintype.card S : ℝ) := by
      have h1 := H_le_log_card P (restrictX X Nv)
      have h2 : Fintype.card (∀ _ : Nv, S) = (Fintype.card S) ^ 5 := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hNv_card]
      rw [h2, Nat.cast_pow, Real.log_pow] at h1
      simpa [h] using h1
    have hH5 : P.H (restrictX X Nv) = (Nv.card : ℝ) * Real.log (Fintype.card S : ℝ) := by
      rw [hNv_card]; exact le_antisymm hle5 hge5
    have hsurj := restrictX_surjective_of_H_eq_card_mul_log P X Nv hH5
    let target : ∀ _ : Nv, S := fun ⟨w, hw⟩ =>
      nbrs (Finset.mem_image.mp hw).choose
    obtain ⟨c, hc⟩ := hsurj target
    refine ⟨c.1, c.2, fun j => ?_⟩
    have hjN : xor16 v (clebschStep j) ∈ Nv := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have h1 := congrFun hc ⟨xor16 v (clebschStep j), hjN⟩
    have hch : (Finset.mem_image.mp hjN).choose = j :=
      clebschStep_xor_inj v _ j (Finset.mem_image.mp hjN).choose_spec.2
    simp only [restrictX, X, target] at h1
    rwa [hch] at h1
  let f : Fin 16 → (Fin 5 → S) → S := fun v nbrs => (hnbr_surj v nbrs).choose v
  have hf_rec : ∀ c ∈ C, ∀ v : Fin 16, f v (fun k => c (xor16 v (clebschStep k))) = c v := by
    intro c hc v
    dsimp only [f]
    have hspec := (hnbr_surj v (fun k => c (xor16 v (clebschStep k)))).choose_spec
    refine hrec v _ hspec.1 c hc (fun y hy => ?_)
    rcases (clebschAdj_iff_exists_step v y).mp hy with ⟨j, rfl⟩
    exact hspec.2 j
  have hf_q : ∀ v : Fin 16, IsQuasigroupOp (f v) := by
    intro v k ctx
    have hsurj_k : Function.Surjective (fun x : S => f v (Function.update ctx k x)) := by
      intro val
      obtain ⟨c, hc, hcv, hcnbr⟩ := hstar_surj v k val ctx
      refine ⟨c (xor16 v (clebschStep k)), ?_⟩
      have hupd : Function.update ctx k (c (xor16 v (clebschStep k))) =
          fun j => c (xor16 v (clebschStep j)) := by
        funext j
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk, hcnbr j hjk]
      dsimp only
      rw [hupd, hf_rec c hc v, hcv]
    exact ⟨Finite.injective_iff_surjective.mpr hsurj_k, hsurj_k⟩
  exact ⟨f, hf_q, hf_rec, hstar_surj⟩

instance : Std.Associative xor16 := ⟨xor16_assoc⟩
instance : Std.Commutative xor16 := ⟨xor16_comm⟩

lemma xor16_zero_right (x : Fin 16) : xor16 x 0 = x := by revert x; decide
lemma xor16_cancel_right (x y : Fin 16) : xor16 (xor16 x y) y = x := by revert x y; decide
lemma xor16_cancel_left (x y : Fin 16) : xor16 x (xor16 x y) = y := by revert x y; decide

/-- Sum (XOR) of all five distinct Clebsch steps in any order is `0`. -/
lemma clebsch_five_steps_xor (p : Equiv.Perm (Fin 5)) :
    xor16 (clebschStep (p 0)) (xor16 (clebschStep (p 1))
      (xor16 (clebschStep (p 2)) (xor16 (clebschStep (p 3)) (clebschStep (p 4))))) = 0 := by
  -- Use `Finset.fold xor16 0 clebschStep` invariance under `p`!
  have hfold_id : (Finset.univ : Finset (Fin 5)).fold xor16 0 clebschStep =
      xor16 (clebschStep 0) (xor16 (clebschStep 1)
        (xor16 (clebschStep 2) (xor16 (clebschStep 3) (clebschStep 4)))) := by
    decide
  have hfold_p : (Finset.univ : Finset (Fin 5)).fold xor16 0 (fun i => clebschStep (p i)) =
      xor16 (clebschStep (p 0)) (xor16 (clebschStep (p 1))
        (xor16 (clebschStep (p 2)) (xor16 (clebschStep (p 3)) (clebschStep (p 4))))) := by
    have huniv : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
    rw [huniv]
    simp only [Finset.fold_insert (by decide : (0 : Fin 5) ∉ ({1, 2, 3, 4} : Finset (Fin 5))),
      Finset.fold_insert (by decide : (1 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5))),
      Finset.fold_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
      Finset.fold_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))),
      Finset.fold_singleton, xor16_zero_right]
  have hfold_eq : (Finset.univ : Finset (Fin 5)).fold xor16 0 (fun i => clebschStep (p i)) =
      (Finset.univ : Finset (Fin 5)).fold xor16 0 clebschStep := by
    have himg : (Finset.univ : Finset (Fin 5)).image p = Finset.univ := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨p.symm i, p.apply_symm_apply i⟩
    conv_rhs => rw [← himg]
    rw [Finset.fold_image (fun x _ y _ h => p.injective h)]
    rfl
  have hzero : xor16 (clebschStep 0) (xor16 (clebschStep 1)
      (xor16 (clebschStep 2) (xor16 (clebschStep 3) (clebschStep 4)))) = 0 := by decide
  rw [← hfold_p, hfold_eq, hfold_id, hzero]

/-- Any nonempty subset of at most 4 Clebsch steps has nonzero XOR (linear independence over `F_2`). -/
lemma clebsch_subset_xor_zero (s : Finset (Fin 5)) (hs : s.card ≤ 4)
    (h : s.fold xor16 0 clebschStep = 0) : s = ∅ := by
  revert s hs h; decide

/-- Affine automorphism `L_{O,p} : Fin 16 → Fin 16` sending `0 ↦ O` and `clebschStep i ↦ clebschStep (p i)`. -/
def clebschPermAut (O : Fin 16) (p : Equiv.Perm (Fin 5)) (x : Fin 16) : Fin 16 :=
  clebschAffMap O (clebschStep (p 0)) (clebschStep (p 1)) (clebschStep (p 2)) (clebschStep (p 3)) x

lemma clebschAffMap_xor (o b0 b1 b2 b3 x y : Fin 16) :
    clebschAffMap o b0 b1 b2 b3 (xor16 x y) =
      xor16 (clebschAffMap 0 b0 b1 b2 b3 x) (clebschAffMap o b0 b1 b2 b3 y) := by
  have hbit : ∀ (a b : Fin 16) (k : Fin 4),
      ((xor16 a b).val / 2 ^ k.val) % 2 = 1 ↔
        (((a.val / 2 ^ k.val) % 2 = 1) ≠ ((b.val / 2 ^ k.val) % 2 = 1)) := by decide
  have hite : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (b : Fin 16),
      (if P ≠ Q then b else 0) = xor16 (if P then b else 0) (if Q then b else 0) := by
    intro P Q _ _ b
    by_cases hP : P <;> by_cases hQ : Q <;>
      simp [hP, hQ, xor16_self, xor16_zero_left, xor16_zero_right]
  have h0 : (xor16 x y).val % 2 = 1 ↔ (x.val % 2 = 1) ≠ (y.val % 2 = 1) := by
    simpa using hbit x y 0
  have h1 : ((xor16 x y).val / 2) % 2 = 1 ↔ ((x.val / 2) % 2 = 1) ≠ ((y.val / 2) % 2 = 1) := by
    simpa using hbit x y 1
  have h2 : ((xor16 x y).val / 4) % 2 = 1 ↔ ((x.val / 4) % 2 = 1) ≠ ((y.val / 4) % 2 = 1) := by
    simpa using hbit x y 2
  have h3 : ((xor16 x y).val / 8) % 2 = 1 ↔ ((x.val / 8) % 2 = 1) ≠ ((y.val / 8) % 2 = 1) := by
    simpa using hbit x y 3
  dsimp only [clebschAffMap]
  simp only [h0, h1, h2, h3, hite, xor16_zero_left]
  ac_rfl

lemma clebschPermAut_xor (O : Fin 16) (p : Equiv.Perm (Fin 5)) (x y : Fin 16) :
    clebschPermAut O p (xor16 x y) = xor16 (clebschPermAut 0 p x) (clebschPermAut O p y) :=
  clebschAffMap_xor O _ _ _ _ x y

lemma clebschPermAut_zero_step (p : Equiv.Perm (Fin 5)) (i : Fin 5) :
    clebschPermAut 0 p (clebschStep i) = clebschStep (p i) := by
  fin_cases i
  · simp [clebschPermAut, clebschAffMap, clebschStep, xor16_zero_left, xor16_zero_right]
  · simp [clebschPermAut, clebschAffMap, clebschStep, xor16_zero_left, xor16_zero_right]
  · simp [clebschPermAut, clebschAffMap, clebschStep, xor16_zero_left, xor16_zero_right]
  · simp [clebschPermAut, clebschAffMap, clebschStep, xor16_zero_left]
  · simp only [clebschPermAut, clebschAffMap, clebschStep, Nat.reduceMod,
      Nat.reduceDiv, ↓reduceIte, xor16_zero_left]
    have hsum := clebsch_five_steps_xor p
    have h1 : xor16 (xor16 (clebschStep (p 0)) (xor16 (clebschStep (p 1))
        (xor16 (clebschStep (p 2)) (clebschStep (p 3))))) (clebschStep (p 4)) = 0 := by
      calc _ = xor16 (clebschStep (p 0)) (xor16 (clebschStep (p 1))
            (xor16 (clebschStep (p 2)) (xor16 (clebschStep (p 3)) (clebschStep (p 4))))) := by ac_rfl
        _ = 0 := hsum
    calc xor16 (clebschStep (p 0)) (xor16 (clebschStep (p 1))
          (xor16 (clebschStep (p 2)) (clebschStep (p 3))))
        = xor16 (xor16 (clebschStep (p 0)) (xor16 (clebschStep (p 1))
            (xor16 (clebschStep (p 2)) (clebschStep (p 3))))) 0 := (xor16_zero_right _).symm
      _ = xor16 (xor16 (clebschStep (p 0)) (xor16 (clebschStep (p 1))
            (xor16 (clebschStep (p 2)) (clebschStep (p 3)))))
            (xor16 (clebschStep (p 4)) (clebschStep (p 4))) := by rw [xor16_self]
      _ = xor16 (xor16 (xor16 (clebschStep (p 0)) (xor16 (clebschStep (p 1))
            (xor16 (clebschStep (p 2)) (clebschStep (p 3))))) (clebschStep (p 4)))
            (clebschStep (p 4)) := by ac_rfl
      _ = clebschStep (p 4) := by rw [h1, xor16_zero_left]

lemma clebschPermAut_bijective (O : Fin 16) (p : Equiv.Perm (Fin 5)) :
    Function.Bijective (clebschPermAut O p) := by
  have hinj : Function.Injective (clebschPermAut O p) := by
    intro x y hxy
    have hdiff : clebschPermAut 0 p (xor16 x y) = 0 := by
      have h1 := clebschPermAut_xor O p (xor16 x y) y
      rw [xor16_cancel_right] at h1
      -- `h1`: `clebschPermAut O p x = xor16 (clebschPermAut 0 p (xor16 x y)) (clebschPermAut O p y)`
      rw [hxy] at h1
      calc clebschPermAut 0 p (xor16 x y)
          = xor16 (xor16 (clebschPermAut 0 p (xor16 x y)) (clebschPermAut O p y))
              (clebschPermAut O p y) := (xor16_cancel_right _ _).symm
        _ = xor16 (clebschPermAut O p y) (clebschPermAut O p y) := by rw [← h1]
        _ = 0 := xor16_self _
    -- Let `z = xor16 x y`; show `z = 0` using `clebsch_subset_xor_zero`!
    let z := xor16 x y
    let S : Finset (Fin 5) :=
      (Finset.univ.filter (fun i : Fin 4 => (z.val / 2 ^ i.val) % 2 = 1)).image
        (fun i : Fin 4 => p ⟨i.val, by omega⟩)
    have hS_le : S.card ≤ 4 := by
      calc S.card ≤ (Finset.univ.filter (fun i : Fin 4 => (z.val / 2 ^ i.val) % 2 = 1)).card :=
            Finset.card_image_le
        _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_univ _
        _ = 4 := by decide
    have hS_fold : S.fold xor16 0 clebschStep = clebschPermAut 0 p z := by
      have hinj_p : Function.Injective (fun i : Fin 4 => p ⟨i.val, by omega⟩) := by
        intro a b hab
        have h1 := congrArg Fin.val (p.injective hab)
        exact Fin.ext h1
      rw [Finset.fold_image (fun a _ b _ h => hinj_p h)]
      -- Expand fold over filtered `Fin 4` = `{0, 1, 2, 3}`!
      have hfold4 : ∀ (P : Fin 4 → Prop) [DecidablePred P] (g : Fin 4 → Fin 16),
          (Finset.univ.filter P).fold xor16 0 g =
            xor16 (if P 0 then g 0 else 0)
              (xor16 (if P 1 then g 1 else 0)
                (xor16 (if P 2 then g 2 else 0) (if P 3 then g 3 else 0))) := by
        intro P _ g
        have huniv4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
        have hstep : ∀ (a : Fin 4) (A : Finset (Fin 4)), a ∉ A →
            ((insert a A).filter P).fold xor16 0 g =
              xor16 (if P a then g a else 0) ((A.filter P).fold xor16 0 g) := by
          intro a A ha
          rw [Finset.filter_insert]
          by_cases hPa : P a
          · have ha' : a ∉ A.filter P := fun h => ha (Finset.mem_filter.mp h).1
            simp [hPa, Finset.fold_insert ha']
          · simp [hPa, xor16_zero_left]
        have h3 : (({3} : Finset (Fin 4)).filter P).fold xor16 0 g = if P 3 then g 3 else 0 := by
          rw [Finset.filter_singleton]; split_ifs <;> simp [xor16_zero_right]
        rw [huniv4,
          hstep 0 {1, 2, 3} (by decide),
          hstep 1 {2, 3} (by decide),
          hstep 2 {3} (by decide),
          h3]
      rw [hfold4]
      simp [clebschPermAut, clebschAffMap, xor16_zero_left]
    have hS_empty : S = ∅ := clebsch_subset_xor_zero S hS_le (hS_fold.trans hdiff)
    have hz_bits : ∀ i : Fin 4, (z.val / 2 ^ i.val) % 2 ≠ 1 := by
      intro i hi
      have hmem : p ⟨i.val, by omega⟩ ∈ S :=
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
      rw [hS_empty] at hmem
      exact Finset.notMem_empty _ hmem
    have hz0 : z = 0 := by
      have haux : ∀ w : Fin 16,
          (w.val % 2 ≠ 1) → ((w.val / 2) % 2 ≠ 1) → ((w.val / 4) % 2 ≠ 1) →
          ((w.val / 8) % 2 ≠ 1) → w = 0 := by decide
      exact haux z (by simpa using hz_bits 0) (by simpa using hz_bits 1)
        (by simpa using hz_bits 2) (by simpa using hz_bits 3)
    calc x = xor16 z y := (xor16_cancel_right x y).symm
      _ = xor16 0 y := by rw [hz0]
      _ = y := xor16_zero_left y
  exact Finite.injective_iff_bijective.mp hinj

/-- The 10 free coordinates `{O, J0, J1, J2, x0, y0, x1, y1, x2, y2}` in Codex's frame
(`ClebschRigidity.md` §2) relative to origin `O : Fin 16` and generator permutation
`p : Equiv.Perm (Fin 5)`. -/
def clebschFrame10 (O : Fin 16) (p : Equiv.Perm (Fin 5)) (i : Fin 10) : Fin 16 :=
  let s : Fin 5 → Fin 16 := fun k => clebschStep (p k)
  match i.val with
  | 0 => O
  | 1 => xor16 (xor16 O (s 1)) (s 2) -- J0 = BC
  | 2 => xor16 (xor16 O (s 0)) (s 2) -- J1 = AC
  | 3 => xor16 (xor16 O (s 0)) (s 1) -- J2 = AB
  | 4 => xor16 (xor16 O (s 0)) (s 3) -- x0 = AD
  | 5 => xor16 (xor16 O (s 0)) (s 4) -- y0 = AE
  | 6 => xor16 (xor16 O (s 1)) (s 3) -- x1 = BD
  | 7 => xor16 (xor16 O (s 1)) (s 4) -- y1 = BE
  | 8 => xor16 (xor16 O (s 2)) (s 3) -- x2 = CD
  | _ => xor16 (xor16 O (s 2)) (s 4) -- y2 = CE

lemma clebschFrame10_eq_permAut (O : Fin 16) (p : Equiv.Perm (Fin 5)) (i : Fin 10) :
    clebschFrame10 O p i = clebschPermAut O p (clebschFrame10 0 (Equiv.refl (Fin 5)) i) := by
  have h0 : clebschPermAut O p 0 = O := by
    simp [clebschPermAut, clebschAffMap, xor16_zero_right]
  have hpair : ∀ a b : Fin 5,
      clebschPermAut O p (xor16 (xor16 0 (clebschStep a)) (clebschStep b)) =
        xor16 (xor16 O (clebschStep (p a))) (clebschStep (p b)) := by
    intro a b
    rw [xor16_zero_left, clebschPermAut_xor, clebschPermAut_zero_step]
    have hb : clebschPermAut O p (clebschStep b) = xor16 O (clebschStep (p b)) := by
      have h := clebschPermAut_xor O p (clebschStep b) 0
      rw [xor16_zero_right, clebschPermAut_zero_step, h0] at h
      rw [h, xor16_comm]
    rw [hb]; ac_rfl
  fin_cases i
  · exact h0.symm
  · exact (hpair 1 2).symm
  · exact (hpair 0 2).symm
  · exact (hpair 0 1).symm
  · exact (hpair 0 3).symm
  · exact (hpair 0 4).symm
  · exact (hpair 1 3).symm
  · exact (hpair 1 4).symm
  · exact (hpair 2 3).symm
  · exact (hpair 2 4).symm

/-- Pairwise distinctness of the 10 vertices in `clebschFrame10 O p`. -/
lemma clebschFrame10_injective (O : Fin 16) (p : Equiv.Perm (Fin 5)) :
    Function.Injective (clebschFrame10 O p) := by
  intro i j hij
  rw [clebschFrame10_eq_permAut O p i, clebschFrame10_eq_permAut O p j] at hij
  have h1 := (clebschPermAut_bijective O p).1 hij
  have h0 : Function.Injective (clebschFrame10 0 (Equiv.refl (Fin 5))) := by decide
  exact h0 h1

/-- Helper: XOR of two distinct steps cancels against the other three steps. -/
lemma clebsch_three_eq_two (p : Equiv.Perm (Fin 5)) (O : Fin 16) :
    xor16 (xor16 (xor16 O (clebschStep (p 1))) (clebschStep (p 2))) (clebschStep (p 0)) =
      xor16 (xor16 O (clebschStep (p 3))) (clebschStep (p 4)) ∧
    xor16 (xor16 (xor16 O (clebschStep (p 1))) (clebschStep (p 2))) (clebschStep (p 3)) =
      xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 4)) ∧
    xor16 (xor16 (xor16 O (clebschStep (p 1))) (clebschStep (p 2))) (clebschStep (p 4)) =
      xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 3)) ∧
    xor16 (xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 2))) (clebschStep (p 1)) =
      xor16 (xor16 O (clebschStep (p 3))) (clebschStep (p 4)) ∧
    xor16 (xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 2))) (clebschStep (p 3)) =
      xor16 (xor16 O (clebschStep (p 1))) (clebschStep (p 4)) ∧
    xor16 (xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 2))) (clebschStep (p 4)) =
      xor16 (xor16 O (clebschStep (p 1))) (clebschStep (p 3)) := by
  have hsum := clebsch_five_steps_xor p
  have hcancel : ∀ x y : Fin 16, xor16 x y = 0 → x = y := by
    intro x y hxy
    calc x = xor16 x 0 := (xor16_zero_right x).symm
      _ = xor16 x (xor16 x y) := by rw [hxy]
      _ = y := xor16_cancel_left x y
  have h012 : xor16 (xor16 (clebschStep (p 1)) (clebschStep (p 2))) (clebschStep (p 0)) =
      xor16 (clebschStep (p 3)) (clebschStep (p 4)) := hcancel _ _ (by
    calc _ = xor16 (clebschStep (p 0)) (xor16 (clebschStep (p 1))
          (xor16 (clebschStep (p 2)) (xor16 (clebschStep (p 3)) (clebschStep (p 4))))) := by ac_rfl
      _ = 0 := hsum)
  have h123 : xor16 (xor16 (clebschStep (p 1)) (clebschStep (p 2))) (clebschStep (p 3)) =
      xor16 (clebschStep (p 0)) (clebschStep (p 4)) := hcancel _ _ (by
    calc _ = xor16 (clebschStep (p 0)) (xor16 (clebschStep (p 1))
          (xor16 (clebschStep (p 2)) (xor16 (clebschStep (p 3)) (clebschStep (p 4))))) := by ac_rfl
      _ = 0 := hsum)
  have h124 : xor16 (xor16 (clebschStep (p 1)) (clebschStep (p 2))) (clebschStep (p 4)) =
      xor16 (clebschStep (p 0)) (clebschStep (p 3)) := hcancel _ _ (by
    calc _ = xor16 (clebschStep (p 0)) (xor16 (clebschStep (p 1))
          (xor16 (clebschStep (p 2)) (xor16 (clebschStep (p 3)) (clebschStep (p 4))))) := by ac_rfl
      _ = 0 := hsum)
  have h021 : xor16 (xor16 (clebschStep (p 0)) (clebschStep (p 2))) (clebschStep (p 1)) =
      xor16 (clebschStep (p 3)) (clebschStep (p 4)) := by
    calc _ = xor16 (xor16 (clebschStep (p 1)) (clebschStep (p 2))) (clebschStep (p 0)) := by ac_rfl
      _ = _ := h012
  have h023 : xor16 (xor16 (clebschStep (p 0)) (clebschStep (p 2))) (clebschStep (p 3)) =
      xor16 (clebschStep (p 1)) (clebschStep (p 4)) := hcancel _ _ (by
    calc _ = xor16 (clebschStep (p 0)) (xor16 (clebschStep (p 1))
          (xor16 (clebschStep (p 2)) (xor16 (clebschStep (p 3)) (clebschStep (p 4))))) := by ac_rfl
      _ = 0 := hsum)
  have h024 : xor16 (xor16 (clebschStep (p 0)) (clebschStep (p 2))) (clebschStep (p 4)) =
      xor16 (clebschStep (p 1)) (clebschStep (p 3)) := hcancel _ _ (by
    calc _ = xor16 (clebschStep (p 0)) (xor16 (clebschStep (p 1))
          (xor16 (clebschStep (p 2)) (xor16 (clebschStep (p 3)) (clebschStep (p 4))))) := by ac_rfl
      _ = 0 := hsum)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc _ = xor16 O (xor16 (xor16 (clebschStep (p 1)) (clebschStep (p 2))) (clebschStep (p 0))) := by ac_rfl
      _ = xor16 O (xor16 (clebschStep (p 3)) (clebschStep (p 4))) := by rw [h012]
      _ = _ := by ac_rfl
  · calc _ = xor16 O (xor16 (xor16 (clebschStep (p 1)) (clebschStep (p 2))) (clebschStep (p 3))) := by ac_rfl
      _ = xor16 O (xor16 (clebschStep (p 0)) (clebschStep (p 4))) := by rw [h123]
      _ = _ := by ac_rfl
  · calc _ = xor16 O (xor16 (xor16 (clebschStep (p 1)) (clebschStep (p 2))) (clebschStep (p 4))) := by ac_rfl
      _ = xor16 O (xor16 (clebschStep (p 0)) (clebschStep (p 3))) := by rw [h124]
      _ = _ := by ac_rfl
  · calc _ = xor16 O (xor16 (xor16 (clebschStep (p 0)) (clebschStep (p 2))) (clebschStep (p 1))) := by ac_rfl
      _ = xor16 O (xor16 (clebschStep (p 3)) (clebschStep (p 4))) := by rw [h021]
      _ = _ := by ac_rfl
  · calc _ = xor16 O (xor16 (xor16 (clebschStep (p 0)) (clebschStep (p 2))) (clebschStep (p 3))) := by ac_rfl
      _ = xor16 O (xor16 (clebschStep (p 1)) (clebschStep (p 4))) := by rw [h023]
      _ = _ := by ac_rfl
  · calc _ = xor16 O (xor16 (xor16 (clebschStep (p 0)) (clebschStep (p 2))) (clebschStep (p 4))) := by ac_rfl
      _ = xor16 O (xor16 (clebschStep (p 1)) (clebschStep (p 3))) := by rw [h024]
      _ = _ := by ac_rfl

/-- The 16 Clebsch vertices are completely covered by `{clebschFrame10 O p i} ∪ {T0, T1, T2, P, D, E}`. -/
lemma clebsch_frame_cover (O : Fin 16) (p : Equiv.Perm (Fin 5)) (v : Fin 16) :
    (∃ i : Fin 10, clebschFrame10 O p i = v) ∨
    v = xor16 O (clebschStep (p 0)) ∨ v = xor16 O (clebschStep (p 1)) ∨
    v = xor16 O (clebschStep (p 2)) ∨ v = xor16 (xor16 O (clebschStep (p 3))) (clebschStep (p 4)) ∨
    v = xor16 O (clebschStep (p 3)) ∨ v = xor16 O (clebschStep (p 4)) := by
  obtain ⟨u, rfl⟩ := (clebschPermAut_bijective O p).2 v
  have h0 : clebschPermAut O p 0 = O := by
    simp [clebschPermAut, clebschAffMap, xor16_zero_right]
  have hsingle : ∀ a : Fin 5, clebschPermAut O p (clebschStep a) = xor16 O (clebschStep (p a)) := by
    intro a
    have h := clebschPermAut_xor O p (clebschStep a) 0
    rw [xor16_zero_right, clebschPermAut_zero_step, h0] at h
    rw [h, xor16_comm]
  have hpair34 : clebschPermAut O p (xor16 (clebschStep 3) (clebschStep 4)) =
      xor16 (xor16 O (clebschStep (p 3))) (clebschStep (p 4)) := by
    rw [clebschPermAut_xor, clebschPermAut_zero_step, hsingle 4]; ac_rfl
  have hbase : ∀ w : Fin 16,
      (∃ i : Fin 10, clebschFrame10 0 (Equiv.refl (Fin 5)) i = w) ∨
      w = clebschStep 0 ∨ w = clebschStep 1 ∨ w = clebschStep 2 ∨
      w = xor16 (clebschStep 3) (clebschStep 4) ∨ w = clebschStep 3 ∨ w = clebschStep 4 := by
    decide
  rcases hbase u with ⟨i, hi⟩ | rfl | rfl | rfl | rfl | rfl | rfl
  · left; exact ⟨i, by rw [clebschFrame10_eq_permAut, hi]⟩
  · right; left; exact hsingle 0
  · right; right; left; exact hsingle 1
  · right; right; right; left; exact hsingle 2
  · right; right; right; right; left; exact hpair34
  · right; right; right; right; right; left; exact hsingle 3
  · right; right; right; right; right; right; exact hsingle 4

/-- **10-Free-Coordinate Injectivity (`ClebschRigidity.md` §2 & `SharpGap.md` §3):**
For ANY Clebsch storage code `C` (of ANY size!) with 5-ary quasigroup decoders `f`, ANY origin
`O : Fin 16`, and ANY generator permutation `p : Equiv.Perm (Fin 5)`, restricting codewords to the
10 coordinates `clebschFrame10 O p` is INJECTIVE `{c // c ∈ C} ↪ (Fin 10 → S)`. -/
lemma clebsch_frame_free10_injective
    {S : Type*} [Fintype S] [DecidableEq S]
    (C : Finset (Fin 16 → S))
    (f : Fin 16 → (Fin 5 → S) → S)
    (hf_q : ∀ v : Fin 16, IsQuasigroupOp (f v))
    (hf_rec : ∀ c ∈ C, ∀ v : Fin 16, f v (fun k => c (xor16 v (clebschStep k))) = c v)
    (O : Fin 16) (p : Equiv.Perm (Fin 5)) :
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
    rw [← hf_rec c1.1 c1.2 v, ← hf_rec c2.1 c2.2 v]
    congr 1; funext k
    have hk := hnbr (p.symm k)
    simpa [s] using hk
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
    have hJ0_eq : f J0 (fun k => c1.1 (xor16 J0 (clebschStep k))) =
        f J0 (fun k => c2.1 (xor16 J0 (clebschStep k))) := by
      rw [hf_rec c1.1 c1.2 J0, hf_rec c2.1 c2.2 J0]
      exact hf10 1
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
        have heq : xor16 J0 (s 2) = T1 := xor16_cancel_right _ _
        rw [heq]; exact hT1
      · change c1.1 (xor16 J0 (s 3)) = c2.1 (xor16 J0 (s 3))
        have heq : xor16 J0 (s 3) = clebschFrame10 O p 5 := h123.2.1
        rw [heq]; exact hf10 5
      · change c1.1 (xor16 J0 (s 4)) = c2.1 (xor16 J0 (s 4))
        have heq : xor16 J0 (s 4) = clebschFrame10 O p 4 := h123.2.2.1
        rw [heq]; exact hf10 4
    have hupd : (fun k => c2.1 (xor16 J0 (clebschStep k))) =
        Function.update (fun k => c1.1 (xor16 J0 (clebschStep k))) (p 0) (c2.1 P) := by
      funext k
      by_cases hk : k = p 0
      · subst hk; simp [hJ0_p0]
      · simp [hk, hother k hk]
    have hupd1 : (fun k => c1.1 (xor16 J0 (clebschStep k))) =
        Function.update (fun k => c1.1 (xor16 J0 (clebschStep k))) (p 0) (c1.1 P) := by
      funext k
      by_cases hk : k = p 0
      · subst hk; simp [hJ0_p0]
      · simp [hk]
    conv_lhs at hJ0_eq => rw [hupd1]
    conv_rhs at hJ0_eq => rw [hupd]
    exact (hf_q J0 (p 0) _).1 hJ0_eq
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

/-- **Key 10-Free-Coordinate Bijection (`ClebschRigidity.md` §2):**
For ANY optimal Clebsch code `C` (`|C| = |S|^10`) with 5-ary quasigroup decoders `f`, ANY origin
`O : Fin 16`, and ANY generator permutation `p : Equiv.Perm (Fin 5)`, restricting codewords to the
10 coordinates `clebschFrame10 O p` is a BIJECTION `{c // c ∈ C} ≃ (Fin 10 → S)`. -/
lemma clebsch_frame_free10
    {S : Type*} [Fintype S] [DecidableEq S]
    (C : Finset (Fin 16 → S))
    (f : Fin 16 → (Fin 5 → S) → S)
    (hf_q : ∀ v : Fin 16, IsQuasigroupOp (f v))
    (hf_rec : ∀ c ∈ C, ∀ v : Fin 16, f v (fun k => c (xor16 v (clebschStep k))) = c v)
    (hopt : C.card = (Fintype.card S) ^ 10)
    (O : Fin 16) (p : Equiv.Perm (Fin 5)) :
    Function.Bijective (fun c : {c // c ∈ C} => fun i : Fin 10 => c.1 (clebschFrame10 O p i)) := by
  have hinj := clebsch_frame_free10_injective C f hf_q hf_rec O p
  have hcard : Fintype.card {c // c ∈ C} = Fintype.card (Fin 10 → S) := by
    rw [Fintype.card_coe, hopt, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- Bijection between the 5-cube `Fin 5 → Bool` and the bipartite double cover `Bool × Fin 16`
of the Clebsch graph (`false` = row/center vertex, `true` = column/input vertex). -/
def cubeParity (x : Fin 5 → Bool) : Bool :=
  xor (x 0) (xor (x 1) (xor (x 2) (xor (x 3) (x 4))))

def cubeToClebsch (x : Fin 5 → Bool) : Fin 16 :=
  xor16 (if x 0 then clebschStep 0 else 0)
    (xor16 (if x 1 then clebschStep 1 else 0)
      (xor16 (if x 2 then clebschStep 2 else 0)
        (xor16 (if x 3 then clebschStep 3 else 0)
          (if x 4 then clebschStep 4 else 0))))

lemma cubeParity_toggleBit (x : Fin 5 → Bool) (k : Fin 5) :
    cubeParity (toggleBit x k) = !cubeParity x := by
  revert x k; decide

lemma cubeToClebsch_toggleBit (x : Fin 5 → Bool) (k : Fin 5) :
    cubeToClebsch (toggleBit x k) = xor16 (cubeToClebsch x) (clebschStep k) := by
  revert x k; decide

lemma cubeDoubleCover_bijective :
    Function.Bijective (fun x : Fin 5 → Bool => (cubeParity x, cubeToClebsch x)) := by
  have hinj : Function.Injective (fun x : Fin 5 → Bool => (cubeParity x, cubeToClebsch x)) := by
    decide
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by decide⟩

/-- Universe-polymorphic cardinality `|clebschGroupCode G| = |G|^10` for ANY finite abelian group `G`. -/
lemma clebschGroupCode_card_exact
    (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    (clebschGroupCode G).card = (Fintype.card G) ^ 10 := by
  have hinj : Function.Injective (clebschGroupLift (G := G)) := by
    intro u v huv
    funext i
    fin_cases i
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
  have hge : (Fintype.card G) ^ 10 ≤ (clebschGroupCode G).card := by
    have hsub : (Finset.univ : Finset (Fin 10 → G)).image (clebschGroupLift (G := G)) ⊆
        clebschGroupCode G := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨u, _, rfl⟩
      exact hmem u
    have hcard_img :
        ((Finset.univ : Finset (Fin 10 → G)).image (clebschGroupLift (G := G))).card =
          (Fintype.card G) ^ 10 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← hcard_img]
    exact Finset.card_le_card hsub
  have hle : (clebschGroupCode G).card ≤ (Fintype.card G) ^ 10 := by
    refine clebsch_storage_code_card_le (clebschGroupCode G) (fun x c₁ hc₁ c₂ hc₂ hnbr => ?_)
    have h1 := (Finset.mem_filter.mp hc₁).2 x
    have h2 := (Finset.mem_filter.mp hc₂).2 x
    rw [h1, h2]
    exact Finset.sum_congr rfl (fun y hy => hnbr y (Finset.mem_filter.mp hy).2)
  exact le_antisymm hle hge

lemma clebschStep_xor_val0 (v : Fin 16) :
    xor16 v (clebschStep 0) = ⟨(v.val ^^^ 1) % 16, Nat.mod_lt _ (by omega)⟩ := by revert v; decide
lemma clebschStep_xor_val1 (v : Fin 16) :
    xor16 v (clebschStep 1) = ⟨(v.val ^^^ 2) % 16, Nat.mod_lt _ (by omega)⟩ := by revert v; decide
lemma clebschStep_xor_val2 (v : Fin 16) :
    xor16 v (clebschStep 2) = ⟨(v.val ^^^ 4) % 16, Nat.mod_lt _ (by omega)⟩ := by revert v; decide
lemma clebschStep_xor_val3 (v : Fin 16) :
    xor16 v (clebschStep 3) = ⟨(v.val ^^^ 8) % 16, Nat.mod_lt _ (by omega)⟩ := by revert v; decide
lemma clebschStep_xor_val4 (v : Fin 16) :
    xor16 v (clebschStep 4) = ⟨(v.val ^^^ 15) % 16, Nat.mod_lt _ (by omega)⟩ := by revert v; decide

/-- Standalone simultaneous-context realization lemma (`ClebschRigidity.md` §2):
for any optimal Clebsch code `C` with quasigroup decoders `f`, any vertex `v`, and any two
distinct step directions `k1 ≠ k2`, both `f v` (in slots `k1, k2`) and `f (v ^ k1 ^ k2)`
(in slots `k2, k1`) have the EXACT SAME context-independent two-input fiber partition! -/
private lemma clebsch_shared_pair_fibers
    {S : Type*} [Fintype S] [DecidableEq S]
    (C : Finset (Fin 16 → S))
    (f : Fin 16 → (Fin 5 → S) → S)
    (hf_q : ∀ v : Fin 16, IsQuasigroupOp (f v))
    (hf_rec : ∀ c ∈ C, ∀ v : Fin 16, f v (fun k => c (xor16 v (clebschStep k))) = c v)
    (hopt : C.card = (Fintype.card S) ^ 10)
    (v : Fin 16) (k1 k2 : Fin 5) (hk12 : k1 ≠ k2) :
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
  classical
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
      _ = xor16 (xor16 (xor16 O (clebschStep (p 3))) (clebschStep (p 4))) (clebschStep (p 0)) := by
            rw [h123.1]
      _ = xor16 (xor16 (xor16 O (clebschStep (p 0))) (clebschStep k1)) (clebschStep k2) := by
            rw [hp3, hp4]; ac_rfl
      _ = w := by rw [hT0_eq]
  have hfree := clebsch_frame_free10 C f hf_q hf_rec hopt O p
  let T1 := xor16 O (s 1)
  let T2 := xor16 O (s 2)
  let P := xor16 (xor16 O (s 3)) (s 4)
  let J1 := clebschFrame10 O p 2
  have hbridge : ∀ (ctxv : Fin 5 → S) (t1 t2 j0 : S) (a b a' b' : S),
      ∃ (c c' : Fin 16 → S), c ∈ C ∧ c' ∈ C ∧
        c v = f v (Function.update (Function.update ctxv k1 a) k2 b) ∧
        c' v = f v (Function.update (Function.update ctxv k1 a') k2 b') ∧
        c w = j0 ∧ c' w = j0 ∧
        c T1 = t1 ∧ c' T1 = t1 ∧ c T2 = t2 ∧ c' T2 = t2 ∧
        c (xor16 v (clebschStep k1)) = a ∧ c (xor16 v (clebschStep k2)) = b ∧
        c' (xor16 v (clebschStep k1)) = a' ∧ c' (xor16 v (clebschStep k2)) = b' ∧
        (c v = c' v ↔ c P = c' P) := by
    intro ctxv t1 t2 j0 a b a' b'
    let vO := ctxv (p 0)
    let vJ2 := ctxv (p 1)
    let vJ1 := ctxv (p 2)
    let vy1 := vO
    let vy2 := vO
    let baseT1 : Fin 5 → S := fun k => match (p.symm k).val with
      | 0 => vJ2 | 1 => vO | 2 => j0 | 3 => vO | _ => vy1
    obtain ⟨vx1, hvx1⟩ := (hf_q T1 (p 3) baseT1).2 t1
    let baseT2 : Fin 5 → S := fun k => match (p.symm k).val with
      | 0 => vJ1 | 1 => j0 | 2 => vO | 3 => vO | _ => vy2
    obtain ⟨vx2, hvx2⟩ := (hf_q T2 (p 3) baseT2).2 t2
    let mk10 : S → S → (Fin 10 → S) := fun u1 u2 i => match i.val with
      | 0 => vO | 1 => j0 | 2 => vJ1 | 3 => vJ2 | 4 => u1 | 5 => u2
      | 6 => vx1 | 7 => vy1 | 8 => vx2 | _ => vy2
    obtain ⟨⟨c, hc⟩, hc10⟩ := hfree.2 (mk10 a b)
    obtain ⟨⟨c', hc'⟩, hc'10⟩ := hfree.2 (mk10 a' b')
    have hc_at : ∀ i : Fin 10, c (clebschFrame10 O p i) = mk10 a b i := fun i => congrFun hc10 i
    have hc'_at : ∀ i : Fin 10, c' (clebschFrame10 O p i) = mk10 a' b' i := fun i => congrFun hc'10 i
    have hv_eval : ∀ (cw : Fin 16 → S) (hcw : cw ∈ C) (u1 u2 : S),
        (∀ i : Fin 10, cw (clebschFrame10 O p i) = mk10 u1 u2 i) →
        cw v = f v (Function.update (Function.update ctxv k1 u1) k2 u2) ∧
        cw T1 = t1 ∧ cw T2 = t2 ∧
        cw (xor16 v (clebschStep k1)) = u1 ∧ cw (xor16 v (clebschStep k2)) = u2 := by
      intro cw hcw u1 u2 hcw10
      have hx0_eq : xor16 v (clebschStep k1) = clebschFrame10 O p 4 := by
        dsimp only [clebschFrame10]; rw [← hT0_eq, hp3]; rfl
      have hy0_eq : xor16 v (clebschStep k2) = clebschFrame10 O p 5 := by
        dsimp only [clebschFrame10]; rw [← hT0_eq, hp4]; rfl
      have hcv : cw v = f v (Function.update (Function.update ctxv k1 u1) k2 u2) := by
        rw [← hf_rec cw hcw v]
        congr 1; funext k
        have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
        rw [hk]
        generalize p.symm k = r
        fin_cases r
        · change cw (xor16 v (clebschStep (p 0))) =
            Function.update (Function.update ctxv k1 u1) k2 u2 (p 0)
          have h0 : xor16 v (clebschStep (p 0)) = clebschFrame10 O p 0 := rfl
          have hne1 : p 0 ≠ k1 := by rw [← hp3]; intro h; exact absurd (p.injective h) (by decide)
          have hne2 : p 0 ≠ k2 := by rw [← hp4]; intro h; exact absurd (p.injective h) (by decide)
          rw [h0, hcw10 0]; simp [mk10, vO, hne1, hne2]
        · change cw (xor16 v (clebschStep (p 1))) =
            Function.update (Function.update ctxv k1 u1) k2 u2 (p 1)
          have h1 : xor16 v (clebschStep (p 1)) = clebschFrame10 O p 3 := by
            dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
          have hne1 : p 1 ≠ k1 := by rw [← hp3]; intro h; exact absurd (p.injective h) (by decide)
          have hne2 : p 1 ≠ k2 := by rw [← hp4]; intro h; exact absurd (p.injective h) (by decide)
          rw [h1, hcw10 3]; simp [mk10, vJ2, hne1, hne2]
        · change cw (xor16 v (clebschStep (p 2))) =
            Function.update (Function.update ctxv k1 u1) k2 u2 (p 2)
          have h2 : xor16 v (clebschStep (p 2)) = clebschFrame10 O p 2 := by
            dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
          have hne1 : p 2 ≠ k1 := by rw [← hp3]; intro h; exact absurd (p.injective h) (by decide)
          have hne2 : p 2 ≠ k2 := by rw [← hp4]; intro h; exact absurd (p.injective h) (by decide)
          rw [h2, hcw10 2]; simp [mk10, vJ1, hne1, hne2]
        · change cw (xor16 v (clebschStep (p 3))) =
            Function.update (Function.update ctxv k1 u1) k2 u2 (p 3)
          rw [hp3, hx0_eq, hcw10 4]; simp [mk10, hk12]
        · change cw (xor16 v (clebschStep (p 4))) =
            Function.update (Function.update ctxv k1 u1) k2 u2 (p 4)
          rw [hp4, hy0_eq, hcw10 5]; simp [mk10]
      have hcT1 : cw T1 = t1 := by
        rw [← hf_rec cw hcw T1, ← hvx1]
        congr 1; funext k
        have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
        rw [hk]
        generalize p.symm k = r
        fin_cases r
        · change cw (xor16 T1 (clebschStep (p 0))) = Function.update baseT1 (p 3) vx1 (p 0)
          have hne : p 0 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
          have heq : xor16 T1 (clebschStep (p 0)) = clebschFrame10 O p 3 := by
            dsimp only [T1, clebschFrame10, s]; ac_rfl
          rw [heq, hcw10 3]; simp [mk10, baseT1, hne]
        · change cw (xor16 T1 (clebschStep (p 1))) = Function.update baseT1 (p 3) vx1 (p 1)
          have hne : p 1 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
          have heq : xor16 T1 (clebschStep (p 1)) = clebschFrame10 O p 0 := xor16_cancel_right _ _
          rw [heq, hcw10 0]; simp [mk10, baseT1, hne]
        · change cw (xor16 T1 (clebschStep (p 2))) = Function.update baseT1 (p 3) vx1 (p 2)
          have hne : p 2 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
          have heq : xor16 T1 (clebschStep (p 2)) = clebschFrame10 O p 1 := rfl
          rw [heq, hcw10 1]; simp [mk10, baseT1, hne]
        · change cw (xor16 T1 (clebschStep (p 3))) = Function.update baseT1 (p 3) vx1 (p 3)
          have heq : xor16 T1 (clebschStep (p 3)) = clebschFrame10 O p 6 := rfl
          rw [heq, hcw10 6]; simp [mk10]
        · change cw (xor16 T1 (clebschStep (p 4))) = Function.update baseT1 (p 3) vx1 (p 4)
          have hne : p 4 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
          have heq : xor16 T1 (clebschStep (p 4)) = clebschFrame10 O p 7 := rfl
          rw [heq, hcw10 7]; simp [mk10, baseT1, hne]
      have hcT2 : cw T2 = t2 := by
        rw [← hf_rec cw hcw T2, ← hvx2]
        congr 1; funext k
        have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
        rw [hk]
        generalize p.symm k = r
        fin_cases r
        · change cw (xor16 T2 (clebschStep (p 0))) = Function.update baseT2 (p 3) vx2 (p 0)
          have hne : p 0 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
          have heq : xor16 T2 (clebschStep (p 0)) = clebschFrame10 O p 2 := by
            dsimp only [T2, clebschFrame10, s]; ac_rfl
          rw [heq, hcw10 2]; simp [mk10, baseT2, hne]
        · change cw (xor16 T2 (clebschStep (p 1))) = Function.update baseT2 (p 3) vx2 (p 1)
          have hne : p 1 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
          have heq : xor16 T2 (clebschStep (p 1)) = clebschFrame10 O p 1 := by
            dsimp only [T2, clebschFrame10, s]; ac_rfl
          rw [heq, hcw10 1]; simp [mk10, baseT2, hne]
        · change cw (xor16 T2 (clebschStep (p 2))) = Function.update baseT2 (p 3) vx2 (p 2)
          have hne : p 2 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
          have heq : xor16 T2 (clebschStep (p 2)) = clebschFrame10 O p 0 := xor16_cancel_right _ _
          rw [heq, hcw10 0]; simp [mk10, baseT2, hne]
        · change cw (xor16 T2 (clebschStep (p 3))) = Function.update baseT2 (p 3) vx2 (p 3)
          have heq : xor16 T2 (clebschStep (p 3)) = clebschFrame10 O p 8 := rfl
          rw [heq, hcw10 8]; simp [mk10]
        · change cw (xor16 T2 (clebschStep (p 4))) = Function.update baseT2 (p 3) vx2 (p 4)
          have hne : p 4 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
          have heq : xor16 T2 (clebschStep (p 4)) = clebschFrame10 O p 9 := rfl
          rw [heq, hcw10 9]; simp [mk10, baseT2, hne]
      exact ⟨hcv, hcT1, hcT2, by rw [hx0_eq, hcw10 4]; rfl, by rw [hy0_eq, hcw10 5]; rfl⟩
    obtain ⟨hcv, hcT1, hcT2, hca, hcb⟩ := hv_eval c hc a b hc_at
    obtain ⟨hc'v, hc'T1, hc'T2, hc'a, hc'b⟩ := hv_eval c' hc' a' b' hc'_at
    have hJ1_iff : c v = c' v ↔ c P = c' P := by
      have hJ1_eq : f J1 (fun k => c (xor16 J1 (clebschStep k))) =
          f J1 (fun k => c' (xor16 J1 (clebschStep k))) := by
        rw [hf_rec c hc J1, hf_rec c' hc' J1, hc_at 2, hc'_at 2]; rfl
      have hJ1_p1 : xor16 J1 (clebschStep (p 1)) = P := h123.2.2.2.1
      have hJ1_p2 : xor16 J1 (clebschStep (p 2)) = v := by
        show xor16 (xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 2))) (clebschStep (p 2)) = v
        rw [xor16_cancel_right, hT0_eq]
      have hJ1_fixed : ∀ k : Fin 5, k ≠ p 1 → k ≠ p 2 →
          c (xor16 J1 (clebschStep k)) = c' (xor16 J1 (clebschStep k)) := by
        intro k hk1 hk2'
        have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
        rw [hk]
        generalize hr : p.symm k = r
        have hr1 : r ≠ 1 := fun h => hk1 (by rw [hk, hr, h])
        have hr2 : r ≠ 2 := fun h => hk2' (by rw [hk, hr, h])
        fin_cases r
        · change c (xor16 J1 (clebschStep (p 0))) = c' (xor16 J1 (clebschStep (p 0)))
          have heq : xor16 J1 (clebschStep (p 0)) = T2 := by
            show xor16 (xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 2))) (clebschStep (p 0)) =
              xor16 O (clebschStep (p 2))
            calc _ = xor16 (xor16 (xor16 O (clebschStep (p 2))) (clebschStep (p 0))) (clebschStep (p 0)) := by ac_rfl
              _ = xor16 O (clebschStep (p 2)) := xor16_cancel_right _ _
          rw [heq, hcT2, hc'T2]
        · exact absurd rfl hr1
        · exact absurd rfl hr2
        · change c (xor16 J1 (clebschStep (p 3))) = c' (xor16 J1 (clebschStep (p 3)))
          have heq : xor16 J1 (clebschStep (p 3)) = clebschFrame10 O p 7 := h123.2.2.2.2.1
          rw [heq, hc_at 7, hc'_at 7]; rfl
        · change c (xor16 J1 (clebschStep (p 4))) = c' (xor16 J1 (clebschStep (p 4)))
          have heq : xor16 J1 (clebschStep (p 4)) = clebschFrame10 O p 6 := h123.2.2.2.2.2
          rw [heq, hc_at 6, hc'_at 6]; rfl
      constructor
      · intro hveq
        have hupd : (fun k => c' (xor16 J1 (clebschStep k))) =
            Function.update (fun k => c (xor16 J1 (clebschStep k))) (p 1) (c' P) := by
          funext k
          by_cases hk1 : k = p 1
          · subst hk1; simp [hJ1_p1]
          · by_cases hk2' : k = p 2
            · subst hk2'; simp [hk1, hJ1_p2, hveq]
            · simp [hk1, hJ1_fixed k hk1 hk2']
        have hupd1 : (fun k => c (xor16 J1 (clebschStep k))) =
            Function.update (fun k => c (xor16 J1 (clebschStep k))) (p 1) (c P) := by
          funext k; by_cases hk1 : k = p 1
          · subst hk1; simp [hJ1_p1]
          · simp [hk1]
        conv_lhs at hJ1_eq => rw [hupd1]
        conv_rhs at hJ1_eq => rw [hupd]
        exact (hf_q J1 (p 1) _).1 hJ1_eq
      · intro hPeq
        have hupd : (fun k => c' (xor16 J1 (clebschStep k))) =
            Function.update (fun k => c (xor16 J1 (clebschStep k))) (p 2) (c' v) := by
          funext k
          by_cases hk2' : k = p 2
          · subst hk2'; simp [hJ1_p2]
          · by_cases hk1 : k = p 1
            · subst hk1; simp [hk2', hJ1_p1, hPeq]
            · simp [hk2', hJ1_fixed k hk1 hk2']
        have hupd1 : (fun k => c (xor16 J1 (clebschStep k))) =
            Function.update (fun k => c (xor16 J1 (clebschStep k))) (p 2) (c v) := by
          funext k; by_cases hk2' : k = p 2
          · subst hk2'; simp [hJ1_p2]
          · simp [hk2']
        conv_lhs at hJ1_eq => rw [hupd1]
        conv_rhs at hJ1_eq => rw [hupd]
        exact (hf_q J1 (p 2) _).1 hJ1_eq
    exact ⟨c, c', hc, hc', hcv, hc'v, by rw [← hJ0_eq, hc_at 1]; rfl, by rw [← hJ0_eq, hc'_at 1]; rfl,
      hcT1, hc'T1, hcT2, hc'T2, hca, hcb, hc'a, hc'b, hJ1_iff⟩
  have hvw : ∀ (ctxv ctxw : Fin 5 → S) (a b a' b' : S),
      f v (Function.update (Function.update ctxv k1 a) k2 b) =
        f v (Function.update (Function.update ctxv k1 a') k2 b') →
      f w (Function.update (Function.update ctxw k2 a) k1 b) =
        f w (Function.update (Function.update ctxw k2 a') k1 b') := by
    intro ctxv ctxw a b a' b' hveq
    let t1 := ctxw (p 2)
    let t2 := ctxw (p 1)
    let j0 := f w (Function.update (Function.update ctxw k2 a) k1 b)
    obtain ⟨c, c', hc, hc', hcv, hc'v, hcw, hc'w, hcT1, hc'T1, hcT2, hc'T2,
      hca, hcb, hc'a, hc'b, hiff⟩ := hbridge ctxv t1 t2 j0 a b a' b'
    have hPeq : c P = c' P := hiff.mp (by rw [hcv, hc'v, hveq])
    have hcw_args : ∀ (cw : Fin 16 → S) (u1 u2 : S),
        cw T1 = t1 → cw T2 = t2 →
        cw (xor16 v (clebschStep k1)) = u1 → cw (xor16 v (clebschStep k2)) = u2 →
        (fun k => cw (xor16 w (clebschStep k))) =
          Function.update (Function.update (Function.update ctxw k2 u1) k1 u2) (p 0) (cw P) := by
      intro cw u1 u2 h1 h2 hu1 hu2
      funext k
      have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
      rw [hk]
      generalize p.symm k = r
      have hp0_ne1 : p 0 ≠ k1 := by rw [← hp3]; intro h; exact absurd (p.injective h) (by decide)
      have hp0_ne2 : p 0 ≠ k2 := by rw [← hp4]; intro h; exact absurd (p.injective h) (by decide)
      have hp1_ne0 : p 1 ≠ p 0 := fun h => absurd (p.injective h) (by decide)
      have hp1_ne1 : p 1 ≠ k1 := by rw [← hp3]; intro h; exact absurd (p.injective h) (by decide)
      have hp1_ne2 : p 1 ≠ k2 := by rw [← hp4]; intro h; exact absurd (p.injective h) (by decide)
      have hp2_ne0 : p 2 ≠ p 0 := fun h => absurd (p.injective h) (by decide)
      have hp2_ne1 : p 2 ≠ k1 := by rw [← hp3]; intro h; exact absurd (p.injective h) (by decide)
      have hp2_ne2 : p 2 ≠ k2 := by rw [← hp4]; intro h; exact absurd (p.injective h) (by decide)
      fin_cases r
      · change cw (xor16 w (clebschStep (p 0))) =
          Function.update (Function.update (Function.update ctxw k2 u1) k1 u2) (p 0) (cw P) (p 0)
        have heq : xor16 w (clebschStep (p 0)) = P := by rw [← hJ0_eq]; exact h123.1
        simp [heq]
      · change cw (xor16 w (clebschStep (p 1))) =
          Function.update (Function.update (Function.update ctxw k2 u1) k1 u2) (p 0) (cw P) (p 1)
        have heq : xor16 w (clebschStep (p 1)) = T2 := by
          rw [← hJ0_eq]; dsimp only [clebschFrame10, T2, s]
          calc xor16 (xor16 (xor16 O (clebschStep (p 1))) (clebschStep (p 2))) (clebschStep (p 1))
              = xor16 (xor16 (xor16 O (clebschStep (p 2))) (clebschStep (p 1))) (clebschStep (p 1)) := by ac_rfl
            _ = xor16 O (clebschStep (p 2)) := xor16_cancel_right _ _
        simp [heq, h2, t2, hp1_ne0, hp1_ne1, hp1_ne2]
      · change cw (xor16 w (clebschStep (p 2))) =
          Function.update (Function.update (Function.update ctxw k2 u1) k1 u2) (p 0) (cw P) (p 2)
        have heq : xor16 w (clebschStep (p 2)) = T1 := by
          rw [← hJ0_eq]; exact xor16_cancel_right _ _
        simp [heq, h1, t1, hp2_ne0, hp2_ne1, hp2_ne2]
      · change cw (xor16 w (clebschStep (p 3))) =
          Function.update (Function.update (Function.update ctxw k2 u1) k1 u2) (p 0) (cw P) (p 3)
        have heq : xor16 w (clebschStep (p 3)) = xor16 v (clebschStep k2) := by
          dsimp only [w]; rw [hp3]
          calc xor16 (xor16 (xor16 v (clebschStep k1)) (clebschStep k2)) (clebschStep k1)
              = xor16 (xor16 (xor16 v (clebschStep k2)) (clebschStep k1)) (clebschStep k1) := by ac_rfl
            _ = xor16 v (clebschStep k2) := xor16_cancel_right _ _
        rw [heq, hu2]; simp [hp3, Ne.symm hp0_ne1]
      · change cw (xor16 w (clebschStep (p 4))) =
          Function.update (Function.update (Function.update ctxw k2 u1) k1 u2) (p 0) (cw P) (p 4)
        have heq : xor16 w (clebschStep (p 4)) = xor16 v (clebschStep k1) := by
          dsimp only [w]; rw [hp4]; exact xor16_cancel_right _ _
        rw [heq, hu1]; simp [hp4, Ne.symm hp0_ne2, Ne.symm hk12]
    have hfc := hf_rec c hc w
    have hfc' := hf_rec c' hc' w
    rw [hcw_args c a b hcT1 hcT2 hca hcb, hcw] at hfc
    rw [hcw_args c' a' b' hc'T1 hc'T2 hc'a hc'b, hc'w] at hfc'
    have hctxw_p0 : c P = ctxw (p 0) := by
      have hp0_ne1 : p 0 ≠ k1 := by rw [← hp3]; intro h; exact absurd (p.injective h) (by decide)
      have hp0_ne2 : p 0 ≠ k2 := by rw [← hp4]; intro h; exact absurd (p.injective h) (by decide)
      have hself : Function.update (Function.update ctxw k2 a) k1 b =
          Function.update (Function.update (Function.update ctxw k2 a) k1 b) (p 0) (ctxw (p 0)) := by
        funext k; by_cases hk : k = p 0
        · subst hk; simp [hp0_ne1, hp0_ne2]
        · simp [hk]
      have hfc_eq : f w (Function.update (Function.update (Function.update ctxw k2 a) k1 b) (p 0) (c P)) =
          f w (Function.update (Function.update (Function.update ctxw k2 a) k1 b) (p 0) (ctxw (p 0))) := by
        rw [hfc]; dsimp only [j0]; rw [← hself]
      exact (hf_q w (p 0) _).1 hfc_eq
    have hself' : Function.update (Function.update (Function.update ctxw k2 a') k1 b') (p 0) (c' P) =
        Function.update (Function.update ctxw k2 a') k1 b' := by
      rw [← hPeq, hctxw_p0]
      have hp0_ne1 : p 0 ≠ k1 := by rw [← hp3]; intro h; exact absurd (p.injective h) (by decide)
      have hp0_ne2 : p 0 ≠ k2 := by rw [← hp4]; intro h; exact absurd (p.injective h) (by decide)
      funext k; by_cases hk : k = p 0
      · subst hk; simp [hp0_ne1, hp0_ne2]
      · simp [hk]
    rw [hself'] at hfc'
    exact hfc'.symm
  refine ⟨fun ctx1 ctx2 a b a' b' h1 => ?_, hvw⟩
  let t0 := ctx1 0
  obtain ⟨c1, c1', hc1, hc1', hcv1, hc'v1, hcw1, hc'w1, hcT1_1, hc'T1_1, hcT2_1, hc'T2_1,
    hca1, hcb1, hc'a1, hc'b1, hiff1⟩ := hbridge ctx1 t0 t0 t0 a b a' b'
  obtain ⟨c2, c2', hc2, hc2', hcv2, hc'v2, hcw2, hc'w2, hcT1_2, hc'T1_2, hcT2_2, hc'T2_2,
    hca2, hcb2, hc'a2, hc'b2, hiff2⟩ := hbridge ctx2 t0 t0 t0 a b a' b'
  have hP_det : ∀ (u1 u2 : S) (d1 d2 : Fin 16 → S), d1 ∈ C → d2 ∈ C →
      d1 w = t0 → d2 w = t0 → d1 T1 = t0 → d2 T1 = t0 → d1 T2 = t0 → d2 T2 = t0 →
      d1 (xor16 v (clebschStep k1)) = u1 → d2 (xor16 v (clebschStep k1)) = u1 →
      d1 (xor16 v (clebschStep k2)) = u2 → d2 (xor16 v (clebschStep k2)) = u2 →
      d1 P = d2 P := by
    intro u1 u2 d1 d2 hd1 hd2 hw1 hw2 ht11 ht12 ht21 ht22 ha1 ha2 hb1 hb2
    have hfw : f w (fun k => d1 (xor16 w (clebschStep k))) =
        f w (fun k => d2 (xor16 w (clebschStep k))) := by
      rw [hf_rec d1 hd1 w, hf_rec d2 hd2 w, hw1, hw2]
    have hwp0 : xor16 w (clebschStep (p 0)) = P := by rw [← hJ0_eq]; exact h123.1
    have hother : ∀ k : Fin 5, k ≠ p 0 →
        d1 (xor16 w (clebschStep k)) = d2 (xor16 w (clebschStep k)) := by
      intro k hk
      have hkeq : k = p (p.symm k) := (p.apply_symm_apply k).symm
      rw [hkeq]
      generalize hr : p.symm k = r
      have hr0 : r ≠ 0 := fun h => hk (by rw [hkeq, hr, h])
      fin_cases r
      · exact absurd rfl hr0
      · change d1 (xor16 w (clebschStep (p 1))) = d2 (xor16 w (clebschStep (p 1)))
        have heq : xor16 w (clebschStep (p 1)) = T2 := by
          rw [← hJ0_eq]; dsimp only [clebschFrame10, T2, s]
          calc xor16 (xor16 (xor16 O (clebschStep (p 1))) (clebschStep (p 2))) (clebschStep (p 1))
              = xor16 (xor16 (xor16 O (clebschStep (p 2))) (clebschStep (p 1))) (clebschStep (p 1)) := by ac_rfl
            _ = xor16 O (clebschStep (p 2)) := xor16_cancel_right _ _
        rw [heq, ht21, ht22]
      · change d1 (xor16 w (clebschStep (p 2))) = d2 (xor16 w (clebschStep (p 2)))
        have heq : xor16 w (clebschStep (p 2)) = T1 := by
          rw [← hJ0_eq]; exact xor16_cancel_right _ _
        rw [heq, ht11, ht12]
      · change d1 (xor16 w (clebschStep (p 3))) = d2 (xor16 w (clebschStep (p 3)))
        have heq : xor16 w (clebschStep (p 3)) = xor16 v (clebschStep k2) := by
          dsimp only [w]; rw [hp3]
          calc xor16 (xor16 (xor16 v (clebschStep k1)) (clebschStep k2)) (clebschStep k1)
              = xor16 (xor16 (xor16 v (clebschStep k2)) (clebschStep k1)) (clebschStep k1) := by ac_rfl
            _ = xor16 v (clebschStep k2) := xor16_cancel_right _ _
        rw [heq, hb1, hb2]
      · change d1 (xor16 w (clebschStep (p 4))) = d2 (xor16 w (clebschStep (p 4)))
        have heq : xor16 w (clebschStep (p 4)) = xor16 v (clebschStep k1) := by
          dsimp only [w]; rw [hp4]; exact xor16_cancel_right _ _
        rw [heq, ha1, ha2]
    have hu1' : (fun k => d1 (xor16 w (clebschStep k))) =
        Function.update (fun k => d1 (xor16 w (clebschStep k))) (p 0) (d1 P) := by
      funext k; by_cases hk : k = p 0
      · subst hk; simp [hwp0]
      · simp [hk]
    have hu2' : (fun k => d2 (xor16 w (clebschStep k))) =
        Function.update (fun k => d1 (xor16 w (clebschStep k))) (p 0) (d2 P) := by
      funext k; by_cases hk : k = p 0
      · subst hk; simp [hwp0]
      · simp [hk, hother k hk]
    conv_lhs at hfw => rw [hu1']
    conv_rhs at hfw => rw [hu2']
    exact (hf_q w (p 0) _).1 hfw
  have hP1 : c1 P = c1' P := hiff1.mp (by rw [hcv1, hc'v1, h1])
  have hP2a : c1 P = c2 P :=
    hP_det a b c1 c2 hc1 hc2 hcw1 hcw2 hcT1_1 hcT1_2 hcT2_1 hcT2_2 hca1 hca2 hcb1 hcb2
  have hP2b : c1' P = c2' P :=
    hP_det a' b' c1' c2' hc1' hc2' hc'w1 hc'w2 hc'T1_1 hc'T1_2 hc'T2_1 hc'T2_2 hc'a1 hc'a2 hc'b1 hc'b2
  have hP2 : c2 P = c2' P := hP2a.symm.trans (hP1.trans hP2b)
  have hv2 := hiff2.mpr hP2
  rwa [hcv2, hc'v2] at hv2

/-- Standalone `Q_5` cocycle alignment lemma (`ClebschRigidity.md` §§3–4 & `SharpGap.md` §4):
given ANY nonempty set of quasigroup decoders `f : Fin 16 → (Fin 5 → S) → S` on Clebsch with a
base word `z0 : Fin 16 → S` (`∀ v, f v (z0 on N(v)) = z0 v`) and shared context-independent
two-input fiber partitions across every 4-cycle, there exist a single abelian group structure
`instG : AddCommGroup S`, coordinate relabelings `π : Fin 16 → (S ≃ S)`, and zero-fixing output
permutations `Φ : Fin 16 → (S ≃ S)` such that for EVERY tuple `x : Fin 5 → S` and EVERY `v`,
`Φ v (π v (f v x)) = ∑ k : Fin 5, π (xor16 v (clebschStep k)) (x k)`! -/
private lemma clebsch_quasigroup_cocycle_align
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

/-- **Theorem 2c (Complete Pure-Axiom Clebsch Nonlinear Abelian Rigidity — `ClebschRigidity.md` §§1–5):**
Every optimal storage code `C ⊆ (Fin 16 → S)` on the Clebsch graph (`C.card = |S|^10`, no linearity,
algebra, or symmetry assumed!) is coordinatewise bijectively equivalent to `clebschGroupCode G` for
some finite abelian group structure `G` on `S`! -/
theorem clebsch_optimal_code_abelian_rigidity
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (C : Finset (Fin 16 → S))
    (hrec : ∀ x : Fin 16, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
      (∀ y : Fin 16, clebschAdj y x → c₁ y = c₂ y) → c₁ x = c₂ x)
    (hopt : C.card = (Fintype.card S) ^ 10) :
    ∃ (inst : AddCommGroup S) (π : Fin 16 → (S ≃ S)),
      ∀ c : Fin 16 → S, c ∈ C ↔
        (fun v => π v (c v)) ∈ @clebschGroupCode S inst _ _ := by
  classical
  obtain ⟨f, hf_q, hf_rec, _⟩ := clebsch_optimal_code_is_quasigroup C hrec hopt
  have hshared_fib := clebsch_shared_pair_fibers C f hf_q hf_rec hopt
  have hC_pos : 0 < C.card := by rw [hopt]; have := Fintype.card_pos (α := S); positivity
  obtain ⟨z0, hz0⟩ := Finset.card_pos.mp hC_pos
  obtain ⟨instG, π, Φ, hΦ_zero, hΦ_eq⟩ :=
    clebsch_quasigroup_cocycle_align f hf_q z0 (hf_rec z0 hz0) hshared_fib
  let _ : AddCommGroup S := instG
  have hΦ_zero' : ∀ u : Fin 16, Φ u 0 = 0 := hΦ_zero
  have hrelab_eq : ∀ c ∈ C, ∀ v : Fin 16,
      Φ v (π v (c v)) = ∑ y ∈ Finset.univ.filter (fun y : Fin 16 => clebschAdj y v), π y (c y) := by
    intro c hc v
    rw [← hf_rec c hc v, hΦ_eq v, sum_clebsch_nbrs, Fin.sum_univ_five,
      clebschStep_xor_val0 v, clebschStep_xor_val1 v, clebschStep_xor_val2 v,
      clebschStep_xor_val3 v, clebschStep_xor_val4 v]
  -- Step 6: 1-symbol elimination of `Φ v` (`ClebschRigidity.md` §5): `∀ v t, Φ v t = t`!
  have hΦ_id : ∀ (v : Fin 16) (t : S), Φ v t = t := by
    intro v t
    let O := xor16 v (clebschStep 0)
    have hT0_eq : xor16 O (clebschStep 0) = v := xor16_cancel_right v (clebschStep 0)
    have hfree := clebsch_frame_free10 C f hf_q hf_rec hopt O (Equiv.refl (Fin 5))
    let target : Fin 10 → S := fun i =>
      (π (clebschFrame10 O (Equiv.refl (Fin 5)) i)).symm (if i = 4 then t else 0)
    obtain ⟨⟨c, hc⟩, hc10⟩ := hfree.2 target
    let z : Fin 16 → S := fun u => π u (c u)
    have hz10 : ∀ i : Fin 10, z (clebschFrame10 O (Equiv.refl (Fin 5)) i) = if i = 4 then t else 0 := by
      intro i
      have hci : c (clebschFrame10 O (Equiv.refl (Fin 5)) i) = target i := congrFun hc10 i
      dsimp only [z]
      rw [hci]; simp [target]
    have hzeq : ∀ u : Fin 16, Φ u (z u) =
        z (xor16 u (clebschStep 0)) + z (xor16 u (clebschStep 1)) +
        z (xor16 u (clebschStep 2)) + z (xor16 u (clebschStep 3)) + z (xor16 u (clebschStep 4)) := by
      intro u
      have h := hrelab_eq c hc u
      rw [sum_clebsch_nbrs, ← clebschStep_xor_val0 u, ← clebschStep_xor_val1 u,
        ← clebschStep_xor_val2 u, ← clebschStep_xor_val3 u, ← clebschStep_xor_val4 u] at h
      exact h
    let T1 := xor16 O (clebschStep 1)
    let T2 := xor16 O (clebschStep 2)
    let J0 := clebschFrame10 O (Equiv.refl (Fin 5)) 1
    let J1 := clebschFrame10 O (Equiv.refl (Fin 5)) 2
    let P := xor16 (xor16 O (clebschStep 3)) (clebschStep 4)
    have h123 := clebsch_three_eq_two (Equiv.refl (Fin 5)) O
    have hzT1 : z T1 = 0 := by
      have h := hzeq T1
      have h0 : xor16 T1 (clebschStep 0) = clebschFrame10 O (Equiv.refl (Fin 5)) 3 := by
        dsimp only [T1, clebschFrame10]; ac_rfl
      have h1 : xor16 T1 (clebschStep 1) = clebschFrame10 O (Equiv.refl (Fin 5)) 0 := xor16_cancel_right _ _
      have h2 : xor16 T1 (clebschStep 2) = clebschFrame10 O (Equiv.refl (Fin 5)) 1 := rfl
      have h3 : xor16 T1 (clebschStep 3) = clebschFrame10 O (Equiv.refl (Fin 5)) 6 := rfl
      have h4 : xor16 T1 (clebschStep 4) = clebschFrame10 O (Equiv.refl (Fin 5)) 7 := rfl
      rw [h0, h1, h2, h3, h4, hz10 3, hz10 0, hz10 1, hz10 6, hz10 7] at h
      simp only [Fin.reduceEq, ↓reduceIte, add_zero] at h
      exact (Φ T1).injective (h.trans (hΦ_zero T1).symm)
    have hzT2 : z T2 = 0 := by
      have h := hzeq T2
      have h0 : xor16 T2 (clebschStep 0) = clebschFrame10 O (Equiv.refl (Fin 5)) 2 := by
        dsimp only [T2, clebschFrame10]; ac_rfl
      have h1 : xor16 T2 (clebschStep 1) = clebschFrame10 O (Equiv.refl (Fin 5)) 1 := by
        dsimp only [T2, clebschFrame10]; ac_rfl
      have h2 : xor16 T2 (clebschStep 2) = clebschFrame10 O (Equiv.refl (Fin 5)) 0 := xor16_cancel_right _ _
      have h3 : xor16 T2 (clebschStep 3) = clebschFrame10 O (Equiv.refl (Fin 5)) 8 := rfl
      have h4 : xor16 T2 (clebschStep 4) = clebschFrame10 O (Equiv.refl (Fin 5)) 9 := rfl
      rw [h0, h1, h2, h3, h4, hz10 2, hz10 1, hz10 0, hz10 8, hz10 9] at h
      simp only [Fin.reduceEq, ↓reduceIte, add_zero] at h
      exact (Φ T2).injective (h.trans (hΦ_zero T2).symm)
    have hzP_add_t : z P + t = 0 := by
      have h := hzeq J0
      have h0 : xor16 J0 (clebschStep 0) = P := h123.1
      have h1 : xor16 J0 (clebschStep 1) = T2 := by
        show xor16 (xor16 (xor16 O (clebschStep 1)) (clebschStep 2)) (clebschStep 1) =
          xor16 O (clebschStep 2)
        calc _ = xor16 (xor16 (xor16 O (clebschStep 2)) (clebschStep 1)) (clebschStep 1) := by ac_rfl
          _ = xor16 O (clebschStep 2) := xor16_cancel_right _ _
      have h2 : xor16 J0 (clebschStep 2) = T1 := xor16_cancel_right _ _
      have h3 : xor16 J0 (clebschStep 3) = clebschFrame10 O (Equiv.refl (Fin 5)) 5 := h123.2.1
      have h4 : xor16 J0 (clebschStep 4) = clebschFrame10 O (Equiv.refl (Fin 5)) 4 := h123.2.2.1
      rw [hz10 1, h0, h1, h2, h3, h4, hzT2, hzT1, hz10 5, hz10 4] at h
      simp only [Fin.reduceEq, ↓reduceIte, hΦ_zero' J0, add_zero] at h
      exact h.symm
    have hzP_add_zv : z P + z v = 0 := by
      have h := hzeq J1
      have h0 : xor16 J1 (clebschStep 0) = T2 := by
        show xor16 (xor16 (xor16 O (clebschStep 0)) (clebschStep 2)) (clebschStep 0) =
          xor16 O (clebschStep 2)
        calc _ = xor16 (xor16 (xor16 O (clebschStep 2)) (clebschStep 0)) (clebschStep 0) := by ac_rfl
          _ = xor16 O (clebschStep 2) := xor16_cancel_right _ _
      have h1 : xor16 J1 (clebschStep 1) = P := h123.2.2.2.1
      have h2 : xor16 J1 (clebschStep 2) = v := by
        show xor16 (xor16 (xor16 O (clebschStep 0)) (clebschStep 2)) (clebschStep 2) = v
        rw [xor16_cancel_right, hT0_eq]
      have h3 : xor16 J1 (clebschStep 3) = clebschFrame10 O (Equiv.refl (Fin 5)) 7 := h123.2.2.2.2.1
      have h4 : xor16 J1 (clebschStep 4) = clebschFrame10 O (Equiv.refl (Fin 5)) 6 := h123.2.2.2.2.2
      rw [hz10 2, h0, h1, h2, h3, h4, hzT2, hz10 7, hz10 6] at h
      simp only [Fin.reduceEq, ↓reduceIte, hΦ_zero' J1, zero_add, add_zero] at h
      exact h.symm
    have hzv_eq : z v = t := add_left_cancel (hzP_add_zv.trans hzP_add_t.symm)
    have hv_eq := hzeq v
    have h0 : xor16 v (clebschStep 0) = clebschFrame10 O (Equiv.refl (Fin 5)) 0 := rfl
    have h1 : xor16 v (clebschStep 1) = clebschFrame10 O (Equiv.refl (Fin 5)) 3 := by
      dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
    have h2 : xor16 v (clebschStep 2) = clebschFrame10 O (Equiv.refl (Fin 5)) 2 := by
      dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
    have h3 : xor16 v (clebschStep 3) = clebschFrame10 O (Equiv.refl (Fin 5)) 4 := by
      dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
    have h4 : xor16 v (clebschStep 4) = clebschFrame10 O (Equiv.refl (Fin 5)) 5 := by
      dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
    rw [h0, h1, h2, h3, h4, hz10 0, hz10 3, hz10 2, hz10 4, hz10 5, hzv_eq] at hv_eq
    simpa only [Fin.reduceEq, ↓reduceIte, zero_add, add_zero] using hv_eq
  refine ⟨instG, π, ?_⟩
  let relab : (Fin 16 → S) → (Fin 16 → S) := fun c v => π v (c v)
  have hrelab_inj : Function.Injective relab := by
    intro c1 c2 h
    funext v; exact (π v).injective (congrFun h v)
  have hsub : C.image relab ⊆ @clebschGroupCode S instG _ _ := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨c, hc, rfl⟩
    rw [clebschGroupCode, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun v => ?_⟩
    have h := hrelab_eq c hc v
    rwa [hΦ_id v] at h
  have hcard_eq : (C.image relab).card = (@clebschGroupCode S instG _ _).card := by
    rw [Finset.card_image_of_injective C hrelab_inj, hopt, clebschGroupCode_card_exact]
  have himg_eq : C.image relab = @clebschGroupCode S instG _ _ :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
  intro c
  rw [← himg_eq, Finset.mem_image]
  constructor
  · intro hc; exact ⟨c, hc, rfl⟩
  · rintro ⟨c', hc', heq⟩
    rwa [← hrelab_inj heq]

/-- **Theorem 2d (Clebsch Group Uniqueness — `ClebschRigidity.md` §6):**
Two finite abelian groups `G` and `H` yield coordinatewise relabeling-equivalent optimal Clebsch
storage codes if and only if `G ≃+ H`! -/
theorem clebsch_group_uniqueness
    {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [Fintype H] [DecidableEq H] :
    (∃ π : Fin 16 → (G ≃ H),
      ∀ c : Fin 16 → G, c ∈ clebschGroupCode G ↔ (fun v => π v (c v)) ∈ clebschGroupCode H) ↔
    Nonempty (G ≃+ H) := by
  constructor
  · rintro ⟨π, hπ⟩
    -- Shift by the image of the all-zero codeword `0 ∈ clebschGroupCode G`!
    have h0G : (0 : Fin 16 → G) ∈ clebschGroupCode G := by
      rw [clebschGroupCode, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun _ => by simp⟩
    have h0H : (fun v => π v 0) ∈ clebschGroupCode H := (hπ 0).mp h0G
    let b : Fin 16 → (G ≃ H) := fun v =>
      { toFun := fun g => π v g - π v 0
        invFun := fun h => (π v).symm (h + π v 0)
        left_inv := fun g => by simp
        right_inv := fun h => by simp }
    have hb0 : ∀ v, b v 0 = 0 := fun v => by simp [b]
    have hb_mem : ∀ c ∈ clebschGroupCode G, (fun v => b v (c v)) ∈ clebschGroupCode H := by
      intro c hc
      have hcH := (hπ c).mp hc
      rw [clebschGroupCode, Finset.mem_filter] at hcH h0H ⊢
      refine ⟨Finset.mem_univ _, fun v => ?_⟩
      change π v (c v) - π v 0 =
        ∑ y ∈ Finset.univ.filter (fun y => clebschAdj y v), (π y (c y) - π y 0)
      have h1 := hcH.2 v
      have h0 := h0H.2 v
      dsimp only at h1 h0
      rw [Finset.sum_sub_distrib, h1, h0]
    have hrecG : ∀ x : Fin 16, ∀ c₁ ∈ clebschGroupCode G, ∀ c₂ ∈ clebschGroupCode G,
        (∀ y : Fin 16, clebschAdj y x → c₁ y = c₂ y) → c₁ x = c₂ x := by
      intro x c₁ hc₁ c₂ hc₂ hnbr
      rw [(Finset.mem_filter.mp hc₁).2 x, (Finset.mem_filter.mp hc₂).2 x]
      exact Finset.sum_congr rfl (fun y hy => hnbr y (Finset.mem_filter.mp hy).2)
    obtain ⟨fG, hfG_q, hfG_rec, _⟩ :=
      clebsch_optimal_code_is_quasigroup (clebschGroupCode G) hrecG (clebschGroupCode_card_exact G)
    have hnbr_real : ∀ (v : Fin 16) (x : Fin 5 → G),
        ∃ c ∈ clebschGroupCode G, ∀ k : Fin 5, c (xor16 v (clebschStep k)) = x k := by
      intro v x
      let O := xor16 v (clebschStep 0)
      have hT0 : xor16 O (clebschStep 0) = v := xor16_cancel_right v (clebschStep 0)
      have hfree := clebsch_frame_free10 (clebschGroupCode G) fG hfG_q hfG_rec
        (clebschGroupCode_card_exact G) O (Equiv.refl (Fin 5))
      let t10 : Fin 10 → G := fun i => match i.val with
        | 0 => x 0 | 2 => x 2 | 3 => x 1 | 4 => x 3 | 5 => x 4 | _ => 0
      obtain ⟨⟨c, hc⟩, hc10⟩ := hfree.2 t10
      refine ⟨c, hc, fun k => ?_⟩
      have hcat : ∀ i : Fin 10, c (clebschFrame10 O (Equiv.refl (Fin 5)) i) = t10 i :=
        fun i => congrFun hc10 i
      fin_cases k
      · exact hcat 0
      · change c (xor16 v (clebschStep 1)) = x 1
        have h1 : xor16 v (clebschStep 1) = clebschFrame10 O (Equiv.refl (Fin 5)) 3 := by
          dsimp only [clebschFrame10]; rw [← hT0]; rfl
        rw [h1, hcat 3]; rfl
      · change c (xor16 v (clebschStep 2)) = x 2
        have h2 : xor16 v (clebschStep 2) = clebschFrame10 O (Equiv.refl (Fin 5)) 2 := by
          dsimp only [clebschFrame10]; rw [← hT0]; rfl
        rw [h2, hcat 2]; rfl
      · change c (xor16 v (clebschStep 3)) = x 3
        have h3 : xor16 v (clebschStep 3) = clebschFrame10 O (Equiv.refl (Fin 5)) 4 := by
          dsimp only [clebschFrame10]; rw [← hT0]; rfl
        rw [h3, hcat 4]; rfl
      · change c (xor16 v (clebschStep 4)) = x 4
        have h4 : xor16 v (clebschStep 4) = clebschFrame10 O (Equiv.refl (Fin 5)) 5 := by
          dsimp only [clebschFrame10]; rw [← hT0]; rfl
        rw [h4, hcat 5]; rfl
    have hb_star : ∀ (v : Fin 16) (x : Fin 5 → G),
        b v (x 0 + x 1 + x 2 + x 3 + x 4) =
          b (xor16 v (clebschStep 0)) (x 0) + b (xor16 v (clebschStep 1)) (x 1) +
          b (xor16 v (clebschStep 2)) (x 2) + b (xor16 v (clebschStep 3)) (x 3) +
          b (xor16 v (clebschStep 4)) (x 4) := by
      intro v x
      obtain ⟨c, hc, hcx⟩ := hnbr_real v x
      have hcG := (Finset.mem_filter.mp hc).2 v
      have hcH := (Finset.mem_filter.mp (hb_mem c hc)).2 v
      dsimp only at hcH
      rw [sum_clebsch_nbrs, ← clebschStep_xor_val0 v, ← clebschStep_xor_val1 v,
        ← clebschStep_xor_val2 v, ← clebschStep_xor_val3 v, ← clebschStep_xor_val4 v,
        hcx 0, hcx 1, hcx 2, hcx 3, hcx 4] at hcG hcH
      rw [← hcG, hcH]
    -- One nonzero input forces `b v g = b (xor16 v (clebschStep k)) g` on EVERY edge!
    have hb_edge : ∀ (v : Fin 16) (k : Fin 5) (g : G),
        b v g = b (xor16 v (clebschStep k)) g := by
      intro v k g
      have h := hb_star v (Function.update 0 k g)
      fin_cases k <;> simpa [hb0] using h
    -- Since every vertex `v : Fin 16` is reachable from `0` by toggling bits `0, 1, 2, 3`, all `b v` equal `b 0`!
    have hb_all : ∀ (v : Fin 16) (g : G), b v g = b 0 g := by
      intro v g
      have hstep : ∀ (u : Fin 16) (k : Fin 5) (h : b u g = b 0 g),
          b (xor16 u (clebschStep k)) g = b 0 g := fun u k h => (hb_edge u k g).symm.trans h
      fin_cases v
      · rfl
      · exact hstep 0 0 rfl
      · exact hstep 0 1 rfl
      · exact hstep 1 1 (hstep 0 0 rfl)
      · exact hstep 0 2 rfl
      · exact hstep 1 2 (hstep 0 0 rfl)
      · exact hstep 2 2 (hstep 0 1 rfl)
      · exact hstep 3 2 (hstep 1 1 (hstep 0 0 rfl))
      · exact hstep 0 3 rfl
      · exact hstep 1 3 (hstep 0 0 rfl)
      · exact hstep 2 3 (hstep 0 1 rfl)
      · exact hstep 3 3 (hstep 1 1 (hstep 0 0 rfl))
      · exact hstep 4 3 (hstep 0 2 rfl)
      · exact hstep 5 3 (hstep 1 2 (hstep 0 0 rfl))
      · exact hstep 6 3 (hstep 2 2 (hstep 0 1 rfl))
      · exact hstep 0 4 rfl
    -- Two nonzero inputs prove `b 0` is additive!
    have hb0_add : ∀ g1 g2 : G, b 0 (g1 + g2) = b 0 g1 + b 0 g2 := by
      intro g1 g2
      have h := hb_star 0 (fun k => if k = 0 then g1 else if k = 1 then g2 else 0)
      simpa only [Fin.reduceEq, ↓reduceIte, add_zero, hb0, hb_all] using h
    exact ⟨{ toEquiv := b 0, map_add' := hb0_add }⟩
  · rintro ⟨φ⟩
    refine ⟨fun _ => φ.toEquiv, fun c => ?_⟩
    simp only [clebschGroupCode, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hc x
      change φ (c x) = ∑ y ∈ Finset.univ.filter (fun y => clebschAdj y x), φ (c y)
      rw [hc x, map_sum]
    · intro hc x
      apply φ.injective
      rw [map_sum]
      exact hc x

/-- **Theorem 2e (Label-Free Local Decoder Torsion Recovery — `ClebschRigidity.md` §10):**
Given ANY two-input Latin-square slice `F a b = γ.symm (α a + β b + t)` of an optimal Clebsch
decoder (under arbitrary unknown symbol relabelings `α, β, γ : S ≃ G`), let `R a : Perm S` be the
row permutation `b ↦ F a b`. For ANY reference row `a0`, output symbol `c`, and `m : ℕ`, the
label-free return count `D_m = #{a | (R a ∘ (R a0)⁻¹)^[m] c = c}` equals the exact `m`-torsion
cardinality `|G[m]| = #{g ∈ G | m • g = 0}`! -/
theorem clebsch_decoder_torsion_recovery
    {S G : Type*} [Fintype S] [DecidableEq S] [AddCommGroup G] [Fintype G] [DecidableEq G]
    (α β γ : S ≃ G) (t : G) (a0 c : S) (m : ℕ) :
    let F : S → S → S := fun a b => γ.symm (α a + β b + t)
    let R : S → Equiv.Perm S := fun a =>
      { toFun := F a
        invFun := fun y => β.symm (γ y - α a - t)
        left_inv := fun b => by
          simp only [F, Equiv.apply_symm_apply]
          rw [show α a + β b + t - α a - t = β b by abel]
          exact β.symm_apply_apply b
        right_inv := fun y => by
          simp only [F, Equiv.apply_symm_apply]
          rw [show α a + (γ y - α a - t) + t = γ y by abel]
          exact γ.symm_apply_apply y }
    (Finset.univ.filter (fun a : S => (((R a0).symm.trans (R a))^[m]) c = c)).card =
      (Finset.univ.filter (fun g : G => m • g = 0)).card := by
  dsimp only
  let F : S → S → S := fun a b => γ.symm (α a + β b + t)
  let R : S → Equiv.Perm S := fun a =>
    { toFun := F a
      invFun := fun y => β.symm (γ y - α a - t)
      left_inv := fun b => by
        simp only [F, Equiv.apply_symm_apply]
        rw [show α a + β b + t - α a - t = β b by abel]
        exact β.symm_apply_apply b
      right_inv := fun y => by
        simp only [F, Equiv.apply_symm_apply]
        rw [show α a + (γ y - α a - t) + t = γ y by abel]
        exact γ.symm_apply_apply y }
  have hstep : ∀ (a y : S), ((R a0).symm.trans (R a)) y = γ.symm (γ y + (α a - α a0)) := by
    intro a y
    simp only [Equiv.trans_apply, R, F, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
      Equiv.apply_symm_apply]
    congr 1; abel
  have hiter : ∀ (k : ℕ) (a y : S),
      (((R a0).symm.trans (R a))^[k]) y = γ.symm (γ y + k • (α a - α a0)) := by
    intro k
    induction k with
    | zero => intro a y; simp
    | succ k ih =>
      intro a y
      rw [Function.iterate_succ_apply', ih a y, hstep a, Equiv.apply_symm_apply, succ_nsmul]
      congr 1; abel
  let e : S ≃ G :=
    { toFun := fun a => α a - α a0
      invFun := fun g => α.symm (g + α a0)
      left_inv := fun a => by simp
      right_inv := fun g => by simp }
  refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 := ha.2
    rw [hiter m a c] at h1
    have h2 : γ c + m • (α a - α a0) = γ c := by
      have := congrArg γ h1
      simpa using this
    exact add_left_cancel (a := γ c) (h2.trans (add_zero (γ c)).symm)
  · intro a1 _ a2 _ h; exact e.injective h
  · intro g hg
    rw [Finset.mem_filter] at hg
    refine ⟨e.symm g, ?_, e.apply_symm_apply g⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hiter m (e.symm g) c]
    have hdiff : α (e.symm g) - α a0 = g := by simp [e]
    rw [hdiff, hg.2, add_zero, Equiv.symm_apply_apply]

end ClebschRigidity

/-! ## Section 3: Universal Regular Residual Stability & Sharp Clebsch Gap (`SharpGap.md`) -/

section ResidualStabilityAndSharpGap

/-- **Theorem 3a (Weighted Quadratic Fiber Bound — `SharpGap.md` §5):**
Let `X : Ω → S` partition a finite set `Ω` into fibers of sizes `n a = #{ω | X ω = a}`.
If EVERY probability distribution `P : FinDist Ω` satisfies
`2 * P.ent ≤ 2 * Real.log m + P.H X` (for some `m > 0`), then
`∑ a : S, (n a : ℝ) ^ 2 ≤ m ^ 2`!
(Proof: the quadratic weighting `P.p ω = n (X ω) / ∑_b (n b)^2` cancels ALL `log (n a)` terms
identically, giving the exact identity `2 * P.ent - P.H X = Real.log (∑ a, (n a)^2)`!) -/
theorem weighted_fiber_sq_le
    {Ω S : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype S] [DecidableEq S]
    (X : Ω → S) (m : ℝ) (hm : 0 < m)
    (hent : ∀ P : FinDist Ω, 2 * P.ent ≤ 2 * Real.log m + P.H X) :
    ∑ a : S, ((Finset.univ.filter (fun ω : Ω => X ω = a)).card : ℝ) ^ 2 ≤ m ^ 2 := by
  classical
  let n : S → ℕ := fun a => (Finset.univ.filter (fun ω : Ω => X ω = a)).card
  let W : ℝ := ∑ a : S, (n a : ℝ) ^ 2
  by_cases hW0 : W = 0
  · dsimp only [W] at hW0
    rw [hW0]; positivity
  · have hW_nonneg : 0 ≤ W := Finset.sum_nonneg (fun a _ => sq_nonneg _)
    have hW_pos : 0 < W := lt_of_le_of_ne hW_nonneg (Ne.symm hW0)
    -- Construct the quadratically weighted distribution `P.p ω = (n (X ω) : ℝ) / W`!
    have hsum_group : ∀ (g : S → ℝ),
        ∑ ω : Ω, g (X ω) = ∑ a : S, (n a : ℝ) * g a := by
      intro g
      have h1 := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset Ω))
        (t := (Finset.univ : Finset S)) (g := X) (fun _ _ => Finset.mem_univ _) (f := fun ω => g (X ω))
      rw [← h1]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have hconst : ∑ ω ∈ Finset.univ.filter (fun ω : Ω => X ω = a), g (X ω) =
          ∑ _ω ∈ Finset.univ.filter (fun ω : Ω => X ω = a), g a :=
        Finset.sum_congr rfl (fun ω hω => congrArg g (Finset.mem_filter.mp hω).2)
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    let P : FinDist Ω :=
      { p := fun ω => (n (X ω) : ℝ) / W
        nonneg := fun ω => div_nonneg (Nat.cast_nonneg _) hW_nonneg
        sum_one := by
          rw [hsum_group (fun a => (n a : ℝ) / W)]
          have h1 : ∑ a : S, (n a : ℝ) * ((n a : ℝ) / W) = (∑ a : S, (n a : ℝ) ^ 2) / W := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl (fun a _ => by ring)
          rw [h1]
          exact div_self hW_pos.ne' }
    have hPX_prob : ∀ a : S, P.prob X a = (n a : ℝ) ^ 2 / W := by
      intro a
      unfold FinDist.prob
      have h1 : ∑ ω : Ω, (if X ω = a then (n (X ω) : ℝ) / W else 0) =
          ∑ ω ∈ Finset.univ.filter (fun ω : Ω => X ω = a), ((n a : ℝ) / W) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl (fun ω hω => ?_)
        rw [(Finset.mem_filter.mp hω).2]
      change ∑ ω : Ω, (if X ω = a then (n (X ω) : ℝ) / W else 0) = (n a : ℝ) ^ 2 / W
      rw [h1, Finset.sum_const, nsmul_eq_mul]
      ring
    have hPent : P.ent = ∑ a : S, (n a : ℝ) * Real.negMulLog ((n a : ℝ) / W) := by
      unfold FinDist.ent
      exact hsum_group (fun a => Real.negMulLog ((n a : ℝ) / W))
    have hPHX : P.H X = ∑ a : S, Real.negMulLog ((n a : ℝ) ^ 2 / W) := by
      unfold FinDist.H FinDist.ent
      refine Finset.sum_congr rfl (fun a _ => ?_)
      change Real.negMulLog (P.prob X a) = _
      rw [hPX_prob a]
    -- Pointwise exact cancellation of `log (n a)`!
    have hpt : ∀ a : S,
        2 * ((n a : ℝ) * Real.negMulLog ((n a : ℝ) / W)) - Real.negMulLog ((n a : ℝ) ^ 2 / W) =
          ((n a : ℝ) ^ 2 / W) * Real.log W := by
      intro a
      by_cases ha : n a = 0
      · simp [ha, Real.negMulLog_zero]
      · have hpos : (0 : ℝ) < (n a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
        unfold Real.negMulLog
        rw [Real.log_div hpos.ne' hW_pos.ne',
            Real.log_div (pow_ne_zero 2 hpos.ne') hW_pos.ne',
            Real.log_pow]
        push_cast
        ring
    have hdiff : 2 * P.ent - P.H X = Real.log W := by
      rw [hPent, hPHX, Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp_rw [hpt]
      rw [← Finset.sum_mul, ← Finset.sum_div]
      change (W / W) * Real.log W = Real.log W
      rw [div_self hW_pos.ne', one_mul]
    have hlog_le : Real.log W ≤ Real.log (m ^ 2) := by
      rw [Real.log_pow]
      push_cast
      linarith [hent P]
    exact (Real.log_le_log_iff hW_pos (by positivity)).mp hlog_le

/-- **Theorem 3b (Universal Regular Residual Stability & Reversibility Criterion — `SharpGap.md` §1):**
Let `(V, adj)` be ANY finite `d`-regular (`1 ≤ d`) symmetric graph, `S` a finite alphabet,
and `m ≥ 1`. Suppose that for EVERY storage code `C ⊆ (V → S)`, EVERY oriented edge
`adj u v`, and EVERY slice `F` of `C` fixing `{v} ∪ (N(v) \ {u})`, every distribution `P` on `F`
satisfies the residual entropy bound `2 * P.ent ≤ 2 * Real.log m + P.H (fun c => c.1 u)`.
Then:
1. Every storage code `C` satisfies `C.card ≤ m * (Fintype.card S) ^ d`;
2. Whenever the deficit satisfies `m * (Fintype.card S) ^ d - m < C.card` (i.e., `t < m`),
   EVERY neighborhood tuple `N(v) → S` occurs in `C`, the local decoder at every vertex `v` is
   uniquely determined, AND every local decoder is a **`d`-ary quasigroup**! -/
theorem regular_residual_stability_reversibility
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
    (adj : V → V → Prop) [DecidableRel adj]
    (h_symm : ∀ u v : V, adj u v → adj v u)
    (d m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hreg : ∀ v : V, (Finset.univ.filter (fun u : V => adj u v)).card = d)
    (C : Finset (V → S))
    (hrec : ∀ v : V, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
      (∀ u : V, adj u v → c₁ u = c₂ u) → c₁ v = c₂ v)
    (hres : ∀ (v u : V), adj u v → ∀ (F : Finset (V → S)), F ⊆ C →
      (∀ c₁ ∈ F, ∀ c₂ ∈ F, c₁ v = c₂ v ∧ ∀ w : V, adj w v → w ≠ u → c₁ w = c₂ w) →
      ∀ P : FinDist {c // c ∈ F},
        2 * P.ent ≤ 2 * Real.log (m : ℝ) + P.H (fun c => c.1 u)) :
    C.card ≤ m * (Fintype.card S) ^ d ∧
    (m * (Fintype.card S) ^ d - m < C.card →
      let N : V → Finset V := fun v => Finset.univ.filter (fun u => adj u v)
      (∀ (v : V) (nbr : ∀ _ : N v, S), ∃ c ∈ C, ∀ w : N v, c w.1 = nbr w) ∧
      ∃ f : ∀ v : V, (∀ _ : N v, S) → S,
        (∀ c ∈ C, ∀ v : V, f v (fun w => c w.1) = c v) ∧
        (∀ v : V, IsQuasigroupOp (f v))) := by
  classical
  let N : V → Finset V := fun v => Finset.univ.filter (fun u => adj u v)
  have hN_card : ∀ v : V, (N v).card = d := hreg
  have hN_ne : ∀ v : V, (N v).Nonempty := fun v => Finset.card_pos.mp (by rw [hN_card v]; omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  -- Step 1: Every fiber `fib v nbr := {c ∈ C | ∀ w ∈ N v, c w = nbr w}` has size `≤ m`!
  let fib : ∀ v : V, (∀ _ : N v, S) → Finset (V → S) := fun v nbr =>
    C.filter (fun c => ∀ w : N v, c w.1 = nbr w)
  have hfib_le : ∀ (v : V) (nbr : ∀ _ : N v, S), (fib v nbr).card ≤ m := by
    intro v nbr
    obtain ⟨u, hu⟩ := hN_ne v
    have huv : adj u v := (Finset.mem_filter.mp hu).2
    have hsub : fib v nbr ⊆ C := Finset.filter_subset _ C
    have hfix : ∀ c₁ ∈ fib v nbr, ∀ c₂ ∈ fib v nbr,
        c₁ v = c₂ v ∧ ∀ w : V, adj w v → w ≠ u → c₁ w = c₂ w := by
      intro c₁ hc₁ c₂ hc₂
      have hn1 := (Finset.mem_filter.mp hc₁).2
      have hn2 := (Finset.mem_filter.mp hc₂).2
      have hall : ∀ w : V, adj w v → c₁ w = c₂ w := fun w hw => by
        have hwN : w ∈ N v := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
        rw [hn1 ⟨w, hwN⟩, hn2 ⟨w, hwN⟩]
      exact ⟨hrec v c₁ (hsub hc₁) c₂ (hsub hc₂) hall, fun w hw _ => hall w hw⟩
    have hsq := weighted_fiber_sq_le (Ω := {c // c ∈ fib v nbr}) (fun c => c.1 u) (m : ℝ) hm_pos
      (hres v u huv (fib v nbr) hsub hfix)
    -- Every `c ∈ fib v nbr` has `c.1 u = nbr ⟨u, hu⟩`, so the single term `a = nbr ⟨u, hu⟩` has card `(fib v nbr).card`!
    have hterm : ((Finset.univ.filter (fun c : {c // c ∈ fib v nbr} => c.1 u = nbr ⟨u, hu⟩)).card : ℝ) ^ 2 ≤
        ∑ a : S, ((Finset.univ.filter (fun c : {c // c ∈ fib v nbr} => c.1 u = a)).card : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun a : S => ((Finset.univ.filter (fun c : {c // c ∈ fib v nbr} => c.1 u = a)).card : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (nbr ⟨u, hu⟩))
    have hall_u : Finset.univ.filter (fun c : {c // c ∈ fib v nbr} => c.1 u = nbr ⟨u, hu⟩) = Finset.univ := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (Finset.mem_filter.mp c.2).2 ⟨u, hu⟩
    rw [hall_u, Finset.card_univ, Fintype.card_coe] at hterm
    have hsq_le : ((fib v nbr).card : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := hterm.trans hsq
    have hreal_le : ((fib v nbr).card : ℝ) ≤ (m : ℝ) := by nlinarith
    exact_mod_cast hreal_le
  -- Sum of fiber sizes over all `|S|^d` tuples `nbr : N v → S` equals `C.card`!
  have hsum_fib : ∀ v : V, ∑ nbr : (∀ _ : N v, S), (fib v nbr).card = C.card := by
    intro v
    have h1 := Finset.card_eq_sum_card_fiberwise (s := C) (t := (Finset.univ : Finset (∀ _ : N v, S)))
      (f := fun c (w : N v) => c w.1) (fun _ _ => Finset.mem_univ _)
    rw [h1]
    refine Finset.sum_congr rfl (fun nbr _ => congrArg Finset.card (by
      ext c; simp only [fib, Finset.mem_filter, funext_iff]))
  have hcard_nbr : ∀ v : V, Fintype.card (∀ _ : N v, S) = (Fintype.card S) ^ d := by
    intro v
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hN_card v]
  -- Pick any vertex to get the size bound `C.card ≤ m * |S|^d`!
  have hC_le : C.card ≤ m * (Fintype.card S) ^ d := by
    by_cases hV : IsEmpty V
    · -- If V is empty, `C ⊆ (Empty → S)` has card `≤ 1 ≤ m * |S|^d`!
      have h1 : C.card ≤ Fintype.card (V → S) := Finset.card_le_univ C
      have h2 : Fintype.card (V → S) = 1 := by simp
      have hS1 : 1 ≤ (Fintype.card S) ^ d := Nat.one_le_pow d _ Fintype.card_pos
      nlinarith
    · obtain ⟨v0⟩ := not_isEmpty_iff.mp hV
      calc C.card = ∑ nbr : (∀ _ : N v0, S), (fib v0 nbr).card := (hsum_fib v0).symm
        _ ≤ ∑ _nbr : (∀ _ : N v0, S), m := Finset.sum_le_sum (fun nbr _ => hfib_le v0 nbr)
        _ = m * (Fintype.card S) ^ d := by
            rw [Finset.sum_const, Finset.card_univ, hcard_nbr v0, smul_eq_mul, mul_comm]
  refine ⟨hC_le, fun hgap => ?_⟩
  -- Define deficit `t := m * |S|^d - C.card < m`!
  let t : ℕ := m * (Fintype.card S) ^ d - C.card
  have ht_lt : t < m := by omega
  -- Total fiber deficit at EVERY vertex `v` equals `t`!
  have hsum_def : ∀ v : V, ∑ nbr : (∀ _ : N v, S), (m - (fib v nbr).card) = t := by
    intro v
    have hadd : (∑ nbr : (∀ _ : N v, S), (m - (fib v nbr).card)) +
        (∑ nbr : (∀ _ : N v, S), (fib v nbr).card) = m * (Fintype.card S) ^ d := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ nbr : (∀ _ : N v, S), (m - (fib v nbr).card) + (fib v nbr).card = m :=
        fun nbr => Nat.sub_add_cancel (hfib_le v nbr)
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, hcard_nbr v, smul_eq_mul, mul_comm]
    rw [hsum_fib v] at hadd
    omega
  -- Step 2: `t < m` forces EVERY fiber `fib v nbr` to be NONEMPTY!
  have hfib_ne : ∀ (v : V) (nbr : ∀ _ : N v, S), (fib v nbr).Nonempty := by
    intro v nbr
    by_contra hemp
    have h0 : (fib v nbr).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
    have hle : m - (fib v nbr).card ≤ ∑ x : (∀ _ : N v, S), (m - (fib v x).card) :=
      Finset.single_le_sum (f := fun x : (∀ _ : N v, S) => m - (fib v x).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ nbr)
    rw [h0, Nat.sub_zero, hsum_def v] at hle
    omega
  have hsurj_nbr : ∀ (v : V) (nbr : ∀ _ : N v, S), ∃ c ∈ C, ∀ w : N v, c w.1 = nbr w := by
    intro v nbr
    obtain ⟨c, hc⟩ := hfib_ne v nbr
    exact ⟨c, (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2⟩
  -- Define the unique local decoder `f v nbr := (hsurj_nbr v nbr).choose v`!
  let f : ∀ v : V, (∀ _ : N v, S) → S := fun v nbr => (hsurj_nbr v nbr).choose v
  have hf_rec : ∀ c ∈ C, ∀ v : V, f v (fun w => c w.1) = c v := by
    intro c hc v
    dsimp only [f]
    have hsp := (hsurj_nbr v (fun w => c w.1)).choose_spec
    refine hrec v _ hsp.1 c hc (fun u hu => ?_)
    exact hsp.2 ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  -- Step 3: Balancedness of `f v`: EVERY symbol `a : S` has `#{nbr | f v nbr = a} = |S|^(d-1)`!
  have hbalanced : ∀ (v : V) (a : S),
      (Finset.univ.filter (fun nbr : (∀ _ : N v, S) => f v nbr = a)).card =
        (Fintype.card S) ^ (d - 1) := by
    intro v
    -- First show `b a ≤ |S|^(d-1)` for every `a : S`!
    have hba_le : ∀ a : S,
        (Finset.univ.filter (fun nbr : (∀ _ : N v, S) => f v nbr = a)).card ≤
          (Fintype.card S) ^ (d - 1) := by
      intro a
      let Ba := Finset.univ.filter (fun nbr : (∀ _ : N v, S) => f v nbr = a)
      let Ca := C.filter (fun c => c v = a)
      -- Upper bound on `|Ca|`: pick a neighbor `u` of `v`, so `v ∈ N u`, and sum fibers over `N u` with `nbr v = a`!
      obtain ⟨u, hu⟩ := hN_ne v
      have huv : adj u v := (Finset.mem_filter.mp hu).2
      have hvu : v ∈ N u := Finset.mem_filter.mpr ⟨Finset.mem_univ v, h_symm u v huv⟩
      let Tu := Finset.univ.filter (fun nbr : (∀ _ : N u, S) => nbr ⟨v, hvu⟩ = a)
      have hCa_eq : Ca.card = ∑ nbr ∈ Tu, (fib u nbr).card := by
        have h1 := Finset.card_eq_sum_card_fiberwise (s := Ca) (t := Tu)
          (f := fun c (w : N u) => c w.1) (fun c hc => by
            simp only [Finset.mem_coe, Tu, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)
        rw [h1]
        refine Finset.sum_congr rfl (fun nbr hnbr => ?_)
        congr 1; ext c
        simp only [Ca, fib, Finset.mem_filter, funext_iff]
        constructor
        · rintro ⟨⟨hcC, _⟩, hcn⟩; exact ⟨hcC, hcn⟩
        · rintro ⟨hcC, hcn⟩
          have hva : c v = a := (hcn ⟨v, hvu⟩).trans (Finset.mem_filter.mp hnbr).2
          exact ⟨⟨hcC, hva⟩, hcn⟩
      have hTu_card : Tu.card = (Fintype.card S) ^ (d - 1) := by
        let e : {nbr : ∀ _ : N u, S // nbr ⟨v, hvu⟩ = a} ≃ (∀ _ : ((N u).erase v), S) :=
          { toFun := fun p ⟨w, hw⟩ => p.1 ⟨w, (Finset.mem_erase.mp hw).2⟩
            invFun := fun g => ⟨fun ⟨w, hw⟩ =>
              if hwv : w = v then a else g ⟨w, Finset.mem_erase.mpr ⟨hwv, hw⟩⟩, by simp⟩
            left_inv := fun ⟨nbr, hnbr⟩ => by
              apply Subtype.ext; funext ⟨w, hw⟩
              by_cases hwv : w = v
              · subst hwv; simp [hnbr]
              · simp [hwv]
            right_inv := fun g => by
              funext ⟨w, hw⟩; simp [(Finset.mem_erase.mp hw).1] }
        have h1 : Tu.card = Fintype.card {nbr : ∀ _ : N u, S // nbr ⟨v, hvu⟩ = a} := by
          rw [Fintype.card_subtype]
        rw [h1, Fintype.card_congr e, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
          Fintype.card_coe, Finset.card_erase_of_mem hvu, hN_card u]
      have hCa_le : Ca.card ≤ m * (Fintype.card S) ^ (d - 1) := by
        rw [hCa_eq]
        calc ∑ nbr ∈ Tu, (fib u nbr).card
            ≤ ∑ _nbr ∈ Tu, m := Finset.sum_le_sum (fun nbr _ => hfib_le u nbr)
          _ = m * (Fintype.card S) ^ (d - 1) := by
              rw [Finset.sum_const, hTu_card, smul_eq_mul, mul_comm]
      -- Lower bound on `|Ca|`: sum fibers over `Ba` at vertex `v`!
      have hCa_eq_v : Ca.card = ∑ nbr ∈ Ba, (fib v nbr).card := by
        have h1 := Finset.card_eq_sum_card_fiberwise (s := Ca) (t := Ba)
          (f := fun c (w : N v) => c w.1) (fun c hc => by
            simp only [Finset.mem_coe, Ba, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [hf_rec c (Finset.mem_filter.mp hc).1 v]
            exact (Finset.mem_filter.mp hc).2)
        rw [h1]
        refine Finset.sum_congr rfl (fun nbr hnbr => ?_)
        congr 1; ext c
        simp only [Ca, fib, Finset.mem_filter, funext_iff]
        constructor
        · rintro ⟨⟨hcC, _⟩, hcn⟩; exact ⟨hcC, hcn⟩
        · rintro ⟨hcC, hcn⟩
          have hfv : c v = a := by
            rw [← hf_rec c hcC v]
            have hfun : (fun w : N v => c w.1) = nbr := funext hcn
            rw [hfun]
            exact (Finset.mem_filter.mp hnbr).2
          exact ⟨⟨hcC, hfv⟩, hcn⟩
      have hdef_Ba : ∑ nbr ∈ Ba, (m - (fib v nbr).card) ≤ t := by
        rw [← hsum_def v]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ Ba)
      have hadd_Ba : (∑ nbr ∈ Ba, (m - (fib v nbr).card)) + Ca.card = Ba.card * m := by
        rw [hCa_eq_v, ← Finset.sum_add_distrib]
        have h1 : ∀ nbr ∈ Ba, (m - (fib v nbr).card) + (fib v nbr).card = m :=
          fun nbr _ => Nat.sub_add_cancel (hfib_le v nbr)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
      -- `Ba.card * m ≤ t + m * |S|^(d-1) < m + m * |S|^(d-1)`, so `Ba.card ≤ |S|^(d-1)`!
      have hmul_lt : Ba.card * m < ((Fintype.card S) ^ (d - 1) + 1) * m := by nlinarith
      have hlt : Ba.card < (Fintype.card S) ^ (d - 1) + 1 :=
        Nat.lt_of_mul_lt_mul_right hmul_lt
      exact Nat.lt_succ_iff.mp hlt
    -- Sum of `b a` over `a : S` equals `|S|^d = |S| * |S|^(d-1)`, forcing equality for every `a`!
    have hsum_ba : ∑ a : S, (Finset.univ.filter (fun nbr : (∀ _ : N v, S) => f v nbr = a)).card =
        ∑ _a : S, (Fintype.card S) ^ (d - 1) := by
      have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (∀ _ : N v, S)))
        (t := (Finset.univ : Finset S)) (f := f v) (fun _ _ => Finset.mem_univ _)
      rw [← h1, Finset.card_univ, hcard_nbr v, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    intro a
    by_contra hne
    have hlt : (Finset.univ.filter (fun nbr : (∀ _ : N v, S) => f v nbr = a)).card <
        (Fintype.card S) ^ (d - 1) := lt_of_le_of_ne (hba_le a) hne
    have hsum_lt : ∑ b : S, (Finset.univ.filter (fun nbr : (∀ _ : N v, S) => f v nbr = b)).card <
        ∑ _b : S, (Fintype.card S) ^ (d - 1) :=
      Finset.sum_lt_sum (fun b _ => hba_le b) ⟨a, Finset.mem_univ a, hlt⟩
    omega
  -- Step 4: Every local decoder `f v` is a `d`-ary quasigroup (`2(2 - √2) > 1` without `sqrt`!)!
  have hf_q : ∀ v : V, IsQuasigroupOp (f v) := by
    intro v u0 ctx0
    -- Helper: ANY line `(ctx)` in direction `u0` that is NOT injective consumes deficit `> m / 2`!
    have hline_def : ∀ (ctx : ∀ _ : N v, S),
        ¬ Function.Injective (fun x : S => f v (Function.update ctx u0 x)) →
        (m : ℝ) / 2 < ∑ x : S, ((m - (fib v (Function.update ctx u0 x)).card : ℕ) : ℝ) := by
      intro ctx hnotinj
      -- There exist `x1 ≠ x2` with the same output `a := f v (update ctx u0 x1)`!
      rw [Function.Injective] at hnotinj
      push Not at hnotinj
      rcases hnotinj with ⟨x1, x2, hfa, hx12⟩
      let a := f v (Function.update ctx u0 x1)
      let K := Finset.univ.filter (fun x : S => f v (Function.update ctx u0 x) = a)
      have hK_ge2 : 2 ≤ K.card := by
        have hsub : ({x1, x2} : Finset S) ⊆ K := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          · rw [Finset.mem_singleton.mp hx2]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfa.symm⟩
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair hx12] at this
      -- Form the union `F := C.filter (c v = a ∧ ∀ w ∈ N v, w ≠ u0 → c w = ctx w ∧ c u0 ∈ K)`!
      let F := C.filter (fun c => c v = a ∧ ∀ w : N v, w ≠ u0 → c w.1 = ctx w)
      have hF_sub : F ⊆ C := Finset.filter_subset _ C
      have hu0v : adj u0.1 v := (Finset.mem_filter.mp u0.2).2
      have hF_fix : ∀ c₁ ∈ F, ∀ c₂ ∈ F, c₁ v = c₂ v ∧ ∀ w : V, adj w v → w ≠ u0.1 → c₁ w = c₂ w := by
        intro c₁ hc₁ c₂ hc₂
        have h1 := (Finset.mem_filter.mp hc₁).2
        have h2 := (Finset.mem_filter.mp hc₂).2
        refine ⟨h1.1.trans h2.1.symm, fun w hw hwu => ?_⟩
        have hwN : w ∈ N v := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
        have hne : (⟨w, hwN⟩ : N v) ≠ u0 := fun h => hwu (congrArg Subtype.val h)
        rw [h1.2 ⟨w, hwN⟩ hne, h2.2 ⟨w, hwN⟩ hne]
      have hsq := weighted_fiber_sq_le (Ω := {c // c ∈ F}) (fun c => c.1 u0.1) (m : ℝ) hm_pos
        (hres v u0.1 hu0v F hF_sub hF_fix)
      -- For every `x ∈ K`, the fiber `{c ∈ F | c u0.1 = x}` equals `fib v (update ctx u0 x)`!
      have hfib_eq : ∀ x ∈ K,
          (Finset.univ.filter (fun c : {c // c ∈ F} => c.1 u0.1 = x)).card =
            (fib v (Function.update ctx u0 x)).card := by
        intro x hx
        have hxK : f v (Function.update ctx u0 x) = a := (Finset.mem_filter.mp hx).2
        refine Finset.card_bij (fun c _ => c.1) ?_ ?_ ?_
        · intro c hc
          have hcx : c.1 u0.1 = x := (Finset.mem_filter.mp hc).2
          have hcF := Finset.mem_filter.mp c.2
          rw [Finset.mem_filter]
          refine ⟨hcF.1, fun w => ?_⟩
          by_cases hwu : w = u0
          · subst hwu; simp [hcx]
          · simp [hwu, hcF.2.2 w hwu]
        · intro c1 _ c2 _ h; exact Subtype.ext h
        · intro c hc
          have hcC := (Finset.mem_filter.mp hc).1
          have hcn := (Finset.mem_filter.mp hc).2
          have hcv : c v = a := by
            rw [← hf_rec c hcC v]
            have hfun : (fun w : N v => c w.1) = Function.update ctx u0 x := funext hcn
            rw [hfun, hxK]
          have hcF : c ∈ F := Finset.mem_filter.mpr ⟨hcC, hcv, fun w hwu => by
            simpa [hwu] using hcn w⟩
          refine ⟨⟨c, hcF⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          simpa using hcn u0
      have hsum_sq_le : ∑ x ∈ K, ((fib v (Function.update ctx u0 x)).card : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
        calc ∑ x ∈ K, ((fib v (Function.update ctx u0 x)).card : ℝ) ^ 2
            = ∑ x ∈ K, ((Finset.univ.filter (fun c : {c // c ∈ F} => c.1 u0.1 = x)).card : ℝ) ^ 2 :=
              Finset.sum_congr rfl (fun x hx => by rw [hfib_eq x hx])
          _ ≤ ∑ x : S, ((Finset.univ.filter (fun c : {c // c ∈ F} => c.1 u0.1 = x)).card : ℝ) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
          _ ≤ (m : ℝ) ^ 2 := hsq
      -- Cauchy–Schwarz: `(∑_{x ∈ K} n_x)^2 ≤ K.card * ∑_{x ∈ K} n_x^2 ≤ K.card * m^2`!
      let S1 : ℝ := ∑ x ∈ K, ((fib v (Function.update ctx u0 x)).card : ℝ)
      have hcs : S1 ^ 2 ≤ (K.card : ℝ) * ∑ x ∈ K, ((fib v (Function.update ctx u0 x)).card : ℝ) ^ 2 := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq K (fun _ => (1 : ℝ))
          (fun x => ((fib v (Function.update ctx u0 x)).card : ℝ))
        simpa [S1] using h1
      have hS1_sq : S1 ^ 2 ≤ (K.card : ℝ) * (m : ℝ) ^ 2 :=
        hcs.trans (mul_le_mul_of_nonneg_left hsum_sq_le (Nat.cast_nonneg _))
      have hK_real : (2 : ℝ) ≤ (K.card : ℝ) := by exact_mod_cast hK_ge2
      -- Key sqrt-free inequality: `S1 < (K.card - 1/2) * m`, i.e., `m / 2 < K.card * m - S1`!
      have hdef_K : (m : ℝ) / 2 < (K.card : ℝ) * (m : ℝ) - S1 := by
        by_contra hle
        push Not at hle
        have hge : ((K.card : ℝ) - 1 / 2) * (m : ℝ) ≤ S1 := by linarith
        have hpos_k : 0 ≤ ((K.card : ℝ) - 1 / 2) * (m : ℝ) := by nlinarith
        have hsq_ge : (((K.card : ℝ) - 1 / 2) * (m : ℝ)) ^ 2 ≤ S1 ^ 2 := by nlinarith
        nlinarith [sq_nonneg ((K.card : ℝ) - 1), hS1_sq]
      have hdef_eq : ∑ x ∈ K, ((m - (fib v (Function.update ctx u0 x)).card : ℕ) : ℝ) =
          (K.card : ℝ) * (m : ℝ) - S1 := by
        have hcast : ∀ x ∈ K,
            ((m - (fib v (Function.update ctx u0 x)).card : ℕ) : ℝ) =
              (m : ℝ) - ((fib v (Function.update ctx u0 x)).card : ℝ) :=
          fun x _ => Nat.cast_sub (hfib_le v _)
        rw [Finset.sum_congr rfl hcast, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      calc (m : ℝ) / 2
          < ∑ x ∈ K, ((m - (fib v (Function.update ctx u0 x)).card : ℕ) : ℝ) := by
            rw [hdef_eq]; exact hdef_K
        _ ≤ ∑ x : S, ((m - (fib v (Function.update ctx u0 x)).card : ℕ) : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
    -- Prove `f v (update ctx0 u0 ·)` is injective (hence bijective on finite `S`)!
    have hinj : Function.Injective (fun x : S => f v (Function.update ctx0 u0 x)) := by
      by_contra hnotinj
      -- Since `f v (update ctx0 u0 ·)` is not injective, some symbol `a` appears `≥ 2` times on `ctx0`'s line!
      have hnotinj' := hnotinj
      rw [Function.Injective] at hnotinj'
      push Not at hnotinj'
      rcases hnotinj' with ⟨x1, x2, hfa, hx12⟩
      let a := f v (Function.update ctx0 u0 x1)
      -- Parametrize lines in direction `u0` by `L := ∀ _ : ((N v).erase u0.1), S`!
      let mkLine : (∀ _ : ((N v).erase u0.1), S) → S → (∀ _ : N v, S) := fun base x ⟨w, hw⟩ =>
        if hwu : w = u0.1 then x else base ⟨w, Finset.mem_erase.mpr ⟨hwu, hw⟩⟩
      let base0 : ∀ _ : ((N v).erase u0.1), S := fun ⟨w, hw⟩ => ctx0 ⟨w, (Finset.mem_erase.mp hw).2⟩
      have hmk0 : ∀ x : S, mkLine base0 x = Function.update ctx0 u0 x := by
        intro x; funext ⟨w, hw⟩
        by_cases hwu : w = u0.1
        · subst hwu
          have heq : (⟨u0.1, hw⟩ : N v) = u0 := Subtype.ext rfl
          simp [mkLine, heq]
        · have hne : (⟨w, hw⟩ : N v) ≠ u0 := fun h => hwu (congrArg Subtype.val h)
          simp [mkLine, base0, hne]
      -- Total occurrences of `a` across all `|S|^(d-1)` lines equals `|S|^(d-1)` (by `hbalanced`)!
      let cnt : (∀ _ : ((N v).erase u0.1), S) → ℕ := fun base =>
        (Finset.univ.filter (fun x : S => f v (mkLine base x) = a)).card
      have hsum_cnt : ∑ base : (∀ _ : ((N v).erase u0.1), S), cnt base = (Fintype.card S) ^ (d - 1) := by
        rw [← hbalanced v a]
        let e : (∀ _ : N v, S) ≃ ((∀ _ : ((N v).erase u0.1), S) × S) :=
          { toFun := fun nbr => (fun ⟨w, hw⟩ => nbr ⟨w, (Finset.mem_erase.mp hw).2⟩, nbr u0)
            invFun := fun p => mkLine p.1 p.2
            left_inv := fun nbr => by
              funext ⟨w, hw⟩
              by_cases hwu : w = u0.1
              · subst hwu
                have heq : (⟨u0.1, hw⟩ : N v) = u0 := Subtype.ext rfl
                simp [mkLine, heq]
              · dsimp only [mkLine]; rw [dite_eq_right hwu]
            right_inv := fun ⟨base, x⟩ => by
              apply Prod.ext
              · funext ⟨w, hw⟩
                dsimp only [mkLine]; rw [dite_eq_right (Finset.mem_erase.mp hw).1]
              · simp [mkLine] }
        have h1 : (Finset.univ.filter (fun nbr : (∀ _ : N v, S) => f v nbr = a)).card =
            (Finset.univ.filter (fun p : (∀ _ : ((N v).erase u0.1), S) × S => f v (mkLine p.1 p.2) = a)).card := by
          refine Finset.card_bij (fun nbr _ => e nbr) ?_ ?_ ?_
          · intro nbr hnbr
            rw [Finset.mem_filter] at hnbr ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            have hinv : mkLine (e nbr).1 (e nbr).2 = nbr := e.left_inv nbr
            rw [hinv]; exact hnbr.2
          · intro n1 _ n2 _ h; exact e.injective h
          · intro p hp
            rw [Finset.mem_filter] at hp
            refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, e.apply_symm_apply p⟩
        rw [h1]
        have h2 : (Finset.univ.filter (fun p : (∀ _ : ((N v).erase u0.1), S) × S => f v (mkLine p.1 p.2) = a)).card =
            ∑ base : (∀ _ : ((N v).erase u0.1), S), cnt base := by
          rw [Finset.card_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun base _ => ?_)
          dsimp only [cnt]; rw [Finset.card_filter]
        exact h2.symm
      have hcnt0 : 2 ≤ cnt base0 := by
        have hsub : ({x1, x2} : Finset S) ⊆ Finset.univ.filter (fun x : S => f v (mkLine base0 x) = a) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [hmk0]⟩
          · rw [Finset.mem_singleton.mp hx2, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, by rw [hmk0]; exact hfa.symm⟩
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair hx12] at this
      -- Since `cnt base0 ≥ 2` and `∑ base, cnt base = |bases|`, SOME `base1 ≠ base0` has `cnt base1 = 0`!
      have hcard_bases : Fintype.card (∀ _ : ((N v).erase u0.1), S) = (Fintype.card S) ^ (d - 1) := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
          Finset.card_erase_of_mem u0.2, hN_card v]
      have hex_base1 : ∃ base1 : (∀ _ : ((N v).erase u0.1), S), base1 ≠ base0 ∧ cnt base1 = 0 := by
        by_contra hall
        push Not at hall
        have hge1 : ∀ base, base ≠ base0 → 1 ≤ cnt base := fun base hb => Nat.pos_of_ne_zero (hall base hb)
        have hgt : Fintype.card (∀ _ : ((N v).erase u0.1), S) <
            ∑ base : (∀ _ : ((N v).erase u0.1), S), cnt base := by
          rw [← Finset.add_sum_erase Finset.univ cnt (Finset.mem_univ base0)]
          have hrest : (Finset.univ.erase base0).card ≤ ∑ base ∈ Finset.univ.erase base0, cnt base := by
            calc (Finset.univ.erase base0).card
                = ∑ _base ∈ Finset.univ.erase base0, 1 := by simp
              _ ≤ ∑ base ∈ Finset.univ.erase base0, cnt base :=
                  Finset.sum_le_sum (fun base hb => hge1 base (Finset.mem_erase.mp hb).1)
          rw [Finset.card_erase_of_mem (Finset.mem_univ base0), Finset.card_univ] at hrest
          have hpos_b : 1 ≤ Fintype.card (∀ _ : ((N v).erase u0.1), S) :=
            Fintype.card_pos_iff.mpr ⟨base0⟩
          omega
        omega
      rcases hex_base1 with ⟨base1, hne10, hcnt1⟩
      -- Line `base1` misses symbol `a`, so it is NOT surjective, hence NOT injective!
      let ctx1 : ∀ _ : N v, S := mkLine base1 x1
      have hmk1 : ∀ x : S, mkLine base1 x = Function.update ctx1 u0 x := by
        intro x; funext ⟨w, hw⟩
        by_cases hwu : w = u0.1
        · subst hwu
          have heq : (⟨u0.1, hw⟩ : N v) = u0 := Subtype.ext rfl
          simp [mkLine, heq]
        · have hne : (⟨w, hw⟩ : N v) ≠ u0 := fun h => hwu (congrArg Subtype.val h)
          simp [mkLine, ctx1, hne]
      have hnotinj1 : ¬ Function.Injective (fun x : S => f v (Function.update ctx1 u0 x)) := by
        intro hinj1
        have hsurj1 := Finite.injective_iff_surjective.mp hinj1
        obtain ⟨x, hx⟩ := hsurj1 a
        have hxmem : x ∈ Finset.univ.filter (fun y : S => f v (mkLine base1 y) = a) := by
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [hmk1]; exact hx⟩
        have hpos : 0 < cnt base1 := Finset.card_pos.mpr ⟨x, hxmem⟩
        omega
      -- Both disjoint lines `base0` and `base1` consume deficit `> m / 2`, so total deficit `t > m`!
      have hd0 := hline_def ctx0 hnotinj
      have hd1 := hline_def ctx1 hnotinj1
      let A0 : Finset (∀ _ : N v, S) := Finset.univ.image (mkLine base0)
      let A1 : Finset (∀ _ : N v, S) := Finset.univ.image (mkLine base1)
      have hdisj : Disjoint A0 A1 := by
        rw [Finset.disjoint_left]
        intro nbr hn0 hn1
        rcases Finset.mem_image.mp hn0 with ⟨y0, _, rfl⟩
        rcases Finset.mem_image.mp hn1 with ⟨y1, _, heq⟩
        apply hne10
        funext ⟨w, hw⟩
        have hwu : w ≠ u0.1 := (Finset.mem_erase.mp hw).1
        have h1 := congrFun heq ⟨w, (Finset.mem_erase.mp hw).2⟩
        dsimp only [mkLine] at h1
        rwa [dite_eq_right hwu, dite_eq_right hwu] at h1
      have hmk_inj : ∀ base, Function.Injective (mkLine base) := fun base y1 y2 h => by
        have := congrFun h u0; simpa [mkLine] using this
      have hsum_A0 : ∑ nbr ∈ A0, ((m - (fib v nbr).card : ℕ) : ℝ) =
          ∑ x : S, ((m - (fib v (Function.update ctx0 u0 x)).card : ℕ) : ℝ) := by
        rw [Finset.sum_image (fun y1 _ y2 _ h => hmk_inj base0 h)]
        refine Finset.sum_congr rfl (fun x _ => by rw [hmk0 x])
      have hsum_A1 : ∑ nbr ∈ A1, ((m - (fib v nbr).card : ℕ) : ℝ) =
          ∑ x : S, ((m - (fib v (Function.update ctx1 u0 x)).card : ℕ) : ℝ) := by
        rw [Finset.sum_image (fun y1 _ y2 _ h => hmk_inj base1 h)]
        refine Finset.sum_congr rfl (fun x _ => by rw [hmk1 x])
      have hsum_le_t : (∑ nbr ∈ A0, ((m - (fib v nbr).card : ℕ) : ℝ)) +
          (∑ nbr ∈ A1, ((m - (fib v nbr).card : ℕ) : ℝ)) ≤ (t : ℝ) := by
        rw [← Finset.sum_union hdisj]
        have hle := Finset.sum_le_univ_sum_of_nonneg (s := A0 ∪ A1)
          (f := fun nbr : (∀ _ : N v, S) => ((m - (fib v nbr).card : ℕ) : ℝ))
          (fun _ => Nat.cast_nonneg _)
        have htot : ∑ nbr : (∀ _ : N v, S), ((m - (fib v nbr).card : ℕ) : ℝ) = (t : ℝ) := by
          exact_mod_cast hsum_def v
        rwa [htot] at hle
      have ht_real : (t : ℝ) < (m : ℝ) := by exact_mod_cast ht_lt
      linarith
    exact Finite.injective_iff_bijective.mp hinj
  exact ⟨hsurj_nbr, f, hf_rec, hf_q⟩

/-- The 11-vertex residual graph `R_11` obtained by deleting `{0, 2, 4, 8, 15}` (vertex `0` and
four of its neighbors, keeping neighbor `1`) from the Clebsch graph (`SharpGap.md` §2). -/
def res11Verts : Fin 11 → Fin 16
  | 0  => 1  | 1  => 3  | 2  => 5  | 3  => 6  | 4  => 7  | 5  => 9
  | 6  => 10 | 7  => 11 | 8  => 12 | 9  => 13 | 10 => 14

def res11Adj (i j : Fin 11) : Prop :=
  clebschAdj (res11Verts i) (res11Verts j)

instance : DecidableRel res11Adj := fun i j => by
  unfold res11Adj; infer_instance

/-- Subset of `Fin 11` given by an 11-bit natural number bitmask. -/
def res11Mask (m : ℕ) : Finset (Fin 11) :=
  Finset.univ.filter (fun i : Fin 11 => (m / 2 ^ i.val) % 2 = 1)

/-- Concrete `Fin 11 → Fin 11` permutation from an 11-entry `Fin 11 → Fin 11` tuple (for `S_4`). -/
def res11Perm (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Fin 11) (i : Fin 11) : Fin 11 :=
  match i.val with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5
  | 6 => a6 | 7 => a7 | 8 => a8 | 9 => a9 | _ => a10

/-- **Theorem 3c (Codex's 10-Inequality `R_11` Residual Entropy Certificate — Pure-Axiom Lean 4):**
For ANY polymatroid `h : Finset (Fin 11) → ℝ` satisfying local neighbor recovery on `res11Adj`
(`∀ x A, (∀ y, res11Adj y x → y ∈ A) → h (insert x A) = h A`),
`2 * h Finset.univ ≤ ∑ i : Fin 11, h {i}`! -/
theorem clebsch_residual_entropy_certificate
    (h : Finset (Fin 11) → ℝ)
    (hh : IsPolymatroid h)
    (hloc : ∀ (x : Fin 11) (A : Finset (Fin 11)),
      (∀ y : Fin 11, res11Adj y x → y ∈ A) → h (insert x A) = h A) :
    2 * h Finset.univ ≤ ∑ i : Fin 11, h {i} := by
  let ha := graphAutAvg res11Adj h
  have hha_poly : IsPolymatroid ha := graphAutAvg_isPolymatroid res11Adj hh
  have hha_loc : ∀ (x : Fin 11) (A : Finset (Fin 11)),
      (∀ y : Fin 11, res11Adj y x → y ∈ A) → ha (insert x A) = ha A :=
    graphAutAvg_local_recovery res11Adj hloc
  -- Polymatroid subadditivity: `ha B - ha A ≤ ∑ i ∈ B \ A, ha {i}` (proved by induction on `B \ A`!).
  have hsubadd : ∀ (A B : Finset (Fin 11)), A ⊆ B →
      ha B - ha A ≤ ∑ i ∈ B \ A, ha {i} := by
    intro A B hAB
    have hstep : ∀ (D : Finset (Fin 11)), ha (A ∪ D) - ha A ≤ ∑ i ∈ D, ha {i} := by
      intro D
      induction D using Finset.induction_on with
      | empty => simp
      | @insert x D hx ih =>
        have h1 : A ∪ insert x D = insert x (A ∪ D) := by simp
        rw [h1, Finset.sum_insert hx]
        have hsm := hha_poly.submod {x} (A ∪ D)
        have hU : {x} ∪ (A ∪ D) = insert x (A ∪ D) := by simp
        have hnonneg : 0 ≤ ha ({x} ∩ (A ∪ D)) := hha_poly.nonneg _
        rw [hU] at hsm
        linarith
    have hEq : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset hAB
    have := hstep (B \ A)
    rwa [hEq] at this
  have hha_empty : ha (res11Mask 0) = 0 := by
    have h0 : res11Mask 0 = ∅ := by decide
    rw [h0, hha_poly.empty_eq]
  -- Helper for 1-vertex local recovery closure between masks
  have c1 : ∀ (m m' : ℕ) (x : Fin 11), insert x (res11Mask m) = res11Mask m' →
      (∀ y : Fin 11, res11Adj y x → y ∈ res11Mask m) →
      ha (res11Mask m') = ha (res11Mask m) := fun m m' x h1 h2 => by
    rw [← h1]; exact hha_loc x (res11Mask m) h2
  -- Helper for submodularity diamond between masks
  have sstep : ∀ (mA mB mU mI : ℕ),
      res11Mask mA ∪ res11Mask mB = res11Mask mU →
      res11Mask mA ∩ res11Mask mB = res11Mask mI →
      ha (res11Mask mU) + ha (res11Mask mI) ≤ ha (res11Mask mA) + ha (res11Mask mB) :=
    fun mA mB mU mI hu hi => by
      rw [← hu, ← hi]; exact hha_poly.submod (res11Mask mA) (res11Mask mB)
  -- 3 subadditivity inequalities from `verify_gap.py`: (0, 14), (0, 14), (24, 345)
  have sa1 : ha (res11Mask 14) ≤ ha {1} + ha {2} + ha {3} := by
    have h1 := hsubadd (res11Mask 0) (res11Mask 14) (by decide)
    have hdiff : res11Mask 14 \ res11Mask 0 = ({1, 2, 3} : Finset (Fin 11)) := by decide
    rw [hdiff, hha_empty, sub_zero,
      Finset.sum_insert (by decide : (1 : Fin 11) ∉ ({2, 3} : Finset (Fin 11))),
      Finset.sum_pair (by decide : (2 : Fin 11) ≠ 3)] at h1
    linarith
  have sa2 : ha (res11Mask 345) - ha (res11Mask 24) ≤ ha {0} + ha {6} + ha {8} := by
    have h1 := hsubadd (res11Mask 24) (res11Mask 345) (by decide)
    have hdiff : res11Mask 345 \ res11Mask 24 = ({0, 6, 8} : Finset (Fin 11)) := by decide
    rw [hdiff,
      Finset.sum_insert (by decide : (0 : Fin 11) ∉ ({6, 8} : Finset (Fin 11))),
      Finset.sum_pair (by decide : (6 : Fin 11) ≠ 8)] at h1
    linarith
  -- 7 submodularity inequalities from `verify_gap.py`:
  -- (8, 71), (8, 323), (30, 1080), (55, 435), (95, 467), (695, 1087), (703, 1015)
  have sm1 := sstep 8 71 79 0 (by decide) (by decide)
  have sm2 := sstep 8 323 331 0 (by decide) (by decide)
  have sm3 := sstep 30 1080 1086 24 (by decide) (by decide)
  have sm4 := sstep 55 435 439 51 (by decide) (by decide)
  have sm5 := sstep 95 467 479 83 (by decide) (by decide)
  have sm6 := sstep 695 1087 1727 55 (by decide) (by decide)
  have sm7 := sstep 703 1015 1023 695 (by decide) (by decide)
  -- Local recovery closures!
  have cl1 := c1 14 30 4 (by decide) (by decide)
  have cl2 := c1 345 1369 10 (by decide) (by decide)
  have cl3 := c1 79 95 4 (by decide) (by decide)
  have cl4 := c1 331 1355 10 (by decide) (by decide)
  have cl5 := c1 1086 1087 0 (by decide) (by decide)
  have cl6 := c1 439 951 9 (by decide) (by decide)
  have cl7 := c1 479 1503 10 (by decide) (by decide)
  have cl8a := c1 1727 1791 6 (by decide) (by decide)
  have cl8b := c1 1791 2047 8 (by decide) (by decide)
  have cl9 := c1 1023 2047 10 (by decide) (by decide)
  -- 7 nontrivial `S_4` orbit equalities!
  have o1 : ha (res11Mask 30) = ha (res11Mask 1080) :=
    graphAutAvg_eq_of_map res11Adj h _ _ (res11Perm 0 5 10 4 3 1 6 7 9 8 2) (by decide) (by decide) (by decide)
  have o2 : ha (res11Mask 51) = ha (res11Mask 71) :=
    graphAutAvg_eq_of_map res11Adj h _ _ (res11Perm 0 2 10 7 6 1 3 4 9 8 5) (by decide) (by decide) (by decide)
  have o3 : ha (res11Mask 83) = ha (res11Mask 323) :=
    graphAutAvg_eq_of_map res11Adj h _ _ (res11Perm 0 1 10 9 8 5 6 7 4 3 2) (by decide) (by decide) (by decide)
  have o4 : ha (res11Mask 1355) = ha (res11Mask 435) :=
    graphAutAvg_eq_of_map res11Adj h _ _ (res11Perm 0 5 2 8 9 10 4 3 7 6 1) (by decide) (by decide) (by decide)
  have o5 : ha (res11Mask 1369) = ha (res11Mask 467) :=
    graphAutAvg_eq_of_map res11Adj h _ _ (res11Perm 0 2 10 7 6 5 8 9 4 3 1) (by decide) (by decide) (by decide)
  have o6 : ha (res11Mask 951) = ha (res11Mask 703) :=
    graphAutAvg_eq_of_map res11Adj h _ _ (res11Perm 0 5 1 6 7 2 8 9 3 4 10) (by decide) (by decide) (by decide)
  have o7 : ha (res11Mask 1503) = ha (res11Mask 1015) :=
    graphAutAvg_eq_of_map res11Adj h _ _ (res11Perm 0 1 5 6 7 10 9 8 4 3 2) (by decide) (by decide) (by decide)
  -- Singleton orbit equalities: `{1, 2, 5, 10}` (size 4) and `{3, 4, 6, 7, 8, 9}` (size 6)!
  have hs12 : ha {1} = ha {2} :=
    graphAutAvg_eq_of_map res11Adj h _ _ (res11Perm 0 2 1 3 4 5 8 9 6 7 10) (by decide) (by decide) (by decide)
  have hs15 : ha {1} = ha {5} :=
    graphAutAvg_eq_of_map res11Adj h _ _ (res11Perm 0 5 1 6 7 2 8 9 3 4 10) (by decide) (by decide) (by decide)
  have hs110 : ha {1} = ha {10} :=
    graphAutAvg_eq_of_map res11Adj h _ _ (res11Perm 0 10 1 9 8 2 7 6 3 4 5) (by decide) (by decide) (by decide)
  have hs34 : ha {3} = ha {4} :=
    graphAutAvg_eq_of_map res11Adj h _ _ (res11Perm 0 5 10 4 3 1 6 7 9 8 2) (by decide) (by decide) (by decide)
  have hs36 : ha {3} = ha {6} :=
    graphAutAvg_eq_of_map res11Adj h _ _ (res11Perm 0 1 5 6 7 2 3 4 8 9 10) (by decide) (by decide) (by decide)
  have hs37 : ha {3} = ha {7} :=
    graphAutAvg_eq_of_map res11Adj h _ _ (res11Perm 0 2 10 7 6 1 3 4 9 8 5) (by decide) (by decide) (by decide)
  have hs38 : ha {3} = ha {8} :=
    graphAutAvg_eq_of_map res11Adj h _ _ (res11Perm 0 2 5 8 9 1 3 4 6 7 10) (by decide) (by decide) (by decide)
  have hs39 : ha {3} = ha {9} :=
    graphAutAvg_eq_of_map res11Adj h _ _ (res11Perm 0 1 10 9 8 2 3 4 7 6 5) (by decide) (by decide) (by decide)
  have hm8 : res11Mask 8 = ({3} : Finset (Fin 11)) := by decide
  have hm2047 : res11Mask 2047 = Finset.univ := by decide
  have hha_univ : ha (res11Mask 2047) = h Finset.univ := by
    rw [hm2047]; exact graphAutAvg_univ res11Adj h
  have hsum_sing : ∑ i : Fin 11, h {i} =
      ha {0} + 4 * ha {1} + 6 * ha {3} := by
    rw [← graphAutAvg_sum_singletons res11Adj h]
    have hexp : ∑ i : Fin 11, ha {i} =
        ha {0} + ha {1} + ha {2} + ha {3} + ha {4} + ha {5} +
        ha {6} + ha {7} + ha {8} + ha {9} + ha {10} := by
      have hu : (Finset.univ : Finset (Fin 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
      rw [hu]
      simp only [Finset.sum_insert (by decide : (0 : Fin 11) ∉ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset (Fin 11))),
        Finset.sum_insert (by decide : (1 : Fin 11) ∉ ({2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset (Fin 11))),
        Finset.sum_insert (by decide : (2 : Fin 11) ∉ ({3, 4, 5, 6, 7, 8, 9, 10} : Finset (Fin 11))),
        Finset.sum_insert (by decide : (3 : Fin 11) ∉ ({4, 5, 6, 7, 8, 9, 10} : Finset (Fin 11))),
        Finset.sum_insert (by decide : (4 : Fin 11) ∉ ({5, 6, 7, 8, 9, 10} : Finset (Fin 11))),
        Finset.sum_insert (by decide : (5 : Fin 11) ∉ ({6, 7, 8, 9, 10} : Finset (Fin 11))),
        Finset.sum_insert (by decide : (6 : Fin 11) ∉ ({7, 8, 9, 10} : Finset (Fin 11))),
        Finset.sum_insert (by decide : (7 : Fin 11) ∉ ({8, 9, 10} : Finset (Fin 11))),
        Finset.sum_insert (by decide : (8 : Fin 11) ∉ ({9, 10} : Finset (Fin 11))),
        Finset.sum_pair (by decide : (9 : Fin 11) ≠ 10)]
      ring
    rw [hexp, ← hs12, ← hs15, ← hs110, ← hs34, ← hs36, ← hs37, ← hs38, ← hs39]
    ring
  rw [hm8] at sm1 sm2
  linarith

/-- Helper: Clebsch residual slices satisfy `2 * P.ent ≤ 2 * log (|S|^5) + P.H (fun c => c.1 u)`. -/
private lemma clebsch_residual_slice_entropy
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
  -- Map `R_11` onto `V \ ({v} ∪ (N(v) \ {u}))` via `clebschAut (v, k)` where `xor16 v (clebschStep k) = u`!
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
    · have hyx : res11Adj y x := by
        unfold res11Adj
        exact (clebschAut_adj (v, k) (res11Verts y) (res11Verts x)).mp hw
      exact hnbr y hyx
  have hcert := clebsch_residual_entropy_certificate h hh_poly hh_loc
  -- `restrictX X11 Finset.univ` is INJECTIVE on `{c // c ∈ F}` (since the other 5 coords are fixed on `F`)!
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
  -- Bound the 10 singletons `i ≠ 0` by `log |S|`, keeping `h {0} = P.H (fun c => c.1 u)`!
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

/-- Helper: in `K_{N, N}`, any non-constant labeling of left and right vertices has at least `N`
disagreeing edges (`SharpGap.md` §3). -/
private lemma complete_bipartite_disagree_ge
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
    -- Now `cR r1 = cL l0 ≠ cR r0`, so EVERY `l : L` disagrees with either `r0` or `r1`!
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

/-- **Theorem 3d (Sharp Clebsch Second-Best Gap & Unique Optimal Completion — `SharpGap.md` §§1–4):**
For ANY finite alphabet `S` and ANY storage code `C ⊆ (Fin 16 → S)` with strictly more than
`|S|^10 - |S|^5` words (`(Fintype.card S) ^ 10 - (Fintype.card S) ^ 5 < C.card`, no linearity or
reversibility assumed!):
1. There exist a finite abelian group structure `inst : AddCommGroup S` and coordinate relabelings
   `π : Fin 16 → (S ≃ S)` whose optimal code `C_opt := {c | (fun v => π v (c v)) ∈ clebschGroupCode S}`
   satisfies `C ⊆ C_opt` and `C_opt.card = (Fintype.card S) ^ 10`;
2. **Unique optimal extension:** EVERY optimal Clebsch storage code `C'` with `C ⊆ C'` and
   `C'.card = (Fintype.card S) ^ 10` equals `C_opt`;
3. **Sharp strategy gap:** EVERY deterministic local strategy `g : Fin 16 → (Fin 16 → S) → S`
   recovering `C` has fixed-point set `{c | ∀ v, g v c = c v} = C_opt` of exact cardinality
   `|S|^10` — so NO deterministic strategy on Clebsch can achieve a win count strictly between
   `|S|^10 - |S|^5` and `|S|^10`! -/
theorem clebsch_sharp_gap_unique_completion
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (C : Finset (Fin 16 → S))
    (hrec : ∀ x : Fin 16, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
      (∀ y : Fin 16, clebschAdj y x → c₁ y = c₂ y) → c₁ x = c₂ x)
    (hbig : (Fintype.card S) ^ 10 - (Fintype.card S) ^ 5 < C.card) :
    ∃ (inst : AddCommGroup S) (π : Fin 16 → (S ≃ S)),
      let C_opt : Finset (Fin 16 → S) :=
        Finset.univ.filter (fun c => (fun v => π v (c v)) ∈ @clebschGroupCode S inst _ _)
      C ⊆ C_opt ∧
      C_opt.card = (Fintype.card S) ^ 10 ∧
      (∀ C' : Finset (Fin 16 → S), C ⊆ C' →
        (∀ x : Fin 16, ∀ c₁ ∈ C', ∀ c₂ ∈ C',
          (∀ y : Fin 16, clebschAdj y x → c₁ y = c₂ y) → c₁ x = c₂ x) →
        C'.card = (Fintype.card S) ^ 10 → C' = C_opt) ∧
      (∀ (g : Fin 16 → (Fin 16 → S) → S),
        (∀ x c₁ c₂, (∀ y, clebschAdj y x → c₁ y = c₂ y) → g x c₁ = g x c₂) →
        (∀ c ∈ C, ∀ x, g x c = c x) →
        Finset.univ.filter (fun c : Fin 16 → S => ∀ x, g x c = c x) = C_opt) := by
  classical
  have hS_pos : 1 ≤ Fintype.card S := Fintype.card_pos
  have hm_pos : 1 ≤ (Fintype.card S) ^ 5 := Nat.one_le_pow 5 _ hS_pos
  have hpow10 : (Fintype.card S) ^ 5 * (Fintype.card S) ^ 5 = (Fintype.card S) ^ 10 := by ring
  have hclebsch_symm : ∀ u v : Fin 16, clebschAdj u v → clebschAdj v u := by decide
  have hclebsch_reg : ∀ v : Fin 16, (Finset.univ.filter (fun u : Fin 16 => clebschAdj u v)).card = 5 := by
    decide
  -- Step 1: Apply Theorem 3b (`regular_residual_stability_reversibility`) + `clebsch_residual_slice_entropy`!
  have hstab := regular_residual_stability_reversibility clebschAdj hclebsch_symm
    5 ((Fintype.card S) ^ 5) (by omega) hm_pos hclebsch_reg C hrec
    (clebsch_residual_slice_entropy C hrec)
  have hbig' : (Fintype.card S) ^ 5 * (Fintype.card S) ^ 5 - (Fintype.card S) ^ 5 < C.card := by
    rwa [hpow10]
  obtain ⟨hsurj_N, fN, hfN_rec, hfN_q⟩ := hstab.2 hbig'
  -- Re-index `fN` by `k : Fin 5` via `clebschStep k`!
  let Nv : Fin 16 → Finset (Fin 16) := fun v => Finset.univ.filter (fun u => clebschAdj u v)
  have hstep_mem : ∀ (v : Fin 16) (k : Fin 5), xor16 v (clebschStep k) ∈ Nv v := by
    intro v k; rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (clebschAdj_iff_exists_step v _).mpr ⟨k, rfl⟩⟩
  let eN : ∀ v : Fin 16, Fin 5 ≃ Nv v := fun v =>
    Equiv.ofBijective (fun k : Fin 5 => ⟨xor16 v (clebschStep k), hstep_mem v k⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun j1 j2 h => clebschStep_xor_inj v j1 j2 (congrArg Subtype.val h),
         by rw [Fintype.card_fin, Fintype.card_coe, hclebsch_reg v]⟩)
  let f : Fin 16 → (Fin 5 → S) → S := fun v x => fN v (fun w => x ((eN v).symm w))
  have hf_rec : ∀ c ∈ C, ∀ v : Fin 16, f v (fun k => c (xor16 v (clebschStep k))) = c v := by
    intro c hc v
    dsimp only [f]
    have h1 : (fun w : Nv v => c (xor16 v (clebschStep ((eN v).symm w)))) = fun w : Nv v => c w.1 := by
      funext w
      have hw := congrArg Subtype.val ((eN v).apply_symm_apply w)
      exact congrArg c hw
    rw [h1]
    exact hfN_rec c hc v
  have hf_q : ∀ v : Fin 16, IsQuasigroupOp (f v) := by
    intro v k ctx
    have hcomp : (fun x : S => f v (Function.update ctx k x)) =
        fun x : S => fN v (Function.update (fun w => ctx ((eN v).symm w)) (eN v k) x) := by
      funext x; dsimp only [f]; congr 1; funext w
      by_cases hw : w = eN v k
      · subst hw; simp
      · have hne : (eN v).symm w ≠ k := fun h => hw (by rw [← h, (eN v).apply_symm_apply])
        simp [hw, hne]
    rw [hcomp]
    exact hfN_q v (eN v k) _
  -- Step 2: Bipartite hole-counting (`SharpGap.md` §3) recovers full shared-pair fiber compatibility!
  have hshared_fib : ∀ (v : Fin 16) (k1 k2 : Fin 5), k1 ≠ k2 →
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
        _ = xor16 (xor16 (xor16 O (clebschStep (p 3))) (clebschStep (p 4))) (clebschStep (p 0)) := by
              rw [h123.1]
        _ = xor16 (xor16 (xor16 O (clebschStep (p 0))) (clebschStep k1)) (clebschStep k2) := by
              rw [hp3, hp4]; ac_rfl
        _ = w := by rw [hT0_eq]
    let T1 := xor16 O (s 1)
    let T2 := xor16 O (s 2)
    let P := xor16 (xor16 O (s 3)) (s 4)
    let J1 := clebschFrame10 O p 2
    -- Project `C` injectively into `Fin 10 → S`, leaving `< |S|^5` holes!
    let proj : {c // c ∈ C} → (Fin 10 → S) := fun c i => c.1 (clebschFrame10 O p i)
    have hproj_inj := clebsch_frame_free10_injective C f hf_q hf_rec O p
    let present : Finset (Fin 10 → S) := Finset.univ.image proj
    let holes : Finset (Fin 10 → S) := Finset.univ \ present
    have hholes_lt : holes.card < (Fintype.card S) ^ 5 := by
      have hpres : present.card = C.card := by
        rw [Finset.card_image_of_injective _ hproj_inj, Finset.card_univ, Fintype.card_coe]
      have htot : (Finset.univ : Finset (Fin 10 → S)).card = (Fintype.card S) ^ 10 := by
        rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), htot, hpres]
      omega
    -- Left contexts `L = S × S × S` (`(vO, vJ2, vJ1)`) and right contexts `R = S × S × S` (`(t1, t2, j0)`).
    -- Define the two-input fiber-equivalence predicate `Bool`-table `(S × S) × (S × S) → Bool` for each!
    let mkVctx : (S × S × S) → Fin 5 → S := fun ⟨vO, vJ2, vJ1⟩ k => match (p.symm k).val with
      | 0 => vO | 1 => vJ2 | 2 => vJ1 | _ => vO
    let mkWctx : (S × S × S) → Fin 5 → S := fun ⟨t1, t2, _⟩ k => match (p.symm k).val with
      | 0 => t1 | 1 => t2 | 2 => t1 | _ => t1
    -- For right context `R = (t1, t2, j0)` and pair `(a, b)`, `invP R a b` is the unique `z : S` with
    -- `f w (p 0 ↦ z, p 1 ↦ t2, p 2 ↦ t1, p 3 ↦ b, p 4 ↦ a) = j0`!
    let invP : (S × S × S) → S → S → S := fun ⟨t1, t2, j0⟩ a b =>
      let base := Function.update (Function.update (mkWctx (t1, t2, j0)) k2 a) k1 b
      (Equiv.ofBijective (fun z => f w (Function.update base (p 0) z)) (hf_q w (p 0) base)).symm j0
    let partL : (S × S × S) → ((S × S) × (S × S) → Bool) := fun l q =>
      decide (f v (Function.update (Function.update (mkVctx l) k1 q.1.1) k2 q.1.2) =
        f v (Function.update (Function.update (mkVctx l) k1 q.2.1) k2 q.2.2))
    let partR : (S × S × S) → ((S × S) × (S × S) → Bool) := fun r q =>
      decide (invP r q.1.1 q.1.2 = invP r q.2.1 q.2.2)
    -- Every disagreeing pair `(l, r)` produces `≥ |S|^2` disjoint holes (one per `(vy1, vy2)`!)!
    have hpart_all_eq : ∀ (l r : S × S × S), partL l = partR r := by
      by_contra hnot
      push Not at hnot
      have hdis_ge := complete_bipartite_disagree_ge (L := S × S × S) (R := S × S × S) rfl
        partL partR hnot
      let Dis := Finset.univ.filter (fun lr : (S × S × S) × (S × S × S) => partL lr.1 ≠ partR lr.2)
      -- For every `(l, r) ∈ Dis` and every `(vy1, vy2) : S × S`, construct a hole `H(l, r, vy1, vy2) ∈ holes`!
      have hhole_ex : ∀ (l r : S × S × S), partL l ≠ partR r → ∀ (vy1 vy2 : S),
          ∃ (a b : S),
            let vO := l.1; let vJ2 := l.2.1; let vJ1 := l.2.2
            let t1 := r.1; let t2 := r.2.1; let j0 := r.2.2
            let baseT1 : Fin 5 → S := fun k => match (p.symm k).val with
              | 0 => vJ2 | 1 => vO | 2 => j0 | 3 => vO | _ => vy1
            let vx1 := (Equiv.ofBijective _ (hf_q T1 (p 3) baseT1)).symm t1
            let baseT2 : Fin 5 → S := fun k => match (p.symm k).val with
              | 0 => vJ1 | 1 => j0 | 2 => vO | 3 => vO | _ => vy2
            let vx2 := (Equiv.ofBijective _ (hf_q T2 (p 3) baseT2)).symm t2
            (fun i : Fin 10 => match i.val with
              | 0 => vO | 1 => j0 | 2 => vJ1 | 3 => vJ2 | 4 => a | 5 => b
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
        by_contra hall_pres
        push Not at hall_pres
        -- Every `(u1, u2)` is NOT in `holes`, hence IS in `present`!
        have hcw : ∀ u1 u2 : S, ∃ c ∈ C, ∀ i : Fin 10, c (clebschFrame10 O p i) = mk10 u1 u2 i := by
          intro u1 u2
          have hmem : mk10 u1 u2 ∈ present := by
            by_contra hnp
            exact hall_pres u1 u2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnp⟩)
          rcases Finset.mem_image.mp hmem with ⟨⟨c, hc⟩, _, hc10⟩
          exact ⟨c, hc, fun i => congrFun hc10 i⟩
        -- Evaluate `cw v`, `cw T1`, `cw T2`, `cw P` for any such codeword `cw`!
        have heval : ∀ (u1 u2 : S) (cw : Fin 16 → S), cw ∈ C →
            (∀ i : Fin 10, cw (clebschFrame10 O p i) = mk10 u1 u2 i) →
            cw v = f v (Function.update (Function.update (mkVctx (vO, vJ2, vJ1)) k1 u1) k2 u2) ∧
            cw T1 = t1 ∧ cw T2 = t2 ∧ cw P = invP (t1, t2, j0) u1 u2 := by
          intro u1 u2 cw hcw hcw10
          have hx0_eq : xor16 v (clebschStep k1) = clebschFrame10 O p 4 := by
            dsimp only [clebschFrame10]; rw [← hT0_eq, hp3]; rfl
          have hy0_eq : xor16 v (clebschStep k2) = clebschFrame10 O p 5 := by
            dsimp only [clebschFrame10]; rw [← hT0_eq, hp4]; rfl
          have hcv : cw v = f v (Function.update (Function.update (mkVctx (vO, vJ2, vJ1)) k1 u1) k2 u2) := by
            rw [← hf_rec cw hcw v]
            suffices harg : (fun k => cw (xor16 v (clebschStep k))) =
                Function.update (Function.update (mkVctx (vO, vJ2, vJ1)) k1 u1) k2 u2 by rw [harg]
            funext k
            have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
            rw [hk]; generalize p.symm k = r
            fin_cases r
            · change cw (xor16 v (clebschStep (p 0))) = _
              have hne1 : p 0 ≠ k1 := by rw [← hp3]; intro h; exact absurd (p.injective h) (by decide)
              have hne2 : p 0 ≠ k2 := by rw [← hp4]; intro h; exact absurd (p.injective h) (by decide)
              have h0 : xor16 v (clebschStep (p 0)) = clebschFrame10 O p 0 := rfl
              rw [h0, hcw10 0]; simp [mk10, mkVctx, hne1, hne2]
            · change cw (xor16 v (clebschStep (p 1))) = _
              have hne1 : p 1 ≠ k1 := by rw [← hp3]; intro h; exact absurd (p.injective h) (by decide)
              have hne2 : p 1 ≠ k2 := by rw [← hp4]; intro h; exact absurd (p.injective h) (by decide)
              have h1 : xor16 v (clebschStep (p 1)) = clebschFrame10 O p 3 := by
                dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
              rw [h1, hcw10 3]; simp [mk10, mkVctx, hne1, hne2]
            · change cw (xor16 v (clebschStep (p 2))) = _
              have hne1 : p 2 ≠ k1 := by rw [← hp3]; intro h; exact absurd (p.injective h) (by decide)
              have hne2 : p 2 ≠ k2 := by rw [← hp4]; intro h; exact absurd (p.injective h) (by decide)
              have h2 : xor16 v (clebschStep (p 2)) = clebschFrame10 O p 2 := by
                dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
              rw [h2, hcw10 2]; simp [mk10, mkVctx, hne1, hne2]
            · change cw (xor16 v (clebschStep (p 3))) =
                  Function.update (Function.update (mkVctx (vO, vJ2, vJ1)) k1 u1) k2 u2 (p 3)
              rw [hp3, hx0_eq, hcw10 4, Function.update_of_ne hk12, Function.update_self]; rfl
            · change cw (xor16 v (clebschStep (p 4))) =
                  Function.update (Function.update (mkVctx (vO, vJ2, vJ1)) k1 u1) k2 u2 (p 4)
              rw [hp4, hy0_eq, hcw10 5, Function.update_self]; rfl
          have hcT1 : cw T1 = t1 := by
            rw [← hf_rec cw hcw T1, ← hvx1]
            suffices harg : (fun k => cw (xor16 T1 (clebschStep k))) =
                Function.update baseT1 (p 3) vx1 by rw [harg]
            funext k
            have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
            rw [hk]; generalize p.symm k = r
            fin_cases r
            · change cw (xor16 T1 (clebschStep (p 0))) = _
              have hne : p 0 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
              have heq : xor16 T1 (clebschStep (p 0)) = clebschFrame10 O p 3 := by
                dsimp only [T1, clebschFrame10, s]; ac_rfl
              rw [heq, hcw10 3]; simp [mk10, baseT1, hne]
            · change cw (xor16 T1 (clebschStep (p 1))) = _
              have hne : p 1 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
              have heq : xor16 T1 (clebschStep (p 1)) = clebschFrame10 O p 0 := xor16_cancel_right _ _
              rw [heq, hcw10 0]; simp [mk10, baseT1, hne]
            · change cw (xor16 T1 (clebschStep (p 2))) = _
              have hne : p 2 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
              have heq : xor16 T1 (clebschStep (p 2)) = clebschFrame10 O p 1 := rfl
              rw [heq, hcw10 1]; simp [mk10, baseT1, hne]
            · change cw (xor16 T1 (clebschStep (p 3))) = _
              have heq : xor16 T1 (clebschStep (p 3)) = clebschFrame10 O p 6 := rfl
              rw [heq, hcw10 6]; simp [mk10]
            · change cw (xor16 T1 (clebschStep (p 4))) = _
              have hne : p 4 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
              have heq : xor16 T1 (clebschStep (p 4)) = clebschFrame10 O p 7 := rfl
              rw [heq, hcw10 7]; simp [mk10, baseT1, hne]
          have hcT2 : cw T2 = t2 := by
            rw [← hf_rec cw hcw T2, ← hvx2]
            suffices harg : (fun k => cw (xor16 T2 (clebschStep k))) =
                Function.update baseT2 (p 3) vx2 by rw [harg]
            funext k
            have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
            rw [hk]; generalize p.symm k = r
            fin_cases r
            · change cw (xor16 T2 (clebschStep (p 0))) = _
              have hne : p 0 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
              have heq : xor16 T2 (clebschStep (p 0)) = clebschFrame10 O p 2 := by
                dsimp only [T2, clebschFrame10, s]; ac_rfl
              rw [heq, hcw10 2]; simp [mk10, baseT2, hne]
            · change cw (xor16 T2 (clebschStep (p 1))) = _
              have hne : p 1 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
              have heq : xor16 T2 (clebschStep (p 1)) = clebschFrame10 O p 1 := by
                dsimp only [T2, clebschFrame10, s]; ac_rfl
              rw [heq, hcw10 1]; simp [mk10, baseT2, hne]
            · change cw (xor16 T2 (clebschStep (p 2))) = _
              have hne : p 2 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
              have heq : xor16 T2 (clebschStep (p 2)) = clebschFrame10 O p 0 := xor16_cancel_right _ _
              rw [heq, hcw10 0]; simp [mk10, baseT2, hne]
            · change cw (xor16 T2 (clebschStep (p 3))) = _
              have heq : xor16 T2 (clebschStep (p 3)) = clebschFrame10 O p 8 := rfl
              rw [heq, hcw10 8]; simp [mk10]
            · change cw (xor16 T2 (clebschStep (p 4))) = _
              have hne : p 4 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
              have heq : xor16 T2 (clebschStep (p 4)) = clebschFrame10 O p 9 := rfl
              rw [heq, hcw10 9]; simp [mk10, baseT2, hne]
          have hcP : cw P = invP (t1, t2, j0) u1 u2 := by
            dsimp only [invP]
            symm
            rw [Equiv.symm_apply_eq]
            change j0 = f w (Function.update (Function.update (Function.update (mkWctx (t1, t2, j0)) k2 u1) k1 u2) (p 0) (cw P))
            symm
            have hcw_j0 : cw w = j0 := by rw [← hJ0_eq, hcw10 1]; rfl
            rw [← hcw_j0, ← hf_rec cw hcw w]
            let baseW := Function.update (Function.update (mkWctx (t1, t2, j0)) k2 u1) k1 u2
            suffices harg : Function.update baseW (p 0) (cw P) =
                (fun k => cw (xor16 w (clebschStep k))) by rw [harg]
            funext k
            have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
            rw [hk]; generalize p.symm k = r
            have hp0_ne1 : p 0 ≠ k1 := by rw [← hp3]; intro h; exact absurd (p.injective h) (by decide)
            have hp0_ne2 : p 0 ≠ k2 := by rw [← hp4]; intro h; exact absurd (p.injective h) (by decide)
            have hp1_ne0 : p 1 ≠ p 0 := fun h => absurd (p.injective h) (by decide)
            have hp1_ne1 : p 1 ≠ k1 := by rw [← hp3]; intro h; exact absurd (p.injective h) (by decide)
            have hp1_ne2 : p 1 ≠ k2 := by rw [← hp4]; intro h; exact absurd (p.injective h) (by decide)
            have hp2_ne0 : p 2 ≠ p 0 := fun h => absurd (p.injective h) (by decide)
            have hp2_ne1 : p 2 ≠ k1 := by rw [← hp3]; intro h; exact absurd (p.injective h) (by decide)
            have hp2_ne2 : p 2 ≠ k2 := by rw [← hp4]; intro h; exact absurd (p.injective h) (by decide)
            fin_cases r
            · change Function.update baseW (p 0) (cw P) (p 0) = cw (xor16 w (clebschStep (p 0)))
              have heq : xor16 w (clebschStep (p 0)) = P := by rw [← hJ0_eq]; exact h123.1
              simp [heq]
            · change Function.update baseW (p 0) (cw P) (p 1) = cw (xor16 w (clebschStep (p 1)))
              have heq : xor16 w (clebschStep (p 1)) = T2 := by
                rw [← hJ0_eq]; show xor16 (xor16 (xor16 O (clebschStep (p 1))) (clebschStep (p 2))) (clebschStep (p 1)) =
                  xor16 O (clebschStep (p 2))
                calc _ = xor16 (xor16 (xor16 O (clebschStep (p 2))) (clebschStep (p 1))) (clebschStep (p 1)) := by ac_rfl
                  _ = xor16 O (clebschStep (p 2)) := xor16_cancel_right _ _
              rw [heq, hcT2]; simp [baseW, mkWctx, hp1_ne0, hp1_ne1, hp1_ne2]
            · change Function.update baseW (p 0) (cw P) (p 2) = cw (xor16 w (clebschStep (p 2)))
              have heq : xor16 w (clebschStep (p 2)) = T1 := by rw [← hJ0_eq]; exact xor16_cancel_right _ _
              rw [heq, hcT1]; simp [baseW, mkWctx, hp2_ne0, hp2_ne1, hp2_ne2]
            · change Function.update baseW (p 0) (cw P) (p 3) = cw (xor16 w (clebschStep (p 3)))
              have heq : xor16 w (clebschStep (p 3)) = clebschFrame10 O p 5 := by
                rw [← hJ0_eq]; exact h123.2.1
              rw [heq, hcw10 5]; simp [baseW, mk10, hp3, Ne.symm hp0_ne1]
            · change Function.update baseW (p 0) (cw P) (p 4) = cw (xor16 w (clebschStep (p 4)))
              have heq : xor16 w (clebschStep (p 4)) = clebschFrame10 O p 4 := by
                rw [← hJ0_eq]; exact h123.2.2.1
              rw [heq, hcw10 4]; simp [baseW, mk10, hp4, Ne.symm hp0_ne2, Ne.symm hk12]
          exact ⟨hcv, hcT1, hcT2, hcP⟩
        -- Now prove `partL (vO, vJ2, vJ1) = partR (t1, t2, j0)` via `J1`, contradicting `hdis`!
        apply hdis
        funext ⟨⟨a, b⟩, ⟨a', b'⟩⟩
        obtain ⟨c1, hc1, hc1_at⟩ := hcw a b
        obtain ⟨c2, hc2, hc2_at⟩ := hcw a' b'
        obtain ⟨hv1, _, hT2_1, hP1⟩ := heval a b c1 hc1 hc1_at
        obtain ⟨hv2, _, hT2_2, hP2⟩ := heval a' b' c2 hc2 hc2_at
        -- At `J1`, `c1 v = c2 v ↔ c1 P = c2 P`!
        have hJ1_iff : c1 v = c2 v ↔ c1 P = c2 P := by
          have hJ1_eq : f J1 (fun k => c1 (xor16 J1 (clebschStep k))) =
              f J1 (fun k => c2 (xor16 J1 (clebschStep k))) := by
            rw [hf_rec c1 hc1 J1, hf_rec c2 hc2 J1, hc1_at 2, hc2_at 2]; rfl
          have hJ1_p1 : xor16 J1 (clebschStep (p 1)) = P := h123.2.2.2.1
          have hJ1_p2 : xor16 J1 (clebschStep (p 2)) = v := by
            show xor16 (xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 2))) (clebschStep (p 2)) = v
            rw [xor16_cancel_right, hT0_eq]
          have hJ1_fixed : ∀ k : Fin 5, k ≠ p 1 → k ≠ p 2 →
              c1 (xor16 J1 (clebschStep k)) = c2 (xor16 J1 (clebschStep k)) := by
            intro k hk1 hk2'
            have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
            rw [hk]; generalize hr : p.symm k = r
            have hr1 : r ≠ 1 := fun h => hk1 (by rw [hk, hr, h])
            have hr2 : r ≠ 2 := fun h => hk2' (by rw [hk, hr, h])
            fin_cases r
            · change c1 (xor16 J1 (clebschStep (p 0))) = c2 (xor16 J1 (clebschStep (p 0)))
              have heq : xor16 J1 (clebschStep (p 0)) = T2 := by
                show xor16 (xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 2))) (clebschStep (p 0)) =
                  xor16 O (clebschStep (p 2))
                calc _ = xor16 (xor16 (xor16 O (clebschStep (p 2))) (clebschStep (p 0))) (clebschStep (p 0)) := by ac_rfl
                  _ = xor16 O (clebschStep (p 2)) := xor16_cancel_right _ _
              rw [heq, hT2_1, hT2_2]
            · exact absurd rfl hr1
            · exact absurd rfl hr2
            · change c1 (xor16 J1 (clebschStep (p 3))) = c2 (xor16 J1 (clebschStep (p 3)))
              rw [show xor16 J1 (clebschStep (p 3)) = clebschFrame10 O p 7 from h123.2.2.2.2.1,
                hc1_at 7, hc2_at 7]; rfl
            · change c1 (xor16 J1 (clebschStep (p 4))) = c2 (xor16 J1 (clebschStep (p 4)))
              rw [show xor16 J1 (clebschStep (p 4)) = clebschFrame10 O p 6 from h123.2.2.2.2.2,
                hc1_at 6, hc2_at 6]; rfl
          constructor
          · intro hveq
            have hupd : (fun k => c2 (xor16 J1 (clebschStep k))) =
                Function.update (fun k => c1 (xor16 J1 (clebschStep k))) (p 1) (c2 P) := by
              funext k; by_cases hk1 : k = p 1
              · subst hk1; simp [hJ1_p1]
              · by_cases hk2' : k = p 2
                · subst hk2'; simp [hk1, hJ1_p2, hveq]
                · simp [hk1, hJ1_fixed k hk1 hk2']
            have hupd1 : (fun k => c1 (xor16 J1 (clebschStep k))) =
                Function.update (fun k => c1 (xor16 J1 (clebschStep k))) (p 1) (c1 P) := by
              funext k; by_cases hk1 : k = p 1
              · subst hk1; simp [hJ1_p1]
              · simp [hk1]
            conv_lhs at hJ1_eq => rw [hupd1]
            conv_rhs at hJ1_eq => rw [hupd]
            exact (hf_q J1 (p 1) _).1 hJ1_eq
          · intro hPeq
            have hupd : (fun k => c2 (xor16 J1 (clebschStep k))) =
                Function.update (fun k => c1 (xor16 J1 (clebschStep k))) (p 2) (c2 v) := by
              funext k; by_cases hk2' : k = p 2
              · subst hk2'; simp [hJ1_p2]
              · by_cases hk1 : k = p 1
                · subst hk1; simp [hk2', hJ1_p1, hPeq]
                · simp [hk2', hJ1_fixed k hk1 hk2']
            have hupd1 : (fun k => c1 (xor16 J1 (clebschStep k))) =
                Function.update (fun k => c1 (xor16 J1 (clebschStep k))) (p 2) (c1 v) := by
              funext k; by_cases hk2' : k = p 2
              · subst hk2'; simp [hJ1_p2]
              · simp [hk2']
            conv_lhs at hJ1_eq => rw [hupd1]
            conv_rhs at hJ1_eq => rw [hupd]
            exact (hf_q J1 (p 2) _).1 hJ1_eq
        simp only [partL, partR, decide_eq_decide]
        rwa [hv1, hv2, hP1, hP2] at hJ1_iff
      -- Inject `Dis × (S × S)` into `holes`, yielding `|S|^5 ≤ Dis.card * |S|^2 ≤ holes.card < |S|^5`!
      let mkHole : {lr // lr ∈ Dis} × (S × S) → (Fin 10 → S) := fun ⟨⟨⟨l, r⟩, hlr⟩, ⟨vy1, vy2⟩⟩ =>
        let hdis := (Finset.mem_filter.mp hlr).2
        let a := (hhole_ex l r hdis vy1 vy2).choose
        let b := (hhole_ex l r hdis vy1 vy2).choose_spec.choose
        let baseT1 : Fin 5 → S := fun k => match (p.symm k).val with
          | 0 => l.2.1 | 1 => l.1 | 2 => r.2.2 | 3 => l.1 | _ => vy1
        let vx1 := (Equiv.ofBijective _ (hf_q T1 (p 3) baseT1)).symm r.1
        let baseT2 : Fin 5 → S := fun k => match (p.symm k).val with
          | 0 => l.2.2 | 1 => r.2.2 | 2 => l.1 | 3 => l.1 | _ => vy2
        let vx2 := (Equiv.ofBijective _ (hf_q T2 (p 3) baseT2)).symm r.2.1
        fun i : Fin 10 => match i.val with
          | 0 => l.1 | 1 => r.2.2 | 2 => l.2.2 | 3 => l.2.1 | 4 => a | 5 => b
          | 6 => vx1 | 7 => vy1 | 8 => vx2 | _ => vy2
      have hmkHole_inj : Function.Injective mkHole := by
        rintro ⟨⟨⟨⟨vO1, vJ2_1, vJ1_1⟩, ⟨t1_1, t2_1, j0_1⟩⟩, hlr1⟩, ⟨vy1_1, vy2_1⟩⟩
               ⟨⟨⟨⟨vO2, vJ2_2, vJ1_2⟩, ⟨t1_2, t2_2, j0_2⟩⟩, hlr2⟩, ⟨vy1_2, vy2_2⟩⟩ heq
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
        have ht1 : t1_1 = t1_2 := by
          have := (Equiv.ofBijective _ (hf_q T1 (p 3) _)).symm.injective h6
          exact this
        have ht2 : t2_1 = t2_2 := by
          have := (Equiv.ofBijective _ (hf_q T2 (p 3) _)).symm.injective h8
          exact this
        subst ht1; subst ht2
        rfl
      have hsub_holes : Finset.univ.image mkHole ⊆ holes := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨⟨⟨⟨l, r⟩, hlr⟩, ⟨vy1, vy2⟩⟩, _, rfl⟩
        exact (hhole_ex l r (Finset.mem_filter.mp hlr).2 vy1 vy2).choose_spec.choose_spec
      have hcard_le := Finset.card_le_card hsub_holes
      rw [Finset.card_image_of_injective _ hmkHole_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_coe, Fintype.card_prod] at hcard_le
      have hcardL : Fintype.card (S × S × S) = (Fintype.card S) ^ 3 := by
        simp [Fintype.card_prod]; ring
      have hDis_ge : (Fintype.card S) ^ 3 ≤ Dis.card := by rwa [hcardL] at hdis_ge
      have hprod_ge : (Fintype.card S) ^ 5 ≤ Dis.card * (Fintype.card S * Fintype.card S) := by
        calc (Fintype.card S) ^ 5
            = (Fintype.card S) ^ 3 * (Fintype.card S * Fintype.card S) := by ring
          _ ≤ Dis.card * (Fintype.card S * Fintype.card S) :=
              Nat.mul_le_mul_right _ hDis_ge
      omega
    -- Extract BOTH constant-pair-fibers for `f v` AND shared-pair equality `(f v, f w)` from `hpart_all_eq`!
    have hVctx_eq : ∀ (ctx : Fin 5 → S) (a b : S),
        Function.update (Function.update ctx k1 a) k2 b =
          Function.update (Function.update (mkVctx (ctx (p 0), ctx (p 1), ctx (p 2))) k1 a) k2 b := by
      intro ctx a b; funext k
      have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
      rw [hk]; generalize p.symm k = r
      fin_cases r
      · change Function.update (Function.update ctx k1 a) k2 b (p 0) = _
        have hne1 : p 0 ≠ k1 := by rw [← hp3]; intro h; exact absurd (p.injective h) (by decide)
        have hne2 : p 0 ≠ k2 := by rw [← hp4]; intro h; exact absurd (p.injective h) (by decide)
        simp [mkVctx, hne1, hne2]
      · change Function.update (Function.update ctx k1 a) k2 b (p 1) = _
        have hne1 : p 1 ≠ k1 := by rw [← hp3]; intro h; exact absurd (p.injective h) (by decide)
        have hne2 : p 1 ≠ k2 := by rw [← hp4]; intro h; exact absurd (p.injective h) (by decide)
        simp [mkVctx, hne1, hne2]
      · change Function.update (Function.update ctx k1 a) k2 b (p 2) = _
        have hne1 : p 2 ≠ k1 := by rw [← hp3]; intro h; exact absurd (p.injective h) (by decide)
        have hne2 : p 2 ≠ k2 := by rw [← hp4]; intro h; exact absurd (p.injective h) (by decide)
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
      -- Show `invP r a b = ctxw (p 0)` and `f w (update (update ctxw k2 a') k1 b') = j0`!
      have hWctx_eq : ∀ (u1 u2 z : S),
          Function.update (Function.update (Function.update (mkWctx r) k2 u1) k1 u2) (p 0) z =
            Function.update (Function.update (Function.update ctxw k2 u1) k1 u2) (p 0) z := by
        intro u1 u2 z; funext k
        have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
        rw [hk]; generalize p.symm k = r'
        have hp1_ne0 : p 1 ≠ p 0 := fun h => absurd (p.injective h) (by decide)
        have hp1_ne1 : p 1 ≠ k1 := by rw [← hp3]; intro h; exact absurd (p.injective h) (by decide)
        have hp1_ne2 : p 1 ≠ k2 := by rw [← hp4]; intro h; exact absurd (p.injective h) (by decide)
        have hp2_ne0 : p 2 ≠ p 0 := fun h => absurd (p.injective h) (by decide)
        have hp2_ne1 : p 2 ≠ k1 := by rw [← hp3]; intro h; exact absurd (p.injective h) (by decide)
        have hp2_ne2 : p 2 ≠ k2 := by rw [← hp4]; intro h; exact absurd (p.injective h) (by decide)
        fin_cases r'
        · change Function.update (Function.update (Function.update (mkWctx r) k2 u1) k1 u2) (p 0) z (p 0) =
              Function.update (Function.update (Function.update ctxw k2 u1) k1 u2) (p 0) z (p 0)
          simp
        · change Function.update (Function.update (Function.update (mkWctx r) k2 u1) k1 u2) (p 0) z (p 1) =
              Function.update (Function.update (Function.update ctxw k2 u1) k1 u2) (p 0) z (p 1)
          simp [mkWctx, r, hp1_ne0, hp1_ne1, hp1_ne2]
        · change Function.update (Function.update (Function.update (mkWctx r) k2 u1) k1 u2) (p 0) z (p 2) =
              Function.update (Function.update (Function.update ctxw k2 u1) k1 u2) (p 0) z (p 2)
          simp [mkWctx, r, hp2_ne0, hp2_ne1, hp2_ne2]
        · change Function.update (Function.update (Function.update (mkWctx r) k2 u1) k1 u2) (p 0) z (p 3) =
              Function.update (Function.update (Function.update ctxw k2 u1) k1 u2) (p 0) z (p 3)
          have hne : k1 ≠ p 0 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
          rw [hp3]; simp [hne]
        · change Function.update (Function.update (Function.update (mkWctx r) k2 u1) k1 u2) (p 0) z (p 4) =
              Function.update (Function.update (Function.update ctxw k2 u1) k1 u2) (p 0) z (p 4)
          have hne : k2 ≠ p 0 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
          rw [hp4]; simp [hne, hk12.symm]
      have hself : ∀ (u1 u2 : S),
          Function.update (Function.update (Function.update ctxw k2 u1) k1 u2) (p 0) (ctxw (p 0)) =
            Function.update (Function.update ctxw k2 u1) k1 u2 := by
        intro u1 u2; funext k
        have hp0_ne1 : p 0 ≠ k1 := by rw [← hp3]; intro h; exact absurd (p.injective h) (by decide)
        have hp0_ne2 : p 0 ≠ k2 := by rw [← hp4]; intro h; exact absurd (p.injective h) (by decide)
        by_cases hk : k = p 0
        · subst hk; simp [hp0_ne1, hp0_ne2]
        · simp [hk]
      have hinv_ab : invP r a b = ctxw (p 0) := by
        dsimp only [invP]
        rw [Equiv.symm_apply_eq]
        change j0 = f w (Function.update (Function.update (Function.update (mkWctx r) k2 a) k1 b) (p 0) (ctxw (p 0)))
        rw [hWctx_eq a b (ctxw (p 0)), hself a b]
      have hinv_a'b' : f w (Function.update (Function.update (Function.update (mkWctx r) k2 a') k1 b') (p 0) (invP r a' b')) = j0 :=
        (Equiv.ofBijective _ (hf_q w (p 0) _)).apply_symm_apply j0
      rw [← hinv_eq, hinv_ab, hWctx_eq a' b' (ctxw (p 0)), hself a' b'] at hinv_a'b'
      exact hinv_a'b'.symm
  -- Step 3: Align all 32 local groups onto one `instG : AddCommGroup S` via `clebsch_quasigroup_cocycle_align`!
  have hC_pos : 0 < C.card := by omega
  obtain ⟨z0, hz0⟩ := Finset.card_pos.mp hC_pos
  obtain ⟨instG, π, Φ, hΦ_zero, hΦ_eq⟩ :=
    clebsch_quasigroup_cocycle_align f hf_q z0 (hf_rec z0 hz0) hshared_fib
  let _ : AddCommGroup S := instG
  have hΦ_zero' : ∀ u : Fin 16, Φ u 0 = 0 := hΦ_zero
  -- Step 4: Eliminate `Φ v` using ONE complete line among the `|S|^9` lines (`t < |S|^5 ≤ |S|^9`)!
  have hΦ_id : ∀ (v : Fin 16) (t : S), Φ v t = t := by
    intro v
    let O := xor16 v (clebschStep 0)
    have hT0_eq : xor16 O (clebschStep 0) = v := xor16_cancel_right v (clebschStep 0)
    let proj : {c // c ∈ C} → (Fin 10 → S) := fun c i => c.1 (clebschFrame10 O (Equiv.refl (Fin 5)) i)
    have hproj_inj := clebsch_frame_free10_injective C f hf_q hf_rec O (Equiv.refl (Fin 5))
    let present : Finset (Fin 10 → S) := Finset.univ.image proj
    -- Group `Fin 10 → S` into `|S|^9` lines indexed by `Fin 9 → S` (the 9 coordinates other than `4`)!
    let mk10 : (Fin 10 → S) → S → (Fin 10 → S) := fun base x => Function.update base 4 x
    -- Count how many bases `b : {b : Fin 10 → S // b 4 = z0 (clebschFrame10 O 1 4)}` have ALL `x : S` present!
    let Bases := Finset.univ.filter (fun b : Fin 10 → S => b 4 = z0 (clebschFrame10 O (Equiv.refl (Fin 5)) 4))
    have hBases_card : Bases.card = (Fintype.card S) ^ 9 := by
      let e : {b : Fin 10 → S // b 4 = z0 (clebschFrame10 O (Equiv.refl (Fin 5)) 4)} ≃
          (∀ _ : ((Finset.univ : Finset (Fin 10)).erase 4), S) :=
        { toFun := fun b ⟨i, _⟩ => b.1 i
          invFun := fun g => ⟨fun i =>
            if hi : i = 4 then z0 (clebschFrame10 O (Equiv.refl (Fin 5)) 4)
            else g ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩, by simp⟩
          left_inv := fun ⟨b, hb⟩ => by
            apply Subtype.ext; funext i; by_cases hi : i = 4
            · subst hi; simp [hb]
            · simp [hi]
          right_inv := fun g => by funext ⟨i, hi⟩; simp [(Finset.mem_erase.mp hi).1] }
      rw [show Bases.card = Fintype.card {b : Fin 10 → S // b 4 = z0 (clebschFrame10 O (Equiv.refl (Fin 5)) 4)} from
        (Fintype.card_subtype _).symm, Fintype.card_congr e, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ 4),
        Finset.card_univ, Fintype.card_fin]
    have hex_line : ∃ b ∈ Bases, ∀ x : S, Function.update b 4 x ∈ present := by
      by_contra hnone
      push Not at hnone
      -- Each `b ∈ Bases` contributes a distinct hole `Function.update b 4 (x_b) ∉ present`!
      let holeOf : {b // b ∈ Bases} → (Fin 10 → S) := fun b =>
        Function.update b.1 4 (hnone b.1 b.2).choose
      have hhole_inj : Function.Injective holeOf := by
        intro b1 b2 h
        apply Subtype.ext; funext i
        by_cases hi : i = 4
        · subst hi; rw [(Finset.mem_filter.mp b1.2).2, (Finset.mem_filter.mp b2.2).2]
        · have h1 := congrFun h i
          simpa [holeOf, hi] using h1
      have hsub : Finset.univ.image holeOf ⊆ Finset.univ \ present := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hnone b.1 b.2).choose_spec⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hhole_inj, Finset.card_univ, Fintype.card_coe, hBases_card,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ hproj_inj, Finset.card_univ, Fintype.card_coe] at hle
      have hpow59 : (Fintype.card S) ^ 5 ≤ (Fintype.card S) ^ 9 :=
        Nat.pow_le_pow_right hS_pos (by omega)
      omega
    rcases hex_line with ⟨b0, _, hb0_full⟩
    -- On this complete line, for every `x : S`, pick the codeword `cw x ∈ C` realizing `update b0 4 x`!
    let cw : S → Fin 16 → S := fun x => (Finset.mem_image.mp (hb0_full x)).choose.1
    have hcw_mem : ∀ x : S, cw x ∈ C := fun x => (Finset.mem_image.mp (hb0_full x)).choose.2
    have hcw_at : ∀ (x : S) (i : Fin 10),
        cw x (clebschFrame10 O (Equiv.refl (Fin 5)) i) = Function.update b0 4 x i := fun x i =>
      congrFun (Finset.mem_image.mp (hb0_full x)).choose_spec.2 i
    let z : S → Fin 16 → S := fun x u => π u (cw x u)
    have hzeq : ∀ (x : S) (u : Fin 16), Φ u (z x u) =
        z x (xor16 u (clebschStep 0)) + z x (xor16 u (clebschStep 1)) +
        z x (xor16 u (clebschStep 2)) + z x (xor16 u (clebschStep 3)) + z x (xor16 u (clebschStep 4)) := by
      intro x u
      dsimp only [z]
      rw [← hf_rec (cw x) (hcw_mem x) u]
      exact (hΦ_eq u (fun k => cw x (xor16 u (clebschStep k)))).trans (Fin.sum_univ_five _)
    let T1 := xor16 O (clebschStep 1)
    let T2 := xor16 O (clebschStep 2)
    let J0 := clebschFrame10 O (Equiv.refl (Fin 5)) 1
    let J1 := clebschFrame10 O (Equiv.refl (Fin 5)) 2
    let P := xor16 (xor16 O (clebschStep 3)) (clebschStep 4)
    have h123 := clebsch_three_eq_two (Equiv.refl (Fin 5)) O
    -- `z x T1` and `z x T2` are independent of `x` (all 5 neighbors are fixed in `b0` outside index 4)!
    have hzT1_const : ∀ x y : S, z x T1 = z y T1 := by
      intro x y
      apply (Φ T1).injective
      rw [hzeq x T1, hzeq y T1]
      have h0 : xor16 T1 (clebschStep 0) = clebschFrame10 O (Equiv.refl (Fin 5)) 3 := by dsimp only [T1, clebschFrame10]; ac_rfl
      have h1 : xor16 T1 (clebschStep 1) = clebschFrame10 O (Equiv.refl (Fin 5)) 0 := xor16_cancel_right _ _
      have h2 : xor16 T1 (clebschStep 2) = clebschFrame10 O (Equiv.refl (Fin 5)) 1 := rfl
      have h3 : xor16 T1 (clebschStep 3) = clebschFrame10 O (Equiv.refl (Fin 5)) 6 := rfl
      have h4 : xor16 T1 (clebschStep 4) = clebschFrame10 O (Equiv.refl (Fin 5)) 7 := rfl
      dsimp only [z]
      rw [h0, h1, h2, h3, h4, hcw_at x 3, hcw_at y 3, hcw_at x 0, hcw_at y 0,
        hcw_at x 1, hcw_at y 1, hcw_at x 6, hcw_at y 6, hcw_at x 7, hcw_at y 7]
      simp
    have hzT2_const : ∀ x y : S, z x T2 = z y T2 := by
      intro x y
      apply (Φ T2).injective
      rw [hzeq x T2, hzeq y T2]
      have h0 : xor16 T2 (clebschStep 0) = clebschFrame10 O (Equiv.refl (Fin 5)) 2 := by dsimp only [T2, clebschFrame10]; ac_rfl
      have h1 : xor16 T2 (clebschStep 1) = clebschFrame10 O (Equiv.refl (Fin 5)) 1 := by dsimp only [T2, clebschFrame10]; ac_rfl
      have h2 : xor16 T2 (clebschStep 2) = clebschFrame10 O (Equiv.refl (Fin 5)) 0 := xor16_cancel_right _ _
      have h3 : xor16 T2 (clebschStep 3) = clebschFrame10 O (Equiv.refl (Fin 5)) 8 := rfl
      have h4 : xor16 T2 (clebschStep 4) = clebschFrame10 O (Equiv.refl (Fin 5)) 9 := rfl
      dsimp only [z]
      rw [h0, h1, h2, h3, h4, hcw_at x 2, hcw_at y 2, hcw_at x 1, hcw_at y 1,
        hcw_at x 0, hcw_at y 0, hcw_at x 8, hcw_at y 8, hcw_at x 9, hcw_at y 9]
      simp
    -- At `J0`: `z x P + π x0 x` is constant in `x`!
    let x0 := clebschFrame10 O (Equiv.refl (Fin 5)) 4
    have hJ0_const : ∀ x y : S, z x P + π x0 x = z y P + π x0 y := by
      intro x y
      have hJ0_eq : Φ J0 (z x J0) = Φ J0 (z y J0) := by
        dsimp only [z]; rw [hcw_at x 1, hcw_at y 1]; simp
      rw [hzeq x J0, hzeq y J0] at hJ0_eq
      have h0 : xor16 J0 (clebschStep 0) = P := h123.1
      have h1 : xor16 J0 (clebschStep 1) = T2 := by
        show xor16 (xor16 (xor16 O (clebschStep 1)) (clebschStep 2)) (clebschStep 1) =
          xor16 O (clebschStep 2)
        calc _ = xor16 (xor16 (xor16 O (clebschStep 2)) (clebschStep 1)) (clebschStep 1) := by ac_rfl
          _ = xor16 O (clebschStep 2) := xor16_cancel_right _ _
      have h2 : xor16 J0 (clebschStep 2) = T1 := xor16_cancel_right _ _
      have h3 : xor16 J0 (clebschStep 3) = clebschFrame10 O (Equiv.refl (Fin 5)) 5 := h123.2.1
      have h4 : xor16 J0 (clebschStep 4) = x0 := h123.2.2.1
      rw [h0, h1, h2, h3, h4, hzT2_const x y, hzT1_const x y] at hJ0_eq
      have h5 : z x (clebschFrame10 O (Equiv.refl (Fin 5)) 5) =
          z y (clebschFrame10 O (Equiv.refl (Fin 5)) 5) := by
        dsimp only [z]; rw [hcw_at x 5, hcw_at y 5]; simp
      have hx0_val : ∀ u : S, z u x0 = π x0 u := fun u => by
        dsimp only [z, x0]; rw [hcw_at u 4]; simp
      rw [h5, hx0_val x, hx0_val y] at hJ0_eq
      -- Direct abelian cancellation:
      have hre : (z x P + π x0 x) + (z y T2 + z y T1 + z y (clebschFrame10 O (Equiv.refl (Fin 5)) 5)) =
          (z y P + π x0 y) + (z y T2 + z y T1 + z y (clebschFrame10 O (Equiv.refl (Fin 5)) 5)) := by
        calc _ = z x P + z y T2 + z y T1 + z y (clebschFrame10 O (Equiv.refl (Fin 5)) 5) + π x0 x := by abel
          _ = z y P + z y T2 + z y T1 + z y (clebschFrame10 O (Equiv.refl (Fin 5)) 5) + π x0 y := hJ0_eq
          _ = _ := by abel
      exact add_right_cancel hre
    -- At `J1`: `z x P + z x v` is constant in `x`!
    have hJ1_const : ∀ x y : S, z x P + z x v = z y P + z y v := by
      intro x y
      have hJ1_eq : Φ J1 (z x J1) = Φ J1 (z y J1) := by
        dsimp only [z]; rw [hcw_at x 2, hcw_at y 2]; simp
      rw [hzeq x J1, hzeq y J1] at hJ1_eq
      have h0 : xor16 J1 (clebschStep 0) = T2 := by
        show xor16 (xor16 (xor16 O (clebschStep 0)) (clebschStep 2)) (clebschStep 0) =
          xor16 O (clebschStep 2)
        calc _ = xor16 (xor16 (xor16 O (clebschStep 2)) (clebschStep 0)) (clebschStep 0) := by ac_rfl
          _ = xor16 O (clebschStep 2) := xor16_cancel_right _ _
      have h1 : xor16 J1 (clebschStep 1) = P := h123.2.2.2.1
      have h2 : xor16 J1 (clebschStep 2) = v := by
        show xor16 (xor16 (xor16 O (clebschStep 0)) (clebschStep 2)) (clebschStep 2) = v
        rw [xor16_cancel_right, hT0_eq]
      have h3 : xor16 J1 (clebschStep 3) = clebschFrame10 O (Equiv.refl (Fin 5)) 7 := h123.2.2.2.2.1
      have h4 : xor16 J1 (clebschStep 4) = clebschFrame10 O (Equiv.refl (Fin 5)) 6 := h123.2.2.2.2.2
      rw [h0, h1, h2, h3, h4, hzT2_const x y] at hJ1_eq
      have h7 : z x (clebschFrame10 O (Equiv.refl (Fin 5)) 7) =
          z y (clebschFrame10 O (Equiv.refl (Fin 5)) 7) := by
        dsimp only [z]; rw [hcw_at x 7, hcw_at y 7]; simp
      have h6 : z x (clebschFrame10 O (Equiv.refl (Fin 5)) 6) =
          z y (clebschFrame10 O (Equiv.refl (Fin 5)) 6) := by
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
    -- Hence `z x v - π x0 x = z y v - π x0 y` AND `Φ v (z x v) - π x0 x = Φ v (z y v) - π x0 y`!
    have hdiff_zv : ∀ x y : S, z x v - π x0 x = z y v - π x0 y := by
      intro x y
      have h1 := hJ0_const x y
      have h2 := hJ1_const x y
      have h3 : z x P + z x v - (z x P + π x0 x) = z y P + z y v - (z y P + π x0 y) := by
        rw [h1, h2]
      calc z x v - π x0 x = z x P + z x v - (z x P + π x0 x) := by abel
        _ = z y P + z y v - (z y P + π x0 y) := h3
        _ = z y v - π x0 y := by abel
    have hdiff_Φ : ∀ x y : S, Φ v (z x v) - π x0 x = Φ v (z y v) - π x0 y := by
      intro x y
      have h0 : xor16 v (clebschStep 0) = clebschFrame10 O (Equiv.refl (Fin 5)) 0 := rfl
      have h1 : xor16 v (clebschStep 1) = clebschFrame10 O (Equiv.refl (Fin 5)) 3 := by
        dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
      have h2 : xor16 v (clebschStep 2) = clebschFrame10 O (Equiv.refl (Fin 5)) 2 := by
        dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
      have h3 : xor16 v (clebschStep 3) = x0 := by dsimp only [x0, clebschFrame10]; rw [← hT0_eq]; rfl
      have h4 : xor16 v (clebschStep 4) = clebschFrame10 O (Equiv.refl (Fin 5)) 5 := by
        dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
      have hx_eq := hzeq x v
      have hy_eq := hzeq y v
      rw [h0, h1, h2, h3, h4] at hx_eq hy_eq
      have hf0 : z x (clebschFrame10 O (Equiv.refl (Fin 5)) 0) = z y (clebschFrame10 O (Equiv.refl (Fin 5)) 0) := by
        dsimp only [z]; rw [hcw_at x 0, hcw_at y 0]; simp
      have hf3 : z x (clebschFrame10 O (Equiv.refl (Fin 5)) 3) = z y (clebschFrame10 O (Equiv.refl (Fin 5)) 3) := by
        dsimp only [z]; rw [hcw_at x 3, hcw_at y 3]; simp
      have hf2 : z x (clebschFrame10 O (Equiv.refl (Fin 5)) 2) = z y (clebschFrame10 O (Equiv.refl (Fin 5)) 2) := by
        dsimp only [z]; rw [hcw_at x 2, hcw_at y 2]; simp
      have hf5 : z x (clebschFrame10 O (Equiv.refl (Fin 5)) 5) = z y (clebschFrame10 O (Equiv.refl (Fin 5)) 5) := by
        dsimp only [z]; rw [hcw_at x 5, hcw_at y 5]; simp
      have hx0_val : ∀ u : S, z u x0 = π x0 u := fun u => by
        dsimp only [z, x0]; rw [hcw_at u 4]; simp
      rw [hx_eq, hy_eq, hf0, hf3, hf2, hf5, hx0_val x, hx0_val y]
      abel
    -- As `x` ranges over `S`, `z x v = π x0 x + c0` ranges over ALL of `S`, forcing `Φ v = id`!
    let x_base : S := (π x0).symm 0
    let c0 : S := z x_base v - π x0 x_base
    have hzv_surj : ∀ g : S, ∃ x : S, z x v = g := by
      intro g
      refine ⟨(π x0).symm (g - c0), ?_⟩
      have h := hdiff_zv ((π x0).symm (g - c0)) x_base
      simp only [Equiv.apply_symm_apply] at h
      calc z ((π x0).symm (g - c0)) v
          = (z ((π x0).symm (g - c0)) v - (g - c0)) + (g - c0) := by abel
        _ = c0 + (g - c0) := by rw [h]
        _ = g := by abel
    intro t
    obtain ⟨xt, hxt⟩ := hzv_surj t
    obtain ⟨x_zero, hx_zero⟩ := hzv_surj 0
    have h1 := hdiff_zv xt x_zero
    have h2 := hdiff_Φ xt x_zero
    rw [hxt, hx_zero] at h1 h2
    rw [hΦ_zero' v] at h2
    calc Φ v t = (Φ v t - π x0 xt) - (t - π x0 xt) + t := by abel
      _ = (0 - π x0 x_zero) - (0 - π x0 x_zero) + t := by rw [h2, h1]
      _ = t := by abel
  -- Step 5: Assemble `C_opt`, containment, uniqueness of optimal extension, and sharp strategy gap!
  refine ⟨instG, π, ?_, ?_, ?_, ?_⟩
  · -- `C ⊆ C_opt`
    intro c hc
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [clebschGroupCode, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun v => ?_⟩
    have h := hΦ_eq v (fun k => c (xor16 v (clebschStep k)))
    rw [hf_rec c hc v, hΦ_id v, Fin.sum_univ_five] at h
    rw [sum_clebsch_nbrs, ← clebschStep_xor_val0 v, ← clebschStep_xor_val1 v,
      ← clebschStep_xor_val2 v, ← clebschStep_xor_val3 v, ← clebschStep_xor_val4 v]
    exact h
  · -- `C_opt.card = |S|^10`
    let relab : (Fin 16 → S) ≃ (Fin 16 → S) :=
      { toFun := fun c v => π v (c v)
        invFun := fun d v => (π v).symm (d v)
        left_inv := fun c => by funext v; simp
        right_inv := fun d => by funext v; simp }
    have hcard : (Finset.univ.filter (fun c => relab c ∈ @clebschGroupCode S instG _ _)).card =
        (@clebschGroupCode S instG _ _).card := by
      refine Finset.card_bij (fun c _ => relab c) ?_ ?_ ?_
      · intro c hc; exact (Finset.mem_filter.mp hc).2
      · intro c1 _ c2 _ h; exact relab.injective h
      · intro d hd
        refine ⟨relab.symm d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, relab.apply_symm_apply d⟩
        rwa [relab.apply_symm_apply]
    simpa [relab] using hcard.trans (clebschGroupCode_card_exact S)
  · -- Unique optimal extension: every optimal `C' ⊇ C` has `C' = C_opt`!
    intro C' hCC' hrec' hopt'
    -- First show `C' ⊆ C_opt` because every `N(v)` tuple occurs in `C`, forcing `C'` to obey `f`!
    have hsub' : C' ⊆ Finset.univ.filter (fun c => (fun v => π v (c v)) ∈ @clebschGroupCode S instG _ _) := by
      intro c hc'
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [clebschGroupCode, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun v => ?_⟩
      -- Pick `c0 ∈ C` agreeing with `c` on `N(v)` (via `hsurj_N`)!
      obtain ⟨c0, hc0, hc0_nbr⟩ := hsurj_N v (fun w => c w.1)
      have hcv : c v = c0 v := hrec' v c hc' c0 (hCC' hc0) (fun y hy =>
        (hc0_nbr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩).symm)
      have h := hΦ_eq v (fun k => c0 (xor16 v (clebschStep k)))
      rw [hf_rec c0 hc0 v, hΦ_id v, Fin.sum_univ_five] at h
      dsimp only
      rw [hcv, h, sum_clebsch_nbrs, ← clebschStep_xor_val0 v, ← clebschStep_xor_val1 v,
        ← clebschStep_xor_val2 v, ← clebschStep_xor_val3 v, ← clebschStep_xor_val4 v]
      have hagree : ∀ k : Fin 5, c0 (xor16 v (clebschStep k)) = c (xor16 v (clebschStep k)) :=
        fun k => hc0_nbr ⟨xor16 v (clebschStep k), hstep_mem v k⟩
      rw [hagree 0, hagree 1, hagree 2, hagree 3, hagree 4]
    -- Equal cardinality `|C'| = |S|^10 = |C_opt|` forces `C' = C_opt`!
    let relab : (Fin 16 → S) ≃ (Fin 16 → S) :=
      { toFun := fun c v => π v (c v)
        invFun := fun d v => (π v).symm (d v)
        left_inv := fun c => by funext v; simp
        right_inv := fun d => by funext v; simp }
    have hopt_card : (Finset.univ.filter (fun c : Fin 16 → S => (fun v => π v (c v)) ∈ @clebschGroupCode S instG _ _)).card =
        (Fintype.card S) ^ 10 := by
      have hcard : (Finset.univ.filter (fun c : Fin 16 → S => relab c ∈ @clebschGroupCode S instG _ _)).card =
          (@clebschGroupCode S instG _ _).card := by
        refine Finset.card_bij (fun c _ => relab c)
          (fun c hc => (Finset.mem_filter.mp hc).2)
          (fun _ _ _ _ h => relab.injective h)
          (fun d hd => ⟨relab.symm d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [relab.apply_symm_apply]⟩,
            relab.apply_symm_apply d⟩)
      simpa [relab] using hcard.trans (clebschGroupCode_card_exact S)
    exact Finset.eq_of_subset_of_card_le hsub' (by rw [hopt_card, hopt'])
  · -- Sharp strategy gap: every deterministic local strategy `g` recovering `C` has `{c | ∀ x, g x c = c x} = C_opt`!
    intro g hlocal hgC
    -- Since every neighborhood tuple at `v` occurs in `C`, `g v c` MUST equal `f v (c on N(v))` for ALL `c`!
    have hg_eq : ∀ (v : Fin 16) (c : Fin 16 → S),
        g v c = f v (fun k => c (xor16 v (clebschStep k))) := by
      intro v c
      obtain ⟨c0, hc0, hc0_nbr⟩ := hsurj_N v (fun w => c w.1)
      have h1 : g v c = g v c0 := hlocal v c c0 (fun y hy =>
        (hc0_nbr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩).symm)
      rw [h1, hgC c0 hc0 v, ← hf_rec c0 hc0 v]
      suffices harg : (fun k => c0 (xor16 v (clebschStep k))) =
          (fun k => c (xor16 v (clebschStep k))) by rw [harg]
      funext k
      exact hc0_nbr ⟨xor16 v (clebschStep k), hstep_mem v k⟩
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, clebschGroupCode]
    constructor
    · intro hgc v
      have h1 := hgc v
      rw [hg_eq v c] at h1
      have h2 := hΦ_eq v (fun k => c (xor16 v (clebschStep k)))
      rw [h1, hΦ_id v, Fin.sum_univ_five] at h2
      rw [sum_clebsch_nbrs, ← clebschStep_xor_val0 v, ← clebschStep_xor_val1 v,
        ← clebschStep_xor_val2 v, ← clebschStep_xor_val3 v, ← clebschStep_xor_val4 v]
      exact h2
    · intro hc_opt v
      rw [hg_eq v c]
      apply (π v).injective
      have h2 := hΦ_eq v (fun k => c (xor16 v (clebschStep k)))
      rw [hΦ_id v, Fin.sum_univ_five] at h2
      rw [h2]
      have h := hc_opt v
      rw [sum_clebsch_nbrs, ← clebschStep_xor_val0 v, ← clebschStep_xor_val1 v,
        ← clebschStep_xor_val2 v, ← clebschStep_xor_val3 v, ← clebschStep_xor_val4 v] at h
      exact h.symm

/-- Helper (`SharpGap.md` §4): over ANY abelian group `G` (including characteristic 2!),
the 15 Clebsch neighbor-sum equations at `x ≠ 0` automatically force the equation at `x = 0`! -/
private lemma clebsch_fifteen_forces_origin
    {G : Type*} [AddCommGroup G]
    (c : Fin 16 → G)
    (h15 : ∀ x : Fin 16, x ≠ 0 → c x = ∑ y ∈ Finset.univ.filter (fun y => clebschAdj y x), c y) :
    c 0 = ∑ y ∈ Finset.univ.filter (fun y => clebschAdj y 0), c y := by
  have heq : ∀ x : Fin 16, x ≠ 0 → c x =
      c ⟨(x.val ^^^ 1) % 16, Nat.mod_lt _ (by omega)⟩ +
      c ⟨(x.val ^^^ 2) % 16, Nat.mod_lt _ (by omega)⟩ +
      c ⟨(x.val ^^^ 4) % 16, Nat.mod_lt _ (by omega)⟩ +
      c ⟨(x.val ^^^ 8) % 16, Nat.mod_lt _ (by omega)⟩ +
      c ⟨(x.val ^^^ 15) % 16, Nat.mod_lt _ (by omega)⟩ := fun x hx => by
    have h := h15 x hx; rwa [sum_clebsch_nbrs] at h
  have e1 := heq 1 (by decide)
  have e2 := heq 2 (by decide)
  have e4 := heq 4 (by decide)
  have e8 := heq 8 (by decide)
  have e15 := heq 15 (by decide)
  have e3 := heq 3 (by decide)
  rw [sum_clebsch_nbrs]
  have h2S : c 0 + c 0 + (c 3 + c 5 + c 6 + c 7 + c 9 + c 10 + c 11 + c 12 + c 13 + c 14) = 0 := by
    have h1 : c 3 = c 2 + c 1 + c 7 + c 11 + c 12 := e3
    have h2 : c 1 = c 0 + c 3 + c 5 + c 9 + c 14 := e1
    have h3 : c 2 = c 3 + c 0 + c 6 + c 10 + c 13 := e2
    have h4 : c 3 + 0 = c 3 + (c 0 + c 0 + (c 3 + c 5 + c 6 + c 7 + c 9 + c 10 + c 11 + c 12 + c 13 + c 14)) := by
      calc c 3 + 0 = c 3 := by abel
        _ = c 2 + c 1 + c 7 + c 11 + c 12 := h1
        _ = (c 3 + c 0 + c 6 + c 10 + c 13) + (c 0 + c 3 + c 5 + c 9 + c 14) + c 7 + c 11 + c 12 := by
            rw [h2, h3]
        _ = _ := by abel
    exact (add_left_cancel h4).symm
  have hsum5 : c 1 + c 2 + c 4 + c 8 + c 15 =
      c 0 + 2 • (c 0 + c 0 + (c 3 + c 5 + c 6 + c 7 + c 9 + c 10 + c 11 + c 12 + c 13 + c 14)) := by
    have h1 : c 1 = c 0 + c 3 + c 5 + c 9 + c 14 := e1
    have h2 : c 2 = c 3 + c 0 + c 6 + c 10 + c 13 := e2
    have h4 : c 4 = c 5 + c 6 + c 0 + c 12 + c 11 := e4
    have h8 : c 8 = c 9 + c 10 + c 12 + c 0 + c 7 := e8
    have h15 : c 15 = c 14 + c 13 + c 11 + c 7 + c 0 := e15
    rw [h1, h2, h4, h8, h15]
    abel
  rw [h2S, smul_zero, add_zero] at hsum5
  exact hsum5.symm

/-- Helper: if `e10 : {c // c ∈ C} ≃ (Fin 10 → G)` reads off `clebschFrame10 1 id`, then the
subset of `C` vanishing on `N(0)` has exact cardinality `|G|^5`! -/
private lemma clebsch_zero_nbr0_card
    {G : Type*} [Fintype G] [DecidableEq G] [Zero G]
    (C : Finset (Fin 16 → G))
    (hfree : Function.Bijective (fun (c : {c // c ∈ C}) (i : Fin 10) =>
      c.1 (clebschFrame10 1 (Equiv.refl (Fin 5)) i))) :
    (C.filter (fun c => ∀ y : Fin 16, clebschAdj y 0 → c y = 0)).card = (Fintype.card G) ^ 5 := by
  let e10 : {c // c ∈ C} ≃ (Fin 10 → G) := Equiv.ofBijective _ hfree
  let Lost := C.filter (fun c => ∀ y : Fin 16, clebschAdj y 0 → c y = 0)
  let idx5 : Fin 5 → Fin 10 := fun k => match k.val with
    | 0 => 1 | 1 => 6 | 2 => 7 | 3 => 8 | _ => 9
  have hidx_adj : ∀ i : Fin 10, (∀ k : Fin 5, idx5 k ≠ i) →
      clebschAdj (clebschFrame10 1 (Equiv.refl (Fin 5)) i) 0 := by decide
  have hN0_idx : ∀ y : Fin 16, clebschAdj y 0 ↔
      y = clebschFrame10 1 (Equiv.refl (Fin 5)) 0 ∨
      y = clebschFrame10 1 (Equiv.refl (Fin 5)) 2 ∨
      y = clebschFrame10 1 (Equiv.refl (Fin 5)) 3 ∨
      y = clebschFrame10 1 (Equiv.refl (Fin 5)) 4 ∨
      y = clebschFrame10 1 (Equiv.refl (Fin 5)) 5 := by decide
  let φ : {c // c ∈ Lost} → (Fin 5 → G) := fun c k =>
    c.1 (clebschFrame10 1 (Equiv.refl (Fin 5)) (idx5 k))
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro ⟨c1, hc1⟩ ⟨c2, hc2⟩ h
      apply Subtype.ext
      have hc1C := (Finset.mem_filter.mp hc1).1
      have hc2C := (Finset.mem_filter.mp hc2).1
      have h01 := (Finset.mem_filter.mp hc1).2
      have h02 := (Finset.mem_filter.mp hc2).2
      have heq10 : e10 ⟨c1, hc1C⟩ = e10 ⟨c2, hc2C⟩ := by
        funext i
        by_cases hex : ∃ k : Fin 5, idx5 k = i
        · rcases hex with ⟨k, rfl⟩
          exact congrFun h k
        · push Not at hex
          exact (h01 _ (hidx_adj i hex)).trans (h02 _ (hidx_adj i hex)).symm
      exact congrArg (fun x : {c // c ∈ C} => x.1) (e10.injective heq10)
    · intro u
      let t : Fin 10 → G := fun i => match i.val with
        | 1 => u 0 | 6 => u 1 | 7 => u 2 | 8 => u 3 | 9 => u 4 | _ => 0
      have hspec : ∀ i : Fin 10, (e10.symm t).1 (clebschFrame10 1 (Equiv.refl (Fin 5)) i) = t i :=
        fun i => congrFun (e10.apply_symm_apply t) i
      have hmem : (e10.symm t).1 ∈ Lost := Finset.mem_filter.mpr ⟨(e10.symm t).2, fun y hy => by
        rcases (hN0_idx y).mp hy with rfl | rfl | rfl | rfl | rfl
        · exact hspec 0
        · exact hspec 2
        · exact hspec 3
        · exact hspec 4
        · exact hspec 5⟩
      refine ⟨⟨(e10.symm t).1, hmem⟩, ?_⟩
      funext k
      dsimp only [φ]
      rw [hspec (idx5 k)]
      fin_cases k <;> rfl
  rw [← Fintype.card_coe, Fintype.card_of_bijective hφ_bij, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- **Theorem 3e (Sharpness — Second-Best Win Count `|G|^10 - |G|^5` Achieved for Every Abelian Group `G`):**
For ANY finite abelian group `G` with `2 ≤ Fintype.card G`, altering a SINGLE entry of the
neighbor-sum decoder at vertex `0` yields a local deterministic hat-guessing strategy whose
fixed-point set has EXACT cardinality `(Fintype.card G) ^ 10 - (Fintype.card G) ^ 5`! -/
theorem clebsch_second_best_achieved
    (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) :
    ∃ g : Fin 16 → (Fin 16 → G) → G,
      (∀ x c₁ c₂, (∀ y, clebschAdj y x → c₁ y = c₂ y) → g x c₁ = g x c₂) ∧
      (Finset.univ.filter (fun c : Fin 16 → G => ∀ x, g x c = c x)).card =
        (Fintype.card G) ^ 10 - (Fintype.card G) ^ 5 := by
  -- Pick a nonzero shift `d : G` (`d ≠ 0`) from `2 ≤ |G|`.
  have hex_d : ∃ d : G, d ≠ 0 := by
    have hlt : ({(0 : G)} : Finset G).card < (Finset.univ : Finset G).card := by
      rw [Finset.card_singleton, Finset.card_univ]; omega
    obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨d, fun h => hd (by simp [h])⟩
  rcases hex_d with ⟨d, hd0⟩
  -- Alter vertex `0`'s neighbor-sum decoder ONLY when all 5 neighbors of `0` equal `0`!
  let g : Fin 16 → (Fin 16 → G) → G := fun x c =>
    if x = 0 ∧ (∀ y : Fin 16, clebschAdj y 0 → c y = 0) then d
    else ∑ y ∈ Finset.univ.filter (fun y => clebschAdj y x), c y
  have hg_local : ∀ x c₁ c₂, (∀ y, clebschAdj y x → c₁ y = c₂ y) → g x c₁ = g x c₂ := by
    intro x c₁ c₂ hnbr
    dsimp only [g]
    have hsum : ∑ y ∈ Finset.univ.filter (fun y => clebschAdj y x), c₁ y =
        ∑ y ∈ Finset.univ.filter (fun y => clebschAdj y x), c₂ y :=
      Finset.sum_congr rfl (fun y hy => hnbr y (Finset.mem_filter.mp hy).2)
    by_cases hx0 : x = 0
    · subst hx0
      have hiff : (∀ y : Fin 16, clebschAdj y 0 → c₁ y = 0) ↔
          (∀ y : Fin 16, clebschAdj y 0 → c₂ y = 0) :=
        ⟨fun h y hy => (hnbr y hy).symm.trans (h y hy), fun h y hy => (hnbr y hy).trans (h y hy)⟩
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.mp h1.2) (fun h => h2 ⟨rfl, h⟩)
      · exact absurd (hiff.mpr h2.2) (fun h => h1 ⟨rfl, h⟩)
      · exact hsum
    · simp only [hx0, false_and, ↓reduceIte, hsum]
  -- Therefore `{c | ∀ x, g x c = c x} = clebschGroupCode G \ {c ∈ clebschGroupCode G | ∀ y ~ 0, c y = 0}`!
  have hmem_code : ∀ c : Fin 16 → G, c ∈ clebschGroupCode G ↔
      ∀ x : Fin 16, c x = ∑ y ∈ Finset.univ.filter (fun y => clebschAdj y x), c y := fun c => by
    simp only [clebschGroupCode, Finset.mem_filter, Finset.mem_univ, true_and]
  let Lost := (clebschGroupCode G).filter (fun c => ∀ y : Fin 16, clebschAdj y 0 → c y = 0)
  have hWin_eq : Finset.univ.filter (fun c : Fin 16 → G => ∀ x, g x c = c x) =
      clebschGroupCode G \ Lost := by
    ext c
    rw [Finset.mem_filter, Finset.mem_sdiff]
    simp only [Finset.mem_univ, true_and, Lost, Finset.mem_filter, hmem_code]
    constructor
    · intro hg
      have h15 : ∀ x : Fin 16, x ≠ 0 → c x = ∑ y ∈ Finset.univ.filter (fun y => clebschAdj y x), c y := by
        intro x hx
        have h := hg x
        simpa only [g, hx, false_and, ↓reduceIte] using h.symm
      have h0 := clebsch_fifteen_forces_origin c h15
      have hcode : ∀ x : Fin 16, c x = ∑ y ∈ Finset.univ.filter (fun y => clebschAdj y x), c y := fun x =>
        if hx : x = 0 then by subst hx; exact h0 else h15 x hx
      refine ⟨hcode, fun ⟨_, hall0⟩ => ?_⟩
      have hgc0 := hg 0
      dsimp only [g] at hgc0
      split_ifs at hgc0 with hcond
      · have hc0_zero : c 0 = 0 := by
          rw [h0]; exact Finset.sum_eq_zero (fun y hy => hall0 y (Finset.mem_filter.mp hy).2)
        exact hd0 (hgc0.trans hc0_zero)
      · exact hcond ⟨rfl, hall0⟩
    · rintro ⟨hcode, hnotLost⟩ x
      dsimp only [g]
      split_ifs with hcond
      · exact absurd ⟨hcode, hcond.2⟩ hnotLost
      · exact (hcode x).symm
  -- Count `Lost.card = |G|^5` via `clebsch_frame_free10` with origin `O = 1` (since `N(0) ⊆ clebschFrame10 1 1`)!
  let fG : Fin 16 → (Fin 5 → G) → G := fun _ x => ∑ k : Fin 5, x k
  have hfG_q : ∀ v : Fin 16, IsQuasigroupOp (fG v) := by
    intro _ k ctx
    refine Finite.injective_iff_bijective.mp (fun x y hxy => ?_)
    have hsum : ∀ z : G, fG 0 (Function.update ctx k z) =
        z + ∑ j ∈ Finset.univ.erase k, ctx j := fun z => by
      dsimp only [fG]
      rw [← Finset.add_sum_erase Finset.univ (Function.update ctx k z) (Finset.mem_univ k),
        Function.update_self]
      congr 1
      exact Finset.sum_congr rfl (fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 z ctx)
    change fG 0 (Function.update ctx k x) = fG 0 (Function.update ctx k y) at hxy
    rw [hsum x, hsum y] at hxy
    exact add_right_cancel hxy
  have hfG_rec : ∀ c ∈ clebschGroupCode G, ∀ v : Fin 16,
      fG v (fun k => c (xor16 v (clebschStep k))) = c v := by
    intro c hc v
    dsimp only [fG]
    rw [Fin.sum_univ_five, ((hmem_code c).mp hc) v, sum_clebsch_nbrs,
      clebschStep_xor_val0 v, clebschStep_xor_val1 v, clebschStep_xor_val2 v,
      clebschStep_xor_val3 v, clebschStep_xor_val4 v]
  have hfree := clebsch_frame_free10 (clebschGroupCode G) fG hfG_q hfG_rec
    (clebschGroupCode_card_exact G) 1 (Equiv.refl (Fin 5))
  have hLost_card : Lost.card = (Fintype.card G) ^ 5 :=
    clebsch_zero_nbr0_card (clebschGroupCode G) hfree
  refine ⟨g, hg_local, ?_⟩
  rw [hWin_eq, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
    clebschGroupCode_card_exact G, hLost_card]

end ResidualStabilityAndSharpGap

/-!
## Section 4: General & Strictly Sharpened Triangle-Free Polymatroid Bounds

We formalize Codex's `TriangleFree.md` min-convolution polymatroid bound for triangle-free graphs
with a uniform `k`-coclique family, AND establish our **strict regular-neighborhood sharpening**:
for every `d`-regular triangle-free graph with `n > 2d`, deleting the diagonal `y = x` term where
`K_x = N(x)` gives the strictly sharper factor `(d - 1) / (n - d - 1) < d / (n - d)`, which hits
the EXACT nonlinear/polymatroid capacity on both `K_2 ⊔ K_2` (`2`) and `C_5` (`5/2`).
-/

section TriangleFreePolymatroidBounds

/-- The dual storage-code polymatroid `f(A) := |A| * log |S| + H(X_{V \ A}) - H(X_V)` associated
with a nonempty storage code `C ⊆ (V → S)`. Used in both Section 4 (triangle-free bounds) and
Section 5 (the general single-automorphism bridge theorem). -/
noncomputable def dualCodePolymatroid
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (C : Finset (V → S)) [Nonempty {c // c ∈ C}] (A : Finset V) : ℝ :=
  let P : FinDist {c // c ∈ C} := uniformFinDist {c // c ∈ C}
  let X : ∀ _ : V, {c // c ∈ C} → S := fun v c => c.1 v
  (A.card : ℝ) * Real.log (Fintype.card S : ℝ) +
    P.H (restrictX X (Finset.univ \ A)) - P.H (restrictX X Finset.univ)

/-- Complete specification of `dualCodePolymatroid`: it is a polymatroid with
`f(univ) = |V| * log |S| - log |C|` and exact non-neighbor marginal `log |S|` whenever `v ∉ A`
and `A` contains no neighbor of `v`. -/
lemma dualCodePolymatroid_spec
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
    (adj : V → V → Prop) (h_irrefl : ∀ v : V, ¬ adj v v)
    (C : Finset (V → S)) [Nonempty {c // c ∈ C}]
    (hrec : ∀ v : V, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
      (∀ u : V, adj u v → c₁ u = c₂ u) → c₁ v = c₂ v) :
    IsPolymatroid (dualCodePolymatroid C) ∧
    dualCodePolymatroid C Finset.univ =
      (Fintype.card V : ℝ) * Real.log (Fintype.card S : ℝ) - Real.log (C.card : ℝ) ∧
    (∀ (v : V) (A : Finset V), v ∉ A → (∀ u ∈ A, ¬ adj u v) →
      dualCodePolymatroid C (insert v A) - dualCodePolymatroid C A =
        Real.log (Fintype.card S : ℝ)) := by
  classical
  let P : FinDist {c // c ∈ C} := uniformFinDist {c // c ∈ C}
  let X : ∀ _ : V, {c // c ∈ C} → S := fun v c => c.1 v
  let H : Finset V → ℝ := fun A => P.H (restrictX X A)
  obtain ⟨hH_poly, _, hH_unit, _⟩ := rvRestrictEntropy_isPolymatroid P X
  have hH_loc : ∀ (x : V) (A : Finset V), (∀ y : V, adj y x → y ∈ A) → H (insert x A) = H A :=
    rvRestrictEntropy_local_recovery adj P X (fun x c1 c2 _ _ hnbr =>
      hrec x c1.1 c1.2 c2.1 c2.2 hnbr)
  have hH_add_le : ∀ (A D : Finset V), H (A ∪ D) ≤ H A + (D.card : ℝ) * Real.log (Fintype.card S : ℝ) := by
    intro A D
    induction D using Finset.induction with
    | empty => simp
    | @insert a D' ha ih =>
      have h1 : A ∪ insert a D' = insert a (A ∪ D') := by ext x; simp
      rw [h1, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      have hstep := hH_unit a (A ∪ D')
      linarith
  have h_poly : IsPolymatroid (dualCodePolymatroid C) := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [dualCodePolymatroid]
      rw [Finset.card_empty, Finset.sdiff_empty]
      simp
    · intro A B hAB
      dsimp only [dualCodePolymatroid]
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
      dsimp only [H] at hsub
      rw [hcard] at hsub
      linarith
    · intro A B
      dsimp only [dualCodePolymatroid]
      have hcu : Finset.univ \ (A ∪ B) = (Finset.univ \ A) ∩ (Finset.univ \ B) := by
        ext x; simp
      have hci : Finset.univ \ (A ∩ B) = (Finset.univ \ A) ∪ (Finset.univ \ B) := by
        ext x; simp; tauto
      have hcard : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
        exact_mod_cast Finset.card_union_add_card_inter A B
      have hsm := hH_poly.submod (Finset.univ \ A) (Finset.univ \ B)
      dsimp only [P, X] at hsm
      have hcard_mul : ((A ∪ B).card : ℝ) * Real.log (Fintype.card S : ℝ) +
          ((A ∩ B).card : ℝ) * Real.log (Fintype.card S : ℝ) =
          (A.card : ℝ) * Real.log (Fintype.card S : ℝ) +
          (B.card : ℝ) * Real.log (Fintype.card S : ℝ) := by
        linear_combination hcard * Real.log (Fintype.card S : ℝ)
      rw [hcu, hci]
      linarith
  have h_univ : dualCodePolymatroid C Finset.univ =
      (Fintype.card V : ℝ) * Real.log (Fintype.card S : ℝ) - Real.log (C.card : ℝ) := by
    dsimp only [dualCodePolymatroid]
    rw [Finset.card_univ, Finset.sdiff_self]
    have hempty : P.H (restrictX X ∅) = 0 := hH_poly.empty_eq
    have huniv : P.H (restrictX X Finset.univ) = Real.log (C.card : ℝ) :=
      uniformCode_entropy_univ C
    rw [hempty, huniv, add_zero]
  have h_marg : ∀ (v : V) (A : Finset V), v ∉ A → (∀ u ∈ A, ¬ adj u v) →
      dualCodePolymatroid C (insert v A) - dualCodePolymatroid C A =
        Real.log (Fintype.card S : ℝ) := by
    intro v A hvA hno
    dsimp only [dualCodePolymatroid]
    have hcomp : Finset.univ \ A = insert v (Finset.univ \ insert v A) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hxv : x = v
      · subst hxv; simp [hvA]
      · simp [hxv]
    have hnbr : ∀ y : V, adj y v → y ∈ Finset.univ \ insert v A := by
      intro y hy
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, fun hmem => ?_⟩
      rcases Finset.mem_insert.mp hmem with rfl | hyA
      · exact h_irrefl y hy
      · exact hno y hyA hy
    have hH_eq : P.H (restrictX X (Finset.univ \ A)) = P.H (restrictX X (Finset.univ \ insert v A)) := by
      rw [hcomp]; exact hH_loc v _ hnbr
    rw [hH_eq, Finset.card_insert_of_notMem hvA, Nat.cast_add, Nat.cast_one]
    ring
  exact ⟨h_poly, h_univ, h_marg⟩

/-- **Submodular uniform-marginal averaging (`TriangleFree.md`):**
If `f : Finset V → ℝ` is submodular on subsets of `N`, and a finite family `U : ι → Finset V`
of subsets of `N` covers every `u ∈ N` with constant multiplicity `c`, then
`∑ i, f (U i) ≥ (|ι| - c) * f ∅ + c * f N`. Proved cleanly by `Finset.induction` on `N`. -/
lemma submod_uniform_marginal_sum
    {V ι : Type*} [DecidableEq V] [Fintype ι]
    (f : Finset V → ℝ)
    (hf_submod : ∀ A B : Finset V, f (A ∪ B) + f (A ∩ B) ≤ f A + f B)
    (N : Finset V) (c : ℕ) (U : ι → Finset V)
    (hU_sub : ∀ i : ι, U i ⊆ N)
    (hU_cov : ∀ u ∈ N, (Finset.univ.filter (fun i : ι => u ∈ U i)).card = c) :
    ((Fintype.card ι : ℝ) - (c : ℝ)) * f ∅ + (c : ℝ) * f N ≤ ∑ i : ι, f (U i) := by
  classical
  induction N using Finset.induction generalizing U with
  | empty =>
    have hU_emp : ∀ i : ι, U i = ∅ := fun i => Finset.subset_empty.mp (hU_sub i)
    simp_rw [hU_emp]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring_nf; exact le_rfl
  | @insert a N' ha ih =>
    let U' : ι → Finset V := fun i => (U i).erase a
    have hU'_sub : ∀ i : ι, U' i ⊆ N' := fun i x hx => by
      have hx1 := Finset.mem_erase.mp hx
      rcases Finset.mem_insert.mp (hU_sub i hx1.2) with rfl | hxN'
      · exact absurd rfl hx1.1
      · exact hxN'
    have hU'_cov : ∀ u ∈ N', (Finset.univ.filter (fun i : ι => u ∈ U' i)).card = c := by
      intro u hu
      have hua : u ≠ a := fun h => ha (h ▸ hu)
      have heq : Finset.univ.filter (fun i : ι => u ∈ U' i) =
          Finset.univ.filter (fun i : ι => u ∈ U i) := by
        ext i; simp [U', hua]
      rw [heq]
      exact hU_cov u (Finset.mem_insert_of_mem hu)
    have hIH := ih U' hU'_sub hU'_cov
    -- For every `i` with `a ∈ U i`, submodularity gives `f (U i) - f (U' i) ≥ f (insert a N') - f N'`!
    have hdiff_i : ∀ i : ι,
        (if a ∈ U i then f (insert a N') - f N' else 0) ≤ f (U i) - f (U' i) := by
      intro i
      split_ifs with hai
      · have hins : insert a (U' i) = U i := Finset.insert_erase hai
        have hunion : U i ∪ N' = insert a N' := by
          ext x
          simp only [Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro (hx | hx)
            · exact Finset.mem_insert.mp (hU_sub i hx)
            · exact Or.inr hx
          · rintro (rfl | hx)
            · exact Or.inl hai
            · exact Or.inr hx
        have hinter : U i ∩ N' = U' i := by
          ext x
          simp only [Finset.mem_inter, U', Finset.mem_erase]
          constructor
          · rintro ⟨hxU, hxN'⟩
            exact ⟨fun h => ha (h ▸ hxN'), hxU⟩
          · rintro ⟨hxa, hxU⟩
            exact ⟨hxU, hU'_sub i (Finset.mem_erase.mpr ⟨hxa, hxU⟩)⟩
        have hsm := hf_submod (U i) N'
        rw [hunion, hinter] at hsm
        linarith
      · have heq : U' i = U i := Finset.erase_eq_of_notMem hai
        rw [heq, sub_self]
    have hsum_diff : (c : ℝ) * (f (insert a N') - f N') ≤ ∑ i : ι, (f (U i) - f (U' i)) := by
      have h1 : (c : ℝ) * (f (insert a N') - f N') =
          ∑ i : ι, (if a ∈ U i then f (insert a N') - f N' else 0) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          hU_cov a (Finset.mem_insert_self a N')]
      rw [h1]
      exact Finset.sum_le_sum (fun i _ => hdiff_i i)
    rw [Finset.sum_sub_distrib] at hsum_diff
    linarith

/-- Non-neighbors of `x` excluding `x`: `V \ N[x]`. -/
def nonClosedNbr {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (x : V) : Finset V :=
  Finset.univ.filter (fun y : V => y ≠ x ∧ ¬ adj y x)

/-- Marginal `d_x := h(insert x (V \ N[x])) - h(V \ N[x])` from `TriangleFree.md`. -/
def tfVertexWeight {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (h : Finset V → ℝ) (x : V) : ℝ :=
  h (insert x (nonClosedNbr adj x)) - h (nonClosedNbr adj x)

/-- Polymatroid min-convolution `g(A) := min_{B ⊆ A} (h(B) + ∑_{x ∈ A \ B} d_x)` (`TriangleFree.md`). -/
noncomputable def tfMinConv {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (h : Finset V → ℝ) (A : Finset V) : ℝ :=
  A.powerset.inf' (Finset.powerset_nonempty A)
    (fun B => h B + ∑ x ∈ A \ B, tfVertexWeight adj h x)

/-- Complete structural specification of the min-convolution `g = tfMinConv adj h`:
polymatroid, `g ≤ h`, `g ≤ w`, exact isolated-vertex marginal `g(insert x A) = g(A) + d_x`,
`g(K) = w(K)` for every independent set `K`, and `h(V) - w(K) ≥ g(insert x (K ∩ N(x))) - w(K ∩ N(x))`
for every independent `K` with `x ∉ K`. -/
lemma tfMinConv_spec
    {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (h_symm : ∀ u v : V, adj u v → adj v u)
    (h : Finset V → ℝ) (hh : IsPolymatroid h) :
    let d := tfVertexWeight adj h
    let w : Finset V → ℝ := fun A => ∑ x ∈ A, d x
    let g := tfMinConv adj h
    (∀ x : V, 0 ≤ d x) ∧
    IsPolymatroid g ∧
    (∀ A : Finset V, g A ≤ h A) ∧
    (∀ A : Finset V, g A ≤ w A) ∧
    (∀ (x : V) (A : Finset V), x ∉ A → (∀ y ∈ A, ¬ adj y x) → g (insert x A) = g A + d x) ∧
    (∀ K : Finset V, (∀ u ∈ K, ∀ v ∈ K, ¬ adj u v) → g K = w K) ∧
    (∀ (K : Finset V) (x : V), (∀ u ∈ K, ∀ v ∈ K, ¬ adj u v) → x ∉ K →
      let U := K ∩ Finset.univ.filter (fun y => adj y x)
      g (insert x U) - w U ≤ h Finset.univ - w K) := by
  classical
  dsimp only
  let d := tfVertexWeight adj h
  let w : Finset V → ℝ := fun A => ∑ x ∈ A, d x
  let g := tfMinConv adj h
  have hd_nonneg : ∀ x : V, 0 ≤ d x := fun x => by
    dsimp only [d, tfVertexWeight]
    have := hh.mono (Finset.subset_insert x (nonClosedNbr adj x))
    linarith
  have hw_mono : ∀ {A B : Finset V}, A ⊆ B → w A ≤ w B := fun hAB =>
    Finset.sum_le_sum_of_subset_of_nonneg hAB (fun x _ _ => hd_nonneg x)
  -- Diminishing returns of `h` at any non-neighbor set `A`: `h(insert x A) - h A ≥ d x`!
  have hh_marg_ge : ∀ (x : V) (A : Finset V), x ∉ A → (∀ y ∈ A, ¬ adj y x) →
      d x ≤ h (insert x A) - h A := by
    intro x A hxA hno
    have hA_sub : A ⊆ nonClosedNbr adj x := fun y hy =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hxA (h ▸ hy), hno y hy⟩
    have hx_not : x ∉ nonClosedNbr adj x := fun hm => (Finset.mem_filter.mp hm).2.1 rfl
    have hunion : insert x A ∪ nonClosedNbr adj x = insert x (nonClosedNbr adj x) := by
      ext y; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ((rfl | hy) | hy)
        · exact Or.inl rfl
        · exact Or.inr (hA_sub hy)
        · exact Or.inr hy
      · rintro (rfl | hy)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hy
    have hinter : insert x A ∩ nonClosedNbr adj x = A := by
      ext y; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hy, hyN⟩
        · exact absurd hyN hx_not
        · exact hy
      · intro hy; exact ⟨Or.inr hy, hA_sub hy⟩
    have hsm := hh.submod (insert x A) (nonClosedNbr adj x)
    rw [hunion, hinter] at hsm
    dsimp only [d, tfVertexWeight]
    linarith
  have hg_le_h : ∀ A : Finset V, g A ≤ h A := fun A =>
    (Finset.inf'_le (f := fun B => h B + ∑ x ∈ A \ B, tfVertexWeight adj h x)
      (Finset.mem_powerset.mpr (Subset.refl A))).trans_eq (by simp)
  have hg_le_w : ∀ A : Finset V, g A ≤ w A := fun A =>
    (Finset.inf'_le (f := fun B => h B + ∑ x ∈ A \ B, tfVertexWeight adj h x)
      (Finset.mem_powerset.mpr (Finset.empty_subset A))).trans_eq (by simp [hh.empty_eq, w, d])
  have hg_poly : IsPolymatroid g := by
    refine ⟨?_, ?_, ?_⟩
    · have h1 : g ∅ ≤ h ∅ := hg_le_h ∅
      have h2 : 0 ≤ g ∅ := Finset.le_inf' _ _ (fun B hB => by
        rw [Finset.mem_powerset, Finset.subset_empty] at hB
        subst hB; simp [hh.empty_eq])
      linarith [hh.empty_eq]
    · intro A1 A2 h12
      obtain ⟨B2, hB2_mem, hB2_eq⟩ := Finset.exists_mem_eq_inf' (Finset.powerset_nonempty A2)
        (fun B => h B + w (A2 \ B))
      have hB2_sub : B2 ⊆ A2 := Finset.mem_powerset.mp hB2_mem
      let B1 := B2 ∩ A1
      have hB1_sub : B1 ⊆ A1 := Finset.inter_subset_right
      have hB1_le : B1 ⊆ B2 := Finset.inter_subset_left
      have hsdiff_sub : A1 \ B1 ⊆ A2 \ B2 := fun x hx => by
        rw [Finset.mem_sdiff] at hx ⊢
        refine ⟨h12 hx.1, fun hxB2 => hx.2 (Finset.mem_inter.mpr ⟨hxB2, hx.1⟩)⟩
      have hle : g A1 ≤ h B1 + w (A1 \ B1) :=
        Finset.inf'_le (f := fun B => h B + w (A1 \ B)) (Finset.mem_powerset.mpr hB1_sub)
      have hg2 : g A2 = h B2 + w (A2 \ B2) := hB2_eq
      linarith [hh.mono hB1_le, hw_mono hsdiff_sub]
    · intro A1 A2
      obtain ⟨B1, hB1_mem, hB1_eq⟩ := Finset.exists_mem_eq_inf' (Finset.powerset_nonempty A1)
        (fun B => h B + w (A1 \ B))
      obtain ⟨B2, hB2_mem, hB2_eq⟩ := Finset.exists_mem_eq_inf' (Finset.powerset_nonempty A2)
        (fun B => h B + w (A2 \ B))
      have hB1_sub : B1 ⊆ A1 := Finset.mem_powerset.mp hB1_mem
      have hB2_sub : B2 ⊆ A2 := Finset.mem_powerset.mp hB2_mem
      have hu_sub : B1 ∪ B2 ⊆ A1 ∪ A2 := Finset.union_subset_union hB1_sub hB2_sub
      have hi_sub : B1 ∩ B2 ⊆ A1 ∩ A2 := Finset.inter_subset_inter hB1_sub hB2_sub
      have hgu : g (A1 ∪ A2) ≤ h (B1 ∪ B2) + w ((A1 ∪ A2) \ (B1 ∪ B2)) :=
        Finset.inf'_le (f := fun B => h B + w ((A1 ∪ A2) \ B)) (Finset.mem_powerset.mpr hu_sub)
      have hgi : g (A1 ∩ A2) ≤ h (B1 ∩ B2) + w ((A1 ∩ A2) \ (B1 ∩ B2)) :=
        Finset.inf'_le (f := fun B => h B + w ((A1 ∩ A2) \ B)) (Finset.mem_powerset.mpr hi_sub)
      -- Pointwise modular identity for `w`:
      have hw_eq : w ((A1 ∪ A2) \ (B1 ∪ B2)) + w ((A1 ∩ A2) \ (B1 ∩ B2)) = w (A1 \ B1) + w (A2 \ B2) := by
        have hsum_ind : ∀ S : Finset V, w S = ∑ x : V, if x ∈ S then d x else 0 := fun S => by
          dsimp only [w]; rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [hsum_ind, hsum_ind, hsum_ind, hsum_ind, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases ha1 : x ∈ A1 <;> by_cases ha2 : x ∈ A2 <;> by_cases hb1 : x ∈ B1 <;> by_cases hb2 : x ∈ B2
        · simp [ha1, ha2, hb1, hb2]
        · simp [ha1, ha2, hb1, hb2]
        · simp [ha1, ha2, hb1, hb2]
        · simp [ha1, ha2, hb1, hb2]
        · exact absurd (hB2_sub hb2) ha2
        · simp [ha1, ha2, hb1, hb2]
        · exact absurd (hB2_sub hb2) ha2
        · simp [ha1, ha2, hb1, hb2]
        · exact absurd (hB1_sub hb1) ha1
        · exact absurd (hB1_sub hb1) ha1
        · simp [ha1, ha2, hb1, hb2]
        · simp [ha1, ha2, hb1, hb2]
        · exact absurd (hB1_sub hb1) ha1
        · exact absurd (hB1_sub hb1) ha1
        · exact absurd (hB2_sub hb2) ha2
        · simp [ha1, ha2, hb1, hb2]
      have hsm := hh.submod B1 B2
      have hg1 : g A1 = h B1 + w (A1 \ B1) := hB1_eq
      have hg2 : g A2 = h B2 + w (A2 \ B2) := hB2_eq
      linarith
  have hg_isol : ∀ (x : V) (A : Finset V), x ∉ A → (∀ y ∈ A, ¬ adj y x) →
      g (insert x A) = g A + d x := by
    intro x A hxA hno
    apply le_antisymm
    · obtain ⟨B, hB_mem, hB_eq⟩ := Finset.exists_mem_eq_inf' (Finset.powerset_nonempty A)
        (fun B => h B + w (A \ B))
      have hB_sub : B ⊆ A := Finset.mem_powerset.mp hB_mem
      have hxB : x ∉ B := fun h => hxA (hB_sub h)
      have hsdiff : insert x A \ B = insert x (A \ B) := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hyA, hyB⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyA, hyB⟩
        · rintro (rfl | ⟨hyA, hyB⟩)
          · exact ⟨Or.inl rfl, hxB⟩
          · exact ⟨Or.inr hyA, hyB⟩
      have hle : g (insert x A) ≤ h B + w (insert x A \ B) :=
        Finset.inf'_le (f := fun B' => h B' + w (insert x A \ B'))
          (Finset.mem_powerset.mpr (hB_sub.trans (Finset.subset_insert x A)))
      have hxAB : x ∉ A \ B := fun h => hxA (Finset.mem_sdiff.mp h).1
      rw [hsdiff] at hle
      have hw_ins : w (insert x (A \ B)) = d x + w (A \ B) := Finset.sum_insert hxAB
      have hgA : g A = h B + w (A \ B) := hB_eq
      linarith
    · refine Finset.le_inf' _ _ (fun B hB => ?_)
      have hB_sub : B ⊆ insert x A := Finset.mem_powerset.mp hB
      by_cases hxB : x ∈ B
      · let B' := B.erase x
        have hB'_sub : B' ⊆ A := fun y hy => by
          have hy1 := Finset.mem_erase.mp hy
          rcases Finset.mem_insert.mp (hB_sub hy1.2) with rfl | hyA
          · exact absurd rfl hy1.1
          · exact hyA
        have hxB' : x ∉ B' := Finset.notMem_erase x B
        have hins : insert x B' = B := Finset.insert_erase hxB
        have hsdiff : insert x A \ B = A \ B' := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, B', Finset.mem_erase]
          constructor
          · rintro ⟨rfl | hyA, hyB⟩
            · exact absurd hxB hyB
            · exact ⟨hyA, fun h => hyB h.2⟩
          · rintro ⟨hyA, hyB'⟩
            have hyx : y ≠ x := fun h => hxA (h ▸ hyA)
            exact ⟨Or.inr hyA, fun hyB => hyB' ⟨hyx, hyB⟩⟩
        have hmarg := hh_marg_ge x B' hxB' (fun y hy => hno y (hB'_sub hy))
        rw [hins] at hmarg
        have hleA : g A ≤ h B' + w (A \ B') :=
          Finset.inf'_le (f := fun B'' => h B'' + w (A \ B'')) (Finset.mem_powerset.mpr hB'_sub)
        rw [hsdiff]
        linarith
      · have hB_subA : B ⊆ A := fun y hy => by
          rcases Finset.mem_insert.mp (hB_sub hy) with rfl | hyA
          · exact absurd hy hxB
          · exact hyA
        have hsdiff : insert x A \ B = insert x (A \ B) := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hyA, hyB⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hyA, hyB⟩
          · rintro (rfl | ⟨hyA, hyB⟩)
            · exact ⟨Or.inl rfl, hxB⟩
            · exact ⟨Or.inr hyA, hyB⟩
        have hxAB : x ∉ A \ B := fun h => hxA (Finset.mem_sdiff.mp h).1
        have hleA : g A ≤ h B + w (A \ B) :=
          Finset.inf'_le (f := fun B'' => h B'' + w (A \ B'')) (Finset.mem_powerset.mpr hB_subA)
        have hw_ins : w (insert x (A \ B)) = d x + w (A \ B) := Finset.sum_insert hxAB
        rw [hsdiff]
        linarith
  have hg_indep : ∀ K : Finset V, (∀ u ∈ K, ∀ v ∈ K, ¬ adj u v) → g K = w K := by
    intro K hK
    induction K using Finset.induction with
    | empty =>
      dsimp only [w]; rw [Finset.sum_empty]; exact hg_poly.empty_eq
    | @insert a K' ha ih =>
      have hK' : ∀ u ∈ K', ∀ v ∈ K', ¬ adj u v := fun u hu v hv =>
        hK u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
      have hno : ∀ y ∈ K', ¬ adj y a := fun y hy =>
        hK y (Finset.mem_insert_of_mem hy) a (Finset.mem_insert_self a K')
      rw [hg_isol a K' ha hno, ih hK']
      dsimp only [w]; rw [Finset.sum_insert ha]; ring
  have hg_slice : ∀ (K : Finset V) (x : V), (∀ u ∈ K, ∀ v ∈ K, ¬ adj u v) → x ∉ K →
      let U := K ∩ Finset.univ.filter (fun y => adj y x)
      g (insert x U) - w U ≤ h Finset.univ - w K := by
    intro K x hK hxK
    let Nx := Finset.univ.filter (fun y => adj y x)
    let U := K ∩ Nx
    let Rest := K \ Nx
    have hdisj : Disjoint U Rest := by
      rw [Finset.disjoint_left]
      intro y hyU hyR
      exact (Finset.mem_sdiff.mp hyR).2 (Finset.mem_inter.mp hyU).2
    have hunion_K : U ∪ Rest = K := by
      ext y; simp only [U, Rest, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases h : y ∈ Nx <;> simp [h]
    -- Every vertex in `Rest` has NO neighbor in `insert x U ∪ Rest = insert x K`!
    have hadd_rest : ∀ R : Finset V, R ⊆ Rest → g (insert x U ∪ R) = g (insert x U) + w R := by
      intro R hR
      induction R using Finset.induction with
      | empty => simp [w]
      | @insert a R' ha ih =>
        have haR : a ∈ Rest := hR (Finset.mem_insert_self a R')
        have haK : a ∈ K := (Finset.mem_sdiff.mp haR).1
        have haNx : a ∉ Nx := (Finset.mem_sdiff.mp haR).2
        have hax : a ≠ x := fun h => hxK (h ▸ haK)
        have ha_notU : a ∉ U := fun h => haNx (Finset.mem_inter.mp h).2
        have ha_not : a ∉ insert x U ∪ R' := by
          simp only [Finset.mem_union, Finset.mem_insert, not_or]
          exact ⟨⟨hax, ha_notU⟩, ha⟩
        have hno : ∀ y ∈ insert x U ∪ R', ¬ adj y a := by
          intro y hy
          rcases Finset.mem_union.mp hy with hy1 | hyR'
          · rcases Finset.mem_insert.mp hy1 with rfl | hyU
            · intro hxa; exact haNx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_symm y a hxa⟩)
            · exact hK y (Finset.mem_inter.mp hyU).1 a haK
          · exact hK y (Finset.mem_sdiff.mp (hR (Finset.mem_insert_of_mem hyR'))).1 a haK
        have hins_eq : insert x U ∪ insert a R' = insert a (insert x U ∪ R') := by
          ext y; simp
        rw [hins_eq, hg_isol a _ ha_not hno, ih (fun y hy => hR (Finset.mem_insert_of_mem hy))]
        dsimp only [w]; rw [Finset.sum_insert ha]; ring
    have hfull := hadd_rest Rest (Subset.refl Rest)
    have hg_le_R : g (insert x U ∪ Rest) ≤ h Finset.univ :=
      (hg_poly.mono (Finset.subset_univ _)).trans (hg_le_h Finset.univ)
    have hw_split : w K = w U + w Rest := by
      rw [← hunion_K]; exact Finset.sum_union hdisj
    linarith
  exact ⟨hd_nonneg, hg_poly, hg_le_h, hg_le_w, hg_isol, hg_indep, hg_slice⟩

/-- **Theorem 4a (Codex's `TriangleFree.md` Uniform-Coclique Polymatroid Bound):**
On ANY finite simple triangle-free graph `(V, adj)` with `n = |V|`, ANY polymatroid `h : Finset V → ℝ`,
and ANY nonempty finite family `K : ι → Finset V` of independent sets of constant size `k`
(`0 < k < n`) covering every vertex uniformly (`r` times each),
`(k + 1 - k / (n - k)) * (∑ x, d_x) ≤ n * h(V)`. -/
theorem triangle_free_uniform_coclique_bound
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
    (adj : V → V → Prop) [DecidableRel adj]
    (h_symm : ∀ u v : V, adj u v → adj v u)
    (h_tf : ∀ a b c : V, adj a b → adj b c → ¬ adj a c)
    (h : Finset V → ℝ) (hh : IsPolymatroid h)
    (k r : ℕ) (hk_lt : k < Fintype.card V)
    (K : ι → Finset V)
    (hK_indep : ∀ i : ι, ∀ u ∈ K i, ∀ v ∈ K i, ¬ adj u v)
    (hK_card : ∀ i : ι, (K i).card = k)
    (hK_unif : ∀ v : V, (Finset.univ.filter (fun i : ι => v ∈ K i)).card = r) :
    ((k : ℝ) + 1 - (k : ℝ) / ((Fintype.card V : ℝ) - (k : ℝ))) *
        (∑ x : V, tfVertexWeight adj h x) ≤
      (Fintype.card V : ℝ) * h Finset.univ := by
  classical
  let d := tfVertexWeight adj h
  let w : Finset V → ℝ := fun A => ∑ x ∈ A, d x
  let g := tfMinConv adj h
  let S : ℝ := ∑ x : V, d x
  let R : ℝ := h Finset.univ
  let n : ℕ := Fintype.card V
  let M : ℕ := Fintype.card ι
  obtain ⟨_, hg_poly, _, _, _, hg_indep, hg_slice⟩ := tfMinConv_spec adj h_symm h hh
  -- Double counting `{(v, i) | v ∈ K i}` gives `n * r = M * k`!
  have hdouble : n * r = M * k := by
    have h1 : ∑ v : V, (Finset.univ.filter (fun i : ι => v ∈ K i)).card = n * r := by
      simp_rw [hK_unif]; rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h2 : ∑ i : ι, (K i).card = M * k := by
      simp_rw [hK_card]; rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← h1, ← h2]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp
  -- For each vertex `x : V`, average `R - w (K i)` over the `M - r` indices `i` with `x ∉ K i`!
  have hper_x : ∀ x : V,
      ((M : ℝ) - 2 * (r : ℝ)) * d x ≤
        ∑ i ∈ Finset.univ.filter (fun i : ι => x ∉ K i), (R - w (K i)) := by
    intro x
    let Nx := Finset.univ.filter (fun y : V => adj y x)
    let Ix := Finset.univ.filter (fun i : ι => x ∉ K i)
    have hIx_card : Ix.card = M - r := by
      have hpart : Ix.card + (Finset.univ.filter (fun i : ι => x ∈ K i)).card = M := by
        have hdisj : Disjoint Ix (Finset.univ.filter (fun i : ι => x ∈ K i)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hunion : Ix ∪ Finset.univ.filter (fun i : ι => x ∈ K i) = Finset.univ := by
          ext i; simp only [Ix, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact em' (x ∈ K i)
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
      rw [hK_unif x] at hpart
      omega
    -- Define `f U := g (insert x U) - w U`: submodular, `f ∅ = d x`, and `f Nx ≥ 0` (since `Nx` is independent)!
    let f : Finset V → ℝ := fun U => g (insert x U) - w U
    have hf_submod : ∀ A B : Finset V, f (A ∪ B) + f (A ∩ B) ≤ f A + f B := by
      intro A B
      dsimp only [f]
      have hu : insert x (A ∪ B) = insert x A ∪ insert x B := by ext y; simp
      have hi : insert x (A ∩ B) = insert x A ∩ insert x B := by ext y; simp; tauto
      have hsm := hg_poly.submod (insert x A) (insert x B)
      rw [← hu, ← hi] at hsm
      have hw_mod : w (A ∪ B) + w (A ∩ B) = w A + w B := Finset.sum_union_inter
      linarith
    have hf_emp : f ∅ = d x := by
      dsimp only [f, w, g]
      rw [Finset.sum_empty, sub_zero]
      have h1 : tfMinConv adj h (insert x ∅) = tfMinConv adj h ∅ + d x :=
        (tfMinConv_spec adj h_symm h hh).2.2.2.2.1 x ∅ (Finset.notMem_empty x) (fun _ h => absurd h (Finset.notMem_empty _))
      rw [h1, hg_poly.empty_eq, zero_add]
    have hNx_indep : ∀ u ∈ Nx, ∀ v ∈ Nx, ¬ adj u v := fun u hu v hv huv =>
      h_tf u v x huv (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hu).2
    have hf_Nx : 0 ≤ f Nx := by
      dsimp only [f, g]
      have h1 : tfMinConv adj h Nx ≤ tfMinConv adj h (insert x Nx) := hg_poly.mono (Finset.subset_insert x Nx)
      rw [hg_indep Nx hNx_indep] at h1
      linarith
    -- Apply `submod_uniform_marginal_sum` to `U : {i // i ∈ Ix} → Finset V := fun i => K i.1 ∩ Nx`!
    let U : {i // i ∈ Ix} → Finset V := fun i => K i.1 ∩ Nx
    have hU_sub : ∀ i : {i // i ∈ Ix}, U i ⊆ Nx := fun _ => Finset.inter_subset_right
    have hU_cov : ∀ u ∈ Nx, (Finset.univ.filter (fun i : {i // i ∈ Ix} => u ∈ U i)).card = r := by
      intro u hu
      have hux : adj u x := (Finset.mem_filter.mp hu).2
      rw [← hK_unif u]
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp (Finset.mem_filter.mp hi).2).1⟩
      · intro i1 _ i2 _ heq; exact Subtype.ext heq
      · intro i hi
        have hui : u ∈ K i := (Finset.mem_filter.mp hi).2
        have hxi : x ∉ K i := fun h => hK_indep i u hui x h hux
        have hiIx : i ∈ Ix := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩
        exact ⟨⟨i, hiIx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_inter.mpr ⟨hui, hu⟩⟩, rfl⟩
    have havg := submod_uniform_marginal_sum f hf_submod Nx r U hU_sub hU_cov
    rw [Fintype.card_coe, hIx_card, hf_emp] at havg
    have hr_le_M : r ≤ M := by
      rw [← hK_unif x]; exact Finset.card_le_univ _
    have hsub_cast : ((M - r : ℕ) : ℝ) - (r : ℝ) = (M : ℝ) - 2 * (r : ℝ) := by
      rw [Nat.cast_sub hr_le_M]; ring
    rw [hsub_cast] at havg
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) * f Nx := mul_nonneg (Nat.cast_nonneg r) hf_Nx
    have hsum_le : ∑ i : {i // i ∈ Ix}, f (U i) ≤ ∑ i ∈ Ix, (R - w (K i)) := by
      rw [← Finset.sum_attach Ix (fun i => R - w (K i))]
      refine Finset.sum_le_sum (fun i _ => ?_)
      exact hg_slice (K i.1) x (hK_indep i.1) (Finset.mem_filter.mp i.2).2
    linarith
  -- Sum `hper_x` over all `x : V`!
  have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun x _ => hper_x x)
  rw [← Finset.mul_sum] at hsum_all
  have hRHS_eq : ∑ x : V, ∑ i ∈ Finset.univ.filter (fun i : ι => x ∉ K i), (R - w (K i)) =
      ((n : ℝ) - (k : ℝ)) * ((M : ℝ) * R - (r : ℝ) * S) := by
    have hswap : ∑ x : V, ∑ i ∈ Finset.univ.filter (fun i : ι => x ∉ K i), (R - w (K i)) =
        ∑ i : ι, ((n : ℝ) - (k : ℝ)) * (R - w (K i)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcompl : (Finset.univ.filter (fun x : V => x ∉ K i)).card = n - k := by
        have hdisj : Disjoint (K i) (Finset.univ.filter (fun x : V => x ∉ K i)) := by
          rw [Finset.disjoint_left]; intro x hx hnx; exact (Finset.mem_filter.mp hnx).2 hx
        have hunion : K i ∪ Finset.univ.filter (fun x : V => x ∉ K i) = Finset.univ := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact em (x ∈ K i)
        have hcard := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, hK_card i] at hcard
        omega
      rw [hcompl, Nat.cast_sub (le_of_lt hk_lt)]
    rw [hswap, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsum_w : ∑ i : ι, w (K i) = (r : ℝ) * S := by
      dsimp only [w, S]
      have h1 : ∀ i : ι, ∑ x ∈ K i, d x = ∑ x : V, if x ∈ K i then d x else 0 := fun i => by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hK_unif x]
    rw [hsum_w]
  rw [hRHS_eq] at hsum_all
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hk_lt
    linarith
  have hdbl_real : (n : ℝ) * (r : ℝ) = (M : ℝ) * (k : ℝ) := by exact_mod_cast hdouble
  -- Multiply `hsum_all` by `n` and divide by `M * (n - k) > 0`!
  have hstep1 : (M : ℝ) * (((n : ℝ) - 2 * (k : ℝ)) * S) ≤
      (M : ℝ) * (((n : ℝ) - (k : ℝ)) * ((n : ℝ) * R - (k : ℝ) * S)) := by
    have h1 : (n : ℝ) * (((M : ℝ) - 2 * (r : ℝ)) * S) ≤
        (n : ℝ) * (((n : ℝ) - (k : ℝ)) * ((M : ℝ) * R - (r : ℝ) * S)) :=
      mul_le_mul_of_nonneg_left hsum_all (Nat.cast_nonneg n)
    have hL : (n : ℝ) * (((M : ℝ) - 2 * (r : ℝ)) * S) = (M : ℝ) * (((n : ℝ) - 2 * (k : ℝ)) * S) := by
      calc (n : ℝ) * (((M : ℝ) - 2 * (r : ℝ)) * S)
          = ((n : ℝ) * (M : ℝ) - 2 * ((n : ℝ) * (r : ℝ))) * S := by ring
        _ = ((n : ℝ) * (M : ℝ) - 2 * ((M : ℝ) * (k : ℝ))) * S := by rw [hdbl_real]
        _ = (M : ℝ) * (((n : ℝ) - 2 * (k : ℝ)) * S) := by ring
    have hR : (n : ℝ) * (((n : ℝ) - (k : ℝ)) * ((M : ℝ) * R - (r : ℝ) * S)) =
        (M : ℝ) * (((n : ℝ) - (k : ℝ)) * ((n : ℝ) * R - (k : ℝ) * S)) := by
      calc (n : ℝ) * (((n : ℝ) - (k : ℝ)) * ((M : ℝ) * R - (r : ℝ) * S))
          = ((n : ℝ) - (k : ℝ)) * ((n : ℝ) * (M : ℝ) * R - ((n : ℝ) * (r : ℝ)) * S) := by ring
        _ = ((n : ℝ) - (k : ℝ)) * ((n : ℝ) * (M : ℝ) * R - ((M : ℝ) * (k : ℝ)) * S) := by rw [hdbl_real]
        _ = (M : ℝ) * (((n : ℝ) - (k : ℝ)) * ((n : ℝ) * R - (k : ℝ) * S)) := by ring
    linarith
  have hstep2 : ((n : ℝ) - 2 * (k : ℝ)) * S ≤ ((n : ℝ) - (k : ℝ)) * ((n : ℝ) * R - (k : ℝ) * S) :=
    le_of_mul_le_mul_left hstep1 hM_pos
  have hdiv : (((n : ℝ) - 2 * (k : ℝ)) / ((n : ℝ) - (k : ℝ))) * S ≤ (n : ℝ) * R - (k : ℝ) * S := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hnk_pos]
    linarith
  have hcoeff : (k : ℝ) + 1 - (k : ℝ) / ((n : ℝ) - (k : ℝ)) =
      (k : ℝ) + ((n : ℝ) - 2 * (k : ℝ)) / ((n : ℝ) - (k : ℝ)) := by
    field_simp [ne_of_gt hnk_pos]; ring
  rw [hcoeff]
  linarith

/-- Storage-code corollary of `triangle_free_uniform_coclique_bound`:
`log |C| ≤ (n - k - 1 + k / (n - k)) * log |S|` for every nonempty storage code `C ⊆ (V → S)`. -/
theorem triangle_free_uniform_coclique_storage_code_bound
    {V S ι : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype ι] [Nonempty ι]
    (adj : V → V → Prop) [DecidableRel adj]
    (h_symm : ∀ u v : V, adj u v → adj v u)
    (h_irrefl : ∀ v : V, ¬ adj v v)
    (h_tf : ∀ a b c : V, adj a b → adj b c → ¬ adj a c)
    (k r : ℕ) (hk_lt : k < Fintype.card V)
    (K : ι → Finset V)
    (hK_indep : ∀ i : ι, ∀ u ∈ K i, ∀ v ∈ K i, ¬ adj u v)
    (hK_card : ∀ i : ι, (K i).card = k)
    (hK_unif : ∀ v : V, (Finset.univ.filter (fun i : ι => v ∈ K i)).card = r)
    (C : Finset (V → S)) (hC_ne : C.Nonempty)
    (hrec : ∀ v : V, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
      (∀ u : V, adj u v → c₁ u = c₂ u) → c₁ v = c₂ v) :
    Real.log (C.card : ℝ) ≤
      ((Fintype.card V : ℝ) - (k : ℝ) - 1 + (k : ℝ) / ((Fintype.card V : ℝ) - (k : ℝ))) *
        Real.log (Fintype.card S : ℝ) := by
  classical
  have : Nonempty {c // c ∈ C} := ⟨⟨hC_ne.choose, hC_ne.choose_spec⟩⟩
  obtain ⟨hf_poly, hf_univ, hf_marg⟩ := dualCodePolymatroid_spec adj h_irrefl C hrec
  have hb := triangle_free_uniform_coclique_bound adj h_symm h_tf (dualCodePolymatroid C) hf_poly
    k r hk_lt K hK_indep hK_card hK_unif
  have hd_eq : ∀ x : V, tfVertexWeight adj (dualCodePolymatroid C) x = Real.log (Fintype.card S : ℝ) := by
    intro x
    refine hf_marg x (nonClosedNbr adj x)
      (fun h => (Finset.mem_filter.mp (show x ∈ Finset.univ.filter _ from h)).2.1 rfl)
      (fun y hy => (Finset.mem_filter.mp (show y ∈ Finset.univ.filter _ from hy)).2.2)
  simp_rw [hd_eq] at hb
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hf_univ] at hb
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (Fintype.card V : ℝ) * Real.log (C.card : ℝ) ≤
      (Fintype.card V : ℝ) *
        (((Fintype.card V : ℝ) - (k : ℝ) - 1 + (k : ℝ) / ((Fintype.card V : ℝ) - (k : ℝ))) *
          Real.log (Fintype.card S : ℝ)) := by
    linarith
  exact le_of_mul_le_mul_left h1 hn_pos

/-- **Theorem 4b (NEW — Strict Regular-Neighborhood Sharpening of `TriangleFree.md`):**
On ANY `d`-regular finite simple triangle-free graph `(V, adj)` with `n = |V|`, `1 ≤ d`, and
`2 * d < n`:
1. Dropping the diagonal `y = x` term (`K_x = N(x)`) improves the polymatroid bound from
   `d + 1 - d / (n - d)` strictly to **`d + 1 - (d - 1) / (n - d - 1)`**:
   `(d + 1 - (d - 1) / (n - d - 1)) * (∑ x, d_x) ≤ n * h(V)`;
2. The improvement is **strict for every `n > 2d`**: `(d - 1) / (n - d - 1) < d / (n - d)`.
This recovers the **exact** nonlinear/polymatroid capacity on both `K_2 ⊔ K_2` (`2`) and `C_5`
(`5/2`), and strictly tightens Codex's `TriangleFree.md` bound on Clebsch (`10 + 2/5` vs `10 + 5/11`)
and Higman–Sims (`77 + 3/11` vs `77 + 11/39`). -/
theorem triangle_free_regular_neighborhood_sharp_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (h_symm : ∀ u v : V, adj u v → adj v u)
    (h_irrefl : ∀ v : V, ¬ adj v v)
    (h_tf : ∀ a b c : V, adj a b → adj b c → ¬ adj a c)
    (d : ℕ) (hd : 1 ≤ d) (hnd : 2 * d < Fintype.card V)
    (hreg : ∀ v : V, (Finset.univ.filter (fun u : V => adj u v)).card = d)
    (h : Finset V → ℝ) (hh : IsPolymatroid h) :
    ((d : ℝ) + 1 - ((d : ℝ) - 1) / ((Fintype.card V : ℝ) - (d : ℝ) - 1)) *
        (∑ x : V, tfVertexWeight adj h x) ≤
      (Fintype.card V : ℝ) * h Finset.univ ∧
    ((d : ℝ) - 1) / ((Fintype.card V : ℝ) - (d : ℝ) - 1) <
      (d : ℝ) / ((Fintype.card V : ℝ) - (d : ℝ)) := by
  classical
  let dv := tfVertexWeight adj h
  let w : Finset V → ℝ := fun A => ∑ x ∈ A, dv x
  let g := tfMinConv adj h
  let S : ℝ := ∑ x : V, dv x
  let R : ℝ := h Finset.univ
  let n : ℕ := Fintype.card V
  let N : V → Finset V := fun v => Finset.univ.filter (fun u => adj u v)
  obtain ⟨_, hg_poly, _, _, _, hg_indep, hg_slice⟩ := tfMinConv_spec adj h_symm h hh
  have hN_indep : ∀ v : V, ∀ u ∈ N v, ∀ w' ∈ N v, ¬ adj u w' := fun v u hu w' hw' huw =>
    h_tf u w' v huw (Finset.mem_filter.mp hw').2 (Finset.mem_filter.mp hu).2
  have hM_card : ∀ x : V, (nonClosedNbr adj x).card = n - d - 1 := by
    intro x
    have hdisj1 : Disjoint ({x} : Finset V) (N x) := by
      rw [Finset.disjoint_singleton_left]; intro hx; exact h_irrefl x (Finset.mem_filter.mp hx).2
    have hcl_card : (insert x (N x)).card = d + 1 := by
      rw [Finset.card_insert_of_notMem (by intro hx; exact h_irrefl x (Finset.mem_filter.mp hx).2), hreg x]
    have hdisj2 : Disjoint (insert x (N x)) (nonClosedNbr adj x) := by
      rw [Finset.disjoint_left]; intro y h1 h2
      rw [nonClosedNbr, Finset.mem_filter] at h2
      rcases Finset.mem_insert.mp h1 with rfl | hyN
      · exact h2.2.1 rfl
      · exact h2.2.2 (Finset.mem_filter.mp hyN).2
    have hunion : insert x (N x) ∪ nonClosedNbr adj x = Finset.univ := by
      ext y; simp only [Finset.mem_union, Finset.mem_insert, N, nonClosedNbr, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      by_cases hyx : y = x
      · exact Or.inl (Or.inl hyx)
      · by_cases hadj : adj y x
        · exact Or.inl (Or.inr hadj)
        · exact Or.inr ⟨hyx, hadj⟩
    have htot := Finset.card_union_of_disjoint hdisj2
    rw [hunion, Finset.card_univ, hcl_card] at htot
    omega
  -- For each `x : V`, average `R - w (N y)` over the `n - d - 1` NON-DIAGONAL vertices `y ∈ nonClosedNbr adj x`!
  have hper_x : ∀ x : V,
      ((n : ℝ) - 2 * (d : ℝ)) * dv x ≤ ∑ y ∈ nonClosedNbr adj x, (R - w (N y)) := by
    intro x
    let Mx := nonClosedNbr adj x
    let f : Finset V → ℝ := fun U => g (insert x U) - w U
    have hf_submod : ∀ A B : Finset V, f (A ∪ B) + f (A ∩ B) ≤ f A + f B := by
      intro A B
      dsimp only [f]
      have hu : insert x (A ∪ B) = insert x A ∪ insert x B := by ext y; simp
      have hi : insert x (A ∩ B) = insert x A ∩ insert x B := by ext y; simp; tauto
      have hsm := hg_poly.submod (insert x A) (insert x B)
      rw [← hu, ← hi] at hsm
      have hw_mod : w (A ∪ B) + w (A ∩ B) = w A + w B := Finset.sum_union_inter
      linarith
    have hf_emp : f ∅ = dv x := by
      dsimp only [f, w, g]
      rw [Finset.sum_empty, sub_zero]
      have h1 : tfMinConv adj h (insert x ∅) = tfMinConv adj h ∅ + dv x :=
        (tfMinConv_spec adj h_symm h hh).2.2.2.2.1 x ∅ (Finset.notMem_empty x) (fun _ h => absurd h (Finset.notMem_empty _))
      rw [h1, hg_poly.empty_eq, zero_add]
    have hf_Nx : 0 ≤ f (N x) := by
      dsimp only [f, g]
      have h1 : tfMinConv adj h (N x) ≤ tfMinConv adj h (insert x (N x)) := hg_poly.mono (Finset.subset_insert x (N x))
      rw [hg_indep (N x) (hN_indep x)] at h1
      linarith
    -- Every `u ∈ N x` has `d - 1` neighbors `y ∈ Mx` (since `x ∈ N u` and `N u ∩ N x = ∅` by triangle-freeness)!
    let U : {y // y ∈ Mx} → Finset V := fun y => N y.1 ∩ N x
    have hU_sub : ∀ y : {y // y ∈ Mx}, U y ⊆ N x := fun _ => Finset.inter_subset_right
    have hU_cov : ∀ u ∈ N x, (Finset.univ.filter (fun y : {y // y ∈ Mx} => u ∈ U y)).card = d - 1 := by
      intro u hu
      have hux : adj u x := (Finset.mem_filter.mp hu).2
      have hxu : x ∈ N u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_symm u x hux⟩
      have hcard_er : ((N u).erase x).card = d - 1 := by
        rw [Finset.card_erase_of_mem hxu, hreg u]
      rw [← hcard_er]
      refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
      · intro y hy
        have huy : adj u y.1 := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hy).2).1).2
        have hyM := Finset.mem_filter.mp (show y.1 ∈ Finset.univ.filter (fun z => z ≠ x ∧ ¬ adj z x) from y.2)
        exact Finset.mem_erase.mpr ⟨hyM.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_symm u y.1 huy⟩⟩
      · intro y1 _ y2 _ heq; exact Subtype.ext heq
      · intro y hy
        have hy1 := Finset.mem_erase.mp hy
        have hyu : adj y u := (Finset.mem_filter.mp hy1.2).2
        have hnot_yx : ¬ adj y x := fun hyx => h_tf y u x hyu hux hyx
        have hyM : y ∈ Mx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1.1, hnot_yx⟩
        exact ⟨⟨y, hyM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_symm y u hyu⟩, hu⟩⟩, rfl⟩
    have havg := submod_uniform_marginal_sum f hf_submod (N x) (d - 1) U hU_sub hU_cov
    rw [Fintype.card_coe, hM_card x, hf_emp] at havg
    have hcoeff_cast : ((n - d - 1 : ℕ) : ℝ) - ((d - 1 : ℕ) : ℝ) = (n : ℝ) - 2 * (d : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub hd]
      push_cast; ring
    rw [hcoeff_cast] at havg
    have hnonneg : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * f (N x) := mul_nonneg (Nat.cast_nonneg _) hf_Nx
    have hsum_le : ∑ y : {y // y ∈ Mx}, f (U y) ≤ ∑ y ∈ Mx, (R - w (N y)) := by
      rw [← Finset.sum_attach Mx (fun y => R - w (N y))]
      refine Finset.sum_le_sum (fun y _ => ?_)
      have hyM := Finset.mem_filter.mp (show y.1 ∈ Finset.univ.filter (fun z => z ≠ x ∧ ¬ adj z x) from y.2)
      have hxNy : x ∉ N y.1 := fun h => hyM.2.2 (h_symm x y.1 (Finset.mem_filter.mp h).2)
      exact hg_slice (N y.1) x (hN_indep y.1) hxNy
    linarith
  -- Sum `hper_x` over all `x : V`!
  have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun x _ => hper_x x)
  rw [← Finset.mul_sum] at hsum_all
  have hRHS_eq : ∑ x : V, ∑ y ∈ nonClosedNbr adj x, (R - w (N y)) =
      ((n : ℝ) - (d : ℝ) - 1) * ((n : ℝ) * R - (d : ℝ) * S) := by
    have hswap : ∑ x : V, ∑ y ∈ nonClosedNbr adj x, (R - w (N y)) =
        ∑ y : V, ((n : ℝ) - (d : ℝ) - 1) * (R - w (N y)) := by
      simp_rw [nonClosedNbr, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have hpred : (fun x : V => if y ≠ x ∧ ¬ adj y x then R - w (N y) else 0) =
          (fun x : V => if x ∈ nonClosedNbr adj y then R - w (N y) else 0) := by
        funext x
        have hiff : (y ≠ x ∧ ¬ adj y x) ↔ x ∈ nonClosedNbr adj y := by
          simp only [nonClosedNbr, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 (h_symm x y h)⟩,
            fun ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 (h_symm y x h)⟩⟩
        simp only [hiff]
      rw [hpred, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hM_card y]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hswap, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsum_w : ∑ y : V, w (N y) = (d : ℝ) * S := by
      dsimp only [w, S]
      have h1 : ∀ y : V, ∑ x ∈ N y, dv x = ∑ x : V, if adj x y then dv x else 0 := fun y => by
        dsimp only [N]; rw [Finset.sum_filter]
      simp_rw [h1]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hpred : (fun y : V => if adj x y then dv x else 0) =
          (fun y : V => if y ∈ N x then dv x else 0) := by
        funext y
        have hiff : adj x y ↔ y ∈ N x := by
          simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨h_symm x y, h_symm y x⟩
        simp only [hiff]
      rw [hpred, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hreg x]
    rw [hsum_w]
  rw [hRHS_eq] at hsum_all
  have hnd1_pos : (0 : ℝ) < (n : ℝ) - (d : ℝ) - 1 := by
    have : (2 * d : ℝ) < (n : ℝ) := by exact_mod_cast hnd
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hnd_pos : (0 : ℝ) < (n : ℝ) - (d : ℝ) := by linarith
  have hdiv : (((n : ℝ) - 2 * (d : ℝ)) / ((n : ℝ) - (d : ℝ) - 1)) * S ≤ (n : ℝ) * R - (d : ℝ) * S := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hnd1_pos]
    linarith
  have hcoeff : (d : ℝ) + 1 - ((d : ℝ) - 1) / ((n : ℝ) - (d : ℝ) - 1) =
      (d : ℝ) + ((n : ℝ) - 2 * (d : ℝ)) / ((n : ℝ) - (d : ℝ) - 1) := by
    field_simp [ne_of_gt hnd1_pos]; ring
  refine ⟨by rw [hcoeff]; linarith, ?_⟩
  -- Strict superiority: `(d - 1) / (n - d - 1) < d / (n - d)` ↔ `2d < n`!
  rw [div_lt_div_iff₀ hnd1_pos hnd_pos]
  have hnd_real : 2 * (d : ℝ) < (n : ℝ) := by exact_mod_cast hnd
  nlinarith

/-- Storage-code corollary of `triangle_free_regular_neighborhood_sharp_bound`:
`log |C| ≤ (n - d - 1 + (d - 1) / (n - d - 1)) * log |S|`, strictly beating `TriangleFree.md`
for every `d`-regular triangle-free graph with `n > 2d` (and hitting exact capacity on `C_5` and `K_2 ⊔ K_2`). -/
theorem triangle_free_regular_neighborhood_storage_code_bound
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
    (adj : V → V → Prop) [DecidableRel adj]
    (h_symm : ∀ u v : V, adj u v → adj v u)
    (h_irrefl : ∀ v : V, ¬ adj v v)
    (h_tf : ∀ a b c : V, adj a b → adj b c → ¬ adj a c)
    (d : ℕ) (hd : 1 ≤ d) (hnd : 2 * d < Fintype.card V)
    (hreg : ∀ v : V, (Finset.univ.filter (fun u : V => adj u v)).card = d)
    (C : Finset (V → S)) (hC_ne : C.Nonempty)
    (hrec : ∀ v : V, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
      (∀ u : V, adj u v → c₁ u = c₂ u) → c₁ v = c₂ v) :
    Real.log (C.card : ℝ) ≤
      ((Fintype.card V : ℝ) - (d : ℝ) - 1 +
        ((d : ℝ) - 1) / ((Fintype.card V : ℝ) - (d : ℝ) - 1)) *
        Real.log (Fintype.card S : ℝ) := by
  classical
  have : Nonempty {c // c ∈ C} := ⟨⟨hC_ne.choose, hC_ne.choose_spec⟩⟩
  obtain ⟨hf_poly, hf_univ, hf_marg⟩ := dualCodePolymatroid_spec adj h_irrefl C hrec
  have hb := (triangle_free_regular_neighborhood_sharp_bound adj h_symm h_irrefl h_tf d hd hnd hreg
    (dualCodePolymatroid C) hf_poly).1
  have hd_eq : ∀ x : V, tfVertexWeight adj (dualCodePolymatroid C) x = Real.log (Fintype.card S : ℝ) := by
    intro x
    refine hf_marg x (nonClosedNbr adj x)
      (fun h => (Finset.mem_filter.mp (show x ∈ Finset.univ.filter _ from h)).2.1 rfl)
      (fun y hy => (Finset.mem_filter.mp (show y ∈ Finset.univ.filter _ from hy)).2.2)
  simp_rw [hd_eq] at hb
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hf_univ] at hb
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (Fintype.card V : ℝ) * Real.log (C.card : ℝ) ≤
      (Fintype.card V : ℝ) *
        (((Fintype.card V : ℝ) - (d : ℝ) - 1 +
          ((d : ℝ) - 1) / ((Fintype.card V : ℝ) - (d : ℝ) - 1)) *
          Real.log (Fintype.card S : ℝ)) := by
    linarith
  exact le_of_mul_le_mul_left h1 hn_pos

end TriangleFreePolymatroidBounds


/-!
## Section 5: Single-Automorphism Bridge Theorem, Universal Integer-Matrix Kernel Lift,
## and Exact Odd-Alphabet Nonlinear Capacity of the 100-Vertex Higman–Sims Graph

We formalize:
1. **`automorphism_bridge_polymatroid_bound` & `automorphism_bridge_storage_code_bound`**:
   The general single-automorphism bridge theorem (abstracted by Claude E73 from our `CAND-3373`
   Clebsch proof — requiring NO vertex-transitivity, only ONE graph automorphism `g` with
   `g(I ∪ N(x)) ∩ (insert x (I ∩ N(x))) = ∅`).
2. **`intMatrix_kernel_lift`**: Universal integer-matrix kernel lift from any integer solution
   `r0 * E = A * E` with `d0 • I_k` free block to EVERY finite abelian group `G` with
   `Nat.Coprime d0 |G|` and `Nat.Coprime |r0| |G|`, yielding an explicit deterministic local
   strategy achieving `|G|^k`.
3. **100-vertex Higman–Sims `srg(100, 22, 0, 6)`** (pure-kernel verified with ZERO `native_decide`,
   using an integral `d0 = 1` unimodular-free-block `23 × 77` encoder with entries in `[-8, 8]`):
   - **`higman_sims_char2_obstruction`**: `A^2 ≡ 0 (mod 2)` rules out EVERY nontrivial binary
     quasigroup storage code on Higman–Sims (`C.card ≤ 1`, leaving the exact binary capacity
     `gn(Higman–Sims, 2) ∈ [50, 77]` for non-quasigroup strategies open).
   - **`higman_sims_nonlinear_capacity_exact_odd`**: `C.card ≤ |S|^77` for ALL finite alphabets `S`
     and ALL nonlinear storage codes/strategies, AND exact `hsGroupCode.card = |G|^77` for EVERY
     finite abelian group `G` of odd order!
-/

section BridgeAndHigmanSims

/-- Helper: `graphAutAvg` preserves the exact non-neighbor marginal `f (insert v A) = f A + w`. -/
private lemma graphAutAvg_nonNbr_marginal
    {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (f : Finset V → ℝ) (w : ℝ)
    (hf_marg : ∀ (v : V) (A : Finset V), v ∉ A → (∀ u ∈ A, ¬ adj u v) →
      f (insert v A) = f A + w)
    (v : V) (A : Finset V) (hvA : v ∉ A) (hno : ∀ u ∈ A, ¬ adj u v) :
    graphAutAvg adj f (insert v A) = graphAutAvg adj f A + w := by
  classical
  unfold graphAutAvg
  have hterm : ∀ σ : GraphAut adj,
      f ((insert v A).image σ.1) = f (A.image σ.1) + w := by
    intro σ
    rw [Finset.image_insert]
    have hv_not : σ.1 v ∉ A.image σ.1 := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨u, huA, huv⟩
      exact hvA (σ.1.injective huv ▸ huA)
    have hno' : ∀ u' ∈ A.image σ.1, ¬ adj u' (σ.1 v) := by
      intro u' hu' hadj
      rcases Finset.mem_image.mp hu' with ⟨u, huA, rfl⟩
      exact hno u huA ((σ.2 u v).mp hadj)
    exact hf_marg (σ.1 v) (A.image σ.1) hv_not hno'
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div]
  have hpos : (Fintype.card (GraphAut adj) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨Equiv.refl V, fun _ _ => Iff.rfl⟩⟩))
  rw [mul_div_cancel_left₀ w hpos]

/-- **Theorem 5a (General Single-Automorphism Bridge Theorem — Polymatroid Form):**
On ANY finite simple graph `(V, adj)` (no vertex-transitivity needed!), if `I` is an independent
set, `x ∉ I`, `T = I ∩ N(x)` has no edges to `N(x) \ I`, and ONE automorphism `g : GraphAut adj`
satisfies `g(I ∪ N(x)) ∩ (insert x T) = ∅`, then EVERY polymatroid `f : Finset V → ℝ` with exact
non-neighbor marginal `w` satisfies `(|I| + 1) * w ≤ f Finset.univ`. -/
theorem automorphism_bridge_polymatroid_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (h_symm : ∀ u v : V, adj u v → adj v u)
    (h_irrefl : ∀ v : V, ¬ adj v v)
    (I : Finset V) (x : V) (hxI : x ∉ I)
    (hI_indep : ∀ u ∈ I, ∀ v ∈ I, ¬ adj u v)
    (hT_no_edge : ∀ t ∈ I ∩ Finset.univ.filter (fun y => adj y x),
      ∀ u ∈ Finset.univ.filter (fun y => adj y x) \ I, ¬ adj t u)
    (g : GraphAut adj)
    (hg_bridge : ∀ v ∈ I ∪ Finset.univ.filter (fun y => adj y x),
      g.1 v ∉ insert x (I ∩ Finset.univ.filter (fun y => adj y x)))
    (f : Finset V → ℝ) (hf_poly : IsPolymatroid f) (w : ℝ)
    (hf_marg : ∀ (v : V) (A : Finset V), v ∉ A → (∀ u ∈ A, ¬ adj u v) →
      f (insert v A) = f A + w) :
    ((I.card : ℝ) + 1) * w ≤ f Finset.univ := by
  classical
  let fa := graphAutAvg adj f
  have hfa_poly : IsPolymatroid fa := graphAutAvg_isPolymatroid adj hf_poly
  have hfa_univ : fa Finset.univ = f Finset.univ := graphAutAvg_univ adj f
  have hfa_marg : ∀ (v : V) (A : Finset V), v ∉ A → (∀ u ∈ A, ¬ adj u v) →
      fa (insert v A) = fa A + w := graphAutAvg_nonNbr_marginal adj f w hf_marg
  -- Adding a disjoint independent set `D` with no edges to `S` increases `fa` by `|D| * w`!
  have hfa_add_indep : ∀ (S D : Finset V), Disjoint S D →
      (∀ u ∈ D, ∀ v ∈ D, ¬ adj u v) →
      (∀ u ∈ S, ∀ v ∈ D, ¬ adj u v) →
      fa (S ∪ D) = fa S + (D.card : ℝ) * w := by
    intro S D hdisj hD_ind hSD
    induction D using Finset.induction with
    | empty => simp
    | @insert a D' ha ih =>
      have hdisj' : Disjoint S D' := Finset.disjoint_of_subset_right (Finset.subset_insert a D') hdisj
      have hD'_ind : ∀ u ∈ D', ∀ v ∈ D', ¬ adj u v := fun u hu v hv =>
        hD_ind u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
      have hSD' : ∀ u ∈ S, ∀ v ∈ D', ¬ adj u v := fun u hu v hv =>
        hSD u hu v (Finset.mem_insert_of_mem hv)
      have ha_not : a ∉ S ∪ D' := by
        simp only [Finset.mem_union, not_or]
        exact ⟨fun haS => Finset.disjoint_left.mp hdisj haS (Finset.mem_insert_self a D'), ha⟩
      have hno : ∀ u ∈ S ∪ D', ¬ adj u a := by
        intro u hu
        rcases Finset.mem_union.mp hu with huS | huD'
        · exact hSD u huS a (Finset.mem_insert_self a D')
        · exact hD_ind u (Finset.mem_insert_of_mem huD') a (Finset.mem_insert_self a D')
      have hins : S ∪ insert a D' = insert a (S ∪ D') := by ext y; simp
      rw [hins, hfa_marg a (S ∪ D') ha_not hno, ih hdisj' hD'_ind hSD',
        Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      ring
  let Nx := Finset.univ.filter (fun y : V => adj y x)
  let T := I ∩ Nx
  let C0 := I \ Nx
  let A := C0 ∪ (Nx \ T)
  let B := Finset.univ \ insert x Nx
  -- 1. `fa C0 = C0.card * w` (since `C0 ⊆ I` is independent)!
  have hfa_C0 : fa C0 = (C0.card : ℝ) * w := by
    have h1 := hfa_add_indep ∅ C0 (Finset.disjoint_empty_left C0)
      (fun u hu v hv => hI_indep u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1)
      (fun _ hu => absurd hu (Finset.notMem_empty _))
    rw [Finset.empty_union, hfa_poly.empty_eq, zero_add] at h1
    exact h1
  -- 2. `A ∪ T = I ∪ Nx` and `fa (I ∪ Nx) = fa A + T.card * w`!
  have hAT_eq : A ∪ T = I ∪ Nx := by
    ext y; simp only [A, C0, T, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    by_cases hI : y ∈ I <;> by_cases hN : y ∈ Nx <;> simp [hI, hN]
  have hfa_AT : fa (I ∪ Nx) = fa A + (T.card : ℝ) * w := by
    rw [← hAT_eq]
    refine hfa_add_indep A T ?_ ?_ ?_
    · rw [Finset.disjoint_left]
      intro y hyA hyT
      rcases Finset.mem_union.mp hyA with hyC | hyNT
      · exact (Finset.mem_sdiff.mp hyC).2 (Finset.mem_inter.mp hyT).2
      · exact (Finset.mem_sdiff.mp hyNT).2 hyT
    · exact fun u hu v hv => hI_indep u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1
    · intro u huA t htT
      rcases Finset.mem_union.mp huA with huC | huNT
      · exact hI_indep u (Finset.mem_sdiff.mp huC).1 t (Finset.mem_inter.mp htT).1
      · have huN : u ∈ Nx := (Finset.mem_sdiff.mp huNT).1
        have hu_notI : u ∉ I := fun huI => (Finset.mem_sdiff.mp huNT).2 (Finset.mem_inter.mpr ⟨huI, huN⟩)
        exact fun hut => hT_no_edge t htT u (Finset.mem_sdiff.mpr ⟨huN, hu_notI⟩) (h_symm u t hut)
  -- 3. `A ∩ B = C0` and `A ∪ B = Finset.univ \ insert x T`!
  have hAB_inter : A ∩ B = C0 := by
    ext y; simp only [A, B, C0, T, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨⟨hyI, hyN⟩ | ⟨hyN, _⟩, ⟨_, hyN'⟩⟩
      · exact ⟨hyI, hyN⟩
      · exact absurd hyN hyN'
    · rintro ⟨hyI, hyN⟩
      exact ⟨Or.inl ⟨hyI, hyN⟩, ⟨fun h => hxI (h ▸ hyI), hyN⟩⟩
  have hAB_union : A ∪ B = Finset.univ \ insert x T := by
    ext y; simp only [A, B, C0, T, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_inter, not_or, not_and]
    by_cases hyx : y = x
    · subst hyx
      have hxN : y ∉ Nx := fun h => h_irrefl y (Finset.mem_filter.mp h).2
      simp [hxI, hxN]
    · by_cases hyN : y ∈ Nx
      · by_cases hyI : y ∈ I <;> simp [hyx, hyN, hyI]
      · simp [hyx, hyN]
  -- 4. Bridge containment `(I ∪ Nx).image g.1 ⊆ A ∪ B` gives `fa (I ∪ Nx) ≤ fa (A ∪ B)`!
  have hbridge_le : fa (I ∪ Nx) ≤ fa (A ∪ B) := by
    have hsub : (I ∪ Nx).image g.1 ⊆ A ∪ B := by
      rw [hAB_union]
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hg_bridge v hv⟩
    have hinv : fa ((I ∪ Nx).image g.1) = fa (I ∪ Nx) := graphAutAvg_invariant adj f g (I ∪ Nx)
    rw [← hinv]
    exact hfa_poly.mono hsub
  -- 5. Submodularity on `(A, B)` gives `fa B ≥ (C0.card + T.card) * w = I.card * w`!
  have hI_card : (C0.card : ℝ) + (T.card : ℝ) = (I.card : ℝ) := by
    have hdisj : Disjoint C0 T := by
      rw [Finset.disjoint_left]; intro y h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hu : C0 ∪ T = I := by
      ext y; simp only [C0, T, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      by_cases hN : y ∈ Nx <;> simp [hN]
    exact_mod_cast (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hu)
  have hsm := hfa_poly.submod A B
  rw [hAB_inter, hfa_C0] at hsm
  have hmul_w : (C0.card : ℝ) * w + (T.card : ℝ) * w = (I.card : ℝ) * w := by
    linear_combination hI_card * w
  have hfa_B : (I.card : ℝ) * w ≤ fa B := by linarith
  -- 6. Adding `x` to `B = V \ N[x]` adds `w` and stays `≤ fa univ = f univ`!
  have hxB : x ∉ B := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self x Nx)
  have hno_x : ∀ u ∈ B, ¬ adj u x := fun u hu hux =>
    (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩))
  have hfinal := hfa_poly.mono (Finset.subset_univ (insert x B))
  rw [hfa_univ, hfa_marg x B hxB hno_x] at hfinal
  linarith

/-- **Storage-code corollary of `automorphism_bridge_polymatroid_bound`:**
Under the exact single-automorphism bridge hypothesis, EVERY nonlinear storage code `C ⊆ (V → S)`
(over ANY finite alphabet `S`) satisfies `C.card ≤ (Fintype.card S) ^ (|V| - |I| - 1)`! -/
theorem automorphism_bridge_storage_code_bound
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
    (adj : V → V → Prop) [DecidableRel adj]
    (h_symm : ∀ u v : V, adj u v → adj v u)
    (h_irrefl : ∀ v : V, ¬ adj v v)
    (I : Finset V) (x : V) (hxI : x ∉ I)
    (hI_indep : ∀ u ∈ I, ∀ v ∈ I, ¬ adj u v)
    (hT_no_edge : ∀ t ∈ I ∩ Finset.univ.filter (fun y => adj y x),
      ∀ u ∈ Finset.univ.filter (fun y => adj y x) \ I, ¬ adj t u)
    (g : GraphAut adj)
    (hg_bridge : ∀ v ∈ I ∪ Finset.univ.filter (fun y => adj y x),
      g.1 v ∉ insert x (I ∩ Finset.univ.filter (fun y => adj y x)))
    (C : Finset (V → S))
    (hrec : ∀ v : V, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
      (∀ u : V, adj u v → c₁ u = c₂ u) → c₁ v = c₂ v) :
    C.card ≤ (Fintype.card S) ^ (Fintype.card V - I.card - 1) := by
  classical
  by_cases hC_emp : C = ∅
  · subst hC_emp; simp
  have hC_ne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hC_emp
  have : Nonempty {c // c ∈ C} := ⟨⟨hC_ne.choose, hC_ne.choose_spec⟩⟩
  obtain ⟨hf_poly, hf_univ, hf_marg⟩ := dualCodePolymatroid_spec adj h_irrefl C hrec
  have hb := automorphism_bridge_polymatroid_bound adj h_symm h_irrefl I x hxI hI_indep hT_no_edge
    g hg_bridge (dualCodePolymatroid C) hf_poly (Real.log (Fintype.card S : ℝ))
    (fun v A hvA hno => by linarith [hf_marg v A hvA hno])
  rw [hf_univ] at hb
  have hI_le : I.card + 1 ≤ Fintype.card V := by
    have h1 : (insert x I).card ≤ Fintype.card V := Finset.card_le_univ _
    rwa [Finset.card_insert_of_notMem hxI] at h1
  have hlog_le : Real.log (C.card : ℝ) ≤
      Real.log (((Fintype.card S) ^ (Fintype.card V - I.card - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have hC_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hC_ne.card_pos
  have hRHS_pos : (0 : ℝ) < (((Fintype.card S) ^ (Fintype.card V - I.card - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (pow_pos Fintype.card_pos _)
  have hreal_le : (C.card : ℝ) ≤ (((Fintype.card S) ^ (Fintype.card V - I.card - 1) : ℕ) : ℝ) :=
    (Real.log_le_log_iff hC_pos hRHS_pos).mp hlog_le
  exact_mod_cast hreal_le

/-- Helper: in any finite abelian group `G`, scaling by an integer `r` with `Nat.Coprime r.natAbs |G|`
is injective (hence bijective). -/
private lemma zsmul_injective_of_coprime_card
    {G : Type*} [AddCommGroup G] [Fintype G]
    (r : ℤ) (hcop : Nat.Coprime r.natAbs (Fintype.card G)) :
    Function.Injective (fun x : G => r • x) := by
  intro x y hxy
  change r • x = r • y at hxy
  have hsub : r • (x - y) = 0 := by rw [smul_sub, hxy, sub_self]
  have hnat : r.natAbs • (x - y) = 0 := by
    rcases Int.natAbs_eq r with hpos | hneg
    · have h1 : ((r.natAbs : ℤ) • (x - y)) = 0 := by rwa [← hpos]
      simpa [natCast_zsmul] using h1
    · have h1 : (-(r.natAbs : ℤ)) • (x - y) = 0 := by rwa [← hneg]
      rw [neg_zsmul, neg_eq_zero, natCast_zsmul] at h1
      exact h1
  have hdvd1 : addOrderOf (x - y) ∣ r.natAbs := addOrderOf_dvd_of_nsmul_eq_zero hnat
  have hdvd2 : addOrderOf (x - y) ∣ Fintype.card G := addOrderOf_dvd_card (x := x - y)
  have hdvd_gcd : addOrderOf (x - y) ∣ Nat.gcd r.natAbs (Fintype.card G) := Nat.dvd_gcd hdvd1 hdvd2
  rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd_gcd
  have h1 : (1 : ℕ) • (x - y) = 0 := by rw [← hdvd_gcd]; exact addOrderOf_nsmul_eq_zero (x - y)
  rw [one_nsmul] at h1
  exact sub_eq_zero.mp h1

/-- **Theorem 5b (Universal Integer-Matrix Kernel Lift):**
Given ANY integer matrix `E : Fin n → Fin k → ℤ` satisfying `r0 * E v j = ∑_{u ~ v} E u j`
with `d0 • I_k` free block on `free : Fin k → Fin n`, for EVERY finite abelian group `G` with
`Nat.Coprime d0 |G|` and `Nat.Coprime |r0| |G|`, the linear group code
`codeG := {c : Fin n → G | ∀ v, r0 • c v = ∑_{u ~ v} c u}` satisfies local recovery, is the exact
fixed-point set of an explicit deterministic local strategy, and has cardinality `≥ |G|^k`! -/
theorem intMatrix_kernel_lift
    {n k : ℕ} (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (r0 : ℤ) (d0 : ℕ) (E : Fin n → Fin k → ℤ) (free : Fin k → Fin n)
    (hfree_block : ∀ i j : Fin k, E (free i) j = if i = j then (d0 : ℤ) else 0)
    (hker : ∀ (v : Fin n) (j : Fin k),
      r0 * E v j = ∑ u ∈ Finset.univ.filter (fun u : Fin n => adj u v), E u j)
    (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hcop_d : Nat.Coprime d0 (Fintype.card G))
    (hcop_r : Nat.Coprime r0.natAbs (Fintype.card G)) :
    let codeG : Finset (Fin n → G) :=
      Finset.univ.filter (fun c => ∀ v : Fin n,
        r0 • c v = ∑ u ∈ Finset.univ.filter (fun u : Fin n => adj u v), c u)
    (∀ v : Fin n, ∀ c₁ ∈ codeG, ∀ c₂ ∈ codeG,
      (∀ u : Fin n, adj u v → c₁ u = c₂ u) → c₁ v = c₂ v) ∧
    (∃ strat : Fin n → (Fin n → G) → G,
      (∀ v c₁ c₂, (∀ u, adj u v → c₁ u = c₂ u) → strat v c₁ = strat v c₂) ∧
      Finset.univ.filter (fun c : Fin n → G => ∀ v, strat v c = c v) = codeG) ∧
    (Fintype.card G) ^ k ≤ codeG.card := by
  classical
  dsimp only
  let codeG : Finset (Fin n → G) :=
    Finset.univ.filter (fun c => ∀ v : Fin n,
      r0 • c v = ∑ u ∈ Finset.univ.filter (fun u : Fin n => adj u v), c u)
  have hr_inj : Function.Injective (fun x : G => r0 • x) :=
    zsmul_injective_of_coprime_card r0 hcop_r
  have hd_inj : Function.Injective (fun x : G => (d0 : ℤ) • x) :=
    zsmul_injective_of_coprime_card (d0 : ℤ) (by simpa using hcop_d)
  let eR : G ≃ G := Equiv.ofBijective (fun x : G => r0 • x) (Finite.injective_iff_bijective.mp hr_inj)
  -- 1. Local recovery
  have hrec : ∀ v : Fin n, ∀ c₁ ∈ codeG, ∀ c₂ ∈ codeG,
      (∀ u : Fin n, adj u v → c₁ u = c₂ u) → c₁ v = c₂ v := by
    intro v c₁ hc₁ c₂ hc₂ hnbr
    apply hr_inj
    dsimp only
    rw [(Finset.mem_filter.mp hc₁).2 v, (Finset.mem_filter.mp hc₂).2 v]
    exact Finset.sum_congr rfl (fun u hu => hnbr u (Finset.mem_filter.mp hu).2)
  -- 2. Explicit local deterministic strategy `strat v c := eR.symm (∑_{u ~ v} c u)`
  let strat : Fin n → (Fin n → G) → G := fun v c =>
    eR.symm (∑ u ∈ Finset.univ.filter (fun u : Fin n => adj u v), c u)
  have hstrat_loc : ∀ v c₁ c₂, (∀ u, adj u v → c₁ u = c₂ u) → strat v c₁ = strat v c₂ := by
    intro v c₁ c₂ hnbr
    dsimp only [strat]
    congr 1
    exact Finset.sum_congr rfl (fun u hu => hnbr u (Finset.mem_filter.mp hu).2)
  have hstrat_fix : Finset.univ.filter (fun c : Fin n → G => ∀ v, strat v c = c v) = codeG := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, codeG, strat]
    refine forall_congr' (fun v => ?_)
    rw [Equiv.symm_apply_eq]
    exact eq_comm
  -- 3. Injective linear encoder `enc u v := ∑ j, E v j • u j` into `codeG`!
  let enc : (Fin k → G) → (Fin n → G) := fun u v => ∑ j : Fin k, E v j • u j
  have henc_mem : ∀ u : Fin k → G, enc u ∈ codeG := by
    intro u
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun v => ?_⟩
    dsimp only [enc]
    rw [Finset.smul_sum]
    have h1 : ∀ j : Fin k, r0 • (E v j • u j) =
        ∑ w ∈ Finset.univ.filter (fun w : Fin n => adj w v), E w j • u j := by
      intro j
      rw [← mul_zsmul, hker v j, Finset.sum_smul]
    simp_rw [h1]
    exact Finset.sum_comm
  have henc_inj : Function.Injective enc := by
    intro u1 u2 heq
    funext i
    have hval := congrFun heq (free i)
    dsimp only [enc] at hval
    have heval : ∀ u : Fin k → G, ∑ j : Fin k, E (free i) j • u j = (d0 : ℤ) • u i := fun u => by
      have hite : ∀ j : Fin k, E (free i) j • u j = if i = j then (d0 : ℤ) • u j else 0 := fun j => by
        rw [hfree_block i j]; split_ifs <;> simp
      simp_rw [hite]
      simp
    rw [heval u1, heval u2] at hval
    exact hd_inj hval
  have hsub : (Finset.univ : Finset (Fin k → G)).image enc ⊆ codeG := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨u, _, rfl⟩
    exact henc_mem u
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ henc_inj, Finset.card_univ, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcard_le
  exact ⟨hrec, ⟨strat, hstrat_loc, hstrat_fix⟩, hcard_le⟩

/-! ### 100-Vertex Higman–Sims Graph `srg(100, 22, 0, 6)` (Pure-Kernel Verified, Zero `native_decide`) -/

/-- Structurally recursive balanced range checker of depth `d` (covers `≤ 2^d` indices in `O(d)` stack depth). -/
private def allRangeD : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, len, lo, p => if len = 0 then true else p lo
  | d + 1, len, lo, p =>
    if len ≤ 1 then (if len = 0 then true else p lo)
    else
      let half := len / 2
      allRangeD d half lo p && allRangeD d (len - half) (lo + half) p

private lemma allRangeD_true : ∀ (d len lo : ℕ) (p : ℕ → Bool),
    len ≤ 2 ^ d → allRangeD d len lo p = true → ∀ i : ℕ, lo ≤ i → i < lo + len → p i = true := by
  intro d
  induction d with
  | zero =>
    intro len lo p hlen h i hlo hhi
    simp only [Nat.pow_zero] at hlen
    have hl1 : len = 1 := by omega
    have hi : i = lo := by omega
    subst hl1; subst hi
    simpa [allRangeD] using h
  | succ d ih =>
    intro len lo p hlen h i hlo hhi
    by_cases h1 : len ≤ 1
    · have hl1 : len = 1 := by omega
      have hi : i = lo := by omega
      subst hl1; subst hi
      simpa [allRangeD] using h
    · have hlt : ¬ len ≤ 1 := h1
      simp only [allRangeD, hlt, ↓reduceIte, Bool.and_eq_true] at h
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      by_cases hmid : i < lo + len / 2
      · exact ih (len / 2) lo p (by omega) h.1 i hlo hmid
      · exact ih (len - len / 2) (lo + len / 2) p (by omega) h.2 i (by omega) (by omega)

private lemma allFin128_true {n : ℕ} {p : ℕ → Bool} (hn : n ≤ 128) (h : allRangeD 7 n 0 p = true) :
    ∀ i : Fin n, p i.val = true :=
  fun i => allRangeD_true 7 n 0 p (by omega) h i.val (Nat.zero_le _) (by omega)

private def hsMask (v : ℕ) : ℕ :=
  match v / 10 with
  | 0 => match v % 10 with
    | 0 => 8585744382
    | 1 => 1267649995765319594182115852289
    | 2 => 1228037123415560295940811128833
    | 3 => 39623714903194959747463774209
    | 4 => 113895357167955412065089748993
    | 5 => 63753945118995606483521241089
    | 6 => 168989397047827070353649827841
    | 7 => 178730105549772485427513851905
    | 8 => 653749050562938963839901270017
    | _ => 328095273508823329319633895425
  | 1 => match v % 10 with
    | 0 => 324495788644084856036976009217
    | 1 => 646515715732722253169168633857
    | 2 => 496419518738066974586478561280
    | 3 => 227820919653204094933543224320
    | 4 => 138814379637320155374186138112
    | 5 => 129676960455950794439077664000
    | 6 => 716154215723904555181369074304
    | 7 => 381365363788338669352687568960
    | 8 => 406123858874709491593045344416
    | _ => 358230202684510395703678271824
  | 2 => match v % 10 with
    | 0 => 723024686939078268215053915304
    | 1 => 3763990539757476342604660884
    | 2 => 635232566249798135055099797505
    | 3 => 80795622353272058285800955905
    | 4 => 44923686210455041935648559105
    | 5 => 336749995319659898736579018753
    | 6 => 81793810730698014421970071553
    | 7 => 49769060071458107548426637313
    | 8 => 639417949158424020105405689857
    | _ => 160995230419594530784608698369
  | 3 => match v % 10 with
    | 0 => 317923624013773529206739722241
    | 1 => 164724648348480829650359140353
    | 2 => 80041941076567416632221241345
    | 3 => 203800866124172142618879462144
    | 4 => 689533246673196463923667140736
    | 5 => 368920941703501514592955138432
    | 6 => 734102207024632833694293296192
    | 7 => 693580170549988643562099836480
    | 8 => 126290591761762645437682029504
    | _ => 120201124501984110673284566208
  | 4 => match v % 10 with
    | 0 => 802270110866711964636120892448
    | 1 => 242678146975025640787642157088
    | 2 => 238010066695866968617680766752
    | 3 => 955734629792217747820071928032
    | 4 => 396322378717519553958529476960
    | 5 => 676111278102745072711015600208
    | 6 => 200934058987615436273192272400
    | 7 => 199339861629208467493414571280
    | 8 => 478467928920291105073250976016
    | _ => 357204498338516962495642470544
  | 5 => match v % 10 with
    | 0 => 674146911406480317328664827536
    | 1 => 792457751852883438372600840752
    | 2 => 951060509126712457112372387888
    | 3 => 490553085907150867800904515880
    | 4 => 718546822069217732572978623080
    | 5 => 251456590144078252297678881032
    | 6 => 981222243745525799266044346376
    | 7 => 819525982264972931499637375496
    | 8 => 258207227604266574608446524936
    | _ => 402959161609541672734853966216
  | 6 => match v % 10 with
    | 0 => 418771932340943683269683052616
    | 1 => 475649448015558932578596653112
    | 2 => 954548499259566580448490479832
    | 3 => 794486736828150521283809264664
    | 4 => 2092046132149173320170874900
    | 5 => 448511479905689815385986164
    | 6 => 11785817819048525276467316100
    | 7 => 20481621240588106353989127172
    | 8 => 32208806161207587643920482308
    | _ => 25689069210854815670996042244
  | 7 => match v % 10 with
    | 0 => 8982318842406766401608245572
    | 1 => 22521079103414976387581248068
    | 2 => 10411873627053034560601325604
    | 3 => 15023321175627840697625809188
    | 4 => 5063585805940570963139144356
    | 5 => 3588091832616232122958885660
    | 6 => 18066187448327936720176173196
    | 7 => 31345028650971265526768141324
    | 8 => 26209511769251147383944087628
    | _ => 24515730264894346712394
  | 8 => match v % 10 with
    | 0 => 12506896154693989050378
    | 1 => 11123391658403100263050
    | 2 => 27374968238002571120666
    | 3 => 217379464358212502831170
    | 4 => 359310592964801221099522
    | 5 => 382708835299413082514178
    | 6 => 247986805554601146056962
    | 7 => 356559550449120098927746
    | 8 => 195435214610523172145282
    | _ => 114177061163286826942562
  | _ => match v % 10 with
    | 0 => 454634455385551810335266
    | 1 => 117179663495049137687586
    | 2 => 407895152566701945652242
    | 3 => 241209742602567595371090
    | 4 => 456743040589917562499506
    | 5 => 1936162818809902
    | 6 => 2071680915571326998
    | 7 => 12009348695448367302
    | 8 => 8733350526148548102
    | _ => 14077171838842112262

private def hsAdjBool (u v : ℕ) : Bool := (hsMask u >>> v) % 2 == 1

/-- Adjacency relation of the 100-vertex Higman–Sims graph `srg(100, 22, 0, 6)` (relabeled so
vertices `0..22` are pivots and `23..99` are the 77 free coordinates of the integral `2I - A` encoder). -/
def hsAdj (u v : Fin 100) : Prop := hsAdjBool u.val v.val = true

instance : DecidableRel hsAdj := fun u v => by
  unfold hsAdj; infer_instance

private def hsNbrs (v : ℕ) : List (Fin 100) :=
  match v / 10 with
  | 0 => match v % 10 with
    | 0 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]
    | 1 => [0, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99]
    | 2 => [0, 21, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 95, 96, 97, 98, 99]
    | 3 => [0, 20, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 75, 76, 77, 78, 79, 80, 81, 82, 95]
    | 4 => [0, 19, 21, 45, 46, 47, 48, 49, 50, 51, 52, 61, 62, 63, 64, 65, 75, 82, 92, 93, 94, 96]
    | 5 => [0, 18, 20, 40, 41, 42, 43, 44, 51, 52, 53, 54, 61, 65, 72, 73, 74, 89, 90, 91, 94, 95]
    | 6 => [0, 17, 19, 36, 37, 38, 39, 43, 44, 45, 54, 60, 62, 65, 70, 71, 78, 79, 83, 89, 93, 97]
    | 7 => [0, 16, 18, 20, 21, 34, 35, 38, 39, 43, 49, 50, 59, 62, 66, 74, 76, 81, 87, 88, 94, 97]
    | 8 => [0, 15, 19, 33, 35, 38, 42, 44, 47, 48, 53, 55, 59, 66, 70, 73, 75, 79, 85, 86, 94, 99]
    | _ => [0, 14, 16, 33, 37, 38, 42, 46, 50, 51, 54, 57, 58, 69, 71, 74, 75, 81, 85, 90, 93, 98]
  | 1 => match v % 10 with
    | 0 => [0, 13, 15, 20, 36, 37, 39, 40, 42, 47, 50, 58, 63, 65, 66, 67, 77, 79, 87, 91, 92, 98]
    | 1 => [0, 12, 14, 17, 33, 39, 41, 44, 47, 49, 58, 59, 61, 64, 67, 74, 78, 80, 88, 91, 93, 99]
    | 2 => [11, 15, 20, 24, 26, 27, 28, 32, 38, 45, 50, 54, 65, 73, 75, 76, 79, 82, 90, 94, 97, 98]
    | 3 => [10, 16, 22, 23, 26, 28, 30, 44, 52, 54, 59, 62, 64, 70, 74, 75, 80, 85, 93, 94, 95, 97]
    | 4 => [9, 11, 28, 29, 30, 31, 40, 43, 48, 53, 62, 63, 65, 66, 70, 76, 79, 83, 87, 94, 95, 96]
    | 5 => [8, 10, 12, 21, 22, 25, 29, 31, 43, 51, 57, 61, 62, 71, 74, 78, 81, 88, 89, 93, 95, 96]
    | 6 => [7, 9, 13, 17, 19, 24, 25, 27, 31, 47, 53, 61, 65, 73, 77, 78, 79, 82, 89, 91, 96, 99]
    | 7 => [6, 11, 16, 20, 21, 22, 23, 29, 32, 42, 51, 55, 63, 66, 72, 75, 81, 86, 92, 94, 95, 98]
    | 8 => [5, 7, 22, 24, 28, 29, 33, 37, 45, 47, 57, 63, 67, 70, 75, 78, 79, 80, 86, 93, 96, 98]
    | _ => [4, 6, 8, 16, 20, 26, 28, 29, 40, 41, 57, 58, 67, 68, 74, 76, 80, 87, 88, 90, 95, 98]
  | 2 => match v % 10 with
    | 0 => [3, 5, 7, 10, 12, 17, 19, 30, 31, 33, 46, 48, 64, 69, 70, 71, 83, 84, 85, 93, 96, 99]
    | 1 => [2, 4, 7, 15, 17, 27, 28, 30, 33, 37, 40, 44, 53, 54, 56, 58, 79, 80, 83, 85, 90, 91]
    | 2 => [0, 13, 15, 17, 18, 38, 41, 46, 48, 49, 53, 58, 60, 65, 68, 69, 76, 82, 83, 87, 90, 99]
    | 3 => [0, 13, 17, 33, 35, 40, 43, 45, 48, 50, 56, 57, 61, 67, 71, 73, 76, 79, 84, 88, 90, 96]
    | 4 => [0, 12, 16, 18, 36, 40, 44, 48, 51, 55, 56, 58, 62, 64, 66, 68, 71, 83, 85, 88, 92, 95]
    | 5 => [0, 15, 16, 33, 34, 39, 40, 41, 45, 46, 54, 55, 63, 64, 70, 72, 76, 80, 83, 84, 94, 98]
    | 6 => [0, 12, 13, 19, 33, 34, 37, 43, 49, 51, 53, 56, 63, 66, 69, 72, 78, 81, 83, 86, 91, 96]
    | 7 => [0, 12, 16, 21, 36, 41, 42, 43, 48, 52, 57, 59, 60, 63, 67, 69, 70, 84, 86, 87, 93, 95]
    | 8 => [0, 12, 13, 14, 18, 19, 21, 35, 39, 42, 46, 55, 60, 61, 71, 72, 77, 81, 84, 89, 92, 99]
    | _ => [0, 14, 15, 17, 18, 19, 34, 36, 50, 52, 54, 56, 59, 64, 69, 73, 77, 82, 84, 85, 91, 97]
  | 3 => match v % 10 with
    | 0 => [0, 13, 14, 20, 21, 34, 36, 38, 41, 45, 47, 51, 55, 57, 68, 73, 78, 82, 86, 88, 89, 98]
    | 1 => [0, 14, 15, 16, 20, 35, 37, 44, 45, 49, 52, 56, 60, 67, 68, 72, 75, 80, 86, 90, 92, 97]
    | 2 => [0, 12, 17, 34, 35, 37, 40, 46, 47, 52, 53, 57, 62, 68, 70, 74, 77, 80, 85, 87, 89, 96]
    | 3 => [8, 9, 11, 18, 20, 21, 23, 25, 26, 36, 52, 60, 62, 65, 68, 77, 82, 87, 89, 92, 95, 97]
    | 4 => [7, 25, 26, 29, 30, 32, 42, 44, 48, 58, 60, 61, 65, 67, 71, 75, 79, 90, 92, 93, 95, 99]
    | 5 => [7, 8, 23, 28, 31, 32, 36, 41, 51, 54, 58, 63, 64, 65, 69, 78, 82, 83, 91, 93, 95, 98]
    | 6 => [6, 10, 24, 27, 29, 30, 33, 35, 46, 49, 53, 61, 72, 74, 75, 76, 80, 81, 90, 94, 96, 99]
    | 7 => [6, 9, 10, 18, 21, 26, 31, 32, 41, 48, 55, 59, 61, 64, 73, 76, 82, 84, 88, 94, 95, 99]
    | 8 => [6, 7, 8, 9, 12, 22, 30, 40, 52, 56, 61, 63, 64, 67, 72, 77, 80, 84, 91, 92, 95, 96]
    | _ => [6, 7, 10, 11, 25, 28, 48, 51, 52, 53, 56, 57, 68, 69, 73, 75, 82, 85, 86, 90, 95, 96]
  | 4 => match v % 10 with
    | 0 => [5, 10, 14, 19, 21, 23, 24, 25, 32, 38, 49, 59, 60, 69, 75, 78, 81, 82, 86, 93, 97, 99]
    | 1 => [5, 11, 19, 22, 25, 27, 30, 35, 37, 50, 56, 62, 66, 71, 75, 77, 79, 81, 85, 92, 96, 97]
    | 2 => [5, 8, 9, 10, 17, 27, 28, 34, 45, 49, 56, 62, 64, 68, 76, 78, 80, 82, 83, 88, 96, 97]
    | 3 => [5, 6, 7, 14, 15, 23, 26, 27, 46, 47, 55, 58, 64, 68, 75, 77, 80, 82, 85, 92, 98, 99]
    | 4 => [5, 6, 8, 11, 13, 21, 24, 31, 34, 46, 50, 57, 63, 69, 76, 77, 81, 82, 84, 87, 96, 98]
    | 5 => [4, 6, 12, 18, 23, 25, 30, 31, 42, 53, 58, 59, 66, 69, 74, 77, 81, 85, 87, 91, 95, 99]
    | 6 => [4, 9, 20, 22, 25, 28, 32, 36, 43, 44, 56, 59, 66, 67, 73, 78, 79, 86, 88, 91, 95, 97]
    | 7 => [4, 8, 10, 11, 16, 18, 30, 32, 43, 54, 56, 60, 69, 71, 72, 76, 81, 83, 84, 90, 95, 97]
    | 8 => [4, 8, 14, 20, 22, 23, 24, 27, 34, 37, 39, 54, 72, 74, 77, 78, 80, 81, 89, 91, 97, 98]
    | _ => [4, 7, 11, 22, 26, 31, 36, 40, 42, 54, 55, 57, 70, 71, 73, 77, 79, 84, 85, 89, 95, 98]
  | 5 => match v % 10 with
    | 0 => [4, 7, 9, 10, 12, 23, 29, 41, 44, 53, 55, 60, 68, 70, 72, 78, 80, 83, 86, 89, 95, 99]
    | 1 => [4, 5, 9, 15, 17, 24, 26, 30, 35, 39, 59, 60, 67, 70, 76, 77, 79, 80, 84, 87, 97, 99]
    | 2 => [4, 5, 13, 27, 29, 31, 32, 33, 38, 39, 55, 58, 66, 71, 76, 78, 79, 81, 83, 88, 98, 99]
    | 3 => [3, 5, 8, 14, 16, 21, 22, 26, 32, 36, 39, 45, 50, 64, 67, 71, 84, 88, 92, 93, 97, 98]
    | 4 => [3, 5, 6, 9, 12, 13, 21, 25, 29, 35, 47, 48, 49, 66, 67, 68, 86, 87, 88, 92, 96, 99]
    | 5 => [3, 8, 17, 24, 25, 28, 30, 37, 43, 49, 50, 52, 65, 67, 69, 74, 87, 90, 91, 93, 96, 97]
    | 6 => [3, 21, 23, 24, 26, 29, 31, 38, 39, 41, 42, 46, 47, 65, 70, 74, 87, 89, 93, 94, 98, 99]
    | 7 => [3, 9, 15, 18, 19, 23, 27, 30, 32, 39, 44, 49, 64, 65, 66, 72, 83, 91, 92, 94, 97, 99]
    | 8 => [3, 9, 10, 11, 19, 21, 22, 24, 34, 35, 43, 45, 52, 70, 72, 73, 84, 86, 89, 94, 96, 97]
    | _ => [3, 7, 8, 11, 13, 27, 29, 37, 40, 45, 46, 51, 65, 68, 71, 72, 83, 89, 90, 92, 96, 98]
  | 6 => match v % 10 with
    | 0 => [3, 6, 22, 27, 28, 31, 33, 34, 40, 47, 50, 51, 64, 66, 73, 74, 85, 88, 91, 94, 96, 98]
    | 1 => [3, 4, 5, 11, 15, 16, 23, 28, 34, 36, 37, 38, 66, 68, 69, 70, 83, 85, 86, 87, 97, 98]
    | 2 => [3, 4, 6, 7, 13, 14, 15, 24, 32, 33, 41, 42, 67, 69, 72, 73, 84, 86, 90, 91, 98, 99]
    | 3 => [3, 4, 10, 14, 17, 18, 25, 26, 27, 35, 38, 44, 68, 71, 73, 74, 85, 88, 89, 90, 97, 99]
    | 4 => [2, 4, 11, 13, 20, 24, 25, 29, 35, 37, 38, 42, 43, 53, 57, 60, 79, 81, 86, 87, 89, 90]
    | 5 => [2, 4, 5, 6, 10, 12, 14, 16, 22, 33, 34, 35, 55, 56, 57, 59, 80, 81, 84, 85, 86, 88]
    | 6 => [2, 7, 8, 10, 14, 17, 24, 26, 41, 45, 46, 52, 54, 57, 60, 61, 80, 82, 84, 89, 90, 93]
    | 7 => [2, 10, 11, 18, 19, 23, 27, 31, 34, 38, 46, 51, 53, 54, 55, 62, 81, 82, 83, 85, 89, 94]
    | 8 => [2, 19, 22, 24, 30, 31, 32, 33, 39, 42, 43, 50, 54, 59, 61, 63, 79, 81, 84, 91, 93, 94]
    | _ => [2, 9, 20, 22, 26, 27, 29, 35, 39, 40, 44, 45, 47, 55, 61, 62, 79, 80, 88, 89, 92, 94]
  | 7 => match v % 10 with
    | 0 => [2, 6, 8, 13, 14, 18, 20, 25, 27, 32, 49, 50, 51, 56, 58, 61, 81, 82, 88, 90, 91, 92]
    | 1 => [2, 6, 9, 15, 20, 23, 24, 28, 34, 41, 47, 49, 52, 53, 59, 63, 80, 82, 86, 87, 91, 94]
    | 2 => [2, 5, 17, 25, 26, 28, 31, 36, 38, 47, 48, 50, 57, 58, 59, 62, 79, 82, 85, 87, 88, 93]
    | 3 => [2, 5, 8, 12, 16, 23, 29, 30, 37, 39, 46, 49, 58, 60, 62, 63, 80, 81, 83, 87, 92, 93]
    | 4 => [2, 5, 7, 9, 11, 13, 15, 19, 32, 36, 45, 48, 55, 56, 60, 63, 79, 82, 83, 84, 86, 92]
    | 5 => [2, 3, 4, 8, 9, 12, 13, 17, 18, 31, 34, 36, 39, 40, 41, 43, 83, 84, 87, 88, 89, 91]
    | 6 => [2, 3, 7, 12, 14, 19, 22, 23, 25, 36, 37, 42, 44, 47, 51, 52, 85, 86, 89, 91, 92, 93]
    | 7 => [2, 3, 10, 16, 28, 29, 32, 33, 38, 41, 43, 44, 45, 48, 49, 51, 83, 86, 88, 90, 93, 94]
    | 8 => [2, 3, 6, 11, 15, 16, 18, 26, 30, 35, 40, 42, 46, 48, 50, 52, 84, 85, 87, 90, 92, 94]
    | _ => [1, 3, 6, 8, 10, 12, 14, 16, 18, 21, 23, 34, 41, 46, 49, 51, 52, 64, 68, 69, 72, 74]
  | 8 => match v % 10 with
    | 0 => [1, 3, 11, 13, 18, 19, 21, 25, 31, 32, 36, 38, 42, 43, 48, 50, 51, 65, 66, 69, 71, 73]
    | 1 => [1, 3, 7, 9, 15, 17, 26, 28, 36, 40, 41, 44, 45, 47, 48, 52, 64, 65, 67, 68, 70, 73]
    | 2 => [1, 3, 4, 12, 16, 22, 29, 30, 33, 35, 37, 39, 40, 42, 43, 44, 66, 67, 70, 71, 72, 74]
    | 3 => [1, 6, 14, 20, 21, 22, 24, 25, 26, 35, 42, 47, 50, 52, 57, 59, 61, 67, 73, 74, 75, 77]
    | 4 => [1, 20, 23, 25, 27, 28, 29, 37, 38, 44, 47, 49, 51, 53, 58, 62, 65, 66, 68, 74, 75, 78]
    | 5 => [1, 8, 9, 13, 20, 21, 24, 29, 32, 39, 41, 43, 45, 49, 60, 61, 63, 65, 67, 72, 76, 78]
    | 6 => [1, 8, 17, 18, 26, 27, 30, 31, 39, 40, 46, 50, 54, 58, 61, 62, 64, 65, 71, 74, 76, 77]
    | 7 => [1, 7, 10, 14, 19, 22, 27, 32, 33, 44, 45, 51, 54, 55, 56, 61, 64, 71, 72, 73, 75, 78]
    | 8 => [1, 7, 11, 15, 19, 23, 24, 30, 37, 42, 46, 52, 53, 54, 60, 63, 65, 69, 70, 72, 75, 77]
    | _ => [1, 5, 6, 15, 16, 28, 30, 32, 33, 48, 49, 50, 56, 58, 59, 63, 64, 66, 67, 69, 75, 76]
  | _ => match v % 10 with
    | 0 => [1, 5, 9, 12, 19, 21, 22, 23, 31, 34, 36, 39, 47, 55, 59, 62, 63, 64, 66, 70, 77, 78]
    | 1 => [1, 5, 10, 11, 16, 21, 26, 29, 35, 38, 45, 46, 48, 55, 57, 60, 62, 68, 70, 71, 75, 76]
    | 2 => [1, 4, 10, 17, 24, 28, 31, 33, 34, 38, 41, 43, 53, 54, 57, 59, 69, 70, 73, 74, 76, 78]
    | 3 => [1, 4, 6, 9, 11, 13, 15, 18, 20, 27, 34, 35, 40, 53, 55, 56, 66, 68, 72, 73, 76, 77]
    | 4 => [1, 4, 5, 7, 8, 12, 13, 14, 17, 25, 36, 37, 56, 57, 58, 60, 67, 68, 69, 71, 77, 78]
    | 5 => [1, 2, 3, 5, 13, 14, 15, 17, 19, 24, 27, 33, 34, 35, 37, 38, 39, 45, 46, 47, 49, 50]
    | 6 => [1, 2, 4, 14, 15, 16, 18, 20, 23, 26, 32, 36, 38, 39, 41, 42, 44, 54, 55, 58, 59, 60]
    | 7 => [1, 2, 6, 7, 12, 13, 29, 31, 33, 40, 41, 42, 46, 47, 48, 51, 53, 55, 57, 58, 61, 63]
    | 8 => [1, 2, 9, 10, 12, 17, 18, 19, 25, 30, 35, 43, 44, 48, 49, 52, 53, 56, 59, 60, 61, 62]
    | _ => [1, 2, 8, 11, 16, 20, 22, 28, 34, 36, 37, 40, 43, 45, 50, 51, 52, 54, 56, 57, 62, 63]

private def hsGPacked : ℕ := 4000795494229117603820881674679600825202970233287136036368817881886600795431243410865210714756558767118554846196297449487345126362635810027756946248026651914701432826463328637153284263108379158198874179241086848
private def hsGInvPacked : ℕ := 712024440003369411437284846363387395417975031132640722306759268792121601009852469629433309168573355488544569480825579342864590487704831570322386901470418476915342832659377547731775767673475904546088944151135616
private def hsGVal (v : ℕ) : ℕ := (hsGPacked >>> (7 * v)) % 128
private def hsGInvVal (v : ℕ) : ℕ := (hsGInvPacked >>> (7 * v)) % 128
private def hsIMask : ℕ := 734102207024632833694293296192
private def hsIList : List (Fin 100) := [6, 10, 24, 27, 29, 30, 33, 35, 46, 49, 53, 61, 72, 74, 75, 76, 80, 81, 90, 94, 96, 99]
private def hsX : Fin 100 := ⟨31, by omega⟩

private def hsKRow (r : ℕ) : ℕ :=
  match r with
  | 0 => 32421252921949892552257300467723203108191940084342401107915590586442488039312005444219744175231161154767786305005958
  | 1 => 27649918582508827337758048972612941970588600383127767014621705902213443204819079155431413067865882877871539904390471
  | 2 => 25187293119476974046158589285940041020622875916845838680938871704005445854913833424446969911914082717299346341405991
  | 3 => 22722187671163168103729680445860054506951848518612959882753312561322218730724840433489515450748370720750118088515879
  | 4 => 25184885936791020852973778058603381939108134431037637822583005745717321706020239674321549283145405155995149721215271
  | 5 => 20259562283819081066021478101892923396154986146724233594043616136183439252321904486346303343141550656424131305939239
  | 6 => 25261767826708965420999812124348421016525368861690863271148470783566063582149167049553449187738224270578192751074600
  | 7 => 17873891588988865945199753337086239930725682698082518709099417597313045558213769294833846150947309637854874367663368
  | 8 => 22722187671163168172150035927838769087253208902236171211622482007253226305609795001271188627604728068551928277411079
  | 9 => 30187093830378190162384070525832101166336901194968376482845695785649184640436103444920588892620562560457698918637928
  | 10 => 12948570213604393380990725047150187324700955189703150307616689410976323229945839305468877451111139489043467241465032
  | 11 => 25261770177477850162474662641036185431627024389417404253819196630115166813807884487801879402195696367488857476997416
  | 12 => 13025527330277010294350406398395832836839693730390157446043260808557392128271449344404685063541919147289389314547912
  | 13 => 13025527330276942423364360751226713118789681548519241055087753941611308626622745027155815454945678493500556034908362
  | 14 => 27724470791576613787586765482116539220405747267903025742496855945284337851109768471541940071137599284850097152926024
  | 15 => 8023321714064534578278370402594132456816176949280126096205199155157708864119477602810166021213932731874942036093064
  | 16 => 20488026228755316519260617642365400953664296892719800203679243521996961154977033699326702844681954646955633536145674
  | 17 => 15562702575924478530030329533341081191717111827303621312296438765397373021362884200681450369346489236146230386694346
  | 18 => 15411268479088902398448586898184239562016288672672022978527390083448219531728932384842766438825146373390349990306056
  | 19 => 22873694572816642660809212623398714694416782804242617347375156665064213951784996461642863868361087948866917924935944
  | 20 => 13023120071833860881368832468805471170160748517825207512689775354471717421206746271684794147980307554519736180218056
  | 21 => 15411268476867075680359076416711441078546886688242203226927910169832293167280769104905675081572163118537990654337224
  | _ => 12948570213532721549307721822825101645554689770898250883826682865967370859001996995917862445351515030056867523110089

/-- Exact integral `100 × 77` kernel encoder `E` for Higman–Sims (`2 * E = A * E` over `ℤ`,
with identity block `I_77` on vertices `23..99` and pivot entries in `[-8, 8]`). -/
def hsEncVal (v j : ℕ) : ℤ :=
  if v < 23 then (((hsKRow v >>> (5 * j)) % 32 : ℕ) : ℤ) - 8
  else if v = j + 23 then 1 else 0

private def hsNbrSum (v j : ℕ) : ℤ :=
  (hsNbrs v).foldl (fun acc u => acc + hsEncVal u.val j) 0

private lemma hs_symm_bool : ∀ u v : Fin 100, hsAdjBool u.val v.val = hsAdjBool v.val u.val := by
  have h : allRangeD 7 100 0 (fun u => allRangeD 7 100 0 (fun v => hsAdjBool u v == hsAdjBool v u)) = true := rfl
  intro u v; exact beq_iff_eq.mp (allFin128_true (by omega) (allFin128_true (by omega) h u) v)

private lemma hs_irrefl_bool : ∀ v : Fin 100, hsAdjBool v.val v.val = false := by
  have h : allRangeD 7 100 0 (fun v => !hsAdjBool v v) = true := rfl
  intro v; simpa using allFin128_true (by omega) h v

private lemma hs_nbrs_eq_filter : ∀ v : Fin 100,
    (List.finRange 100).filter (fun u => hsAdjBool u.val v.val) = hsNbrs v.val := by
  have h : allRangeD 7 100 0 (fun v =>
      ((List.finRange 100).filter (fun u => hsAdjBool u.val v)) == hsNbrs v) = true := rfl
  intro v; exact beq_iff_eq.mp (allFin128_true (by omega) h v)

private lemma hs_nbrs_len : ∀ v : Fin 100, (hsNbrs v.val).length = 22 := by
  have h : allRangeD 7 100 0 (fun v => (hsNbrs v).length == 22) = true := rfl
  intro v; exact beq_iff_eq.mp (allFin128_true (by omega) h v)

private lemma hs_nbrs_nodup : ∀ v : Fin 100, (hsNbrs v.val).Nodup := fun v => by
  rw [← hs_nbrs_eq_filter v]
  exact (List.nodup_finRange 100).filter _

private lemma hs_nbrs_toFinset : ∀ v : Fin 100,
    (hsNbrs v.val).toFinset = Finset.univ.filter (fun u : Fin 100 => hsAdj u v) := by
  intro v
  ext u
  rw [List.mem_toFinset, ← hs_nbrs_eq_filter v, List.mem_filter, Finset.mem_filter]
  simp [hsAdj]

private lemma hs_tf_bool : ∀ u : Fin 100,
    (hsNbrs u.val).all (fun v => (hsNbrs v.val).all (fun w => !hsAdjBool u.val w.val)) = true := by
  have h : allRangeD 7 100 0 (fun u =>
      (hsNbrs u).all (fun v => (hsNbrs v.val).all (fun w => !hsAdjBool u w.val))) = true := rfl
  exact allFin128_true (by omega) h

private lemma hs_srg_codeg_bool : ∀ u v : Fin 100,
    (hsNbrs u.val).countP (fun w => hsAdjBool w.val v.val) =
      if u.val = v.val then 22 else if hsAdjBool u.val v.val then 0 else 6 := by
  have h : allRangeD 7 100 0 (fun u => allRangeD 7 100 0 (fun v =>
      (hsNbrs u).countP (fun w => hsAdjBool w.val v) ==
        (if u == v then 22 else if hsAdjBool u v then 0 else 6))) = true := rfl
  intro u v
  have hv := beq_iff_eq.mp (allFin128_true (by omega) (allFin128_true (by omega) h u) v)
  simpa using hv

private lemma hs_g_inv_val : ∀ v : Fin 100, hsGVal v.val < 100 ∧ hsGInvVal v.val < 100 ∧
    hsGVal (hsGInvVal v.val) = v.val ∧ hsGInvVal (hsGVal v.val) = v.val := by
  have h : allRangeD 7 100 0 (fun v =>
      decide (hsGVal v < 100) && decide (hsGInvVal v < 100) &&
      (hsGVal (hsGInvVal v) == v) && (hsGInvVal (hsGVal v) == v)) = true := rfl
  intro v
  have hv := allFin128_true (by omega) h v
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  exact ⟨hv.1.1.1, hv.1.1.2, hv.1.2, hv.2⟩

private lemma hs_g_aut_bool : ∀ u v : Fin 100,
    hsAdjBool (hsGVal u.val) (hsGVal v.val) = hsAdjBool u.val v.val := by
  have h : allRangeD 7 100 0 (fun u => allRangeD 7 100 0 (fun v =>
      hsAdjBool (hsGVal u) (hsGVal v) == hsAdjBool u v)) = true := rfl
  intro u v; exact beq_iff_eq.mp (allFin128_true (by omega) (allFin128_true (by omega) h u) v)

private lemma hs_enc_ker_chunk0 : allRangeD 5 25 0 (fun v => allRangeD 7 77 0 (fun j => 2 * hsEncVal v j == hsNbrSum v j)) = true := rfl
private lemma hs_enc_ker_chunk1 : allRangeD 5 25 25 (fun v => allRangeD 7 77 0 (fun j => 2 * hsEncVal v j == hsNbrSum v j)) = true := rfl
private lemma hs_enc_ker_chunk2 : allRangeD 5 25 50 (fun v => allRangeD 7 77 0 (fun j => 2 * hsEncVal v j == hsNbrSum v j)) = true := rfl
private lemma hs_enc_ker_chunk3 : allRangeD 5 25 75 (fun v => allRangeD 7 77 0 (fun j => 2 * hsEncVal v j == hsNbrSum v j)) = true := rfl

private lemma hs_enc_ker_foldl : ∀ v : Fin 100, ∀ j : Fin 77,
    2 * hsEncVal v.val j.val = hsNbrSum v.val j.val := by
  intro v j
  have hv : allRangeD 7 77 0 (fun j => 2 * hsEncVal v.val j == hsNbrSum v.val j) = true := by
    by_cases h1 : v.val < 25
    · exact allRangeD_true 5 25 0 _ (by omega) hs_enc_ker_chunk0 v.val (Nat.zero_le _) h1
    · by_cases h2 : v.val < 50
      · exact allRangeD_true 5 25 25 _ (by omega) hs_enc_ker_chunk1 v.val (by omega) h2
      · by_cases h3 : v.val < 75
        · exact allRangeD_true 5 25 50 _ (by omega) hs_enc_ker_chunk2 v.val (by omega) h3
        · exact allRangeD_true 5 25 75 _ (by omega) hs_enc_ker_chunk3 v.val (by omega) v.isLt
  exact beq_iff_eq.mp (allFin128_true (by omega) hv j)

private lemma list_foldl_add_eq_sum {α : Type*} (f : α → ℤ) (L : List α) :
    ∀ init : ℤ, L.foldl (fun acc x => acc + f x) init = init + (L.map f).sum := by
  induction L with
  | nil => intro init; simp
  | cons a t ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (init + f a)]
    ring

/-- **Exact strongly regular graph certification of the 100-vertex Higman–Sims graph `srg(100, 22, 0, 6)`:**
Certifies symmetry, irreflexivity, `k = 22`-regularity, `λ = 0` (triangle-freeness),
**exact `μ = 6`** common neighbors for every pair of distinct non-adjacent vertices, and
`A^2 ≡ 0 (mod 2)` (`Even` common-neighbor counts for all pairs). By Higman–Sims (1968) /
Gewirtz (1969), `srg(100, 22, 0, 6)` is unique up to graph isomorphism, so this theorem uniquely
pins `hsAdj` to the Higman–Sims graph inside Lean's kernel. -/
theorem hsAdj_structural_invariants :
    (∀ u v : Fin 100, hsAdj u v → hsAdj v u) ∧
    (∀ v : Fin 100, ¬ hsAdj v v) ∧
    (∀ v : Fin 100, (Finset.univ.filter (fun u : Fin 100 => hsAdj u v)).card = 22) ∧
    (∀ a b c : Fin 100, hsAdj a b → hsAdj b c → ¬ hsAdj a c) ∧
    (∀ u v : Fin 100, u ≠ v → ¬ hsAdj u v →
      (Finset.univ.filter (fun w : Fin 100 => hsAdj u w ∧ hsAdj w v)).card = 6) ∧
    (∀ u v : Fin 100, Even (Finset.univ.filter (fun w : Fin 100 => hsAdj u w ∧ hsAdj w v)).card) := by
  have hsymm : ∀ u v : Fin 100, hsAdj u v → hsAdj v u := fun u v h => by
    unfold hsAdj at h ⊢; rwa [hs_symm_bool u v] at h
  have hirr : ∀ v : Fin 100, ¬ hsAdj v v := fun v h => by
    unfold hsAdj at h; rw [hs_irrefl_bool v] at h; cases h
  have hreg : ∀ v : Fin 100, (Finset.univ.filter (fun u : Fin 100 => hsAdj u v)).card = 22 := fun v => by
    rw [← hs_nbrs_toFinset v, List.toFinset_card_of_nodup (hs_nbrs_nodup v), hs_nbrs_len v]
  have htf : ∀ a b c : Fin 100, hsAdj a b → hsAdj b c → ¬ hsAdj a c := by
    intro a b c hab hbc hac
    have hb_mem : b ∈ hsNbrs a.val := by
      rw [← hs_nbrs_eq_filter a, List.mem_filter]
      exact ⟨List.mem_finRange b, by rw [hs_symm_bool b a]; exact hab⟩
    have hc_mem : c ∈ hsNbrs b.val := by
      rw [← hs_nbrs_eq_filter b, List.mem_filter]
      exact ⟨List.mem_finRange c, by rw [hs_symm_bool c b]; exact hbc⟩
    have h1 := List.all_eq_true.mp (hs_tf_bool a) b hb_mem
    have h2 := List.all_eq_true.mp h1 c hc_mem
    unfold hsAdj at hac
    simp [hac] at h2
  have hcard_codeg : ∀ u v : Fin 100,
      (Finset.univ.filter (fun w : Fin 100 => hsAdj u w ∧ hsAdj w v)).card =
        (hsNbrs u.val).countP (fun w => hsAdjBool w.val v.val) := by
    intro u v
    rw [List.countP_eq_length_filter]
    have hsub : ((hsNbrs u.val).filter (fun w => hsAdjBool w.val v.val)).toFinset =
        Finset.univ.filter (fun w : Fin 100 => hsAdj u w ∧ hsAdj w v) := by
      ext w
      rw [List.mem_toFinset, List.mem_filter, ← hs_nbrs_eq_filter u, List.mem_filter, Finset.mem_filter]
      simp [hsAdj, hs_symm_bool w u]
    rw [← hsub, List.toFinset_card_of_nodup ((hs_nbrs_nodup u).filter _)]
  have hmu6 : ∀ u v : Fin 100, u ≠ v → ¬ hsAdj u v →
      (Finset.univ.filter (fun w : Fin 100 => hsAdj u w ∧ hsAdj w v)).card = 6 := by
    intro u v hne hnadj
    rw [hcard_codeg u v, hs_srg_codeg_bool u v]
    have hval_ne : u.val ≠ v.val := fun h => hne (Fin.ext h)
    have hfalse : hsAdjBool u.val v.val = false := by
      cases h : hsAdjBool u.val v.val
      · rfl
      · exact absurd h hnadj
    simp [hval_ne, hfalse]
  have hA2 : ∀ u v : Fin 100, Even (Finset.univ.filter (fun w : Fin 100 => hsAdj u w ∧ hsAdj w v)).card := by
    intro u v
    rw [hcard_codeg u v, hs_srg_codeg_bool u v]
    split_ifs
    · exact ⟨11, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
  exact ⟨hsymm, hirr, hreg, htf, hmu6, hA2⟩

/-- **Theorem 5c (Higman–Sims Characteristic-2 Quasigroup Parity Obstruction):**
Because `A^2 ≡ 0 (mod 2)` on Higman–Sims, EVERY binary quasigroup storage code
`C ⊆ (Fin 100 → ZMod 2)` on Higman–Sims has `C.card ≤ 1`!
(Note: non-quasigroup binary storage codes exist—e.g. a 50-edge perfect matching gives `2^50` via
copy-partner rules—leaving the exact binary capacity `gn(Higman–Sims, 2) ∈ [50, 77]` open.) -/
theorem higman_sims_char2_obstruction
    (C : Finset (Fin 100 → ZMod 2))
    (f : ∀ v : Fin 100, (∀ _ : Finset.univ.filter (fun u : Fin 100 => hsAdj u v), ZMod 2) → ZMod 2)
    (hf_q : ∀ v : Fin 100, IsQuasigroupOp (f v))
    (hf_rec : ∀ c ∈ C, ∀ v : Fin 100, f v (fun u => c u.1) = c v) :
    C.card ≤ 1 := by
  obtain ⟨hsymm, _, _, _, _, hA2⟩ := hsAdj_structural_invariants
  let F : Fin 100 → (Fin 100 → ZMod 2) → ZMod 2 := fun v x => f v (fun u => x u.1)
  have hF_rec : ∀ c ∈ C, ∀ v : Fin 100, F v c = c v := hf_rec
  have hF_loc : ∀ v x y, (∀ u, hsAdj u v → x u = y u) → F v x = F v y := by
    intro v x y hnbr
    dsimp only [F]
    congr 1; funext u
    exact hnbr u.1 (Finset.mem_filter.mp u.2).2
  have hF_flip : ∀ v u, hsAdj u v → ∀ x, F v (Function.update x u (x u + 1)) = F v x + 1 := by
    intro v u huv x
    let u' : Finset.univ.filter (fun w : Fin 100 => hsAdj w v) :=
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩⟩
    let ctx : (∀ _ : Finset.univ.filter (fun w : Fin 100 => hsAdj w v), ZMod 2) := fun w => x w.1
    have hbij := hf_q v u' ctx
    have hupd_eq : (fun w : Finset.univ.filter (fun w : Fin 100 => hsAdj w v) =>
        Function.update x u (x u + 1) w.1) = Function.update ctx u' (x u + 1) := by
      funext w
      by_cases hw : w = u'
      · subst hw; simp [u']
      · have hne : w.1 ≠ u := fun h => hw (Subtype.ext h)
        simp [ctx, hw, hne]
    have hself_eq : (fun w : Finset.univ.filter (fun w : Fin 100 => hsAdj w v) => x w.1) =
        Function.update ctx u' (x u) := by
      funext w
      by_cases hw : w = u'
      · subst hw; simp [u']
      · simp [ctx, hw]
    dsimp only [F]
    rw [hupd_eq, hself_eq]
    have hneq_in : x u + 1 ≠ x u := by
      have h : ∀ a : ZMod 2, a + 1 ≠ a := by decide
      exact h (x u)
    have hneq_out : f v (Function.update ctx u' (x u + 1)) ≠ f v (Function.update ctx u' (x u)) :=
      fun h => hneq_in (hbij.1 h)
    have hstep : ∀ a b : ZMod 2, a ≠ b → a = b + 1 := by decide
    exact hstep _ _ hneq_out
  have hobs := binary_quasigroup_parity_obstruction hsAdj C F hF_rec hF_loc hF_flip
  refine hobs.2 (fun v w => ?_)
  have hsum_card : (∑ u : Fin 100, (if hsAdj u v then (1 : ZMod 2) else 0) *
        (if hsAdj w u then (1 : ZMod 2) else 0)) =
      ((Finset.univ.filter (fun u : Fin 100 => hsAdj w u ∧ hsAdj u v)).card : ZMod 2) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases h1 : hsAdj u v <;> by_cases h2 : hsAdj w u <;> simp [h1, h2]
  rw [hsum_card]
  rcases hA2 w v with ⟨k, hk⟩
  rw [hk]
  have h2 : ((k + k : ℕ) : ZMod 2) = (2 : ZMod 2) * (k : ZMod 2) := by push_cast; ring
  rw [h2]
  have h20 : (2 : ZMod 2) = 0 := rfl
  rw [h20, zero_mul]

/-- Helper: universal nonlinear upper bound `C.card ≤ |S|^77` on the 100-vertex Higman–Sims graph
for ANY finite alphabet `S`, proved via `automorphism_bridge_storage_code_bound`. -/
private lemma hs_nonlinear_upper_bound
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (C : Finset (Fin 100 → S))
    (hrec : ∀ v : Fin 100, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
      (∀ u : Fin 100, hsAdj u v → c₁ u = c₂ u) → c₁ v = c₂ v) :
    C.card ≤ (Fintype.card S) ^ 77 := by
  obtain ⟨hsymm, hirr, _, htf, _, _⟩ := hsAdj_structural_invariants
  let I : Finset (Fin 100) := hsIList.toFinset
  have hI_nodup : hsIList.Nodup := by decide
  have hI_len : hsIList.length = 22 := rfl
  have hI_card : I.card = 22 := by
    dsimp only [I]; rw [List.toFinset_card_of_nodup hI_nodup, hI_len]
  have hxI : hsX ∉ I := by
    dsimp only [I]; rw [List.mem_toFinset]; decide
  have hI_indep : ∀ u ∈ I, ∀ v ∈ I, ¬ hsAdj u v := by
    have hall : hsIList.all (fun u => hsIList.all (fun v => !hsAdjBool u.val v.val)) = true := rfl
    intro u hu v hv hadj
    have h1 := List.all_eq_true.mp hall u (List.mem_toFinset.mp hu)
    have h2 := List.all_eq_true.mp h1 v (List.mem_toFinset.mp hv)
    unfold hsAdj at hadj; simp [hadj] at h2
  have hT_no : ∀ t ∈ I ∩ Finset.univ.filter (fun y => hsAdj y hsX),
      ∀ u ∈ Finset.univ.filter (fun y => hsAdj y hsX) \ I, ¬ hsAdj t u := by
    intro t ht u hu htu
    exact htf t u hsX htu (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp ht).2).2
  let gAut : GraphAut hsAdj :=
    ⟨{ toFun := fun v => ⟨hsGVal v.val, (hs_g_inv_val v).1⟩
       invFun := fun v => ⟨hsGInvVal v.val, (hs_g_inv_val v).2.1⟩
       left_inv := fun v => Fin.ext (hs_g_inv_val v).2.2.2
       right_inv := fun v => Fin.ext (hs_g_inv_val v).2.2.1 },
     fun u v => by
       change hsAdjBool (hsGVal u.val) (hsGVal v.val) = true ↔ hsAdjBool u.val v.val = true
       rw [hs_g_aut_bool u v]⟩
  have hg_bridge : ∀ v ∈ I ∪ Finset.univ.filter (fun y => hsAdj y hsX),
      gAut.1 v ∉ insert hsX (I ∩ Finset.univ.filter (fun y => hsAdj y hsX)) := by
    have hall : (hsIList ++ hsNbrs hsX.val).all (fun v =>
        let gv := hsGVal v.val
        (gv != hsX.val) && !(((hsIMask >>> gv) % 2 == 1) && hsAdjBool gv hsX.val)) = true := rfl
    have hI_mask : ∀ z : Fin 100, z ∈ hsIList → (hsIMask >>> z.val) % 2 = 1 := by
      have hm : hsIList.all (fun z => (hsIMask >>> z.val) % 2 == 1) = true := rfl
      intro z hz
      exact beq_iff_eq.mp (List.all_eq_true.mp hm z hz)
    intro v hv hbad
    have hv_mem : v ∈ hsIList ++ hsNbrs hsX.val := by
      rw [List.mem_append]
      rcases Finset.mem_union.mp hv with hvI | hvN
      · exact Or.inl (List.mem_toFinset.mp hvI)
      · right; rw [← List.mem_toFinset, hs_nbrs_toFinset hsX]; exact hvN
    have hcheck := List.all_eq_true.mp hall v hv_mem
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne, ne_eq] at hcheck
    rcases Finset.mem_insert.mp hbad with hgx | hgT
    · exact hcheck.1 (congrArg Fin.val hgx)
    · have hgI : gAut.1 v ∈ hsIList := List.mem_toFinset.mp (Finset.mem_inter.mp hgT).1
      have hgN : hsAdj (gAut.1 v) hsX := (Finset.mem_filter.mp (Finset.mem_inter.mp hgT).2).2
      have hmask1 : (hsIMask >>> hsGVal v.val) % 2 = 1 := hI_mask (gAut.1 v) hgI
      have hadj1 : hsAdjBool (hsGVal v.val) hsX.val = true := hgN
      rcases hcheck.2 with hm0 | hn0
      · exact hm0 hmask1
      · rw [hadj1] at hn0; cases hn0
  have hb := automorphism_bridge_storage_code_bound hsAdj hsymm hirr I hsX hxI hI_indep hT_no
    gAut hg_bridge C hrec
  simpa [hI_card] using hb

/-- **Theorem 5d (Exact Odd-Alphabet Nonlinear Capacity `77` of the 100-Vertex Higman–Sims Graph):**
1. **Universal Nonlinear Upper Bound (ALL finite alphabets `S`, ALL nonlinear storage codes/strategies):**
   Every storage code `C ⊆ (Fin 100 → S)` on Higman–Sims satisfies **`C.card ≤ (Fintype.card S) ^ 77`**!
2. **Exact Odd-Abelian Attainment (EVERY finite abelian group `G` of odd order — infinitely many odd
   alphabet sizes and all non-cyclic odd abelian groups!):**
   For every finite abelian group `G` with `Odd (Fintype.card G)`, the neighbor-sum group code
   `hsGroupCode G := {c : Fin 100 → G | ∀ v, (2 : ℤ) • c v = ∑_{u ~ v} c u}` satisfies local
   recovery, is the exact fixed-point set of a deterministic local hat-guessing strategy, and has
   **exact cardinality `(Fintype.card G) ^ 77`**! -/
theorem higman_sims_nonlinear_capacity_exact_odd :
    (∀ (S : Type*) [Fintype S] [DecidableEq S] [Nonempty S] (C : Finset (Fin 100 → S)),
      (∀ v : Fin 100, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
        (∀ u : Fin 100, hsAdj u v → c₁ u = c₂ u) → c₁ v = c₂ v) →
      C.card ≤ (Fintype.card S) ^ 77) ∧
    (∀ (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G],
      Odd (Fintype.card G) →
      let hsGroupCode : Finset (Fin 100 → G) :=
        Finset.univ.filter (fun c => ∀ v : Fin 100,
          (2 : ℤ) • c v = ∑ u ∈ Finset.univ.filter (fun u : Fin 100 => hsAdj u v), c u)
      (∀ v : Fin 100, ∀ c₁ ∈ hsGroupCode, ∀ c₂ ∈ hsGroupCode,
        (∀ u : Fin 100, hsAdj u v → c₁ u = c₂ u) → c₁ v = c₂ v) ∧
      (∃ strat : Fin 100 → (Fin 100 → G) → G,
        (∀ v c₁ c₂, (∀ u, hsAdj u v → c₁ u = c₂ u) → strat v c₁ = strat v c₂) ∧
        Finset.univ.filter (fun c : Fin 100 → G => ∀ v, strat v c = c v) = hsGroupCode) ∧
      hsGroupCode.card = (Fintype.card G) ^ 77) := by
  refine ⟨fun S _ _ _ C hrec => hs_nonlinear_upper_bound C hrec, ?_⟩
  intro G _ _ _ hodd
  dsimp only
  let E : Fin 100 → Fin 77 → ℤ := fun v j => hsEncVal v.val j.val
  let free : Fin 77 → Fin 100 := fun j => ⟨j.val + 23, by omega⟩
  have hfree_block : ∀ i j : Fin 77, E (free i) j = if i = j then (1 : ℤ) else 0 := by
    intro i j
    dsimp only [E, free, hsEncVal]
    have hnot : ¬ (i.val + 23 < 23) := by omega
    simp only [hnot, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : ¬ (i.val + 23 = j.val + 23) := fun h => hij (Fin.ext (by omega))
      simp only [hne, hij, ↓reduceIte]
  have hker : ∀ (v : Fin 100) (j : Fin 77),
      (2 : ℤ) * E v j = ∑ u ∈ Finset.univ.filter (fun u : Fin 100 => hsAdj u v), E u j := by
    intro v j
    rw [← hs_nbrs_toFinset v, List.sum_toFinset _ (hs_nbrs_nodup v)]
    have h1 := hs_enc_ker_foldl v j
    unfold hsNbrSum at h1
    rw [list_foldl_add_eq_sum (fun u : Fin 100 => hsEncVal u.val j.val) (hsNbrs v.val) 0, zero_add] at h1
    exact h1
  have hcop2 : Nat.Coprime 2 (Fintype.card G) := Nat.coprime_two_left.mpr hodd
  have hlift := intMatrix_kernel_lift hsAdj 2 1 E free hfree_block hker G
    (Nat.coprime_one_left _) hcop2
  obtain ⟨hrecG, hstratG, hlow⟩ := hlift
  have hhigh := hs_nonlinear_upper_bound _ hrecG
  exact ⟨hrecG, hstratG, le_antisymm hhigh hlow⟩

end BridgeAndHigmanSims

end MathDiscovery.StorageCodeRigidity
