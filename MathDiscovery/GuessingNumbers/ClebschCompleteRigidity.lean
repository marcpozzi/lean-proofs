import MathDiscovery.StorageCodeRigidity

/-!
# Complete Nonlinear Rigidity and Runner-Up Strategy Classification on the Clebsch Graph

Pure-axiom Lean 4 formalization closing:
1. **Theorem 1 (`GuessingNumbers.clebsch_equality_unique_completion`):**
   Every recoverable code `C ⊆ (Fin 16 → S)` on the Clebsch graph over ANY finite alphabet `S`
   with `|S| ≥ 2` and `|C| ≥ |S|^10 - |S|^5` (INCLUDING the equality boundary `|C| = |S|^10 - |S|^5`!)
   is contained in a UNIQUE optimal code `C_opt` of size `|S|^10`, which is coordinatewise
   bijectively equivalent to `clebschGroupCode G` for some finite abelian group `G` on `S`.
2. **Theorem 2 (`GuessingNumbers.clebsch_runner_up_classification`):**
   A local deterministic guessing strategy `g` on the Clebsch graph over ANY finite alphabet `S`
   with `|S| ≥ 2` achieves the second-largest win count `|W(g)| = |S|^10 - |S|^5` IF AND ONLY IF
   `g` is obtained from a UNIQUE optimal local strategy `g_opt` (`|W(g_opt)| = |S|^10`) by altering
   the output at a UNIQUE neighborhood input tuple `tup₀` of a UNIQUE vertex `v₀`.

All proofs use only the standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}`
(zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`).
-/

namespace GuessingNumbers

open Finset BigOperators
open MathDiscovery.InformationGeometryCore
open MathDiscovery.EmergentGeometryStability
open MathDiscovery.CausalPolymatroidZigZag
open MathDiscovery.StorageCodeRigidity

/-! ## Section 1: Auxiliary Lemmas (Residual Entropy, 10-Frame Injectivity, Latin Squares, Cocycle) -/

section Helpers

/-- Clebsch residual slices fixing `{v} ∪ (N(v) \ {u})` satisfy
`2 * P.ent ≤ 2 * log (|S|^5) + P.H (fun c => c.1 u)`. -/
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

/-- In `K_{N, N}`, any non-constant labeling of left and right vertices has at least `N`
disagreeing pairs. -/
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

/-- 10-coordinate frame projection is injective whenever `f` recovers `C` at all vertices AND
`f` is a quasigroup at the single vertex `J0 = clebschFrame10 O p 1`. -/
private lemma clebsch_frame_free10_injective_at_J0
    {S : Type*} [Fintype S] [DecidableEq S]
    (C : Finset (Fin 16 → S))
    (f : Fin 16 → (Fin 5 → S) → S)
    (hf_rec : ∀ c ∈ C, ∀ v : Fin 16, f v (fun k => c (xor16 v (clebschStep k))) = c v)
    (O : Fin 16) (p : Equiv.Perm (Fin 5))
    (hfJ0 : IsQuasigroupOp (f (clebschFrame10 O p 1))) :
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
    exact (hfJ0 (p 0) _).1 hJ0_eq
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

/-- **1-Cell Perturbation of a Latin Square:**
If `M` differs from a Latin square `L` at a SINGLE cell `(a₀, b₀)` (and agrees everywhere else),
then `a₀` is the UNIQUE nonpermutation row of `M` and `b₀` is the UNIQUE nonpermutation column of `M`. -/
private lemma latin_square_one_cell_perturbation
    {S : Type*} (L M : S → S → S)
    (hL_row : ∀ a : S, Function.Bijective (L a))
    (hL_col : ∀ b : S, Function.Bijective (fun a => L a b))
    (a₀ b₀ : S)
    (hagree : ∀ a b : S, (a, b) ≠ (a₀, b₀) → M a b = L a b)
    (hdiff : M a₀ b₀ ≠ L a₀ b₀) :
    (∀ a : S, ¬ Function.Bijective (M a) ↔ a = a₀) ∧
    (∀ b : S, ¬ Function.Bijective (fun a => M a b) ↔ b = b₀) := by
  constructor
  · intro a
    constructor
    · intro hnot
      by_contra hne
      apply hnot
      have heq : M a = L a := funext fun b => hagree a b (fun h => hne (Prod.mk.inj h).1)
      rw [heq]
      exact hL_row a
    · intro ha hbij
      subst ha
      obtain ⟨b, hb⟩ := hbij.2 (L a b₀)
      by_cases hbb : b = b₀
      · subst hbb; exact hdiff hb
      · have h1 := hagree a b (fun h => hbb (Prod.mk.inj h).2)
        rw [h1] at hb
        exact hbb ((hL_row a).1 hb)
  · intro b
    constructor
    · intro hnot
      by_contra hne
      apply hnot
      have heq : (fun a => M a b) = (fun a => L a b) :=
        funext fun a => hagree a b (fun h => hne (Prod.mk.inj h).2)
      rw [heq]
      exact hL_col b
    · intro hb hbij
      subst hb
      obtain ⟨a, ha⟩ := hbij.2 (L a₀ b)
      by_cases haa : a = a₀
      · subst haa; exact hdiff ha
      · have h1 := hagree a b (fun h => haa (Prod.mk.inj h).1)
        dsimp only at ha
        rw [h1] at ha
        exact haa ((hL_col b).1 ha)

/-- **Two Distinct Latin Squares Differ in ≥ 2 Positions in the Discrepancy Row:**
If `L₁` and `L₂` are row-bijective squares with `L₁ a₀ b₀ ≠ L₂ a₀ b₀`, then there exists
`b₁ ≠ b₀` with `L₁ a₀ b₁ ≠ L₂ a₀ b₁`. -/
private lemma latin_square_ne_two_diffs
    {S : Type*} (L₁ L₂ : S → S → S)
    (hL₁ : ∀ a : S, Function.Bijective (L₁ a))
    (hL₂ : ∀ a : S, Function.Bijective (L₂ a))
    (a₀ b₀ : S) (hdiff : L₁ a₀ b₀ ≠ L₂ a₀ b₀) :
    ∃ b₁ : S, b₁ ≠ b₀ ∧ L₁ a₀ b₁ ≠ L₂ a₀ b₁ := by
  obtain ⟨b₁, hb₁⟩ := (hL₂ a₀).2 (L₁ a₀ b₀)
  refine ⟨b₁, ?_, ?_⟩
  · intro heq; subst heq; exact hdiff hb₁.symm
  · intro heq
    have h1 : L₁ a₀ b₁ = L₁ a₀ b₀ := heq.trans hb₁
    have h2 : b₁ = b₀ := (hL₁ a₀).1 h1
    subst h2
    exact hdiff hb₁.symm

/-- Standalone `Q_5` cocycle alignment from quasigroup decoders with shared two-input fibers. -/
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

/-- Two disjoint pair displacements from any vertex `v` are adjacent in the Clebsch graph. -/
private lemma clebsch_pair_disjoint_adj (v : Fin 16) :
    clebschAdj
      (xor16 (xor16 v (clebschStep 0)) (clebschStep 1))
      (xor16 (xor16 v (clebschStep 2)) (clebschStep 3)) := by
  revert v; decide

/-- Any two distinct indices `k1 ≠ k2 : Fin 5` can be placed at positions `3` and `4` of a permutation. -/
private lemma exists_perm5_34 (k1 k2 : Fin 5) (hk12 : k1 ≠ k2) :
    ∃ p : Equiv.Perm (Fin 5), p 3 = k1 ∧ p 4 = k2 := by
  have hfin : ∃ a b c : Fin 5,
      a ≠ b ∧ a ≠ c ∧ a ≠ k1 ∧ a ≠ k2 ∧ b ≠ c ∧ b ≠ k1 ∧ b ≠ k2 ∧ c ≠ k1 ∧ c ≠ k2 := by
    revert k1 k2 hk12; decide
  rcases hfin with ⟨a, b, c, hab, hac, hak1, hak2, hbc, hbk1, hbk2, hck1, hck2⟩
  let fn : Fin 5 → Fin 5 := fun i => match i.val with
    | 0 => a | 1 => b | 2 => c | 3 => k1 | _ => k2
  have hfn_inj : Function.Injective fn := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; grind)
  exact ⟨Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hfn_inj), rfl, rfl⟩

end Helpers

/-! ## Section 2: Completing Local Tables & Eliminating Defective Vertices at `|C| = |S|^10 - |S|^5` -/

section EqualityCompletion

/-- Defective-vertex elimination (`clebsch.tex` lines 163–185):
if `v` has full input support and an unbalanced table `f v`, while every neighbor of `v` AND a
pair-vertex `w = v ⊕ k1 ⊕ k2` (`k1 ≠ k2`) are quasigroups, then `|C| = |S|^10 - |S|^5` yields a
contradiction via the unique nonpermutation row and column of a 1-cell non-Latin perturbation. -/
private lemma clebsch_defective_eliminate
    {S : Type*} [Fintype S] [DecidableEq S]
    (hS : 2 ≤ Fintype.card S)
    (C : Finset (Fin 16 → S))
    (hcard : C.card = (Fintype.card S) ^ 10 - (Fintype.card S) ^ 5)
    (f : Fin 16 → (Fin 5 → S) → S)
    (hf_rec : ∀ c ∈ C, ∀ v : Fin 16, f v (fun k => c (xor16 v (clebschStep k))) = c v)
    (v : Fin 16)
    (hfull_v : ∀ nbr : Fin 5 → S,
      (C.filter (fun c => ∀ k : Fin 5, c (xor16 v (clebschStep k)) = nbr k)).Nonempty)
    (hunbal_v : ∃ a : S, (Finset.univ.filter (fun nbr : Fin 5 → S => f v nbr = a)).card ≠ (Fintype.card S) ^ 4)
    (hnbrs_good : ∀ u : Fin 16, clebschAdj u v → IsQuasigroupOp (f u))
    (k1 k2 : Fin 5) (hk12 : k1 ≠ k2)
    (hgood_w : IsQuasigroupOp (f (xor16 (xor16 v (clebschStep k1)) (clebschStep k2)))) :
    False := by
  classical
  have hcard_nbr : Fintype.card (Fin 5 → S) = (Fintype.card S) ^ 5 := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rcases exists_perm5_34 k1 k2 hk12 with ⟨p, hp3, hp4⟩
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
  have hJ0_q : IsQuasigroupOp (f (clebschFrame10 O p 1)) := by rw [hJ0_eq]; exact hgood_w
  have hJ1_adj : clebschAdj J1 v := by
    rw [clebschAdj_iff_exists_step]
    refine ⟨p 2, ?_⟩
    show xor16 v (clebschStep (p 2)) = xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 2))
    rw [hT0_eq]
  have hJ1_q : IsQuasigroupOp (f J1) := hnbrs_good J1 hJ1_adj
  let proj : {c // c ∈ C} → (Fin 10 → S) := fun c i => c.1 (clebschFrame10 O p i)
  have hproj_inj := clebsch_frame_free10_injective_at_J0 C f hf_rec O p hJ0_q
  let present : Finset (Fin 10 → S) := Finset.univ.image proj
  let holes : Finset (Fin 10 → S) := Finset.univ \ present
  have hholes_card : holes.card = (Fintype.card S) ^ 5 := by
    have hpres : present.card = C.card := by
      rw [Finset.card_image_of_injective _ hproj_inj, Finset.card_univ, Fintype.card_coe]
    have htot : (Finset.univ : Finset (Fin 10 → S)).card = (Fintype.card S) ^ 10 := by
      rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hle5 : (Fintype.card S) ^ 5 ≤ (Fintype.card S) ^ 10 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), htot, hpres, hcard]
    omega
  let mkVctx : (S × S × S) → Fin 5 → S := fun ⟨vO, vJ2, vJ1⟩ k => match (p.symm k).val with
    | 0 => vO | 1 => vJ2 | 2 => vJ1 | _ => vO
  have hex_nonLatin : ∃ l : S × S × S, ∃ a₀ : S,
      ¬ Function.Bijective (fun b : S => f v (Function.update (Function.update (mkVctx l) k1 a₀) k2 b)) := by
    by_contra hall; push Not at hall
    rcases hunbal_v with ⟨sym, hsym⟩
    apply hsym
    let mkLine : (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k2), S) → S → (Fin 5 → S) :=
      fun base x j => if hjk : j = k2 then x else base ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩⟩
    let e : (Fin 5 → S) ≃ ((∀ _ : ((Finset.univ : Finset (Fin 5)).erase k2), S) × S) :=
      { toFun := fun nbr => (fun ⟨j, _⟩ => nbr j, nbr k2)
        invFun := fun p => mkLine p.1 p.2
        left_inv := fun nbr => by
          funext j; by_cases hjk : j = k2
          · subst hjk; simp [mkLine]
          · simp [mkLine, hjk]
        right_inv := fun ⟨base, x⟩ => by
          apply Prod.ext
          · funext ⟨j, hj⟩; simp [mkLine, (Finset.mem_erase.mp hj).1]
          · simp [mkLine] }
    have h1 : (Finset.univ.filter (fun nbr : Fin 5 → S => f v nbr = sym)).card =
        ∑ base : (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k2), S),
          (Finset.univ.filter (fun x : S => f v (mkLine base x) = sym)).card := by
      have hbij : (Finset.univ.filter (fun nbr : Fin 5 → S => f v nbr = sym)).card =
          (Finset.univ.filter (fun p : (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k2), S) × S =>
            f v (mkLine p.1 p.2) = sym)).card := by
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
      rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl (fun base _ => (Finset.card_filter _ _).symm)
    rw [h1]
    have hterm : ∀ base : (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k2), S),
        (Finset.univ.filter (fun x : S => f v (mkLine base x) = sym)).card = 1 := by
      intro base
      have hp0_ne : p 0 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
      have hp1_ne : p 1 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
      have hp2_ne : p 2 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
      let l0 : S × S × S :=
        (base ⟨p 0, Finset.mem_erase.mpr ⟨hp0_ne, Finset.mem_univ _⟩⟩,
         base ⟨p 1, Finset.mem_erase.mpr ⟨hp1_ne, Finset.mem_univ _⟩⟩,
         base ⟨p 2, Finset.mem_erase.mpr ⟨hp2_ne, Finset.mem_univ _⟩⟩)
      let a0 : S := base ⟨k1, Finset.mem_erase.mpr ⟨hk12, Finset.mem_univ _⟩⟩
      have hmk_eq : ∀ x : S, mkLine base x =
          Function.update (Function.update (mkVctx l0) k1 a0) k2 x := by
        intro x; funext k
        have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
        rw [hk]; generalize p.symm k = r
        have hp0_ne1 : p 0 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
        have hp1_ne1 : p 1 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
        have hp2_ne1 : p 2 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
        fin_cases r
        · change mkLine base x (p 0) = Function.update (Function.update (mkVctx l0) k1 a0) k2 x (p 0)
          simp [mkLine, hp0_ne, hp0_ne1, mkVctx, l0]
        · change mkLine base x (p 1) = Function.update (Function.update (mkVctx l0) k1 a0) k2 x (p 1)
          simp [mkLine, hp1_ne, hp1_ne1, mkVctx, l0]
        · change mkLine base x (p 2) = Function.update (Function.update (mkVctx l0) k1 a0) k2 x (p 2)
          simp [mkLine, hp2_ne, hp2_ne1, mkVctx, l0]
        · change mkLine base x (p 3) = Function.update (Function.update (mkVctx l0) k1 a0) k2 x (p 3)
          rw [hp3]; simp [mkLine, hk12, a0]
        · change mkLine base x (p 4) = Function.update (Function.update (mkVctx l0) k1 a0) k2 x (p 4)
          rw [hp4]; simp [mkLine]
      have hbij := hall l0 a0
      obtain ⟨xs, hxs⟩ := hbij.2 sym
      have hsing : Finset.univ.filter (fun x : S => f v (mkLine base x) = sym) = {xs} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hmk_eq]
        exact ⟨fun hx => hbij.1 (hx.trans hxs.symm), by rintro rfl; exact hxs⟩
      rw [hsing, Finset.card_singleton]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ k2), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  rcases hex_nonLatin with ⟨⟨vO, vJ2, vJ1⟩, a_bad, hM_not_bij⟩
  let M : S → S → S := fun a b =>
    f v (Function.update (Function.update (mkVctx (vO, vJ2, vJ1)) k1 a) k2 b)
  let mk10 : (Fin 5 → S) → S → S → (Fin 10 → S) := fun r a b i => match i.val with
    | 0 => vO | 1 => r 0 | 2 => vJ1 | 3 => vJ2 | 4 => a | 5 => b
    | 6 => r 1 | 7 => r 2 | 8 => r 3 | _ => r 4
  let t1Of : (Fin 5 → S) → S := fun r =>
    f T1 (fun k => match (p.symm k).val with
      | 0 => vJ2 | 1 => vO | 2 => r 0 | 3 => r 1 | _ => r 2)
  let t2Of : (Fin 5 → S) → S := fun r =>
    f T2 (fun k => match (p.symm k).val with
      | 0 => vJ1 | 1 => r 0 | 2 => vO | 3 => r 3 | _ => r 4)
  let invP : (Fin 5 → S) → S → S → S := fun r a b =>
    let base : Fin 5 → S := fun k => match (p.symm k).val with
      | 0 => vO | 1 => t2Of r | 2 => t1Of r | 3 => b | _ => a
    (Equiv.ofBijective (fun z => f w (Function.update base (p 0) z)) (hgood_w (p 0) base)).symm (r 0)
  let permJ1 : (Fin 5 → S) → S → S := fun r zP =>
    let base : Fin 5 → S := fun k => match (p.symm k).val with
      | 0 => t2Of r | 1 => zP | 2 => vO | 3 => r 2 | _ => r 1
    (Equiv.ofBijective (fun z => f J1 (Function.update base (p 2) z)) (hJ1_q (p 2) base)).symm vJ1
  let L : (Fin 5 → S) → S → S → S := fun r a b => permJ1 r (invP r a b)
  have hpermJ1_bij : ∀ r : Fin 5 → S, Function.Bijective (permJ1 r) := by
    intro r
    refine Finite.injective_iff_bijective.mp (fun z1 z2 h12 => ?_)
    let mkBase : S → Fin 5 → S := fun zP k => match (p.symm k).val with
      | 0 => t2Of r | 1 => zP | 2 => vO | 3 => r 2 | _ => r 1
    have h1 : f J1 (Function.update (mkBase z1) (p 2) (permJ1 r z1)) = vJ1 :=
      (Equiv.ofBijective _ (hJ1_q (p 2) (mkBase z1))).apply_symm_apply vJ1
    have h2 : f J1 (Function.update (mkBase z2) (p 2) (permJ1 r z2)) = vJ1 :=
      (Equiv.ofBijective _ (hJ1_q (p 2) (mkBase z2))).apply_symm_apply vJ1
    rw [h12] at h1
    let common := Function.update (mkBase z1) (p 2) (permJ1 r z2)
    have ha1 : Function.update (mkBase z1) (p 2) (permJ1 r z2) = Function.update common (p 1) z1 := by
      funext k; have hk := (p.apply_symm_apply k).symm; rw [hk]; generalize p.symm k = idx
      have hne : p 1 ≠ p 2 := fun h => absurd (p.injective h) (by decide)
      fin_cases idx <;> simp [common, mkBase, hne]
    have ha2 : Function.update (mkBase z2) (p 2) (permJ1 r z2) = Function.update common (p 1) z2 := by
      funext k; have hk := (p.apply_symm_apply k).symm; rw [hk]; generalize p.symm k = idx
      have h12' : p 1 ≠ p 2 := fun h => absurd (p.injective h) (by decide)
      have h01 : p 0 ≠ p 1 := fun h => absurd (p.injective h) (by decide)
      have h21 : p 2 ≠ p 1 := h12'.symm
      have h31 : p 3 ≠ p 1 := fun h => absurd (p.injective h) (by decide)
      have h41 : p 4 ≠ p 1 := fun h => absurd (p.injective h) (by decide)
      fin_cases idx <;> simp [common, mkBase, h01, h21, h31, h41, h12']
    rw [ha1] at h1; rw [ha2] at h2
    exact (hJ1_q (p 1) common).1 (h1.trans h2.symm)
  have hL_row : ∀ (r : Fin 5 → S) (a : S), Function.Bijective (L r a) := by
    intro r a
    refine (hpermJ1_bij r).comp (Finite.injective_iff_bijective.mp (fun b1 b2 h12 => ?_))
    let mkBase : S → Fin 5 → S := fun b k => match (p.symm k).val with
      | 0 => vO | 1 => t2Of r | 2 => t1Of r | 3 => b | _ => a
    have h1 : f w (Function.update (mkBase b1) (p 0) (invP r a b1)) = r 0 :=
      (Equiv.ofBijective _ (hgood_w (p 0) (mkBase b1))).apply_symm_apply (r 0)
    have h2 : f w (Function.update (mkBase b2) (p 0) (invP r a b2)) = r 0 :=
      (Equiv.ofBijective _ (hgood_w (p 0) (mkBase b2))).apply_symm_apply (r 0)
    rw [h12] at h1
    let common := Function.update (mkBase b1) (p 0) (invP r a b2)
    have ha1 : Function.update (mkBase b1) (p 0) (invP r a b2) = Function.update common (p 3) b1 := by
      funext k; have hk := (p.apply_symm_apply k).symm; rw [hk]; generalize p.symm k = idx
      have hne : p 3 ≠ p 0 := fun h => absurd (p.injective h) (by decide)
      fin_cases idx <;> simp [common, mkBase, hne]
    have ha2 : Function.update (mkBase b2) (p 0) (invP r a b2) = Function.update common (p 3) b2 := by
      funext k; have hk := (p.apply_symm_apply k).symm; rw [hk]; generalize p.symm k = idx
      have h03 : p 0 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
      have h13 : p 1 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
      have h23 : p 2 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
      have h43 : p 4 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
      fin_cases idx <;> simp [common, mkBase, h03, h13, h23, h43]
    rw [ha1] at h1; rw [ha2] at h2
    exact (hgood_w (p 3) common).1 (h1.trans h2.symm)
  have hL_col : ∀ (r : Fin 5 → S) (b : S), Function.Bijective (fun a => L r a b) := by
    intro r b
    refine (hpermJ1_bij r).comp (Finite.injective_iff_bijective.mp (fun a1 a2 h12 => ?_))
    let mkBase : S → Fin 5 → S := fun a k => match (p.symm k).val with
      | 0 => vO | 1 => t2Of r | 2 => t1Of r | 3 => b | _ => a
    have h1 : f w (Function.update (mkBase a1) (p 0) (invP r a1 b)) = r 0 :=
      (Equiv.ofBijective _ (hgood_w (p 0) (mkBase a1))).apply_symm_apply (r 0)
    have h2 : f w (Function.update (mkBase a2) (p 0) (invP r a2 b)) = r 0 :=
      (Equiv.ofBijective _ (hgood_w (p 0) (mkBase a2))).apply_symm_apply (r 0)
    rw [h12] at h1
    let common := Function.update (mkBase a1) (p 0) (invP r a2 b)
    have ha1 : Function.update (mkBase a1) (p 0) (invP r a2 b) = Function.update common (p 4) a1 := by
      funext k; have hk := (p.apply_symm_apply k).symm; rw [hk]; generalize p.symm k = idx
      have hne : p 4 ≠ p 0 := fun h => absurd (p.injective h) (by decide)
      fin_cases idx <;> simp [common, mkBase, hne]
    have ha2 : Function.update (mkBase a2) (p 0) (invP r a2 b) = Function.update common (p 4) a2 := by
      funext k; have hk := (p.apply_symm_apply k).symm; rw [hk]; generalize p.symm k = idx
      have h04 : p 0 ≠ p 4 := fun h => absurd (p.injective h) (by decide)
      have h14 : p 1 ≠ p 4 := fun h => absurd (p.injective h) (by decide)
      have h24 : p 2 ≠ p 4 := fun h => absurd (p.injective h) (by decide)
      have h34 : p 3 ≠ p 4 := fun h => absurd (p.injective h) (by decide)
      fin_cases idx <;> simp [common, mkBase, h04, h14, h24, h34]
    rw [ha1] at h1; rw [ha2] at h2
    exact (hgood_w (p 4) common).1 (h1.trans h2.symm)
  have hpres_eq : ∀ (r : Fin 5 → S) (a b : S), mk10 r a b ∈ present → M a b = L r a b := by
    intro r a b hmem
    rcases Finset.mem_image.mp hmem with ⟨⟨cw, hcw⟩, _, hcw10_eq⟩
    have hcw10 : ∀ i : Fin 10, cw (clebschFrame10 O p i) = mk10 r a b i :=
      fun i => congrFun hcw10_eq i
    have hx0_eq : xor16 v (clebschStep k1) = clebschFrame10 O p 4 := by
      dsimp only [clebschFrame10]; rw [← hT0_eq, hp3]; rfl
    have hy0_eq : xor16 v (clebschStep k2) = clebschFrame10 O p 5 := by
      dsimp only [clebschFrame10]; rw [← hT0_eq, hp4]; rfl
    have hcv : cw v = M a b := by
      rw [← hf_rec cw hcw v]
      dsimp only [M]; congr 1; funext k
      have hk := (p.apply_symm_apply k).symm; rw [hk]; generalize p.symm k = idx
      have hp0_ne1 : p 0 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
      have hp0_ne2 : p 0 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
      have hp1_ne1 : p 1 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
      have hp1_ne2 : p 1 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
      have hp2_ne1 : p 2 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
      have hp2_ne2 : p 2 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
      fin_cases idx
      · change cw (xor16 v (clebschStep (p 0))) =
            Function.update (Function.update (mkVctx (vO, vJ2, vJ1)) k1 a) k2 b (p 0)
        have h0 : xor16 v (clebschStep (p 0)) = clebschFrame10 O p 0 := rfl
        rw [h0, hcw10 0]; simp [mk10, mkVctx, hp0_ne1, hp0_ne2]
      · change cw (xor16 v (clebschStep (p 1))) =
            Function.update (Function.update (mkVctx (vO, vJ2, vJ1)) k1 a) k2 b (p 1)
        have h1 : xor16 v (clebschStep (p 1)) = clebschFrame10 O p 3 := by
          dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
        rw [h1, hcw10 3]; simp [mk10, mkVctx, hp1_ne1, hp1_ne2]
      · change cw (xor16 v (clebschStep (p 2))) =
            Function.update (Function.update (mkVctx (vO, vJ2, vJ1)) k1 a) k2 b (p 2)
        have h2 : xor16 v (clebschStep (p 2)) = clebschFrame10 O p 2 := by
          dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
        rw [h2, hcw10 2]; simp [mk10, mkVctx, hp2_ne1, hp2_ne2]
      · change cw (xor16 v (clebschStep (p 3))) =
            Function.update (Function.update (mkVctx (vO, vJ2, vJ1)) k1 a) k2 b (p 3)
        rw [hp3, hx0_eq, hcw10 4]; simp [mk10, hk12]
      · change cw (xor16 v (clebschStep (p 4))) =
            Function.update (Function.update (mkVctx (vO, vJ2, vJ1)) k1 a) k2 b (p 4)
        rw [hp4, hy0_eq, hcw10 5]; simp [mk10]
    have hcT1 : cw T1 = t1Of r := by
      rw [← hf_rec cw hcw T1]
      dsimp only [t1Of]; congr 1; funext k
      have hk := (p.apply_symm_apply k).symm; rw [hk]; generalize p.symm k = idx
      fin_cases idx
      · change cw (xor16 T1 (clebschStep (p 0))) = _
        have heq : xor16 T1 (clebschStep (p 0)) = clebschFrame10 O p 3 := by
          dsimp only [T1, clebschFrame10, s]; ac_rfl
        rw [heq, hcw10 3]; simp [mk10]
      · change cw (xor16 T1 (clebschStep (p 1))) = _
        have heq : xor16 T1 (clebschStep (p 1)) = clebschFrame10 O p 0 := xor16_cancel_right _ _
        rw [heq, hcw10 0]; simp [mk10]
      · change cw (xor16 T1 (clebschStep (p 2))) = _
        have heq : xor16 T1 (clebschStep (p 2)) = clebschFrame10 O p 1 := rfl
        rw [heq, hcw10 1]; simp [mk10]
      · change cw (xor16 T1 (clebschStep (p 3))) = _
        have heq : xor16 T1 (clebschStep (p 3)) = clebschFrame10 O p 6 := rfl
        rw [heq, hcw10 6]; simp [mk10]
      · change cw (xor16 T1 (clebschStep (p 4))) = _
        have heq : xor16 T1 (clebschStep (p 4)) = clebschFrame10 O p 7 := rfl
        rw [heq, hcw10 7]; simp [mk10]
    have hcT2 : cw T2 = t2Of r := by
      rw [← hf_rec cw hcw T2]
      dsimp only [t2Of]; congr 1; funext k
      have hk := (p.apply_symm_apply k).symm; rw [hk]; generalize p.symm k = idx
      fin_cases idx
      · change cw (xor16 T2 (clebschStep (p 0))) = _
        have heq : xor16 T2 (clebschStep (p 0)) = clebschFrame10 O p 2 := by
          dsimp only [T2, clebschFrame10, s]; ac_rfl
        rw [heq, hcw10 2]; simp [mk10]
      · change cw (xor16 T2 (clebschStep (p 1))) = _
        have heq : xor16 T2 (clebschStep (p 1)) = clebschFrame10 O p 1 := by
          dsimp only [T2, clebschFrame10, s]; ac_rfl
        rw [heq, hcw10 1]; simp [mk10]
      · change cw (xor16 T2 (clebschStep (p 2))) = _
        have heq : xor16 T2 (clebschStep (p 2)) = clebschFrame10 O p 0 := xor16_cancel_right _ _
        rw [heq, hcw10 0]; simp [mk10]
      · change cw (xor16 T2 (clebschStep (p 3))) = _
        have heq : xor16 T2 (clebschStep (p 3)) = clebschFrame10 O p 8 := rfl
        rw [heq, hcw10 8]; simp [mk10]
      · change cw (xor16 T2 (clebschStep (p 4))) = _
        have heq : xor16 T2 (clebschStep (p 4)) = clebschFrame10 O p 9 := rfl
        rw [heq, hcw10 9]; simp [mk10]
    have hcP : cw P = invP r a b := by
      dsimp only [invP]; symm; rw [Equiv.symm_apply_eq]; simp only [Equiv.ofBijective_apply]; symm
      have hcw_w : cw w = r 0 := by rw [← hJ0_eq, hcw10 1]; rfl
      rw [← hcw_w, ← hf_rec cw hcw w]
      congr 1; funext k
      have hk := (p.apply_symm_apply k).symm; rw [hk]; generalize p.symm k = idx
      have h10 : p 1 ≠ p 0 := fun h => absurd (p.injective h) (by decide)
      have h20 : p 2 ≠ p 0 := fun h => absurd (p.injective h) (by decide)
      have h30 : p 3 ≠ p 0 := fun h => absurd (p.injective h) (by decide)
      have h40 : p 4 ≠ p 0 := fun h => absurd (p.injective h) (by decide)
      fin_cases idx
      · change Function.update (_ : Fin 5 → S) (p 0) (cw P) (p 0) = cw (xor16 w (clebschStep (p 0)))
        have heq : xor16 w (clebschStep (p 0)) = P := by rw [← hJ0_eq]; exact h123.1
        simp [heq]
      · change Function.update (_ : Fin 5 → S) (p 0) (cw P) (p 1) = cw (xor16 w (clebschStep (p 1)))
        have heq : xor16 w (clebschStep (p 1)) = T2 := by
          rw [← hJ0_eq]; show xor16 (xor16 (xor16 O (clebschStep (p 1))) (clebschStep (p 2))) (clebschStep (p 1)) =
            xor16 O (clebschStep (p 2))
          calc _ = xor16 (xor16 (xor16 O (clebschStep (p 2))) (clebschStep (p 1))) (clebschStep (p 1)) := by ac_rfl
            _ = xor16 O (clebschStep (p 2)) := xor16_cancel_right _ _
        rw [heq, hcT2]; simp [h10]
      · change Function.update (_ : Fin 5 → S) (p 0) (cw P) (p 2) = cw (xor16 w (clebschStep (p 2)))
        have heq : xor16 w (clebschStep (p 2)) = T1 := by rw [← hJ0_eq]; exact xor16_cancel_right _ _
        rw [heq, hcT1]; simp [h20]
      · change Function.update (_ : Fin 5 → S) (p 0) (cw P) (p 3) = cw (xor16 w (clebschStep (p 3)))
        have heq : xor16 w (clebschStep (p 3)) = clebschFrame10 O p 5 := by rw [← hJ0_eq]; exact h123.2.1
        rw [heq, hcw10 5]; simp [mk10, h30]
      · change Function.update (_ : Fin 5 → S) (p 0) (cw P) (p 4) = cw (xor16 w (clebschStep (p 4)))
        have heq : xor16 w (clebschStep (p 4)) = clebschFrame10 O p 4 := by rw [← hJ0_eq]; exact h123.2.2.1
        rw [heq, hcw10 4]; simp [mk10, h40]
    have hcv_L : cw v = permJ1 r (cw P) := by
      dsimp only [permJ1]; symm; rw [Equiv.symm_apply_eq]; simp only [Equiv.ofBijective_apply]; symm
      have hcw_J1 : cw J1 = vJ1 := by rw [hcw10 2]; rfl
      rw [← hcw_J1, ← hf_rec cw hcw J1]
      congr 1; funext k
      have hk := (p.apply_symm_apply k).symm; rw [hk]; generalize p.symm k = idx
      have h02 : p 0 ≠ p 2 := fun h => absurd (p.injective h) (by decide)
      have h12 : p 1 ≠ p 2 := fun h => absurd (p.injective h) (by decide)
      have h32 : p 3 ≠ p 2 := fun h => absurd (p.injective h) (by decide)
      have h42 : p 4 ≠ p 2 := fun h => absurd (p.injective h) (by decide)
      fin_cases idx
      · change Function.update (_ : Fin 5 → S) (p 2) (cw v) (p 0) = cw (xor16 J1 (clebschStep (p 0)))
        have heq : xor16 J1 (clebschStep (p 0)) = T2 := by
          show xor16 (xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 2))) (clebschStep (p 0)) =
            xor16 O (clebschStep (p 2))
          calc _ = xor16 (xor16 (xor16 O (clebschStep (p 2))) (clebschStep (p 0))) (clebschStep (p 0)) := by ac_rfl
            _ = xor16 O (clebschStep (p 2)) := xor16_cancel_right _ _
        rw [heq, hcT2]; simp [h02]
      · change Function.update (_ : Fin 5 → S) (p 2) (cw v) (p 1) = cw (xor16 J1 (clebschStep (p 1)))
        have heq : xor16 J1 (clebschStep (p 1)) = P := h123.2.2.2.1
        rw [heq]; simp [h12]
      · change Function.update (_ : Fin 5 → S) (p 2) (cw v) (p 2) = cw (xor16 J1 (clebschStep (p 2)))
        have heq : xor16 J1 (clebschStep (p 2)) = v := by
          show xor16 (xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 2))) (clebschStep (p 2)) = v
          rw [xor16_cancel_right, hT0_eq]
        simp [heq]
      · change Function.update (_ : Fin 5 → S) (p 2) (cw v) (p 3) = cw (xor16 J1 (clebschStep (p 3)))
        have heq : xor16 J1 (clebschStep (p 3)) = clebschFrame10 O p 7 := h123.2.2.2.2.1
        rw [heq, hcw10 7]; simp [mk10, h32]
      · change Function.update (_ : Fin 5 → S) (p 2) (cw v) (p 4) = cw (xor16 J1 (clebschStep (p 4)))
        have heq : xor16 J1 (clebschStep (p 4)) = clebschFrame10 O p 6 := h123.2.2.2.2.2
        rw [heq, hcw10 6]; simp [mk10, h42]
    rw [← hcv, hcv_L, hcP]
  have hex_hole : ∀ r : Fin 5 → S, ∃ ab : S × S, mk10 r ab.1 ab.2 ∈ holes := by
    intro r
    by_contra hnone; push Not at hnone
    apply hM_not_bij
    have heq : M a_bad = L r a_bad := funext fun b => by
      have hmem : mk10 r a_bad b ∈ present := by
        by_contra hnp; exact hnone (a_bad, b) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnp⟩)
      exact hpres_eq r a_bad b hmem
    dsimp only [M] at heq
    rw [heq]; exact hL_row r a_bad
  let pickHole : (Fin 5 → S) → (Fin 10 → S) := fun r => mk10 r (hex_hole r).choose.1 (hex_hole r).choose.2
  have hpick_inj : Function.Injective pickHole := by
    intro r1 r2 heq
    funext i; fin_cases i
    · exact congrFun heq 1
    · exact congrFun heq 6
    · exact congrFun heq 7
    · exact congrFun heq 8
    · exact congrFun heq 9
  have hpick_sub : Finset.univ.image pickHole ⊆ holes := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    exact (hex_hole r).choose_spec
  have hpick_eq : Finset.univ.image pickHole = holes := by
    refine Finset.eq_of_subset_of_card_le hpick_sub ?_
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, hcard_nbr, hholes_card]
  have hunique_hole : ∀ (r : Fin 5 → S) (a b : S),
      (a, b) ≠ (hex_hole r).choose → mk10 r a b ∈ present := by
    intro r a b hne
    by_contra hnp
    have hmem : mk10 r a b ∈ holes := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnp⟩
    rw [← hpick_eq] at hmem
    rcases Finset.mem_image.mp hmem with ⟨r', _, hr'⟩
    have hrr : r' = r := by
      funext i; fin_cases i
      · exact congrFun hr' 1
      · exact congrFun hr' 6
      · exact congrFun hr' 7
      · exact congrFun hr' 8
      · exact congrFun hr' 9
    subst hrr
    have ha : (hex_hole r').choose.1 = a := congrFun hr' 4
    have hb : (hex_hole r').choose.2 = b := congrFun hr' 5
    exact hne (Prod.ext ha.symm hb.symm)
  have hcell_spec : ∀ r : Fin 5 → S,
      (∀ a : S, ¬ Function.Bijective (M a) ↔ a = (hex_hole r).choose.1) ∧
      (∀ b : S, ¬ Function.Bijective (fun a => M a b) ↔ b = (hex_hole r).choose.2) := by
    intro r
    have hagree : ∀ a b : S, (a, b) ≠ (hex_hole r).choose → M a b = L r a b :=
      fun a b hne => hpres_eq r a b (hunique_hole r a b hne)
    have hdiff : M (hex_hole r).choose.1 (hex_hole r).choose.2 ≠
        L r (hex_hole r).choose.1 (hex_hole r).choose.2 := by
      intro heq
      have hall_eq : M a_bad = L r a_bad := funext fun b => by
        by_cases h : (a_bad, b) = (hex_hole r).choose
        · have h1 : a_bad = (hex_hole r).choose.1 := congrArg Prod.fst h
          have h2 : b = (hex_hole r).choose.2 := congrArg Prod.snd h
          rw [h1, h2]; exact heq
        · exact hagree a_bad b h
      dsimp only [M] at hall_eq
      rw [hall_eq] at hM_not_bij; exact hM_not_bij (hL_row r a_bad)
    exact latin_square_one_cell_perturbation (L r) M (hL_row r) (hL_col r)
      (hex_hole r).choose.1 (hex_hole r).choose.2 hagree hdiff
  let r0 : Fin 5 → S := fun _ => vO
  let a_star : S := (hex_hole r0).choose.1
  let b_star : S := (hex_hole r0).choose.2
  have hcell_const : ∀ r : Fin 5 → S, (hex_hole r).choose = (a_star, b_star) := by
    intro r
    have ha : a_star = (hex_hole r).choose.1 :=
      ((hcell_spec r).1 a_star).mp (((hcell_spec r0).1 a_star).mpr rfl)
    have hb : b_star = (hex_hole r).choose.2 :=
      ((hcell_spec r).2 b_star).mp (((hcell_spec r0).2 b_star).mpr rfl)
    exact Prod.ext ha.symm hb.symm
  let nbr_star : Fin 5 → S :=
    Function.update (Function.update (mkVctx (vO, vJ2, vJ1)) k1 a_star) k2 b_star
  obtain ⟨c_star, hc_star⟩ := hfull_v nbr_star
  have hcC : c_star ∈ C := (Finset.mem_filter.mp hc_star).1
  have hc_nbr : ∀ k : Fin 5, c_star (xor16 v (clebschStep k)) = nbr_star k :=
    (Finset.mem_filter.mp hc_star).2
  let r_c : Fin 5 → S := fun j => match j.val with
    | 0 => c_star (clebschFrame10 O p 1)
    | 1 => c_star (clebschFrame10 O p 6)
    | 2 => c_star (clebschFrame10 O p 7)
    | 3 => c_star (clebschFrame10 O p 8)
    | _ => c_star (clebschFrame10 O p 9)
  have hproj_eq : proj ⟨c_star, hcC⟩ = mk10 r_c a_star b_star := by
    have hp0_ne1 : p 0 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
    have hp0_ne2 : p 0 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
    have hp1_ne1 : p 1 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
    have hp1_ne2 : p 1 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
    have hp2_ne1 : p 2 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
    have hp2_ne2 : p 2 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
    funext i; fin_cases i
    · change c_star (clebschFrame10 O p 0) = vO
      have h0 : clebschFrame10 O p 0 = xor16 v (clebschStep (p 0)) := rfl
      rw [h0, hc_nbr (p 0)]; simp [nbr_star, mkVctx, hp0_ne1, hp0_ne2]
    · rfl
    · change c_star (clebschFrame10 O p 2) = vJ1
      have h2 : clebschFrame10 O p 2 = xor16 v (clebschStep (p 2)) := by
        dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
      rw [h2, hc_nbr (p 2)]; simp [nbr_star, mkVctx, hp2_ne1, hp2_ne2]
    · change c_star (clebschFrame10 O p 3) = vJ2
      have h3 : clebschFrame10 O p 3 = xor16 v (clebschStep (p 1)) := by
        dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
      rw [h3, hc_nbr (p 1)]; simp [nbr_star, mkVctx, hp1_ne1, hp1_ne2]
    · change c_star (clebschFrame10 O p 4) = a_star
      have h4 : clebschFrame10 O p 4 = xor16 v (clebschStep k1) := by
        dsimp only [clebschFrame10]; rw [← hT0_eq, hp3]; rfl
      rw [h4, hc_nbr k1]; simp [nbr_star, hk12]
    · change c_star (clebschFrame10 O p 5) = b_star
      have h5 : clebschFrame10 O p 5 = xor16 v (clebschStep k2) := by
        dsimp only [clebschFrame10]; rw [← hT0_eq, hp4]; rfl
      rw [h5, hc_nbr k2]; simp [nbr_star]
    · rfl
    · rfl
    · rfl
    · rfl
  have hmem_pres : mk10 r_c a_star b_star ∈ present := by
    rw [← hproj_eq]
    exact Finset.mem_image.mpr ⟨⟨c_star, hcC⟩, Finset.mem_univ _, rfl⟩
  have hmem_hole : mk10 r_c a_star b_star ∈ holes := by
    have hsp := (hex_hole r_c).choose_spec
    rwa [hcell_const r_c] at hsp
  exact (Finset.mem_sdiff.mp hmem_hole).2 hmem_pres

/-- At exact equality `|C| = |S|^10 - |S|^5` (with `2 ≤ |S|`), the occupied local table entries at
EVERY vertex `v : Fin 16` admit a UNIQUE completion to a 5-ary quasigroup `f v`!
(Follows `clebsch.tex` §§4.2–4.3: missing-input filling, unbalancedness via `2(2 - √2) > 1`,
independence of defective vertices, and elimination via 1-cell perturbation of a Latin square.) -/
private lemma clebsch_equality_quasigroup_completion
    {S : Type*} [Fintype S] [DecidableEq S]
    (hS : 2 ≤ Fintype.card S)
    (C : Finset (Fin 16 → S))
    (hrec : ∀ x : Fin 16, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
      (∀ y : Fin 16, clebschAdj y x → c₁ y = c₂ y) → c₁ x = c₂ x)
    (hcard : C.card = (Fintype.card S) ^ 10 - (Fintype.card S) ^ 5) :
    ∃ f : Fin 16 → (Fin 5 → S) → S,
      (∀ v : Fin 16, IsQuasigroupOp (f v)) ∧
      (∀ c ∈ C, ∀ v : Fin 16, f v (fun k => c (xor16 v (clebschStep k))) = c v) ∧
      (∀ f' : Fin 16 → (Fin 5 → S) → S,
        (∀ v : Fin 16, IsQuasigroupOp (f' v)) →
        (∀ c ∈ C, ∀ v : Fin 16, f' v (fun k => c (xor16 v (clebschStep k))) = c v) →
        f' = f) := by
  classical
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  let q : ℕ := Fintype.card S
  let m : ℕ := q ^ 5
  have hq_pos : 1 ≤ q := by omega
  have hm_pos : 1 ≤ m := Nat.one_le_pow 5 q hq_pos
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hqm : m * q ^ 5 = q ^ 10 := by dsimp only [m]; ring
  have hq5_le_q10 : m ≤ q ^ 10 := by
    have : 1 ≤ q ^ 5 := hm_pos
    nlinarith [hqm]
  -- Fibers indexed by `nbr : Fin 5 → S` at each vertex `v : Fin 16`.
  let fib : Fin 16 → (Fin 5 → S) → Finset (Fin 16 → S) := fun v nbr =>
    C.filter (fun c => ∀ k : Fin 5, c (xor16 v (clebschStep k)) = nbr k)
  -- Helper: agreement on all 5 Clebsch step neighbors forces agreement at `v`.
  have hrec_step : ∀ (v : Fin 16) (c₁ c₂ : Fin 16 → S), c₁ ∈ C → c₂ ∈ C →
      (∀ k : Fin 5, c₁ (xor16 v (clebschStep k)) = c₂ (xor16 v (clebschStep k))) → c₁ v = c₂ v := by
    intro v c₁ c₂ hc₁ hc₂ hnbr
    refine hrec v c₁ hc₁ c₂ hc₂ (fun y hy => ?_)
    rcases (clebschAdj_iff_exists_step v y).mp hy with ⟨k, rfl⟩
    exact hnbr k
  -- Step 1: Quadratic line bound `(∑ n_a^2 ≤ m^2)` and individual fiber bound `(fib v nbr).card ≤ m`.
  have hquad_line : ∀ (v : Fin 16) (k : Fin 5) (ctx : Fin 5 → S) (a : S),
      ∑ x ∈ Finset.univ.filter (fun x : S => ∃ c ∈ fib v (Function.update ctx k x), c v = a),
        ((fib v (Function.update ctx k x)).card : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
    intro v k ctx a
    let u := xor16 v (clebschStep k)
    have huv : clebschAdj u v := (clebschAdj_iff_exists_step v u).mpr ⟨k, rfl⟩
    let F := C.filter (fun c => c v = a ∧ ∀ j : Fin 5, j ≠ k → c (xor16 v (clebschStep j)) = ctx j)
    have hF_sub : F ⊆ C := Finset.filter_subset _ C
    have hF_fix : ∀ c₁ ∈ F, ∀ c₂ ∈ F,
        c₁ v = c₂ v ∧ ∀ w : Fin 16, clebschAdj w v → w ≠ u → c₁ w = c₂ w := by
      intro c₁ hc₁ c₂ hc₂
      have h1 := (Finset.mem_filter.mp hc₁).2
      have h2 := (Finset.mem_filter.mp hc₂).2
      refine ⟨h1.1.trans h2.1.symm, fun w hw hwu => ?_⟩
      rcases (clebschAdj_iff_exists_step v w).mp hw with ⟨j, rfl⟩
      have hjk : j ≠ k := fun h => hwu (by rw [h])
      rw [h1.2 j hjk, h2.2 j hjk]
    have hsq := weighted_fiber_sq_le (Ω := {c // c ∈ F}) (fun c => c.1 u) (m : ℝ) hm_rpos
      (clebsch_residual_slice_entropy C hrec v u huv F hF_sub hF_fix)
    let K := Finset.univ.filter (fun x : S => ∃ c ∈ fib v (Function.update ctx k x), c v = a)
    have hfib_eq : ∀ x ∈ K,
        (Finset.univ.filter (fun c : {c // c ∈ F} => c.1 u = x)).card =
          (fib v (Function.update ctx k x)).card := by
      intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨c0, hc0, hc0v⟩
      refine Finset.card_bij (fun c _ => c.1) ?_ ?_ ?_
      · intro c hc
        have hcx : c.1 u = x := (Finset.mem_filter.mp hc).2
        have hcF := Finset.mem_filter.mp c.2
        rw [Finset.mem_filter]
        refine ⟨hcF.1, fun j => ?_⟩
        by_cases hjk : j = k
        · subst hjk; simp [u] at hcx; simp [hcx]
        · simp [hjk, hcF.2.2 j hjk]
      · intro c1 _ c2 _ h; exact Subtype.ext h
      · intro c hc
        have hcC := (Finset.mem_filter.mp hc).1
        have hcn := (Finset.mem_filter.mp hc).2
        have hcv : c v = a := by
          have hc0C := (Finset.mem_filter.mp hc0).1
          have hc0n := (Finset.mem_filter.mp hc0).2
          exact (hrec_step v c c0 hcC hc0C (fun j => (hcn j).trans (hc0n j).symm)).trans hc0v
        have hcF : c ∈ F := Finset.mem_filter.mpr ⟨hcC, hcv, fun j hjk => by simpa [hjk] using hcn j⟩
        refine ⟨⟨c, hcF⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simpa [u] using hcn k
    calc ∑ x ∈ K, ((fib v (Function.update ctx k x)).card : ℝ) ^ 2
        = ∑ x ∈ K, ((Finset.univ.filter (fun c : {c // c ∈ F} => c.1 u = x)).card : ℝ) ^ 2 :=
          Finset.sum_congr rfl (fun x hx => by rw [hfib_eq x hx])
      _ ≤ ∑ x : S, ((Finset.univ.filter (fun c : {c // c ∈ F} => c.1 u = x)).card : ℝ) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      _ ≤ (m : ℝ) ^ 2 := hsq
  have hfib_le : ∀ (v : Fin 16) (nbr : Fin 5 → S), (fib v nbr).card ≤ m := by
    intro v nbr
    by_cases hne : (fib v nbr).Nonempty
    · obtain ⟨c0, hc0⟩ := hne
      have hmem : nbr 0 ∈ Finset.univ.filter
          (fun x : S => ∃ c ∈ fib v (Function.update nbr 0 x), c v = c0 v) := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, c0, ?_, rfl⟩
        simpa using hc0
      have hterm := Finset.single_le_sum
        (f := fun x : S => ((fib v (Function.update nbr 0 x)).card : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) hmem
      have hsq := hterm.trans (hquad_line v 0 nbr (c0 v))
      simp only [Function.update_eq_self] at hsq
      have hreal : ((fib v nbr).card : ℝ) ≤ (m : ℝ) := by nlinarith
      exact_mod_cast hreal
    · rw [Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)]
      exact Nat.zero_le m
  have hcard_nbr : Fintype.card (Fin 5 → S) = q ^ 5 := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum_fib : ∀ v : Fin 16, ∑ nbr : Fin 5 → S, (fib v nbr).card = C.card := by
    intro v
    have h1 := Finset.card_eq_sum_card_fiberwise (s := C) (t := (Finset.univ : Finset (Fin 5 → S)))
      (f := fun c (k : Fin 5) => c (xor16 v (clebschStep k))) (fun _ _ => Finset.mem_univ _)
    rw [h1]
    refine Finset.sum_congr rfl (fun nbr _ => congrArg Finset.card (by
      ext c; simp only [fib, Finset.mem_filter, funext_iff]))
  have hsum_def : ∀ v : Fin 16, ∑ nbr : Fin 5 → S, (m - (fib v nbr).card) = m := by
    intro v
    have hadd : (∑ nbr : Fin 5 → S, (m - (fib v nbr).card)) +
        (∑ nbr : Fin 5 → S, (fib v nbr).card) = q ^ 10 := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ nbr : Fin 5 → S, (m - (fib v nbr).card) + (fib v nbr).card = m :=
        fun nbr => Nat.sub_add_cancel (hfib_le v nbr)
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, hcard_nbr, smul_eq_mul, mul_comm, hqm]
    rw [hsum_fib v, hcard] at hadd
    dsimp only [q, m] at hadd hq5_le_q10 ⊢
    omega
  -- Occupied-entry value `val0 v nbr` (well-defined whenever `(fib v nbr).Nonempty`).
  let val0 : Fin 16 → (Fin 5 → S) → S := fun v nbr =>
    if h : (fib v nbr).Nonempty then h.choose v else Classical.arbitrary S
  have hval0_eq : ∀ (v : Fin 16) (c : Fin 16 → S), c ∈ C →
      val0 v (fun k => c (xor16 v (clebschStep k))) = c v := by
    intro v c hc
    have hmem : c ∈ fib v (fun k => c (xor16 v (clebschStep k))) :=
      Finset.mem_filter.mpr ⟨hc, fun _ => rfl⟩
    have hne : (fib v (fun k => c (xor16 v (clebschStep k)))).Nonempty := ⟨c, hmem⟩
    simp only [val0, hne, ↓reduceDIte]
    have hch := hne.choose_spec
    exact hrec_step v _ c (Finset.mem_filter.mp hch).1 hc (Finset.mem_filter.mp hch).2
  -- Step 2: Missing-input characterization & filling rule (`clebsch.tex` lines 110–116).
  -- If `nbr₀` is missing at `v`, EVERY `nbr ≠ nbr₀` has full fiber `m`, and there is a unique
  -- symbol `a₀` occurring `q^4 - 1` times among `nbr ≠ nbr₀`, which completes `val0 v` to a quasigroup!
  have hmissing_full : ∀ (v : Fin 16) (nbr₀ : Fin 5 → S), ¬ (fib v nbr₀).Nonempty →
      ∀ nbr : Fin 5 → S, nbr ≠ nbr₀ → (fib v nbr).card = m := by
    intro v nbr₀ hmiss nbr hne
    have h0 : (fib v nbr₀).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hmiss)
    have htot := hsum_def v
    rw [← Finset.add_sum_erase Finset.univ (fun x => m - (fib v x).card) (Finset.mem_univ nbr₀),
      h0, Nat.sub_zero] at htot
    have hrest0 : ∑ x ∈ Finset.univ.erase nbr₀, (m - (fib v x).card) = 0 := by omega
    have hterm0 : m - (fib v nbr).card = 0 :=
      (Finset.sum_eq_zero_iff.mp hrest0) nbr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ nbr⟩)
    have hle := hfib_le v nbr
    omega
  have htwo_full_ne : ∀ (v : Fin 16) (k : Fin 5) (ctx : Fin 5 → S) (x₁ x₂ : S),
      x₁ ≠ x₂ →
      (fib v (Function.update ctx k x₁)).card = m →
      (fib v (Function.update ctx k x₂)).card = m →
      val0 v (Function.update ctx k x₁) ≠ val0 v (Function.update ctx k x₂) := by
    intro v k ctx x₁ x₂ hx12 hm1 hm2 heq
    let a := val0 v (Function.update ctx k x₁)
    have hne1 : (fib v (Function.update ctx k x₁)).Nonempty := Finset.card_pos.mp (by omega)
    have hne2 : (fib v (Function.update ctx k x₂)).Nonempty := Finset.card_pos.mp (by omega)
    have h1_mem : x₁ ∈ Finset.univ.filter
        (fun x : S => ∃ c ∈ fib v (Function.update ctx k x), c v = a) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hne1.choose, hne1.choose_spec, ?_⟩
      simp only [a, val0, hne1, ↓reduceDIte]
    have h2_mem : x₂ ∈ Finset.univ.filter
        (fun x : S => ∃ c ∈ fib v (Function.update ctx k x), c v = a) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hne2.choose, hne2.choose_spec, ?_⟩
      have : val0 v (Function.update ctx k x₂) = a := heq.symm
      simpa only [val0, hne2, ↓reduceDIte] using this
    have hsub : ({x₁, x₂} : Finset S) ⊆
        Finset.univ.filter (fun x : S => ∃ c ∈ fib v (Function.update ctx k x), c v = a) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact h1_mem
      · rw [Finset.mem_singleton.mp hx2]; exact h2_mem
    have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun x : S => ((fib v (Function.update ctx k x)).card : ℝ) ^ 2) hsub
      (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_pair hx12, hm1, hm2] at hsum_ge
    have hsq := hquad_line v k ctx a
    nlinarith [hm_rpos]
  -- Helper: counting occurrences of symbol `a` among `nbr ≠ nbr₀` via lines in any direction `k`.
  have hmissing_line_count : ∀ (v : Fin 16) (nbr₀ : Fin 5 → S), ¬ (fib v nbr₀).Nonempty →
      ∀ (k : Fin 5) (a : S),
        (Finset.univ.filter (fun nbr : Fin 5 → S => nbr ≠ nbr₀ ∧ val0 v nbr = a)).card =
          (if ∃ x : S, x ≠ nbr₀ k ∧ val0 v (Function.update nbr₀ k x) = a then q ^ 4 else q ^ 4 - 1) := by
    intro v nbr₀ hmiss k a
    -- Decompose `Fin 5 → S` as `(base : Fin 5 \ {k} → S) × S`!
    let mkLine : (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S) → S → (Fin 5 → S) :=
      fun base x j => if hjk : j = k then x else base ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩⟩
    let base0 : ∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S :=
      fun ⟨j, _⟩ => nbr₀ j
    have hmk_base0 : ∀ x : S, mkLine base0 x = Function.update nbr₀ k x := by
      intro x; funext j; by_cases hjk : j = k
      · subst hjk; simp [mkLine]
      · simp [mkLine, base0, hjk]
    let e : (Fin 5 → S) ≃ ((∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S) × S) :=
      { toFun := fun nbr => (fun ⟨j, _⟩ => nbr j, nbr k)
        invFun := fun p => mkLine p.1 p.2
        left_inv := fun nbr => by
          funext j; by_cases hjk : j = k
          · subst hjk; simp [mkLine]
          · simp [mkLine, hjk]
        right_inv := fun ⟨base, x⟩ => by
          apply Prod.ext
          · funext ⟨j, hj⟩; simp [mkLine, (Finset.mem_erase.mp hj).1]
          · simp [mkLine] }
    have hcard_bases : Fintype.card (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S) = q ^ 4 := by
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    have h1 : (Finset.univ.filter (fun nbr : Fin 5 → S => nbr ≠ nbr₀ ∧ val0 v nbr = a)).card =
        ∑ base : (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S),
          (Finset.univ.filter (fun x : S => mkLine base x ≠ nbr₀ ∧ val0 v (mkLine base x) = a)).card := by
      have hbij : (Finset.univ.filter (fun nbr : Fin 5 → S => nbr ≠ nbr₀ ∧ val0 v nbr = a)).card =
          (Finset.univ.filter (fun p : (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S) × S =>
            mkLine p.1 p.2 ≠ nbr₀ ∧ val0 v (mkLine p.1 p.2) = a)).card := by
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
      rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun base _ => (Finset.card_filter _ _).symm)
    rw [h1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ base0)]
    -- Every `base ≠ base0` gives a complete permutation line, contributing EXACTLY `1`!
    have hother : ∀ base ∈ Finset.univ.erase base0,
        (Finset.univ.filter (fun x : S => mkLine base x ≠ nbr₀ ∧ val0 v (mkLine base x) = a)).card = 1 := by
      intro base hbase
      have hne_base : base ≠ base0 := (Finset.mem_erase.mp hbase).1
      have hne_nbr0 : ∀ x : S, mkLine base x ≠ nbr₀ := by
        intro x heq; apply hne_base; funext ⟨j, hj⟩
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        have h := congrFun heq j
        simpa [mkLine, hjk, base0] using h
      let ctx := mkLine base (nbr₀ k)
      have hmk_upd : ∀ x : S, mkLine base x = Function.update ctx k x := by
        intro x; funext j; by_cases hjk : j = k
        · subst hjk; simp [mkLine]
        · simp [mkLine, ctx, hjk]
      have hinj : Function.Injective (fun x : S => val0 v (mkLine base x)) := by
        intro x1 x2 h12
        dsimp only at h12
        by_contra hne12
        rw [hmk_upd x1, hmk_upd x2] at h12
        exact htwo_full_ne v k ctx x1 x2 hne12
          (hmissing_full v nbr₀ hmiss _ (by rw [← hmk_upd]; exact hne_nbr0 x1))
          (hmissing_full v nbr₀ hmiss _ (by rw [← hmk_upd]; exact hne_nbr0 x2)) h12
      have hsurj : Function.Surjective (fun x : S => val0 v (mkLine base x)) :=
        Finite.injective_iff_surjective.mp hinj
      obtain ⟨xa, hxa⟩ := hsurj a
      have hfilt : Finset.univ.filter (fun x : S => mkLine base x ≠ nbr₀ ∧ val0 v (mkLine base x) = a) = {xa} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨_, hx⟩ => hinj (hx.trans hxa.symm), fun h => by rw [h]; exact ⟨hne_nbr0 xa, hxa⟩⟩
      rw [hfilt, Finset.card_singleton]
    rw [Finset.sum_congr rfl hother, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ base0),
      Finset.card_univ, hcard_bases, smul_eq_mul, mul_one]
    -- On `base0`, the `q - 1` points `x ≠ nbr₀ k` have distinct `val0` outputs, so `a` appears 0 or 1 times!
    have hbase0_inj : ∀ x₁ x₂ : S, x₁ ≠ nbr₀ k → x₂ ≠ nbr₀ k →
        val0 v (Function.update nbr₀ k x₁) = val0 v (Function.update nbr₀ k x₂) → x₁ = x₂ := by
      intro x₁ x₂ hx1 hx2 h12
      by_contra hne12
      have hne_n1 : Function.update nbr₀ k x₁ ≠ nbr₀ := fun h => hx1 (by simpa using congrFun h k)
      have hne_n2 : Function.update nbr₀ k x₂ ≠ nbr₀ := fun h => hx2 (by simpa using congrFun h k)
      exact htwo_full_ne v k nbr₀ x₁ x₂ hne12
        (hmissing_full v nbr₀ hmiss _ hne_n1) (hmissing_full v nbr₀ hmiss _ hne_n2) h12
    have hfilt0 : Finset.univ.filter (fun x : S => mkLine base0 x ≠ nbr₀ ∧ val0 v (mkLine base0 x) = a) =
        Finset.univ.filter (fun x : S => x ≠ nbr₀ k ∧ val0 v (Function.update nbr₀ k x) = a) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmk_base0]
      constructor
      · rintro ⟨hne, hval⟩
        refine ⟨fun hx => hne (by rw [hx, Function.update_eq_self]), hval⟩
      · rintro ⟨hx, hval⟩
        exact ⟨fun h => hx (by simpa using congrFun h k), hval⟩
    rw [hfilt0]
    have hq4_pos : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q hq_pos
    split_ifs with hex
    · rcases hex with ⟨xa, hxa_ne, hxa_val⟩
      have hsing : Finset.univ.filter (fun x : S => x ≠ nbr₀ k ∧ val0 v (Function.update nbr₀ k x) = a) = {xa} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨hx, hval⟩ => hbase0_inj x xa hx hxa_ne (hval.trans hxa_val.symm),
          fun h => by subst h; exact ⟨hxa_ne, hxa_val⟩⟩
      rw [hsing, Finset.card_singleton]; omega
    · have hemp : Finset.univ.filter (fun x : S => x ≠ nbr₀ k ∧ val0 v (Function.update nbr₀ k x) = a) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hx; exact hex ⟨x, hx⟩
      rw [hemp, Finset.card_empty, zero_add]
  -- For any missing input `nbr₀` at `v`, there exists a symbol `a₀` missing from line `(0, nbr₀)`,
  -- which is independent of `k` since it is characterized by count `q^4 - 1` among `nbr ≠ nbr₀`!
  have hmissing_sym_ex : ∀ (v : Fin 16) (nbr₀ : Fin 5 → S), ¬ (fib v nbr₀).Nonempty →
      ∃ a₀ : S, (Finset.univ.filter (fun nbr : Fin 5 → S => nbr ≠ nbr₀ ∧ val0 v nbr = a₀)).card = q ^ 4 - 1 := by
    intro v nbr₀ hmiss
    let img := (Finset.univ.erase (nbr₀ 0)).image (fun x : S => val0 v (Function.update nbr₀ 0 x))
    have hlt : img.card < (Finset.univ : Finset S).card := by
      calc img.card ≤ (Finset.univ.erase (nbr₀ 0)).card := Finset.card_image_le
        _ = q - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        _ < q := by omega
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨a₀, ?_⟩
    rw [hmissing_line_count v nbr₀ hmiss 0 a₀]
    have hno : ¬ ∃ x : S, x ≠ nbr₀ 0 ∧ val0 v (Function.update nbr₀ 0 x) = a₀ := by
      rintro ⟨x, hxne, hval⟩
      exact ha₀ (Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxne, Finset.mem_univ x⟩, hval⟩)
    simp [hno]
  -- Define the completed local decoder `f : Fin 16 → (Fin 5 → S) → S`!
  let f : Fin 16 → (Fin 5 → S) → S := fun v nbr =>
    if h : (fib v nbr).Nonempty then val0 v nbr
    else (hmissing_sym_ex v nbr h).choose
  have hf_occ : ∀ (v : Fin 16) (nbr : Fin 5 → S), (fib v nbr).Nonempty → f v nbr = val0 v nbr := by
    intro v nbr hne; simp [f, hne]
  have hf_rec : ∀ c ∈ C, ∀ v : Fin 16, f v (fun k => c (xor16 v (clebschStep k))) = c v := by
    intro c hc v
    have hne : (fib v (fun k => c (xor16 v (clebschStep k)))).Nonempty :=
      ⟨c, Finset.mem_filter.mpr ⟨hc, fun _ => rfl⟩⟩
    rw [hf_occ v _ hne, hval0_eq v c hc]
  -- Every vertex with a missing input is completed to a QUASIGROUP (`IsQuasigroupOp (f v)`)!
  have hmissing_is_q : ∀ (v : Fin 16) (nbr₀ : Fin 5 → S), ¬ (fib v nbr₀).Nonempty →
      IsQuasigroupOp (f v) := by
    intro v nbr₀ hmiss k ctx
    refine Finite.injective_iff_bijective.mp (fun x₁ x₂ h12 => ?_)
    by_contra hne12
    by_cases h1 : Function.update ctx k x₁ = nbr₀
    · have h2 : Function.update ctx k x₂ ≠ nbr₀ := by
        intro h2eq
        have hx1 : x₁ = nbr₀ k := by simpa using congrFun h1 k
        have hx2 : x₂ = nbr₀ k := by simpa using congrFun h2eq k
        exact hne12 (hx1.trans hx2.symm)
      have hne2 : (fib v (Function.update ctx k x₂)).Nonempty :=
        Finset.card_pos.mp (by rw [hmissing_full v nbr₀ hmiss _ h2]; omega)
      rw [h1, hf_occ v _ hne2] at h12
      simp only [f, hmiss, ↓reduceDIte] at h12
      -- `a₀ := f v nbr₀` has count `q^4 - 1`, yet occurs on `base0` at `x₂ ≠ nbr₀ k`!
      have hcnt := (hmissing_sym_ex v nbr₀ hmiss).choose_spec
      rw [hmissing_line_count v nbr₀ hmiss k _] at hcnt
      have hx2_eq : Function.update ctx k x₂ = Function.update nbr₀ k x₂ := by
        rw [← h1]; funext j; by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk]
      have hx2_ne : x₂ ≠ nbr₀ k := fun h => h2 (by rw [hx2_eq, h, Function.update_eq_self])
      have hex : ∃ x : S, x ≠ nbr₀ k ∧
          val0 v (Function.update nbr₀ k x) = (hmissing_sym_ex v nbr₀ hmiss).choose :=
        ⟨x₂, hx2_ne, by rw [← hx2_eq, h12]⟩
      simp only [hex, ↓reduceIte] at hcnt
      have hq4_pos : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q hq_pos
      omega
    · by_cases h2 : Function.update ctx k x₂ = nbr₀
      · have hne1 : (fib v (Function.update ctx k x₁)).Nonempty :=
          Finset.card_pos.mp (by rw [hmissing_full v nbr₀ hmiss _ h1]; omega)
        rw [h2, hf_occ v _ hne1] at h12
        simp only [f, hmiss, ↓reduceDIte] at h12
        have hcnt := (hmissing_sym_ex v nbr₀ hmiss).choose_spec
        rw [hmissing_line_count v nbr₀ hmiss k _] at hcnt
        have hx1_eq : Function.update ctx k x₁ = Function.update nbr₀ k x₁ := by
          rw [← h2]; funext j; by_cases hjk : j = k
          · subst hjk; simp
          · simp [hjk]
        have hx1_ne : x₁ ≠ nbr₀ k := fun h => h1 (by rw [hx1_eq, h, Function.update_eq_self])
        have hex : ∃ x : S, x ≠ nbr₀ k ∧
            val0 v (Function.update nbr₀ k x) = (hmissing_sym_ex v nbr₀ hmiss).choose :=
          ⟨x₁, hx1_ne, by rw [← hx1_eq, h12]⟩
        simp only [hex, ↓reduceIte] at hcnt
        have hq4_pos : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q hq_pos
        omega
      · have hm1 := hmissing_full v nbr₀ hmiss _ h1
        have hm2 := hmissing_full v nbr₀ hmiss _ h2
        have hne1 : (fib v (Function.update ctx k x₁)).Nonempty := Finset.card_pos.mp (by omega)
        have hne2 : (fib v (Function.update ctx k x₂)).Nonempty := Finset.card_pos.mp (by omega)
        rw [hf_occ v _ hne1, hf_occ v _ hne2] at h12
        exact htwo_full_ne v k ctx x₁ x₂ hne12 hm1 hm2 h12
  -- Step 3: Balanced full-support tables MUST be quasigroups (`2(2 - √2) > 1`, works at `t = m`!).
  have hbalanced_is_q : ∀ v : Fin 16,
      (∀ nbr : Fin 5 → S, (fib v nbr).Nonempty) →
      (∀ a : S, (Finset.univ.filter (fun nbr : Fin 5 → S => f v nbr = a)).card = q ^ 4) →
      IsQuasigroupOp (f v) := by
    intro v hfull hbal k ctx0
    have hline_def : ∀ ctx : Fin 5 → S,
        ¬ Function.Injective (fun x : S => f v (Function.update ctx k x)) →
        (m : ℝ) / 2 < ∑ x : S, ((m - (fib v (Function.update ctx k x)).card : ℕ) : ℝ) := by
      intro ctx hnotinj
      rw [Function.Injective] at hnotinj; push Not at hnotinj
      rcases hnotinj with ⟨x1, x2, hfa, hx12⟩
      let a := f v (Function.update ctx k x1)
      let K := Finset.univ.filter (fun x : S => f v (Function.update ctx k x) = a)
      have hK_ge2 : 2 ≤ K.card := by
        have hsub : ({x1, x2} : Finset S) ⊆ K := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          · rw [Finset.mem_singleton.mp hx2]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfa.symm⟩
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair hx12] at this
      have hK_sub : K ⊆ Finset.univ.filter
          (fun x : S => ∃ c ∈ fib v (Function.update ctx k x), c v = a) := by
        intro x hx
        have hfx : f v (Function.update ctx k x) = a := (Finset.mem_filter.mp hx).2
        rw [Finset.mem_filter]
        obtain ⟨c, hc⟩ := hfull (Function.update ctx k x)
        refine ⟨Finset.mem_univ _, c, hc, ?_⟩
        have h1 := hf_rec c (Finset.mem_filter.mp hc).1 v
        have harg : (fun j => c (xor16 v (clebschStep j))) = Function.update ctx k x :=
          funext (Finset.mem_filter.mp hc).2
        rw [harg, hfx] at h1
        exact h1.symm
      have hsum_sq_le : ∑ x ∈ K, ((fib v (Function.update ctx k x)).card : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hK_sub (fun _ _ _ => sq_nonneg _)).trans
          (hquad_line v k ctx a)
      let S1 : ℝ := ∑ x ∈ K, ((fib v (Function.update ctx k x)).card : ℝ)
      have hcs : S1 ^ 2 ≤ (K.card : ℝ) * ∑ x ∈ K, ((fib v (Function.update ctx k x)).card : ℝ) ^ 2 := by
        simpa [S1] using Finset.sum_mul_sq_le_sq_mul_sq K (fun _ => (1 : ℝ))
          (fun x => ((fib v (Function.update ctx k x)).card : ℝ))
      have hS1_sq : S1 ^ 2 ≤ (K.card : ℝ) * (m : ℝ) ^ 2 :=
        hcs.trans (mul_le_mul_of_nonneg_left hsum_sq_le (Nat.cast_nonneg _))
      have hK_real : (2 : ℝ) ≤ (K.card : ℝ) := by exact_mod_cast hK_ge2
      have hdef_K : (m : ℝ) / 2 < (K.card : ℝ) * (m : ℝ) - S1 := by
        by_contra hle; push Not at hle
        have hge : ((K.card : ℝ) - 1 / 2) * (m : ℝ) ≤ S1 := by linarith
        have hpos_k : 0 ≤ ((K.card : ℝ) - 1 / 2) * (m : ℝ) := by nlinarith
        have hsq_ge : (((K.card : ℝ) - 1 / 2) * (m : ℝ)) ^ 2 ≤ S1 ^ 2 := by nlinarith
        nlinarith [sq_nonneg ((K.card : ℝ) - 1), hS1_sq]
      have hdef_eq : ∑ x ∈ K, ((m - (fib v (Function.update ctx k x)).card : ℕ) : ℝ) =
          (K.card : ℝ) * (m : ℝ) - S1 := by
        have hcast : ∀ x ∈ K, ((m - (fib v (Function.update ctx k x)).card : ℕ) : ℝ) =
            (m : ℝ) - ((fib v (Function.update ctx k x)).card : ℝ) :=
          fun x _ => Nat.cast_sub (hfib_le v _)
        rw [Finset.sum_congr rfl hcast, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      calc (m : ℝ) / 2
          < ∑ x ∈ K, ((m - (fib v (Function.update ctx k x)).card : ℕ) : ℝ) := by rw [hdef_eq]; exact hdef_K
        _ ≤ ∑ x : S, ((m - (fib v (Function.update ctx k x)).card : ℕ) : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
    have hinj : Function.Injective (fun x : S => f v (Function.update ctx0 k x)) := by
      by_contra hnotinj
      have hnotinj' := hnotinj; rw [Function.Injective] at hnotinj'; push Not at hnotinj'
      rcases hnotinj' with ⟨x1, x2, hfa, hx12⟩
      let a := f v (Function.update ctx0 k x1)
      let mkLine : (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S) → S → (Fin 5 → S) :=
        fun base x j => if hjk : j = k then x else base ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩⟩
      let base0 : ∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S := fun ⟨j, _⟩ => ctx0 j
      have hmk0 : ∀ x : S, mkLine base0 x = Function.update ctx0 k x := by
        intro x; funext j; by_cases hjk : j = k
        · subst hjk; simp [mkLine]
        · simp [mkLine, base0, hjk]
      let cnt : (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S) → ℕ := fun base =>
        (Finset.univ.filter (fun x : S => f v (mkLine base x) = a)).card
      have hcard_bases : Fintype.card (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S) = q ^ 4 := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
          Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      have hsum_cnt : ∑ base : (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S), cnt base = q ^ 4 := by
        rw [← hbal a]
        let e : (Fin 5 → S) ≃ ((∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S) × S) :=
          { toFun := fun nbr => (fun ⟨j, _⟩ => nbr j, nbr k)
            invFun := fun p => mkLine p.1 p.2
            left_inv := fun nbr => by
              funext j; by_cases hjk : j = k
              · subst hjk; simp [mkLine]
              · simp [mkLine, hjk]
            right_inv := fun ⟨base, x⟩ => by
              apply Prod.ext
              · funext ⟨j, hj⟩; simp [mkLine, (Finset.mem_erase.mp hj).1]
              · simp [mkLine] }
        have h1 : (Finset.univ.filter (fun nbr : Fin 5 → S => f v nbr = a)).card =
            (Finset.univ.filter (fun p : (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S) × S =>
              f v (mkLine p.1 p.2) = a)).card := by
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
        rw [h1, Finset.card_filter, Fintype.sum_prod_type]
        exact (Finset.sum_congr rfl (fun base _ => (Finset.card_filter _ _).symm)).symm
      have hcnt0 : 2 ≤ cnt base0 := by
        have hsub : ({x1, x2} : Finset S) ⊆ Finset.univ.filter (fun x : S => f v (mkLine base0 x) = a) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmk0]⟩
          · rw [Finset.mem_singleton.mp hx2]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmk0]; exact hfa.symm⟩
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair hx12] at this
      have hex_base1 : ∃ base1 : (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S),
          base1 ≠ base0 ∧ cnt base1 = 0 := by
        by_contra hall; push Not at hall
        have hge1 : ∀ base, base ≠ base0 → 1 ≤ cnt base := fun base hb => Nat.pos_of_ne_zero (hall base hb)
        have hgt : Fintype.card (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S) <
            ∑ base : (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S), cnt base := by
          rw [← Finset.add_sum_erase Finset.univ cnt (Finset.mem_univ base0)]
          have hrest : (Finset.univ.erase base0).card ≤ ∑ base ∈ Finset.univ.erase base0, cnt base := by
            calc (Finset.univ.erase base0).card
                = ∑ _base ∈ Finset.univ.erase base0, 1 := by simp
              _ ≤ ∑ base ∈ Finset.univ.erase base0, cnt base :=
                  Finset.sum_le_sum (fun base hb => hge1 base (Finset.mem_erase.mp hb).1)
          rw [Finset.card_erase_of_mem (Finset.mem_univ base0), Finset.card_univ] at hrest
          have hpos_b : 1 ≤ Fintype.card (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S) :=
            Fintype.card_pos_iff.mpr ⟨base0⟩
          omega
        omega
      rcases hex_base1 with ⟨base1, hne10, hcnt1⟩
      let ctx1 : Fin 5 → S := mkLine base1 x1
      have hmk1 : ∀ x : S, mkLine base1 x = Function.update ctx1 k x := by
        intro x; funext j; by_cases hjk : j = k
        · subst hjk; simp [mkLine]
        · simp [mkLine, ctx1, hjk]
      have hnotinj1 : ¬ Function.Injective (fun x : S => f v (Function.update ctx1 k x)) := by
        intro hinj1
        obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hinj1) a
        have hxmem : x ∈ Finset.univ.filter (fun y : S => f v (mkLine base1 y) = a) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmk1]; exact hx⟩
        have hpos : 0 < cnt base1 := Finset.card_pos.mpr ⟨x, hxmem⟩
        omega
      have hd0 := hline_def ctx0 hnotinj
      have hd1 := hline_def ctx1 hnotinj1
      let A0 : Finset (Fin 5 → S) := Finset.univ.image (mkLine base0)
      let A1 : Finset (Fin 5 → S) := Finset.univ.image (mkLine base1)
      have hdisj : Disjoint A0 A1 := by
        rw [Finset.disjoint_left]
        intro nbr hn0 hn1
        rcases Finset.mem_image.mp hn0 with ⟨y0, _, rfl⟩
        rcases Finset.mem_image.mp hn1 with ⟨y1, _, heq⟩
        apply hne10; funext ⟨j, hj⟩
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        have h1 := congrFun heq j
        simpa [mkLine, hjk] using h1
      have hmk_inj : ∀ base, Function.Injective (mkLine base) := fun base y1 y2 h => by
        simpa [mkLine] using congrFun h k
      have hsum_A0 : ∑ nbr ∈ A0, ((m - (fib v nbr).card : ℕ) : ℝ) =
          ∑ x : S, ((m - (fib v (Function.update ctx0 k x)).card : ℕ) : ℝ) := by
        rw [Finset.sum_image (fun _ _ _ _ h => hmk_inj base0 h)]
        exact Finset.sum_congr rfl (fun x _ => by rw [hmk0 x])
      have hsum_A1 : ∑ nbr ∈ A1, ((m - (fib v nbr).card : ℕ) : ℝ) =
          ∑ x : S, ((m - (fib v (Function.update ctx1 k x)).card : ℕ) : ℝ) := by
        rw [Finset.sum_image (fun _ _ _ _ h => hmk_inj base1 h)]
        exact Finset.sum_congr rfl (fun x _ => by rw [hmk1 x])
      have hsum_le_m : (∑ nbr ∈ A0, ((m - (fib v nbr).card : ℕ) : ℝ)) +
          (∑ nbr ∈ A1, ((m - (fib v nbr).card : ℕ) : ℝ)) ≤ (m : ℝ) := by
        rw [← Finset.sum_union hdisj]
        have hle := Finset.sum_le_univ_sum_of_nonneg (s := A0 ∪ A1)
          (f := fun nbr : Fin 5 → S => ((m - (fib v nbr).card : ℕ) : ℝ))
          (fun _ => Nat.cast_nonneg _)
        have htot : ∑ nbr : Fin 5 → S, ((m - (fib v nbr).card : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast hsum_def v
        rwa [htot] at hle
      linarith
    exact Finite.injective_iff_bijective.mp hinj
  -- Step 4: Defective vertices are independent (`clebsch.tex` lines 127–139).
  have hdefective_indep : ∀ v : Fin 16, ¬ IsQuasigroupOp (f v) →
      (∀ nbr : Fin 5 → S, (fib v nbr).Nonempty) ∧
      (∃ a : S, (Finset.univ.filter (fun nbr : Fin 5 → S => f v nbr = a)).card ≠ q ^ 4) ∧
      (∀ u : Fin 16, clebschAdj u v → IsQuasigroupOp (f u)) := by
    intro v hdef
    have hfull : ∀ nbr : Fin 5 → S, (fib v nbr).Nonempty := by
      intro nbr; by_contra hmiss; exact hdef (hmissing_is_q v nbr hmiss)
    have hunbal : ∃ a : S, (Finset.univ.filter (fun nbr : Fin 5 → S => f v nbr = a)).card ≠ q ^ 4 := by
      by_contra hbal; push Not at hbal; exact hdef (hbalanced_is_q v hfull hbal)
    refine ⟨hfull, hunbal, ?_⟩
    -- For every symbol `a` and every neighbor `u = xor16 v (clebschStep k)`, relate `Ca` to fibers at `u` and `v`.
    let Ba : S → Finset (Fin 5 → S) := fun a => Finset.univ.filter (fun nbr : Fin 5 → S => f v nbr = a)
    let Ca : S → Finset (Fin 16 → S) := fun a => C.filter (fun c => c v = a)
    have hCa_eq_u : ∀ (k : Fin 5) (a : S),
        (Ca a).card = ∑ nbr ∈ Finset.univ.filter (fun nbr : Fin 5 → S => nbr k = a),
          (fib (xor16 v (clebschStep k)) nbr).card := by
      intro k a
      let u := xor16 v (clebschStep k)
      have huv : xor16 u (clebschStep k) = v := xor16_cancel_right v (clebschStep k)
      let Tu := Finset.univ.filter (fun nbr : Fin 5 → S => nbr k = a)
      have h1 := Finset.card_eq_sum_card_fiberwise (s := Ca a) (t := Tu)
        (f := fun c (j : Fin 5) => c (xor16 u (clebschStep j))) (fun c hc => by
          simp only [Finset.mem_coe, Tu, Finset.mem_filter, huv]
          exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)
      rw [h1]
      refine Finset.sum_congr rfl (fun nbr hnbr => ?_)
      congr 1; ext c
      simp only [Ca, fib, Finset.mem_filter, funext_iff]
      constructor
      · rintro ⟨⟨hcC, _⟩, hcn⟩; exact ⟨hcC, hcn⟩
      · rintro ⟨hcC, hcn⟩
        have hva : c v = a := by rw [← huv, hcn k]; exact (Finset.mem_filter.mp hnbr).2
        exact ⟨⟨hcC, hva⟩, hcn⟩
    have hTu_card : ∀ (k : Fin 5) (a : S),
        (Finset.univ.filter (fun nbr : Fin 5 → S => nbr k = a)).card = q ^ 4 := by
      intro k a
      let e : {nbr : Fin 5 → S // nbr k = a} ≃ (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S) :=
        { toFun := fun p ⟨j, _⟩ => p.1 j
          invFun := fun g => ⟨fun j =>
            if hjk : j = k then a else g ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩⟩, by simp⟩
          left_inv := fun ⟨nbr, hnbr⟩ => by
            apply Subtype.ext; funext j; by_cases hjk : j = k
            · subst hjk; simp [hnbr]
            · simp [hjk]
          right_inv := fun g => by funext ⟨j, hj⟩; simp [(Finset.mem_erase.mp hj).1] }
      rw [show (Finset.univ.filter (fun nbr : Fin 5 → S => nbr k = a)).card =
          Fintype.card {nbr : Fin 5 → S // nbr k = a} from (Fintype.card_subtype _).symm,
        Fintype.card_congr e, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    have hCa_le : ∀ a : S, (Ca a).card ≤ q ^ 4 * m := by
      intro a
      rw [hCa_eq_u 0 a]
      calc ∑ nbr ∈ Finset.univ.filter (fun nbr : Fin 5 → S => nbr 0 = a),
              (fib (xor16 v (clebschStep 0)) nbr).card
          ≤ ∑ _nbr ∈ Finset.univ.filter (fun nbr : Fin 5 → S => nbr 0 = a), m :=
            Finset.sum_le_sum (fun nbr _ => hfib_le _ nbr)
        _ = q ^ 4 * m := by rw [Finset.sum_const, hTu_card 0 a, smul_eq_mul]
    have hCa_eq_v : ∀ a : S, (Ca a).card = ∑ nbr ∈ Ba a, (fib v nbr).card := by
      intro a
      have h1 := Finset.card_eq_sum_card_fiberwise (s := Ca a) (t := Ba a)
        (f := fun c (j : Fin 5) => c (xor16 v (clebschStep j))) (fun c hc => by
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
          have hfun : (fun j : Fin 5 => c (xor16 v (clebschStep j))) = nbr := funext hcn
          rw [hfun]; exact (Finset.mem_filter.mp hnbr).2
        exact ⟨⟨hcC, hfv⟩, hcn⟩
    have hadd_Ba : ∀ a : S, (∑ nbr ∈ Ba a, (m - (fib v nbr).card)) + (Ca a).card = (Ba a).card * m := by
      intro a
      rw [hCa_eq_v a, ← Finset.sum_add_distrib]
      have h1 : ∀ nbr ∈ Ba a, (m - (fib v nbr).card) + (fib v nbr).card = m :=
        fun nbr _ => Nat.sub_add_cancel (hfib_le v nbr)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    have hBa_le : ∀ a : S, (Ba a).card ≤ q ^ 4 + 1 := by
      intro a
      have hdef_Ba : ∑ nbr ∈ Ba a, (m - (fib v nbr).card) ≤ m :=
        (Finset.sum_le_sum_of_subset (Finset.subset_univ (Ba a))).trans (le_of_eq (hsum_def v))
      have hmul : (Ba a).card * m ≤ (q ^ 4 + 1) * m := by nlinarith [hadd_Ba a, hCa_le a, hdef_Ba]
      exact Nat.le_of_mul_le_mul_right hmul hm_pos
    -- Since `f v` is unbalanced and `∑_a |Ba a| = q^5 = ∑_a q^4`, SOME `a₁` has `|Ba a₁| = q^4 + 1`!
    have hsum_Ba : ∑ a : S, (Ba a).card = q ^ 5 := by
      have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin 5 → S)))
        (t := (Finset.univ : Finset S)) (f := f v) (fun _ _ => Finset.mem_univ _)
      rw [← h1, Finset.card_univ, hcard_nbr]
    have hex_a1 : ∃ a₁ : S, (Ba a₁).card = q ^ 4 + 1 := by
      by_contra hnone; push Not at hnone
      have hle4 : ∀ a : S, (Ba a).card ≤ q ^ 4 := fun a => by have := hBa_le a; have := hnone a; omega
      rcases hunbal with ⟨b, hb⟩
      have hlt : (Ba b).card < q ^ 4 := lt_of_le_of_ne (hle4 b) hb
      have hsum_lt : ∑ a : S, (Ba a).card < ∑ _a : S, q ^ 4 :=
        Finset.sum_lt_sum (fun a _ => hle4 a) ⟨b, Finset.mem_univ b, hlt⟩
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hsum_Ba] at hsum_lt
      have hpow5 : q * q ^ 4 = q ^ 5 := by ring
      dsimp only [q] at hsum_lt hpow5
      omega
    rcases hex_a1 with ⟨a₁, ha1⟩
    -- All deficit at `v` lies in `Ba a₁`, so `Ca a₁ = q^4 * m` and EVERY `nbr ∉ Ba a₁` has fiber size `m`!
    have hdef_a1 : ∑ nbr ∈ Ba a₁, (m - (fib v nbr).card) = m ∧ (Ca a₁).card = q ^ 4 * m := by
      have h1 := hadd_Ba a₁
      rw [ha1] at h1
      have hdef_le : ∑ nbr ∈ Ba a₁, (m - (fib v nbr).card) ≤ m :=
        (Finset.sum_le_sum_of_subset (Finset.subset_univ (Ba a₁))).trans (le_of_eq (hsum_def v))
      have hCa_le1 := hCa_le a₁
      constructor <;> nlinarith
    have hfull_outside_a1 : ∀ nbr : Fin 5 → S, f v nbr ≠ a₁ → (fib v nbr).card = m := by
      intro nbr hne
      have hnotmem : nbr ∉ Ba a₁ := fun h => hne (Finset.mem_filter.mp h).2
      have hsplit : (∑ x ∈ Ba a₁, (m - (fib v x).card)) +
          (∑ x ∈ Finset.univ \ Ba a₁, (m - (fib v x).card)) = m := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        exact hsum_def v
      rw [hdef_a1.1] at hsplit
      have hzero : ∑ x ∈ Finset.univ \ Ba a₁, (m - (fib v x).card) = 0 := by omega
      have hterm := (Finset.sum_eq_zero_iff.mp hzero) nbr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotmem⟩)
      have hle := hfib_le v nbr
      omega
    -- For every `a ≠ a₁`, `Ca a = (Ba a).card * m`, so `(Ba a).card ≤ q^4`!
    have hCa_other : ∀ a : S, a ≠ a₁ → (Ca a).card = (Ba a).card * m := by
      intro a ha
      rw [hCa_eq_v a]
      have h1 : ∀ nbr ∈ Ba a, (fib v nbr).card = m := fun nbr hnbr =>
        hfull_outside_a1 nbr (by rw [(Finset.mem_filter.mp hnbr).2]; exact ha)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    have hBa_other_le : ∀ a : S, a ≠ a₁ → (Ba a).card ≤ q ^ 4 := by
      intro a ha
      have h1 := hCa_le a
      rw [hCa_other a ha] at h1
      exact Nat.le_of_mul_le_mul_right h1 hm_pos
    -- Since `∑_{a ≠ a₁} (q^4 - |Ba a|) = 1`, there is a UNIQUE `z ≠ a₁` with `|Ba z| < q^4`!
    have hsum_diff : ∑ a ∈ Finset.univ.erase a₁, (q ^ 4 - (Ba a).card) = 1 := by
      have h1 : (∑ a ∈ Finset.univ.erase a₁, (q ^ 4 - (Ba a).card)) +
          (∑ a ∈ Finset.univ.erase a₁, (Ba a).card) = (q - 1) * q ^ 4 := by
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ a ∈ Finset.univ.erase a₁, (q ^ 4 - (Ba a).card) + (Ba a).card = q ^ 4 :=
          fun a ha => Nat.sub_add_cancel (hBa_other_le a (Finset.mem_erase.mp ha).1)
        rw [Finset.sum_congr rfl hpt, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ a₁), Finset.card_univ, smul_eq_mul]
      have h2 := hsum_Ba
      rw [← Finset.add_sum_erase Finset.univ (fun a => (Ba a).card) (Finset.mem_univ a₁), ha1] at h2
      have hq5_eq : (q - 1) * q ^ 4 + q ^ 4 = q ^ 5 := by
        have hq4 : 1 ≤ q := hq_pos
        zify [hq4]; ring
      omega
    have hex_z : ∃ z : S, z ≠ a₁ ∧ ∀ a : S, a ≠ z → (Ca a).card = q ^ 4 * m := by
      have hpos_sum : 0 < ∑ a ∈ Finset.univ.erase a₁, (q ^ 4 - (Ba a).card) := by omega
      obtain ⟨z, hz_mem, hz_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos_sum)
      refine ⟨z, (Finset.mem_erase.mp hz_mem).1, fun a haz => ?_⟩
      by_cases ha1' : a = a₁
      · rw [ha1']; exact hdef_a1.2
      · have hsplit := hsum_diff
        rw [← Finset.add_sum_erase (Finset.univ.erase a₁) _ hz_mem] at hsplit
        have hrest0 : ∑ x ∈ (Finset.univ.erase a₁).erase z, (q ^ 4 - (Ba x).card) = 0 := by omega
        have hterm0 := (Finset.sum_eq_zero_iff.mp hrest0) a
          (Finset.mem_erase.mpr ⟨haz, Finset.mem_erase.mpr ⟨ha1', Finset.mem_univ a⟩⟩)
        have hle := hBa_other_le a ha1'
        have hBa_eq : (Ba a).card = q ^ 4 := by omega
        rw [hCa_other a ha1', hBa_eq]
    rcases hex_z with ⟨z, _, hCa_full⟩
    -- Now prove EVERY neighbor `u` of `v` is nondefective (`IsQuasigroupOp (f u)`)!
    intro u huv
    by_cases hu_full : ∀ nbr : Fin 5 → S, (fib u nbr).Nonempty
    · rcases (clebschAdj_iff_exists_step v u).mp huv with ⟨k, rfl⟩
      -- Every `nbr` at `u` with `nbr k ≠ z` has full fiber size `m`!
      have hu_fib_full : ∀ nbr : Fin 5 → S, nbr k ≠ z → (fib (xor16 v (clebschStep k)) nbr).card = m := by
        intro nbr hnk
        let a := nbr k
        have hsum_u := hCa_eq_u k a
        rw [hCa_full a hnk] at hsum_u
        let Tu := Finset.univ.filter (fun x : Fin 5 → S => x k = a)
        have hdef_u : ∑ x ∈ Tu, (m - (fib (xor16 v (clebschStep k)) x).card) = 0 := by
          have hadd : (∑ x ∈ Tu, (m - (fib (xor16 v (clebschStep k)) x).card)) +
              (∑ x ∈ Tu, (fib (xor16 v (clebschStep k)) x).card) = q ^ 4 * m := by
            rw [← Finset.sum_add_distrib]
            have hpt : ∀ x ∈ Tu, (m - (fib (xor16 v (clebschStep k)) x).card) +
                (fib (xor16 v (clebschStep k)) x).card = m :=
              fun x _ => Nat.sub_add_cancel (hfib_le _ x)
            rw [Finset.sum_congr rfl hpt, Finset.sum_const, hTu_card k a, smul_eq_mul]
          rw [← hsum_u] at hadd; omega
        have hterm := (Finset.sum_eq_zero_iff.mp hdef_u) nbr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        have hle := hfib_le (xor16 v (clebschStep k)) nbr
        omega
      -- Therefore EVERY line at `u` varying direction `k` is injective, hence bijective!
      have hu_line_bij : ∀ ctx : Fin 5 → S,
          Function.Bijective (fun x : S => f (xor16 v (clebschStep k)) (Function.update ctx k x)) := by
        intro ctx
        refine Finite.injective_iff_bijective.mp (fun x₁ x₂ h12 => ?_)
        by_contra hne12
        -- At least one of `x₁, x₂` is `≠ z`, so its fiber has size `m`, while the other has size `≥ 1`!
        let a := f (xor16 v (clebschStep k)) (Function.update ctx k x₁)
        have hmem_k : ∀ x : S, f (xor16 v (clebschStep k)) (Function.update ctx k x) = a →
            x ∈ Finset.univ.filter (fun y : S =>
              ∃ c ∈ fib (xor16 v (clebschStep k)) (Function.update ctx k y), c (xor16 v (clebschStep k)) = a) := by
          intro x hfx
          rw [Finset.mem_filter]
          obtain ⟨c, hc⟩ := hu_full (Function.update ctx k x)
          refine ⟨Finset.mem_univ _, c, hc, ?_⟩
          have h1 := hf_rec c (Finset.mem_filter.mp hc).1 (xor16 v (clebschStep k))
          have harg : (fun j => c (xor16 (xor16 v (clebschStep k)) (clebschStep j))) =
              Function.update ctx k x := funext (Finset.mem_filter.mp hc).2
          rw [harg, hfx] at h1; exact h1.symm
        have hsub : ({x₁, x₂} : Finset S) ⊆ Finset.univ.filter (fun y : S =>
            ∃ c ∈ fib (xor16 v (clebschStep k)) (Function.update ctx k y), c (xor16 v (clebschStep k)) = a) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact hmem_k x rfl
          · rw [Finset.mem_singleton.mp hx2]; exact hmem_k x₂ h12.symm
        have hsum_le := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
          (hquad_line (xor16 v (clebschStep k)) k ctx a)
        rw [Finset.sum_pair hne12] at hsum_le
        have hpos1 : (1 : ℝ) ≤ ((fib (xor16 v (clebschStep k)) (Function.update ctx k x₁)).card : ℝ) := by
          exact_mod_cast (hu_full (Function.update ctx k x₁)).card_pos
        have hpos2 : (1 : ℝ) ≤ ((fib (xor16 v (clebschStep k)) (Function.update ctx k x₂)).card : ℝ) := by
          exact_mod_cast (hu_full (Function.update ctx k x₂)).card_pos
        by_cases hx1z : x₁ = z
        · have hx2z : x₂ ≠ z := fun h => hne12 (hx1z.trans h.symm)
          have hm2 : (fib (xor16 v (clebschStep k)) (Function.update ctx k x₂)).card = m :=
            hu_fib_full _ (by simp [hx2z])
          rw [hm2] at hsum_le; nlinarith
        · have hm1 : (fib (xor16 v (clebschStep k)) (Function.update ctx k x₁)).card = m :=
            hu_fib_full _ (by simp [hx1z])
          rw [hm1] at hsum_le; nlinarith
      -- Every line in direction `k` is bijective, so `f u` is balanced, hence a quasigroup!
      refine hbalanced_is_q (xor16 v (clebschStep k)) hu_full (fun a => ?_)
      let mkLine : (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S) → S → (Fin 5 → S) :=
        fun base x j => if hjk : j = k then x else base ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩⟩
      let e : (Fin 5 → S) ≃ ((∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S) × S) :=
        { toFun := fun nbr => (fun ⟨j, _⟩ => nbr j, nbr k)
          invFun := fun p => mkLine p.1 p.2
          left_inv := fun nbr => by
            funext j; by_cases hjk : j = k
            · subst hjk; simp [mkLine]
            · simp [mkLine, hjk]
          right_inv := fun ⟨base, x⟩ => by
            apply Prod.ext
            · funext ⟨j, hj⟩; simp [mkLine, (Finset.mem_erase.mp hj).1]
            · simp [mkLine] }
      have h1 : (Finset.univ.filter (fun nbr : Fin 5 → S => f (xor16 v (clebschStep k)) nbr = a)).card =
          ∑ base : (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S),
            (Finset.univ.filter (fun x : S => f (xor16 v (clebschStep k)) (mkLine base x) = a)).card := by
        have hbij : (Finset.univ.filter (fun nbr : Fin 5 → S => f (xor16 v (clebschStep k)) nbr = a)).card =
            (Finset.univ.filter (fun p : (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S) × S =>
              f (xor16 v (clebschStep k)) (mkLine p.1 p.2) = a)).card := by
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
        rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl (fun base _ => (Finset.card_filter _ _).symm)
      rw [h1]
      have hterm : ∀ base : (∀ _ : ((Finset.univ : Finset (Fin 5)).erase k), S),
          (Finset.univ.filter (fun x : S => f (xor16 v (clebschStep k)) (mkLine base x) = a)).card = 1 := by
        intro base
        let ctx := mkLine base a
        have hmk : ∀ x : S, mkLine base x = Function.update ctx k x := by
          intro x; funext j; by_cases hjk : j = k
          · subst hjk; simp [mkLine]
          · simp [mkLine, ctx, hjk]
        have hbij := hu_line_bij ctx
        obtain ⟨xa, hxa⟩ := hbij.2 a
        have hsing : Finset.univ.filter (fun x : S => f (xor16 v (clebschStep k)) (mkLine base x) = a) = {xa} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hmk]
          exact ⟨fun hx => hbij.1 (hx.trans hxa.symm), fun h => by subst h; exact hxa⟩
        rw [hsing, Finset.card_singleton]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
    · push Not at hu_full
      rcases hu_full with ⟨nbr₀, hmiss⟩
      exact hmissing_is_q u nbr₀ (Finset.not_nonempty_iff_eq_empty.mpr hmiss)
  -- Step 5: Eliminate ALL defective vertices (`clebsch.tex` lines 163–185)!
  have hf_q : ∀ v : Fin 16, IsQuasigroupOp (f v) := by
    intro v
    by_contra hdef
    obtain ⟨hfull_v, hunbal_v, hnbrs_good⟩ := hdefective_indep v hdef
    have hpair_adj := clebsch_pair_disjoint_adj v
    have hex_good_pair : ∃ k1 k2 : Fin 5, k1 ≠ k2 ∧
        IsQuasigroupOp (f (xor16 (xor16 v (clebschStep k1)) (clebschStep k2))) := by
      by_cases h01 : IsQuasigroupOp (f (xor16 (xor16 v (clebschStep 0)) (clebschStep 1)))
      · exact ⟨0, 1, by decide, h01⟩
      · exact ⟨2, 3, by decide, (hdefective_indep _ h01).2.2 _ (clebsch_triangle_free.2.1 _ _ hpair_adj)⟩
    rcases hex_good_pair with ⟨k1, k2, hk12, hgood_w⟩
    exact clebsch_defective_eliminate hS C hcard f hf_rec v hfull_v hunbal_v hnbrs_good k1 k2 hk12 hgood_w
  -- Step 6: Uniqueness of quasigroup completion `f' = f`!
  refine ⟨f, hf_q, hf_rec, fun f' hf'_q hf'_rec => ?_⟩
  funext v nbr
  have hf'_occ : ∀ x : Fin 5 → S, (fib v x).Nonempty → f' v x = f v x := by
    intro x hx
    obtain ⟨c, hc⟩ := hx
    have hcC := (Finset.mem_filter.mp hc).1
    have harg : (fun k => c (xor16 v (clebschStep k))) = x := funext (Finset.mem_filter.mp hc).2
    rw [← harg, hf'_rec c hcC v, hf_rec c hcC v]
  by_cases hne : (fib v nbr).Nonempty
  · exact hf'_occ nbr hne
  · -- `nbr` is the UNIQUE missing input at `v`, so `f' v` and `f v` agree on `update nbr 0 x` for all `x ≠ nbr 0`!
    by_contra hdiff
    obtain ⟨x, hx⟩ := (hf'_q v 0 nbr).2 (f v nbr)
    dsimp only at hx
    by_cases hxn : x = nbr 0
    · rw [hxn, Function.update_eq_self] at hx; exact hdiff hx
    · have hupd_ne : Function.update nbr 0 x ≠ nbr := fun h => hxn (by simpa using congrFun h 0)
      have hocc_x : (fib v (Function.update nbr 0 x)).Nonempty :=
        Finset.card_pos.mp (by rw [hmissing_full v nbr hne _ hupd_ne]; omega)
      have hagree := hf'_occ (Function.update nbr 0 x) hocc_x
      rw [hx] at hagree
      have hself : f v nbr = f v (Function.update nbr 0 (nbr 0)) := by simp
      rw [hself] at hagree
      exact hxn ((hf_q v 0 nbr).1 hagree.symm)

/-- Shared-pair fiber compatibility at exact equality `|C| = |S|^10 - |S|^5` (`clebsch.tex` Lemma 4.4):
using 2 discrepancies per unlike Latin-square pair gives `2 |S|^5 ≤ |holes| = |S|^5`, contradiction! -/
private lemma clebsch_shared_pair_fibers_at_eq
    {S : Type*} [Fintype S] [DecidableEq S]
    (hS : 2 ≤ Fintype.card S)
    (C : Finset (Fin 16 → S))
    (f : Fin 16 → (Fin 5 → S) → S)
    (hf_q : ∀ v : Fin 16, IsQuasigroupOp (f v))
    (hf_rec : ∀ c ∈ C, ∀ v : Fin 16, f v (fun k => c (xor16 v (clebschStep k))) = c v)
    (hcard : C.card = (Fintype.card S) ^ 10 - (Fintype.card S) ^ 5)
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
  let T1 := xor16 O (s 1)
  let T2 := xor16 O (s 2)
  let P := xor16 (xor16 O (s 3)) (s 4)
  let J1 := clebschFrame10 O p 2
  let proj : {c // c ∈ C} → (Fin 10 → S) := fun c i => c.1 (clebschFrame10 O p i)
  have hproj_inj := clebsch_frame_free10_injective C f hf_q hf_rec O p
  let present : Finset (Fin 10 → S) := Finset.univ.image proj
  let holes : Finset (Fin 10 → S) := Finset.univ \ present
  have hholes_card : holes.card = (Fintype.card S) ^ 5 := by
    have hpres : present.card = C.card := by
      rw [Finset.card_image_of_injective _ hproj_inj, Finset.card_univ, Fintype.card_coe]
    have htot : (Finset.univ : Finset (Fin 10 → S)).card = (Fintype.card S) ^ 10 := by
      rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hle5 : (Fintype.card S) ^ 5 ≤ (Fintype.card S) ^ 10 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), htot, hpres, hcard]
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
    have hdis_ge := complete_bipartite_disagree_ge (L := S × S × S) (R := S × S × S) rfl
      partL partR hnot
    let Dis := Finset.univ.filter (fun lr : (S × S × S) × (S × S × S) => partL lr.1 ≠ partR lr.2)
    -- For every `(l, r) ∈ Dis` and `(vy1, vy2) : S × S`, produce TWO distinct holes `(a0, b0)` and `(a0, b1)`!
    have htwo_holes : ∀ (l r : S × S × S), partL l ≠ partR r → ∀ (vy1 vy2 : S),
        ∃ (a0 b0 b1 : S), b1 ≠ b0 ∧
          let vO := l.1; let vJ2 := l.2.1; let vJ1 := l.2.2
          let t1 := r.1; let t2 := r.2.1; let j0 := r.2.2
          let baseT1 : Fin 5 → S := fun k => match (p.symm k).val with
            | 0 => vJ2 | 1 => vO | 2 => j0 | 3 => vO | _ => vy1
          let vx1 := (Equiv.ofBijective _ (hf_q T1 (p 3) baseT1)).symm t1
          let baseT2 : Fin 5 → S := fun k => match (p.symm k).val with
            | 0 => vJ1 | 1 => j0 | 2 => vO | 3 => vO | _ => vy2
          let vx2 := (Equiv.ofBijective _ (hf_q T2 (p 3) baseT2)).symm t2
          (fun i : Fin 10 => match i.val with
            | 0 => vO | 1 => j0 | 2 => vJ1 | 3 => vJ2 | 4 => a0 | 5 => b0
            | 6 => vx1 | 7 => vy1 | 8 => vx2 | _ => vy2) ∈ holes ∧
          (fun i : Fin 10 => match i.val with
            | 0 => vO | 1 => j0 | 2 => vJ1 | 3 => vJ2 | 4 => a0 | 5 => b1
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
      -- Two row-bijective squares `L₁` (from `f v`) and `L₂` (from `permJ1 ∘ invP`)!
      let L₁ : S → S → S := fun a b =>
        f v (Function.update (Function.update (mkVctx (vO, vJ2, vJ1)) k1 a) k2 b)
      let permJ1 : S → S := fun zP =>
        let base : Fin 5 → S := fun k => match (p.symm k).val with
          | 0 => t2 | 1 => zP | 2 => vO | 3 => vy1 | _ => vx1
        (Equiv.ofBijective (fun z => f J1 (Function.update base (p 2) z)) (hf_q J1 (p 2) base)).symm vJ1
      let L₂ : S → S → S := fun a b => permJ1 (invP (t1, t2, j0) a b)
      have hperm_bij : Function.Bijective permJ1 := by
        refine Finite.injective_iff_bijective.mp (fun z1 z2 h12 => ?_)
        let mkBase : S → Fin 5 → S := fun zP k => match (p.symm k).val with
          | 0 => t2 | 1 => zP | 2 => vO | 3 => vy1 | _ => vx1
        have h1 : f J1 (Function.update (mkBase z1) (p 2) (permJ1 z1)) = vJ1 :=
          (Equiv.ofBijective _ (hf_q J1 (p 2) (mkBase z1))).apply_symm_apply vJ1
        have h2 : f J1 (Function.update (mkBase z2) (p 2) (permJ1 z2)) = vJ1 :=
          (Equiv.ofBijective _ (hf_q J1 (p 2) (mkBase z2))).apply_symm_apply vJ1
        rw [h12] at h1
        let common := Function.update (mkBase z1) (p 2) (permJ1 z2)
        have ha1 : Function.update (mkBase z1) (p 2) (permJ1 z2) = Function.update common (p 1) z1 := by
          funext k; have hk := (p.apply_symm_apply k).symm; rw [hk]; generalize p.symm k = idx
          have hne : p 1 ≠ p 2 := fun h => absurd (p.injective h) (by decide)
          fin_cases idx <;> simp [common, mkBase, hne]
        have ha2 : Function.update (mkBase z2) (p 2) (permJ1 z2) = Function.update common (p 1) z2 := by
          funext k; have hk := (p.apply_symm_apply k).symm; rw [hk]; generalize p.symm k = idx
          have h12' : p 1 ≠ p 2 := fun h => absurd (p.injective h) (by decide)
          have h01 : p 0 ≠ p 1 := fun h => absurd (p.injective h) (by decide)
          have h31 : p 3 ≠ p 1 := fun h => absurd (p.injective h) (by decide)
          have h41 : p 4 ≠ p 1 := fun h => absurd (p.injective h) (by decide)
          fin_cases idx <;> simp [common, mkBase, h01, h12', h12'.symm, h31, h41]
        rw [ha1] at h1; rw [ha2] at h2
        exact (hf_q J1 (p 1) common).1 (h1.trans h2.symm)
      have hL₁_row : ∀ a : S, Function.Bijective (L₁ a) := fun a => hf_q v k2 _
      have hL₂_row : ∀ a : S, Function.Bijective (L₂ a) := by
        intro a
        refine hperm_bij.comp (Finite.injective_iff_bijective.mp (fun b1 b2 h12 => ?_))
        let mkBase : S → Fin 5 → S := fun b =>
          Function.update (Function.update (mkWctx (t1, t2, j0)) k2 a) k1 b
        have h1 : f w (Function.update (mkBase b1) (p 0) (invP (t1, t2, j0) a b1)) = j0 :=
          (Equiv.ofBijective _ (hf_q w (p 0) (mkBase b1))).apply_symm_apply j0
        have h2 : f w (Function.update (mkBase b2) (p 0) (invP (t1, t2, j0) a b2)) = j0 :=
          (Equiv.ofBijective _ (hf_q w (p 0) (mkBase b2))).apply_symm_apply j0
        rw [h12] at h1
        let common := Function.update (mkBase b1) (p 0) (invP (t1, t2, j0) a b2)
        have hne_k1_p0 : k1 ≠ p 0 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
        have ha1 : Function.update (mkBase b1) (p 0) (invP (t1, t2, j0) a b2) =
            Function.update common k1 b1 := by
          funext k; by_cases hk : k = k1
          · subst hk; simp [common, mkBase, hne_k1_p0]
          · simp [common, hk]
        have ha2 : Function.update (mkBase b2) (p 0) (invP (t1, t2, j0) a b2) =
            Function.update common k1 b2 := by
          funext k; by_cases hk : k = k1
          · subst hk; simp [common, mkBase, hne_k1_p0]
          · by_cases h0 : k = p 0
            · subst h0; simp [common, hk]
            · simp [common, mkBase, hk, h0]
        rw [ha1] at h1; rw [ha2] at h2
        exact (hf_q w k1 common).1 (h1.trans h2.symm)
      -- Since `partL ≠ partR` and `permJ1` is injective, `L₁ ≠ L₂` at some `(a0, b0)`!
      have hex_diff : ∃ a0 b0 : S, L₁ a0 b0 ≠ L₂ a0 b0 := by
        by_contra hall; push Not at hall
        apply hdis
        funext ⟨⟨a, b⟩, ⟨a', b'⟩⟩
        simp only [partL, partR, decide_eq_decide]
        change L₁ a b = L₁ a' b' ↔ invP (t1, t2, j0) a b = invP (t1, t2, j0) a' b'
        rw [hall a b, hall a' b']
        exact hperm_bij.1.eq_iff
      rcases hex_diff with ⟨a0, b0, hdiff0⟩
      obtain ⟨b1, hb10, hdiff1⟩ := latin_square_ne_two_diffs L₁ L₂ hL₁_row hL₂_row a0 b0 hdiff0
      -- Any `(u1, u2)` with `L₁ u1 u2 ≠ L₂ u1 u2` MUST be in `holes`!
      have hhole_of_ne : ∀ u1 u2 : S, L₁ u1 u2 ≠ L₂ u1 u2 → mk10 u1 u2 ∈ holes := by
        intro u1 u2 hne
        rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun hpres => hne ?_⟩
        rcases Finset.mem_image.mp hpres with ⟨⟨cw, hcw⟩, _, hcw10_eq⟩
        have hcw10 : ∀ i : Fin 10, cw (clebschFrame10 O p i) = mk10 u1 u2 i :=
          fun i => congrFun hcw10_eq i
        have hx0_eq : xor16 v (clebschStep k1) = clebschFrame10 O p 4 := by
          dsimp only [clebschFrame10]; rw [← hT0_eq, hp3]; rfl
        have hy0_eq : xor16 v (clebschStep k2) = clebschFrame10 O p 5 := by
          dsimp only [clebschFrame10]; rw [← hT0_eq, hp4]; rfl
        have hcv : cw v = L₁ u1 u2 := by
          rw [← hf_rec cw hcw v]
          dsimp only [L₁]; congr 1; funext k
          have hk := (p.apply_symm_apply k).symm; rw [hk]; generalize p.symm k = idx
          have hp0_ne1 : p 0 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
          have hp0_ne2 : p 0 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
          have hp1_ne1 : p 1 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
          have hp1_ne2 : p 1 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
          have hp2_ne1 : p 2 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
          have hp2_ne2 : p 2 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
          fin_cases idx
          · change cw (xor16 v (clebschStep (p 0))) = _
            have h0 : xor16 v (clebschStep (p 0)) = clebschFrame10 O p 0 := rfl
            rw [h0, hcw10 0]; simp [mk10, mkVctx, hp0_ne1, hp0_ne2]
          · change cw (xor16 v (clebschStep (p 1))) = _
            have h1 : xor16 v (clebschStep (p 1)) = clebschFrame10 O p 3 := by
              dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
            rw [h1, hcw10 3]; simp [mk10, mkVctx, hp1_ne1, hp1_ne2]
          · change cw (xor16 v (clebschStep (p 2))) = _
            have h2 : xor16 v (clebschStep (p 2)) = clebschFrame10 O p 2 := by
              dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
            rw [h2, hcw10 2]; simp [mk10, mkVctx, hp2_ne1, hp2_ne2]
          · change cw (xor16 v (clebschStep (p 3))) =
                Function.update (Function.update (mkVctx (vO, vJ2, vJ1)) k1 u1) k2 u2 (p 3)
            rw [hp3, hx0_eq, hcw10 4]; simp [mk10, hk12]
          · change cw (xor16 v (clebschStep (p 4))) =
                Function.update (Function.update (mkVctx (vO, vJ2, vJ1)) k1 u1) k2 u2 (p 4)
            rw [hp4, hy0_eq, hcw10 5]; simp [mk10]
        have hcT1 : cw T1 = t1 := by
          rw [← hf_rec cw hcw T1, ← hvx1]; congr 1; funext k
          have hk := (p.apply_symm_apply k).symm; rw [hk]; generalize p.symm k = idx
          have h03 : p 0 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
          have h13 : p 1 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
          have h23 : p 2 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
          have h43 : p 4 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
          fin_cases idx
          · change cw (xor16 T1 (clebschStep (p 0))) = _
            have heq : xor16 T1 (clebschStep (p 0)) = clebschFrame10 O p 3 := by
              dsimp only [T1, clebschFrame10, s]; ac_rfl
            rw [heq, hcw10 3]; simp [mk10, baseT1, h03]
          · change cw (xor16 T1 (clebschStep (p 1))) = _
            have heq : xor16 T1 (clebschStep (p 1)) = clebschFrame10 O p 0 := xor16_cancel_right _ _
            rw [heq, hcw10 0]; simp [mk10, baseT1, h13]
          · change cw (xor16 T1 (clebschStep (p 2))) = _
            have heq : xor16 T1 (clebschStep (p 2)) = clebschFrame10 O p 1 := rfl
            rw [heq, hcw10 1]; simp [mk10, baseT1, h23]
          · change cw (xor16 T1 (clebschStep (p 3))) = _
            have heq : xor16 T1 (clebschStep (p 3)) = clebschFrame10 O p 6 := rfl
            rw [heq, hcw10 6]; simp [mk10]
          · change cw (xor16 T1 (clebschStep (p 4))) = _
            have heq : xor16 T1 (clebschStep (p 4)) = clebschFrame10 O p 7 := rfl
            rw [heq, hcw10 7]; simp [mk10, baseT1, h43]
        have hcT2 : cw T2 = t2 := by
          rw [← hf_rec cw hcw T2, ← hvx2]; congr 1; funext k
          have hk := (p.apply_symm_apply k).symm; rw [hk]; generalize p.symm k = idx
          have h03 : p 0 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
          have h13 : p 1 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
          have h23 : p 2 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
          have h43 : p 4 ≠ p 3 := fun h => absurd (p.injective h) (by decide)
          fin_cases idx
          · change cw (xor16 T2 (clebschStep (p 0))) = _
            have heq : xor16 T2 (clebschStep (p 0)) = clebschFrame10 O p 2 := by
              dsimp only [T2, clebschFrame10, s]; ac_rfl
            rw [heq, hcw10 2]; simp [mk10, baseT2, h03]
          · change cw (xor16 T2 (clebschStep (p 1))) = _
            have heq : xor16 T2 (clebschStep (p 1)) = clebschFrame10 O p 1 := by
              dsimp only [T2, clebschFrame10, s]; ac_rfl
            rw [heq, hcw10 1]; simp [mk10, baseT2, h13]
          · change cw (xor16 T2 (clebschStep (p 2))) = _
            have heq : xor16 T2 (clebschStep (p 2)) = clebschFrame10 O p 0 := xor16_cancel_right _ _
            rw [heq, hcw10 0]; simp [mk10, baseT2, h23]
          · change cw (xor16 T2 (clebschStep (p 3))) = _
            have heq : xor16 T2 (clebschStep (p 3)) = clebschFrame10 O p 8 := rfl
            rw [heq, hcw10 8]; simp [mk10]
          · change cw (xor16 T2 (clebschStep (p 4))) = _
            have heq : xor16 T2 (clebschStep (p 4)) = clebschFrame10 O p 9 := rfl
            rw [heq, hcw10 9]; simp [mk10, baseT2, h43]
        have hcP : cw P = invP (t1, t2, j0) u1 u2 := by
          dsimp only [invP]; symm; rw [Equiv.symm_apply_eq]; simp only [Equiv.ofBijective_apply]; symm
          have hcw_j0 : cw w = j0 := by rw [← hJ0_eq, hcw10 1]; rfl
          rw [← hcw_j0, ← hf_rec cw hcw w]
          let baseW := Function.update (Function.update (mkWctx (t1, t2, j0)) k2 u1) k1 u2
          suffices harg : Function.update baseW (p 0) (cw P) =
              (fun k => cw (xor16 w (clebschStep k))) by rw [harg]
          funext k; have hk := (p.apply_symm_apply k).symm; rw [hk]; generalize p.symm k = idx
          have hp0_ne1 : p 0 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
          have hp0_ne2 : p 0 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
          have hp1_ne0 : p 1 ≠ p 0 := fun h => absurd (p.injective h) (by decide)
          have hp1_ne1 : p 1 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
          have hp1_ne2 : p 1 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
          have hp2_ne0 : p 2 ≠ p 0 := fun h => absurd (p.injective h) (by decide)
          have hp2_ne1 : p 2 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
          have hp2_ne2 : p 2 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
          fin_cases idx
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
            have heq : xor16 w (clebschStep (p 3)) = clebschFrame10 O p 5 := by rw [← hJ0_eq]; exact h123.2.1
            rw [heq, hcw10 5]; simp [baseW, mk10, hp3, Ne.symm hp0_ne1]
          · change Function.update baseW (p 0) (cw P) (p 4) = cw (xor16 w (clebschStep (p 4)))
            have heq : xor16 w (clebschStep (p 4)) = clebschFrame10 O p 4 := by rw [← hJ0_eq]; exact h123.2.2.1
            rw [heq, hcw10 4]; simp [baseW, mk10, hp4, Ne.symm hp0_ne2, Ne.symm hk12]
        have hcv_L2 : cw v = permJ1 (cw P) := by
          dsimp only [permJ1]; symm; rw [Equiv.symm_apply_eq]; simp only [Equiv.ofBijective_apply]; symm
          have hcw_J1 : cw J1 = vJ1 := by rw [hcw10 2]; rfl
          rw [← hcw_J1, ← hf_rec cw hcw J1]
          congr 1; funext k; have hk := (p.apply_symm_apply k).symm; rw [hk]; generalize p.symm k = idx
          have h02 : p 0 ≠ p 2 := fun h => absurd (p.injective h) (by decide)
          have h12 : p 1 ≠ p 2 := fun h => absurd (p.injective h) (by decide)
          have h32 : p 3 ≠ p 2 := fun h => absurd (p.injective h) (by decide)
          have h42 : p 4 ≠ p 2 := fun h => absurd (p.injective h) (by decide)
          fin_cases idx
          · change Function.update (_ : Fin 5 → S) (p 2) (cw v) (p 0) = cw (xor16 J1 (clebschStep (p 0)))
            have heq : xor16 J1 (clebschStep (p 0)) = T2 := by
              show xor16 (xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 2))) (clebschStep (p 0)) =
                xor16 O (clebschStep (p 2))
              calc _ = xor16 (xor16 (xor16 O (clebschStep (p 2))) (clebschStep (p 0))) (clebschStep (p 0)) := by ac_rfl
                _ = xor16 O (clebschStep (p 2)) := xor16_cancel_right _ _
            rw [heq, hcT2]; simp [h02]
          · change Function.update (_ : Fin 5 → S) (p 2) (cw v) (p 1) = cw (xor16 J1 (clebschStep (p 1)))
            have heq : xor16 J1 (clebschStep (p 1)) = P := h123.2.2.2.1
            rw [heq]; simp [h12]
          · change Function.update (_ : Fin 5 → S) (p 2) (cw v) (p 2) = cw (xor16 J1 (clebschStep (p 2)))
            have heq : xor16 J1 (clebschStep (p 2)) = v := by
              show xor16 (xor16 (xor16 O (clebschStep (p 0))) (clebschStep (p 2))) (clebschStep (p 2)) = v
              rw [xor16_cancel_right, hT0_eq]
            simp [heq]
          · change Function.update (_ : Fin 5 → S) (p 2) (cw v) (p 3) = cw (xor16 J1 (clebschStep (p 3)))
            have heq : xor16 J1 (clebschStep (p 3)) = clebschFrame10 O p 7 := h123.2.2.2.2.1
            rw [heq, hcw10 7]; simp [mk10, h32]
          · change Function.update (_ : Fin 5 → S) (p 2) (cw v) (p 4) = cw (xor16 J1 (clebschStep (p 4)))
            have heq : xor16 J1 (clebschStep (p 4)) = clebschFrame10 O p 6 := h123.2.2.2.2.2
            rw [heq, hcw10 6]; simp [mk10, h42]
        rw [← hcv, hcv_L2, hcP]
      exact ⟨a0, b0, b1, hb10, hhole_of_ne a0 b0 hdiff0, hhole_of_ne a0 b1 hdiff1⟩
    -- Inject `Dis × (S × S) × Bool` into `holes`, yielding `2 * |S|^5 ≤ |holes| = |S|^5`!
    let mkHole : ({lr // lr ∈ Dis} × (S × S)) × Bool → (Fin 10 → S) :=
      fun ⟨⟨⟨⟨l, r⟩, hlr⟩, ⟨vy1, vy2⟩⟩, bit⟩ =>
        let hdis := (Finset.mem_filter.mp hlr).2
        let spec := htwo_holes l r hdis vy1 vy2
        let a0 := spec.choose
        let b0 := spec.choose_spec.choose
        let b1 := spec.choose_spec.choose_spec.choose
        let baseT1 : Fin 5 → S := fun k => match (p.symm k).val with
          | 0 => l.2.1 | 1 => l.1 | 2 => r.2.2 | 3 => l.1 | _ => vy1
        let vx1 := (Equiv.ofBijective _ (hf_q T1 (p 3) baseT1)).symm r.1
        let baseT2 : Fin 5 → S := fun k => match (p.symm k).val with
          | 0 => l.2.2 | 1 => r.2.2 | 2 => l.1 | 3 => l.1 | _ => vy2
        let vx2 := (Equiv.ofBijective _ (hf_q T2 (p 3) baseT2)).symm r.2.1
        fun i : Fin 10 => match i.val with
          | 0 => l.1 | 1 => r.2.2 | 2 => l.2.2 | 3 => l.2.1 | 4 => a0
          | 5 => if bit then b1 else b0
          | 6 => vx1 | 7 => vy1 | 8 => vx2 | _ => vy2
    have hmkHole_inj : Function.Injective mkHole := by
      rintro ⟨⟨⟨⟨⟨vO1, vJ2_1, vJ1_1⟩, ⟨t1_1, t2_1, j0_1⟩⟩, hlr1⟩, ⟨vy1_1, vy2_1⟩⟩, bit1⟩
             ⟨⟨⟨⟨⟨vO2, vJ2_2, vJ1_2⟩, ⟨t1_2, t2_2, j0_2⟩⟩, hlr2⟩, ⟨vy1_2, vy2_2⟩⟩, bit2⟩ heq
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
      have h5 := congrFun heq 5
      have hne_b := (htwo_holes (vO1, vJ2_1, vJ1_1) (t1_1, t2_1, j0_1)
        (Finset.mem_filter.mp hlr1).2 vy1_1 vy2_1).choose_spec.choose_spec.choose_spec.1
      cases bit1 <;> cases bit2
      · rfl
      · exfalso; exact hne_b h5.symm
      · exfalso; exact hne_b h5
      · rfl
    have hsub_holes : Finset.univ.image mkHole ⊆ holes := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨⟨⟨⟨l, r⟩, hlr⟩, ⟨vy1, vy2⟩⟩, bit⟩, _, rfl⟩
      have hsp := (htwo_holes l r (Finset.mem_filter.mp hlr).2 vy1 vy2).choose_spec.choose_spec.choose_spec.2
      cases bit
      · exact hsp.1
      · exact hsp.2
    have hcard_le := Finset.card_le_card hsub_holes
    rw [Finset.card_image_of_injective _ hmkHole_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_coe, Fintype.card_prod, Fintype.card_bool, hholes_card] at hcard_le
    have hcardL : Fintype.card (S × S × S) = (Fintype.card S) ^ 3 := by
      simp [Fintype.card_prod]; ring
    have hDis_ge : (Fintype.card S) ^ 3 ≤ Dis.card := by rwa [hcardL] at hdis_ge
    have hprod_ge : 2 * (Fintype.card S) ^ 5 ≤ Dis.card * (Fintype.card S * Fintype.card S) * 2 := by
      calc 2 * (Fintype.card S) ^ 5
          = (Fintype.card S) ^ 3 * (Fintype.card S * Fintype.card S) * 2 := by ring
        _ ≤ Dis.card * (Fintype.card S * Fintype.card S) * 2 :=
            Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ hDis_ge)
    have hpow_pos : 1 ≤ (Fintype.card S) ^ 5 := Nat.one_le_pow 5 _ (by omega)
    omega
  -- Extract both constant-pair-fibers for `f v` and shared-pair equality `(f v, f w)`!
  have hVctx_eq : ∀ (ctx : Fin 5 → S) (a b : S),
      Function.update (Function.update ctx k1 a) k2 b =
        Function.update (Function.update (mkVctx (ctx (p 0), ctx (p 1), ctx (p 2))) k1 a) k2 b := by
    intro ctx a b; funext k
    have hk : k = p (p.symm k) := (p.apply_symm_apply k).symm
    rw [hk]; generalize p.symm k = r
    have hp0_ne1 : p 0 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
    have hp0_ne2 : p 0 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
    have hp1_ne1 : p 1 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
    have hp1_ne2 : p 1 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
    have hp2_ne1 : p 2 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
    have hp2_ne2 : p 2 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
    fin_cases r
    · change Function.update (Function.update ctx k1 a) k2 b (p 0) = _
      simp [mkVctx, hp0_ne1, hp0_ne2]
    · change Function.update (Function.update ctx k1 a) k2 b (p 1) = _
      simp [mkVctx, hp1_ne1, hp1_ne2]
    · change Function.update (Function.update ctx k1 a) k2 b (p 2) = _
      simp [mkVctx, hp2_ne1, hp2_ne2]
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
      have hp1_ne0 : p 1 ≠ p 0 := fun h => absurd (p.injective h) (by decide)
      have hp1_ne1 : p 1 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
      have hp1_ne2 : p 1 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
      have hp2_ne0 : p 2 ≠ p 0 := fun h => absurd (p.injective h) (by decide)
      have hp2_ne1 : p 2 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
      have hp2_ne2 : p 2 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
      fin_cases r'
      · change Function.update (Function.update (Function.update (mkWctx r) k2 u1) k1 u2) (p 0) z (p 0) = _
        simp
      · change Function.update (Function.update (Function.update (mkWctx r) k2 u1) k1 u2) (p 0) z (p 1) = _
        simp [mkWctx, r, hp1_ne0, hp1_ne1, hp1_ne2]
      · change Function.update (Function.update (Function.update (mkWctx r) k2 u1) k1 u2) (p 0) z (p 2) = _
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
      have hp0_ne1 : p 0 ≠ k1 := by rw [← hp3]; exact fun h => absurd (p.injective h) (by decide)
      have hp0_ne2 : p 0 ≠ k2 := by rw [← hp4]; exact fun h => absurd (p.injective h) (by decide)
      by_cases hk : k = p 0
      · subst hk; simp [hp0_ne1, hp0_ne2]
      · simp [hk]
    have hinv_ab : invP r a b = ctxw (p 0) := by
      dsimp only [invP]; rw [Equiv.symm_apply_eq]
      change j0 = f w (Function.update (Function.update (Function.update (mkWctx r) k2 a) k1 b) (p 0) (ctxw (p 0)))
      rw [hWctx_eq a b (ctxw (p 0)), hself a b]
    have hinv_a'b' : f w (Function.update (Function.update (Function.update (mkWctx r) k2 a') k1 b') (p 0) (invP r a' b')) = j0 :=
      (Equiv.ofBijective _ (hf_q w (p 0) _)).apply_symm_apply j0
    rw [← hinv_eq, hinv_ab, hWctx_eq a' b' (ctxw (p 0)), hself a' b'] at hinv_a'b'
    exact hinv_a'b'.symm

/-- **Theorem 1 (Complete Nonlinear Rigidity & Unique Completion at Equality `|C| ≥ |S|^10 - |S|^5`):**
For ANY finite alphabet `S` (`2 ≤ |S|`) and ANY recoverable code `C : Finset (Fin 16 → S)` on
the Clebsch graph with `|S|^10 - |S|^5 ≤ |C|` (INCLUDING exact equality `|C| = |S|^10 - |S|^5`),
there exist an abelian group structure `inst : AddCommGroup S` and coordinate bijections
`π : Fin 16 → (S ≃ S)` such that `C_opt := {c | (fun v => π v (c v)) ∈ clebschGroupCode S}`
satisfies `C ⊆ C_opt`, `C_opt.card = |S|^10`, AND every optimal recoverable extension `C' ⊇ C`
with `C'.card = |S|^10` equals `C_opt`. -/
theorem clebsch_equality_unique_completion
    {S : Type*} [Fintype S] [DecidableEq S]
    (hS : 2 ≤ Fintype.card S)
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
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  by_cases hlt : (Fintype.card S) ^ 10 - (Fintype.card S) ^ 5 < C.card
  · obtain ⟨inst, π, hsub, hcard_opt, huniq, _⟩ :=
      clebsch_sharp_gap_unique_completion C hrec hlt
    exact ⟨inst, π, hsub, hcard_opt, huniq⟩
  · have hcard : C.card = (Fintype.card S) ^ 10 - (Fintype.card S) ^ 5 := by omega
    obtain ⟨f, hf_q, hf_rec, hf_uniq⟩ :=
      clebsch_equality_quasigroup_completion hS C hrec hcard
    have hshared_fib := clebsch_shared_pair_fibers_at_eq hS C f hf_q hf_rec hcard
    have hC_pos : 0 < C.card := by
      rw [hcard]
      have h1 : (Fintype.card S) ^ 5 < (Fintype.card S) ^ 10 :=
        Nat.pow_lt_pow_right hS (by omega)
      omega
    obtain ⟨z0, hz0⟩ := Finset.card_pos.mp hC_pos
    obtain ⟨instG, π, Φ, hΦ_zero, hΦ_eq⟩ :=
      clebsch_quasigroup_cocycle_align f hf_q z0 (hf_rec z0 hz0) hshared_fib
    let _ : AddCommGroup S := instG
    have hΦ_zero' : ∀ u : Fin 16, Φ u 0 = 0 := hΦ_zero
    -- Eliminate `Φ v` via ONE complete line among the `|S|^9` lines (`|S|^5 < |S|^9` since `2 ≤ |S|`)!
    have hΦ_id : ∀ (v : Fin 16) (t : S), Φ v t = t := by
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
        by_contra hnone; push Not at hnone
        let holeOf : {b // b ∈ Bases} → (Fin 10 → S) := fun b =>
          Function.update b.1 4 (hnone b.1 b.2).choose
        have hhole_inj : Function.Injective holeOf := by
          intro b1 b2 h
          apply Subtype.ext; funext i
          by_cases hi : i = 4
          · subst hi; rw [(Finset.mem_filter.mp b1.2).2, (Finset.mem_filter.mp b2.2).2]
          · simpa [holeOf, hi] using congrFun h i
        have hsub : Finset.univ.image holeOf ⊆ Finset.univ \ present := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hnone b.1 b.2).choose_spec⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hhole_inj, Finset.card_univ, Fintype.card_coe, hBases_card,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ hproj_inj, Finset.card_univ, Fintype.card_coe, hcard] at hle
        have hpow59 : (Fintype.card S) ^ 5 < (Fintype.card S) ^ 9 :=
          Nat.pow_lt_pow_right hS (by omega)
        have hpow510 : (Fintype.card S) ^ 5 ≤ (Fintype.card S) ^ 10 :=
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
      let T1 := xor16 O (clebschStep 1)
      let T2 := xor16 O (clebschStep 2)
      let J0 := clebschFrame10 O (Equiv.refl (Fin 5)) 1
      let J1 := clebschFrame10 O (Equiv.refl (Fin 5)) 2
      let P := xor16 (xor16 O (clebschStep 3)) (clebschStep 4)
      have h123 := clebsch_three_eq_two (Equiv.refl (Fin 5)) O
      have hzT1_const : ∀ x y : S, z x T1 = z y T1 := by
        intro x y; apply (Φ T1).injective; rw [hzeq x T1, hzeq y T1]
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
        intro x y; apply (Φ T2).injective; rw [hzeq x T2, hzeq y T2]
        have h0 : xor16 T2 (clebschStep 0) = clebschFrame10 O (Equiv.refl (Fin 5)) 2 := by dsimp only [T2, clebschFrame10]; ac_rfl
        have h1 : xor16 T2 (clebschStep 1) = clebschFrame10 O (Equiv.refl (Fin 5)) 1 := by dsimp only [T2, clebschFrame10]; ac_rfl
        have h2 : xor16 T2 (clebschStep 2) = clebschFrame10 O (Equiv.refl (Fin 5)) 0 := xor16_cancel_right _ _
        have h3 : xor16 T2 (clebschStep 3) = clebschFrame10 O (Equiv.refl (Fin 5)) 8 := rfl
        have h4 : xor16 T2 (clebschStep 4) = clebschFrame10 O (Equiv.refl (Fin 5)) 9 := rfl
        dsimp only [z]
        rw [h0, h1, h2, h3, h4, hcw_at x 2, hcw_at y 2, hcw_at x 1, hcw_at y 1,
          hcw_at x 0, hcw_at y 0, hcw_at x 8, hcw_at y 8, hcw_at x 9, hcw_at y 9]
        simp
      let x0 := clebschFrame10 O (Equiv.refl (Fin 5)) 4
      have hJ0_const : ∀ x y : S, z x P + π x0 x = z y P + π x0 y := by
        intro x y
        have hJ0_eq : Φ J0 (z x J0) = Φ J0 (z y J0) := by dsimp only [z]; rw [hcw_at x 1, hcw_at y 1]; simp
        rw [hzeq x J0, hzeq y J0] at hJ0_eq
        have h0 : xor16 J0 (clebschStep 0) = P := h123.1
        have h1 : xor16 J0 (clebschStep 1) = T2 := by
          show xor16 (xor16 (xor16 O (clebschStep 1)) (clebschStep 2)) (clebschStep 1) = xor16 O (clebschStep 2)
          calc _ = xor16 (xor16 (xor16 O (clebschStep 2)) (clebschStep 1)) (clebschStep 1) := by ac_rfl
            _ = xor16 O (clebschStep 2) := xor16_cancel_right _ _
        have h2 : xor16 J0 (clebschStep 2) = T1 := xor16_cancel_right _ _
        have h3 : xor16 J0 (clebschStep 3) = clebschFrame10 O (Equiv.refl (Fin 5)) 5 := h123.2.1
        have h4 : xor16 J0 (clebschStep 4) = x0 := h123.2.2.1
        rw [h0, h1, h2, h3, h4, hzT2_const x y, hzT1_const x y] at hJ0_eq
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
          show xor16 (xor16 (xor16 O (clebschStep 0)) (clebschStep 2)) (clebschStep 0) = xor16 O (clebschStep 2)
          calc _ = xor16 (xor16 (xor16 O (clebschStep 2)) (clebschStep 0)) (clebschStep 0) := by ac_rfl
            _ = xor16 O (clebschStep 2) := xor16_cancel_right _ _
        have h1 : xor16 J1 (clebschStep 1) = P := h123.2.2.2.1
        have h2 : xor16 J1 (clebschStep 2) = v := by
          show xor16 (xor16 (xor16 O (clebschStep 0)) (clebschStep 2)) (clebschStep 2) = v
          rw [xor16_cancel_right, hT0_eq]
        have h3 : xor16 J1 (clebschStep 3) = clebschFrame10 O (Equiv.refl (Fin 5)) 7 := h123.2.2.2.2.1
        have h4 : xor16 J1 (clebschStep 4) = clebschFrame10 O (Equiv.refl (Fin 5)) 6 := h123.2.2.2.2.2
        rw [h0, h1, h2, h3, h4, hzT2_const x y] at hJ1_eq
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
        have h0 : xor16 v (clebschStep 0) = clebschFrame10 O (Equiv.refl (Fin 5)) 0 := rfl
        have h1 : xor16 v (clebschStep 1) = clebschFrame10 O (Equiv.refl (Fin 5)) 3 := by dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
        have h2 : xor16 v (clebschStep 2) = clebschFrame10 O (Equiv.refl (Fin 5)) 2 := by dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
        have h3 : xor16 v (clebschStep 3) = x0 := by dsimp only [x0, clebschFrame10]; rw [← hT0_eq]; rfl
        have h4 : xor16 v (clebschStep 4) = clebschFrame10 O (Equiv.refl (Fin 5)) 5 := by dsimp only [clebschFrame10]; rw [← hT0_eq]; rfl
        have hx_eq := hzeq x v; have hy_eq := hzeq y v
        rw [h0, h1, h2, h3, h4] at hx_eq hy_eq
        have hf0 : z x (clebschFrame10 O (Equiv.refl (Fin 5)) 0) = z y (clebschFrame10 O (Equiv.refl (Fin 5)) 0) := by dsimp only [z]; rw [hcw_at x 0, hcw_at y 0]; simp
        have hf3 : z x (clebschFrame10 O (Equiv.refl (Fin 5)) 3) = z y (clebschFrame10 O (Equiv.refl (Fin 5)) 3) := by dsimp only [z]; rw [hcw_at x 3, hcw_at y 3]; simp
        have hf2 : z x (clebschFrame10 O (Equiv.refl (Fin 5)) 2) = z y (clebschFrame10 O (Equiv.refl (Fin 5)) 2) := by dsimp only [z]; rw [hcw_at x 2, hcw_at y 2]; simp
        have hf5 : z x (clebschFrame10 O (Equiv.refl (Fin 5)) 5) = z y (clebschFrame10 O (Equiv.refl (Fin 5)) 5) := by dsimp only [z]; rw [hcw_at x 5, hcw_at y 5]; simp
        have hx0_val : ∀ u : S, z u x0 = π x0 u := fun u => by dsimp only [z, x0]; rw [hcw_at u 4]; simp
        rw [hx_eq, hy_eq, hf0, hf3, hf2, hf5, hx0_val x, hx0_val y]; abel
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
    -- Helper: cardinality of `C_opt` equals `|S|^10`.
    let relab : (Fin 16 → S) ≃ (Fin 16 → S) :=
      { toFun := fun c v => π v (c v)
        invFun := fun d v => (π v).symm (d v)
        left_inv := fun c => by funext v; simp
        right_inv := fun d => by funext v; simp }
    have hopt_card : (Finset.univ.filter (fun c : Fin 16 → S =>
        (fun v => π v (c v)) ∈ @clebschGroupCode S instG _ _)).card = (Fintype.card S) ^ 10 := by
      have hcard' : (Finset.univ.filter (fun c : Fin 16 → S => relab c ∈ @clebschGroupCode S instG _ _)).card =
          (@clebschGroupCode S instG _ _).card := by
        refine Finset.card_bij (fun c _ => relab c)
          (fun c hc => (Finset.mem_filter.mp hc).2)
          (fun _ _ _ _ h => relab.injective h)
          (fun d hd => ⟨relab.symm d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [relab.apply_symm_apply]⟩,
            relab.apply_symm_apply d⟩)
      simpa [relab] using hcard'.trans (clebschGroupCode_card_exact S)
    refine ⟨instG, π, ?_, hopt_card, ?_⟩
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
    · -- Unique optimal extension: any optimal `C' ⊇ C` has quasigroup decoders `f' = f`, hence `C' = C_opt`!
      intro C' hCC' hrec' hopt'
      obtain ⟨f', hf'_q, hf'_rec, _⟩ := clebsch_optimal_code_is_quasigroup C' hrec' hopt'
      have hf'_eq : f' = f := hf_uniq f' hf'_q (fun c hc v => hf'_rec c (hCC' hc) v)
      have hsub' : C' ⊆ Finset.univ.filter (fun c => (fun v => π v (c v)) ∈ @clebschGroupCode S instG _ _) := by
        intro c hc'
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [clebschGroupCode, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun v => ?_⟩
        have h := hΦ_eq v (fun k => c (xor16 v (clebschStep k)))
        have hcv : f v (fun k => c (xor16 v (clebschStep k))) = c v := by
          rw [← hf'_eq]; exact hf'_rec c hc' v
        rw [hcv, hΦ_id v, Fin.sum_univ_five] at h
        rw [sum_clebsch_nbrs, ← clebschStep_xor_val0 v, ← clebschStep_xor_val1 v,
          ← clebschStep_xor_val2 v, ← clebschStep_xor_val3 v, ← clebschStep_xor_val4 v]
        exact h
      exact Finset.eq_of_subset_of_card_le hsub' (by rw [hopt_card, hopt'])

end EqualityCompletion

/-! ## Section 3: Complete Classification of Second-Place Guessing Strategies (Corollary 4.2) -/

section RunnerUpClassification

/-- Translation by `xor16 v` is an automorphism of `clebschAdj`. -/
private lemma clebschAdj_xor_iff (v x y : Fin 16) :
    clebschAdj (xor16 v x) (xor16 v y) ↔ clebschAdj x y := by
  revert v x y; decide

/-- Over ANY abelian group `G` (including characteristic 2), the 15 Clebsch neighbor-sum equations
at `x ≠ 0` automatically force the 16th equation at `x = 0`. -/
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

/-- Translated to ANY vertex `v₀ : Fin 16`: the 15 Clebsch neighbor-sum equations at `x ≠ v₀`
automatically force the 16th equation at `v₀`! -/
private lemma clebsch_fifteen_forces_vertex
    {G : Type*} [AddCommGroup G]
    (v₀ : Fin 16) (c : Fin 16 → G)
    (h15 : ∀ x : Fin 16, x ≠ v₀ → c x = ∑ y ∈ Finset.univ.filter (fun y => clebschAdj y x), c y) :
    c v₀ = ∑ y ∈ Finset.univ.filter (fun y => clebschAdj y v₀), c y := by
  let d : Fin 16 → G := fun x => c (xor16 v₀ x)
  have hsum_tr : ∀ x : Fin 16,
      ∑ y ∈ Finset.univ.filter (fun y => clebschAdj y x), d y =
        ∑ z ∈ Finset.univ.filter (fun z => clebschAdj z (xor16 v₀ x)), c z := by
    intro x
    refine Finset.sum_bij (fun y _ => xor16 v₀ y) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨Finset.mem_univ _, (clebschAdj_xor_iff v₀ y x).mpr hy.2⟩
    · intro y1 _ y2 _ h
      calc y1 = xor16 v₀ (xor16 v₀ y1) := (xor16_cancel_left v₀ y1).symm
        _ = xor16 v₀ (xor16 v₀ y2) := by rw [h]
        _ = y2 := xor16_cancel_left v₀ y2
    · intro z hz
      rw [Finset.mem_filter] at hz
      refine ⟨xor16 v₀ z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, xor16_cancel_left v₀ z⟩
      have h1 := (clebschAdj_xor_iff v₀ (xor16 v₀ z) x).mp
      rw [xor16_cancel_left v₀ z] at h1
      exact h1 hz.2
  have hd15 : ∀ x : Fin 16, x ≠ 0 → d x = ∑ y ∈ Finset.univ.filter (fun y => clebschAdj y x), d y := by
    intro x hx
    rw [hsum_tr x]
    have hne : xor16 v₀ x ≠ v₀ := by
      intro heq
      apply hx
      calc x = xor16 v₀ (xor16 v₀ x) := (xor16_cancel_left v₀ x).symm
        _ = xor16 v₀ v₀ := by rw [heq]
        _ = 0 := xor16_self v₀
    exact h15 (xor16 v₀ x) hne
  have hd0 := clebsch_fifteen_forces_origin d hd15
  rw [hsum_tr 0] at hd0
  simpa only [d, xor16_zero_right] using hd0

/-- Every neighborhood fiber of an optimal Clebsch storage code (`|C| = |S|^10`) at ANY vertex `v₀`
and ANY neighborhood tuple `tup₀` has EXACT cardinality `|S|^5`. -/
private lemma clebsch_optimal_fiber_card
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (C : Finset (Fin 16 → S))
    (hrec : ∀ x : Fin 16, ∀ c₁ ∈ C, ∀ c₂ ∈ C,
      (∀ y : Fin 16, clebschAdj y x → c₁ y = c₂ y) → c₁ x = c₂ x)
    (hopt : C.card = (Fintype.card S) ^ 10)
    (v₀ : Fin 16) (tup₀ : {u : Fin 16 // clebschAdj u v₀} → S) :
    (C.filter (fun c => (fun u : {u : Fin 16 // clebschAdj u v₀} => c u.1) = tup₀)).card =
      (Fintype.card S) ^ 5 := by
  classical
  obtain ⟨f, hf_q, hf_rec, _⟩ := clebsch_optimal_code_is_quasigroup C hrec hopt
  let O := xor16 v₀ (clebschStep 0)
  have hfree := clebsch_frame_free10 C f hf_q hf_rec hopt O (Equiv.refl (Fin 5))
  let e10 : {c // c ∈ C} ≃ (Fin 10 → S) := Equiv.ofBijective _ hfree
  let Fib := C.filter (fun c => (fun u : {u : Fin 16 // clebschAdj u v₀} => c u.1) = tup₀)
  let idx5 : Fin 5 → Fin 10 := fun k => match k.val with
    | 0 => 1 | 1 => 6 | 2 => 7 | 3 => 8 | _ => 9
  have hidx_adj : ∀ (v : Fin 16) (i : Fin 10), (∀ k : Fin 5, idx5 k ≠ i) →
      clebschAdj (clebschFrame10 (xor16 v (clebschStep 0)) (Equiv.refl (Fin 5)) i) v := by
    decide
  have hN_idx : ∀ (v y : Fin 16), clebschAdj y v ↔
      y = clebschFrame10 (xor16 v (clebschStep 0)) (Equiv.refl (Fin 5)) 0 ∨
      y = clebschFrame10 (xor16 v (clebschStep 0)) (Equiv.refl (Fin 5)) 2 ∨
      y = clebschFrame10 (xor16 v (clebschStep 0)) (Equiv.refl (Fin 5)) 3 ∨
      y = clebschFrame10 (xor16 v (clebschStep 0)) (Equiv.refl (Fin 5)) 4 ∨
      y = clebschFrame10 (xor16 v (clebschStep 0)) (Equiv.refl (Fin 5)) 5 := by
    decide
  let φ : {c // c ∈ Fib} → (Fin 5 → S) := fun c k =>
    c.1 (clebschFrame10 O (Equiv.refl (Fin 5)) (idx5 k))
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
          have hadj := hidx_adj v₀ i hex
          have h1 := congrFun h01 ⟨clebschFrame10 O (Equiv.refl (Fin 5)) i, hadj⟩
          have h2 := congrFun h02 ⟨clebschFrame10 O (Equiv.refl (Fin 5)) i, hadj⟩
          exact h1.trans h2.symm
      exact congrArg (fun x : {c // c ∈ C} => x.1) (e10.injective heq10)
    · intro u
      have h0adj : clebschAdj (clebschFrame10 O (Equiv.refl (Fin 5)) 0) v₀ := hidx_adj v₀ 0 (by decide)
      have h2adj : clebschAdj (clebschFrame10 O (Equiv.refl (Fin 5)) 2) v₀ := hidx_adj v₀ 2 (by decide)
      have h3adj : clebschAdj (clebschFrame10 O (Equiv.refl (Fin 5)) 3) v₀ := hidx_adj v₀ 3 (by decide)
      have h4adj : clebschAdj (clebschFrame10 O (Equiv.refl (Fin 5)) 4) v₀ := hidx_adj v₀ 4 (by decide)
      have h5adj : clebschAdj (clebschFrame10 O (Equiv.refl (Fin 5)) 5) v₀ := hidx_adj v₀ 5 (by decide)
      let t : Fin 10 → S := fun i => match i.val with
        | 0 => tup₀ ⟨clebschFrame10 O (Equiv.refl (Fin 5)) 0, h0adj⟩
        | 1 => u 0
        | 2 => tup₀ ⟨clebschFrame10 O (Equiv.refl (Fin 5)) 2, h2adj⟩
        | 3 => tup₀ ⟨clebschFrame10 O (Equiv.refl (Fin 5)) 3, h3adj⟩
        | 4 => tup₀ ⟨clebschFrame10 O (Equiv.refl (Fin 5)) 4, h4adj⟩
        | 5 => tup₀ ⟨clebschFrame10 O (Equiv.refl (Fin 5)) 5, h5adj⟩
        | 6 => u 1
        | 7 => u 2
        | 8 => u 3
        | _ => u 4
      have hspec : ∀ i : Fin 10, (e10.symm t).1 (clebschFrame10 O (Equiv.refl (Fin 5)) i) = t i :=
        fun i => congrFun (e10.apply_symm_apply t) i
      have hmem : (e10.symm t).1 ∈ Fib := Finset.mem_filter.mpr ⟨(e10.symm t).2, by
        funext ⟨y, hy⟩
        rcases (hN_idx v₀ y).mp hy with rfl | rfl | rfl | rfl | rfl
        · exact hspec 0
        · exact hspec 2
        · exact hspec 3
        · exact hspec 4
        · exact hspec 5⟩
      refine ⟨⟨(e10.symm t).1, hmem⟩, ?_⟩
      funext k; dsimp only [φ]; rw [hspec (idx5 k)]
      fin_cases k <;> rfl
  rw [← Fintype.card_coe, Fintype.card_of_bijective hφ_bij, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Two optimal local strategies with the same win set of size `|S|^10` are equal everywhere. -/
private lemma clebsch_optimal_strategy_unique_of_win_set
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (g₁ g₂ : Fin 16 → (Fin 16 → S) → S)
    (hloc₁ : ∀ x c₁ c₂, (∀ y, clebschAdj y x → c₁ y = c₂ y) → g₁ x c₁ = g₁ x c₂)
    (hloc₂ : ∀ x c₁ c₂, (∀ y, clebschAdj y x → c₁ y = c₂ y) → g₂ x c₁ = g₂ x c₂)
    (hopt : (Finset.univ.filter (fun c : Fin 16 → S => ∀ x, g₁ x c = c x)).card = (Fintype.card S) ^ 10)
    (heq : Finset.univ.filter (fun c : Fin 16 → S => ∀ x, g₁ x c = c x) =
      Finset.univ.filter (fun c : Fin 16 → S => ∀ x, g₂ x c = c x)) :
    g₁ = g₂ := by
  let W₁ := Finset.univ.filter (fun c : Fin 16 → S => ∀ x, g₁ x c = c x)
  have hrec₁ : ∀ x : Fin 16, ∀ c₁ ∈ W₁, ∀ c₂ ∈ W₁,
      (∀ y : Fin 16, clebschAdj y x → c₁ y = c₂ y) → c₁ x = c₂ x := by
    intro x c₁ hc₁ c₂ hc₂ hnbr
    rw [← (Finset.mem_filter.mp hc₁).2 x, ← (Finset.mem_filter.mp hc₂).2 x]
    exact hloc₁ x c₁ c₂ hnbr
  funext x c
  let tup : {u : Fin 16 // clebschAdj u x} → S := fun u => c u.1
  have hfib_card := clebsch_optimal_fiber_card W₁ hrec₁ hopt x tup
  have hfib_pos : 0 < (W₁.filter (fun d => (fun u : {u : Fin 16 // clebschAdj u x} => d u.1) = tup)).card := by
    rw [hfib_card]; have := Fintype.card_pos (α := S); positivity
  obtain ⟨c0, hc0⟩ := Finset.card_pos.mp hfib_pos
  have hc0W₁ : c0 ∈ W₁ := (Finset.mem_filter.mp hc0).1
  have hc0W₂ : c0 ∈ Finset.univ.filter (fun c : Fin 16 → S => ∀ x, g₂ x c = c x) := by
    rwa [← heq]
  have hnbr : ∀ y : Fin 16, clebschAdj y x → c y = c0 y := fun y hy =>
    (congrFun (Finset.mem_filter.mp hc0).2 ⟨y, hy⟩).symm
  rw [hloc₁ x c c0 hnbr, (Finset.mem_filter.mp hc0W₁).2 x,
    ← (Finset.mem_filter.mp hc0W₂).2 x, ← hloc₂ x c c0 hnbr]

/-- **Exact `K_5` 4-Cycle Perturbation (`clebsch.tex` lines 323–331):**
Over ANY finite abelian group `G` and ANY nonzero `a : G`, for ANY two distinct vertices
`v₀ ≠ v₁ : Fin 16`, there exists a codeword `δ ∈ clebschGroupCode G` that vanishes on ALL five
neighbors of `v₀` while being NONZERO on at least one neighbor of `v₁`!
(Constructed from two explicit `K_5` 4-cycles `Δ_{rs}=+a, Δ_{st}=-a, Δ_{tu}=+a, Δ_{ur}=-a`
shifted by `xor16 v₀`.) -/
private lemma clebsch_k5_four_cycle_perturbation
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a : G) (ha : a ≠ 0) (v₀ v₁ : Fin 16) (hne : v₁ ≠ v₀) :
    ∃ δ : Fin 16 → G,
      δ ∈ clebschGroupCode G ∧
      (∀ u : Fin 16, clebschAdj u v₀ → δ u = 0) ∧
      (∃ u : Fin 16, clebschAdj u v₁ ∧ δ u ≠ 0) := by
  -- Two `K_5` 4-cycles at origin `0`:
  -- `cycA` on `(0, 1, 2, 3)`: pairs `{3 ↦ +a, 6 ↦ -a, 12 ↦ +a, 9 ↦ -a}`.
  -- `cycB` on `(0, 1, 4, 2)`: pairs `{3 ↦ +a, 13 ↦ -a, 11 ↦ +a, 5 ↦ -a}`.
  let cycA : Fin 16 → G := fun x =>
    if x = 3 then a else if x = 6 then -a else if x = 12 then a else if x = 9 then -a else 0
  let cycB : Fin 16 → G := fun x =>
    if x = 3 then a else if x = 13 then -a else if x = 11 then a else if x = 5 then -a else 0
  have hA_mem : cycA ∈ clebschGroupCode G := by
    rw [clebschGroupCode, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun x => ?_⟩
    rw [sum_clebsch_nbrs]
    fin_cases x <;> simp [cycA]
  have hB_mem : cycB ∈ clebschGroupCode G := by
    rw [clebschGroupCode, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun x => ?_⟩
    rw [sum_clebsch_nbrs]
    fin_cases x <;> simp [cycB]
  have hA_zero : ∀ u : Fin 16, clebschAdj u 0 → cycA u = 0 := by
    intro u hu
    fin_cases u <;> first | exact absurd hu (by decide) | simp [cycA]
  have hB_zero : ∀ u : Fin 16, clebschAdj u 0 → cycB u = 0 := by
    intro u hu
    fin_cases u <;> first | exact absurd hu (by decide) | simp [cycB]
  have hneg_ne : -a ≠ 0 := fun h => ha (neg_eq_zero.mp h)
  -- For every nonzero `d : Fin 16`, either `cycA` or `cycB` is nonzero on some neighbor of `d`!
  let d := xor16 v₀ v₁
  have hd_ne0 : d ≠ 0 := by
    intro hd0; apply hne
    calc v₁ = xor16 v₀ d := (xor16_cancel_left v₀ v₁).symm
      _ = xor16 v₀ 0 := by rw [hd0]
      _ = v₀ := xor16_zero_right v₀
  have hex_at_0_aux : ∀ d' : Fin 16, d' ≠ 0 → ∃ δ0 : Fin 16 → G,
      δ0 ∈ clebschGroupCode G ∧
      (∀ u : Fin 16, clebschAdj u 0 → δ0 u = 0) ∧
      (∃ u : Fin 16, clebschAdj u d' ∧ δ0 u ≠ 0) := by
    intro d' hd'
    fin_cases d'
    · exact absurd rfl hd'
    · exact ⟨cycA, hA_mem, hA_zero, 3, by decide, by simp [cycA, ha]⟩
    · exact ⟨cycA, hA_mem, hA_zero, 3, by decide, by simp [cycA, ha]⟩
    · exact ⟨cycA, hA_mem, hA_zero, 12, by decide, by simp [cycA, ha]⟩
    · exact ⟨cycA, hA_mem, hA_zero, 6, by decide, by simp [cycA, hneg_ne]⟩
    · exact ⟨cycB, hB_mem, hB_zero, 13, by decide, by simp [cycB, hneg_ne]⟩
    · exact ⟨cycA, hA_mem, hA_zero, 9, by decide, by simp [cycA, hneg_ne]⟩
    · exact ⟨cycA, hA_mem, hA_zero, 3, by decide, by simp [cycA, ha]⟩
    · exact ⟨cycA, hA_mem, hA_zero, 9, by decide, by simp [cycA, hneg_ne]⟩
    · exact ⟨cycA, hA_mem, hA_zero, 6, by decide, by simp [cycA, hneg_ne]⟩
    · exact ⟨cycB, hB_mem, hB_zero, 5, by decide, by simp [cycB, hneg_ne]⟩
    · exact ⟨cycA, hA_mem, hA_zero, 3, by decide, by simp [cycA, ha]⟩
    · exact ⟨cycA, hA_mem, hA_zero, 3, by decide, by simp [cycA, ha]⟩
    · exact ⟨cycA, hA_mem, hA_zero, 9, by decide, by simp [cycA, hneg_ne]⟩
    · exact ⟨cycA, hA_mem, hA_zero, 6, by decide, by simp [cycA, hneg_ne]⟩
    · exact ⟨cycB, hB_mem, hB_zero, 13, by decide, by simp [cycB, hneg_ne]⟩
  rcases hex_at_0_aux d hd_ne0 with ⟨δ0, hδ0_mem, hδ0_zero, u0, hu0_adj, hu0_ne⟩
  -- Translate by `xor16 v₀`!
  let δ : Fin 16 → G := fun x => δ0 (xor16 v₀ x)
  refine ⟨δ, ?_, ?_, xor16 v₀ u0, ?_, ?_⟩
  · rw [clebschGroupCode, Finset.mem_filter] at hδ0_mem ⊢
    refine ⟨Finset.mem_univ _, fun x => ?_⟩
    dsimp only [δ]
    rw [hδ0_mem.2 (xor16 v₀ x)]
    refine Finset.sum_bij (fun y _ => xor16 v₀ y) ?_ ?_ ?_ (fun y _ => by rw [xor16_cancel_left])
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 := (clebschAdj_xor_iff v₀ y (xor16 v₀ x)).mpr hy.2
      rwa [xor16_cancel_left] at h1
    · intro y1 _ y2 _ h
      calc y1 = xor16 v₀ (xor16 v₀ y1) := (xor16_cancel_left v₀ y1).symm
        _ = xor16 v₀ (xor16 v₀ y2) := by rw [h]
        _ = y2 := xor16_cancel_left v₀ y2
    · intro z hz
      rw [Finset.mem_filter] at hz
      refine ⟨xor16 v₀ z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, xor16_cancel_left v₀ z⟩
      exact (clebschAdj_xor_iff v₀ z x).mpr hz.2
  · intro u huv
    dsimp only [δ]
    refine hδ0_zero (xor16 v₀ u) ?_
    have h1 := (clebschAdj_xor_iff v₀ u v₀).mpr huv
    rwa [xor16_self] at h1
  · have h1 := (clebschAdj_xor_iff v₀ u0 d).mpr hu0_adj
    dsimp only [d] at h1
    rwa [xor16_cancel_left] at h1
  · dsimp only [δ]; rwa [xor16_cancel_left]

/-- **Helper (Single-Entry Perturbation Exact Win-Set Loss):**
Changing an optimal local strategy `g_opt` at a SINGLE neighborhood tuple `tup₀` of a SINGLE
vertex `v₀` loses EXACTLY the `|S|^5` wins on that fiber and gains NONE! -/
private lemma clebsch_single_perturbation_win_set
    {S : Type*} [Fintype S] [DecidableEq S]
    (hS : 2 ≤ Fintype.card S)
    (g g_opt : Fin 16 → (Fin 16 → S) → S)
    (hloc_opt : ∀ x c₁ c₂, (∀ y, clebschAdj y x → c₁ y = c₂ y) → g_opt x c₁ = g_opt x c₂)
    (hopt : (Finset.univ.filter (fun c : Fin 16 → S => ∀ x, g_opt x c = c x)).card =
      (Fintype.card S) ^ 10)
    (v₀ : Fin 16) (tup₀ : {u : Fin 16 // clebschAdj u v₀} → S)
    (hother : ∀ v : Fin 16, v ≠ v₀ → ∀ c : Fin 16 → S, g v c = g_opt v c)
    (hsame : ∀ c : Fin 16 → S, (fun u : {u : Fin 16 // clebschAdj u v₀} => c u.1) ≠ tup₀ →
      g v₀ c = g_opt v₀ c)
    (hdiff : ∀ c : Fin 16 → S, (fun u : {u : Fin 16 // clebschAdj u v₀} => c u.1) = tup₀ →
      g v₀ c ≠ g_opt v₀ c) :
    let Wg := Finset.univ.filter (fun c : Fin 16 → S => ∀ x, g x c = c x)
    let Wopt := Finset.univ.filter (fun c : Fin 16 → S => ∀ x, g_opt x c = c x)
    Wg = Wopt \ Wopt.filter (fun c => (fun u : {u : Fin 16 // clebschAdj u v₀} => c u.1) = tup₀) ∧
    Wg ⊆ Wopt ∧
    Wg.card = (Fintype.card S) ^ 10 - (Fintype.card S) ^ 5 := by
  classical
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  let Wg := Finset.univ.filter (fun c : Fin 16 → S => ∀ x, g x c = c x)
  let Wopt := Finset.univ.filter (fun c : Fin 16 → S => ∀ x, g_opt x c = c x)
  let Lost := Wopt.filter (fun c => (fun u : {u : Fin 16 // clebschAdj u v₀} => c u.1) = tup₀)
  have hrec_opt : ∀ x : Fin 16, ∀ c₁ ∈ Wopt, ∀ c₂ ∈ Wopt,
      (∀ y : Fin 16, clebschAdj y x → c₁ y = c₂ y) → c₁ x = c₂ x := by
    intro x c₁ hc₁ c₂ hc₂ hnbr
    rw [← (Finset.mem_filter.mp hc₁).2 x, ← (Finset.mem_filter.mp hc₂).2 x]
    exact hloc_opt x c₁ c₂ hnbr
  -- Express `Wopt` in additive coordinates via `clebsch_optimal_code_abelian_rigidity`!
  obtain ⟨instG, π, hWopt_iff⟩ := clebsch_optimal_code_abelian_rigidity Wopt hrec_opt hopt
  let _ : AddCommGroup S := instG
  -- For EVERY `x` and `c`, `π x (g_opt x c) = ∑_{y ~ x} π y (c y)`!
  have hgopt_add : ∀ (x : Fin 16) (c : Fin 16 → S),
      π x (g_opt x c) = ∑ y ∈ Finset.univ.filter (fun y => clebschAdj y x), π y (c y) := by
    intro x c
    let tup : {u : Fin 16 // clebschAdj u x} → S := fun u => c u.1
    have hfib_card := clebsch_optimal_fiber_card Wopt hrec_opt hopt x tup
    have hfib_pos : 0 < (Wopt.filter (fun d => (fun u : {u : Fin 16 // clebschAdj u x} => d u.1) = tup)).card := by
      rw [hfib_card]; positivity
    obtain ⟨c0, hc0⟩ := Finset.card_pos.mp hfib_pos
    have hc0W : c0 ∈ Wopt := (Finset.mem_filter.mp hc0).1
    have hnbr : ∀ y : Fin 16, clebschAdj y x → c y = c0 y := fun y hy =>
      (congrFun (Finset.mem_filter.mp hc0).2 ⟨y, hy⟩).symm
    rw [hloc_opt x c c0 hnbr, (Finset.mem_filter.mp hc0W).2 x]
    have hcode := (Finset.mem_filter.mp ((hWopt_iff c0).mp hc0W)).2 x
    dsimp only at hcode
    rw [hcode]
    exact Finset.sum_congr rfl (fun y hy => congrArg (π y) (hnbr y (Finset.mem_filter.mp hy).2).symm)
  -- Show `Wg = Wopt \ Lost`!
  have hWg_eq : Wg = Wopt \ Lost := by
    ext c
    simp only [Wg, Wopt, Lost, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hgc
      have h15 : ∀ x : Fin 16, x ≠ v₀ →
          π x (c x) = ∑ y ∈ Finset.univ.filter (fun y => clebschAdj y x), π y (c y) := by
        intro x hx
        rw [← hgc x, hother x hx c, hgopt_add x c]
      have hv0 := clebsch_fifteen_forces_vertex v₀ (fun x => π x (c x)) h15
      have hcWopt : ∀ x : Fin 16, g_opt x c = c x := by
        intro x
        apply (π x).injective
        rw [hgopt_add x c]
        by_cases hx : x = v₀
        · subst hx; exact hv0.symm
        · exact (h15 x hx).symm
      refine ⟨hcWopt, fun ⟨_, htup⟩ => ?_⟩
      exact hdiff c htup ((hgc v₀).trans (hcWopt v₀).symm)
    · rintro ⟨hcWopt, hnotLost⟩ x
      by_cases hx : x = v₀
      · subst hx
        have hne : (fun u : {u : Fin 16 // clebschAdj u x} => c u.1) ≠ tup₀ :=
          fun h => hnotLost ⟨hcWopt, h⟩
        rw [hsame c hne, hcWopt x]
      · rw [hother x hx c, hcWopt x]
  have hLost_card : Lost.card = (Fintype.card S) ^ 5 :=
    clebsch_optimal_fiber_card Wopt hrec_opt hopt v₀ tup₀
  refine ⟨hWg_eq, ?_, ?_⟩
  · change Wg ⊆ Wopt; rw [hWg_eq]; exact Finset.sdiff_subset
  · change Wg.card = (Fintype.card S) ^ 10 - (Fintype.card S) ^ 5
    rw [hWg_eq, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hopt, hLost_card]

/-- **Theorem 2 (Complete Classification of Second-Place Guessing Strategies — Corollary 4.2):**
For ANY finite alphabet `S` (`2 ≤ |S|`) and ANY local deterministic guessing strategy `g` on the
Clebsch graph, its win set `W g := {c | ∀ x, g x c = c x}` has exact cardinality `|S|^10 - |S|^5`
IF AND ONLY IF there exist a UNIQUE optimal local strategy `g_opt` (`|W g_opt| = |S|^10`),
a UNIQUE vertex `v₀ : Fin 16`, and a UNIQUE neighborhood tuple `tup₀ : N(v₀) → S` such that `g`
agrees with `g_opt` on every input of every vertex `v ≠ v₀` and on every input `≠ tup₀` of `v₀`,
and disagrees with `g_opt` on `tup₀` at `v₀`. -/
theorem clebsch_runner_up_classification
    {S : Type*} [Fintype S] [DecidableEq S]
    (hS : 2 ≤ Fintype.card S)
    (g : Fin 16 → (Fin 16 → S) → S)
    (hlocal : ∀ x c₁ c₂, (∀ y, clebschAdj y x → c₁ y = c₂ y) → g x c₁ = g x c₂) :
    (Finset.univ.filter (fun c : Fin 16 → S => ∀ x, g x c = c x)).card =
      (Fintype.card S) ^ 10 - (Fintype.card S) ^ 5 ↔
    ∃! g_opt : Fin 16 → (Fin 16 → S) → S,
      (∀ x c₁ c₂, (∀ y, clebschAdj y x → c₁ y = c₂ y) → g_opt x c₁ = g_opt x c₂) ∧
      (Finset.univ.filter (fun c : Fin 16 → S => ∀ x, g_opt x c = c x)).card =
        (Fintype.card S) ^ 10 ∧
      ∃! v₀ : Fin 16, ∃! tup₀ : {u : Fin 16 // clebschAdj u v₀} → S,
        (∀ v : Fin 16, v ≠ v₀ → ∀ c : Fin 16 → S, g v c = g_opt v c) ∧
        (∀ c : Fin 16 → S, (fun u : {u : Fin 16 // clebschAdj u v₀} => c u.1) ≠ tup₀ →
          g v₀ c = g_opt v₀ c) ∧
        (∀ c : Fin 16 → S, (fun u : {u : Fin 16 // clebschAdj u v₀} => c u.1) = tup₀ →
          g v₀ c ≠ g_opt v₀ c) := by
  classical
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  let Wg := Finset.univ.filter (fun c : Fin 16 → S => ∀ x, g x c = c x)
  constructor
  · intro hWg_card
    -- Step 1: Apply Theorem 1 (`clebsch_equality_unique_completion`) to `C := Wg`!
    have hrec : ∀ x : Fin 16, ∀ c₁ ∈ Wg, ∀ c₂ ∈ Wg,
        (∀ y : Fin 16, clebschAdj y x → c₁ y = c₂ y) → c₁ x = c₂ x := by
      intro x c₁ hc₁ c₂ hc₂ hnbr
      rw [← (Finset.mem_filter.mp hc₁).2 x, ← (Finset.mem_filter.mp hc₂).2 x]
      exact hlocal x c₁ c₂ hnbr
    obtain ⟨instG, π, hsub, hCopt_card, hCopt_uniq⟩ :=
      clebsch_equality_unique_completion hS Wg hrec (le_of_eq hWg_card.symm)
    let _ : AddCommGroup S := instG
    let C_opt : Finset (Fin 16 → S) :=
      Finset.univ.filter (fun c => (fun v => π v (c v)) ∈ @clebschGroupCode S instG _ _)
    -- Step 2: Construct the optimal local strategy `g_opt` whose win set is `C_opt`!
    let g_opt : Fin 16 → (Fin 16 → S) → S := fun x c =>
      (π x).symm (∑ y ∈ Finset.univ.filter (fun y => clebschAdj y x), π y (c y))
    have hgopt_loc : ∀ x c₁ c₂, (∀ y, clebschAdj y x → c₁ y = c₂ y) → g_opt x c₁ = g_opt x c₂ := by
      intro x c₁ c₂ hnbr
      dsimp only [g_opt]; congr 1
      exact Finset.sum_congr rfl (fun y hy => congrArg (π y) (hnbr y (Finset.mem_filter.mp hy).2))
    have hWopt_eq : Finset.univ.filter (fun c : Fin 16 → S => ∀ x, g_opt x c = c x) = C_opt := by
      ext c
      simp only [C_opt, clebschGroupCode, Finset.mem_filter, Finset.mem_univ, true_and, g_opt]
      constructor
      · intro h x; have hx := h x; rw [Equiv.symm_apply_eq] at hx; exact hx.symm
      · intro h x; rw [Equiv.symm_apply_eq]; exact (h x).symm
    have hWopt_card : (Finset.univ.filter (fun c : Fin 16 → S => ∀ x, g_opt x c = c x)).card =
        (Fintype.card S) ^ 10 := by
      rw [hWopt_eq]; exact hCopt_card
    have hrec_opt : ∀ x : Fin 16, ∀ c₁ ∈ C_opt, ∀ c₂ ∈ C_opt,
        (∀ y : Fin 16, clebschAdj y x → c₁ y = c₂ y) → c₁ x = c₂ x := by
      intro x c₁ hc₁ c₂ hc₂ hnbr
      rw [← hWopt_eq] at hc₁ hc₂
      rw [← (Finset.mem_filter.mp hc₁).2 x, ← (Finset.mem_filter.mp hc₂).2 x]
      exact hgopt_loc x c₁ c₂ hnbr
    -- Helper: any `(v, c)` with `g v c ≠ g_opt v c` makes `tup(v, c)` UNUSED in `Wg`,
    -- hence `Wg = C_opt \ Fib v tup(v, c)`!
    let Fib : ∀ v : Fin 16, ({u : Fin 16 // clebschAdj u v} → S) → Finset (Fin 16 → S) :=
      fun v tup => C_opt.filter (fun c => (fun u : {u : Fin 16 // clebschAdj u v} => c u.1) = tup)
    have hFib_card : ∀ (v : Fin 16) (tup : {u : Fin 16 // clebschAdj u v} → S),
        (Fib v tup).card = (Fintype.card S) ^ 5 :=
      fun v tup => clebsch_optimal_fiber_card C_opt hrec_opt hCopt_card v tup
    have hne_forces_compl : ∀ (v : Fin 16) (c : Fin 16 → S), g v c ≠ g_opt v c →
        Wg = C_opt \ Fib v (fun u : {u : Fin 16 // clebschAdj u v} => c u.1) := by
      intro v c hneq
      let tup : {u : Fin 16 // clebschAdj u v} → S := fun u => c u.1
      have hdisj : Wg ⊆ C_opt \ Fib v tup := by
        intro d hd
        rw [Finset.mem_sdiff]
        refine ⟨hsub hd, fun hmem => hneq ?_⟩
        have htup := (Finset.mem_filter.mp hmem).2
        have hnbr : ∀ y : Fin 16, clebschAdj y v → c y = d y := fun y hy =>
          (congrFun htup ⟨y, hy⟩).symm
        have hd_opt : g_opt v d = d v := by
          have hd' : d ∈ Finset.univ.filter (fun x : Fin 16 → S => ∀ u, g_opt u x = x u) := by
            rw [hWopt_eq]; exact hsub hd
          exact (Finset.mem_filter.mp hd').2 v
        rw [hlocal v c d hnbr, (Finset.mem_filter.mp hd).2 v, ← hd_opt, ← hgopt_loc v c d hnbr]
      refine Finset.eq_of_subset_of_card_le hdisj ?_
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hCopt_card, hFib_card v tup, hWg_card]
    -- Step 3: There EXISTS at least one `(v₀, c₀)` where `g v₀ c₀ ≠ g_opt v₀ c₀`!
    have hex_diff : ∃ (v₀ : Fin 16) (c₀ : Fin 16 → S), g v₀ c₀ ≠ g_opt v₀ c₀ := by
      by_contra hall; push Not at hall
      have hsame : Wg = C_opt := by
        rw [← hWopt_eq]; ext c; simp [Wg, hall]
      have h1 : (Fintype.card S) ^ 10 - (Fintype.card S) ^ 5 = (Fintype.card S) ^ 10 := by
        rw [← hWg_card]
        change Wg.card = (Fintype.card S) ^ 10
        rw [hsame, hCopt_card]
      have hpow5_pos : 1 ≤ (Fintype.card S) ^ 5 := Nat.one_le_pow 5 _ (by omega)
      have hpow5_le : (Fintype.card S) ^ 5 ≤ (Fintype.card S) ^ 10 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rcases hex_diff with ⟨v₀, c₀, hc₀_ne⟩
    let tup₀ : {u : Fin 16 // clebschAdj u v₀} → S := fun u => c₀ u.1
    have hWg_eq0 : Wg = C_opt \ Fib v₀ tup₀ := hne_forces_compl v₀ c₀ hc₀_ne
    -- Step 4: NO OTHER `(v₁, c₁)` can disagree with `g_opt` (`K_5` 4-cycle perturbation)!
    have hdiff_iff : ∀ (v₁ : Fin 16) (c₁ : Fin 16 → S), g v₁ c₁ ≠ g_opt v₁ c₁ →
        v₁ = v₀ ∧ (fun u : {u : Fin 16 // clebschAdj u v₁} => c₁ u.1) =
          fun u : {u : Fin 16 // clebschAdj u v₁} => c₀ u.1 := by
      -- First show `v₁ = v₀` by `clebsch_k5_four_cycle_perturbation`!
      intro v₁ c₁ hne₁
      let tup₁ : {u : Fin 16 // clebschAdj u v₁} → S := fun u => c₁ u.1
      have hWg_eq1 : Wg = C_opt \ Fib v₁ tup₁ := hne_forces_compl v₁ c₁ hne₁
      have hFib_eq : Fib v₁ tup₁ = Fib v₀ tup₀ := by
        ext x
        have h1 := Finset.ext_iff.mp (hWg_eq1.symm.trans hWg_eq0) x
        simp only [Finset.mem_sdiff] at h1
        constructor
        · intro hx
          have hxC : x ∈ C_opt := (Finset.mem_filter.mp hx).1
          by_contra hx0; exact (h1.mpr ⟨hxC, hx0⟩).2 hx
        · intro hx
          have hxC : x ∈ C_opt := (Finset.mem_filter.mp hx).1
          by_contra hx1; exact (h1.mp ⟨hxC, hx1⟩).2 hx
      have hv10 : v₁ = v₀ := by
        by_contra hvne
        -- Pick nonzero `a : S` (from `2 ≤ |S|`) and a `K_5` 4-cycle perturbation `δ`!
        have hex_a : ∃ a : S, a ≠ 0 := by
          have hlt : ({(0 : S)} : Finset S).card < (Finset.univ : Finset S).card := by
            rw [Finset.card_singleton, Finset.card_univ]; omega
          obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          exact ⟨a, fun h => ha (by simp [h])⟩
        rcases hex_a with ⟨a, ha0⟩
        obtain ⟨δ, hδ_code, hδ_zero0, u_hit, hu_adj, hδ_hit⟩ :=
          clebsch_k5_four_cycle_perturbation a ha0 v₀ v₁ hvne
        -- Pick ANY codeword `w ∈ Fib v₀ tup₀` and perturb by `δ`!
        have hFib0_pos : 0 < (Fib v₀ tup₀).card := by
          rw [hFib_card v₀ tup₀]; have := Fintype.card_pos (α := S); positivity
        obtain ⟨w, hw0⟩ := Finset.card_pos.mp hFib0_pos
        have hwC : w ∈ C_opt := (Finset.mem_filter.mp hw0).1
        let w' : Fin 16 → S := fun x => (π x).symm (π x (w x) + δ x)
        have hw'C : w' ∈ C_opt := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hw_code := (Finset.mem_filter.mp ((Finset.mem_filter.mp hwC).2)).2
          have hδ_eq := (Finset.mem_filter.mp hδ_code).2
          rw [clebschGroupCode, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun x => ?_⟩
          dsimp only [w']
          simp only [Equiv.apply_symm_apply]
          rw [Finset.sum_add_distrib, ← hw_code x, ← hδ_eq x]
        have hw'0 : w' ∈ Fib v₀ tup₀ := by
          rw [Finset.mem_filter]
          refine ⟨hw'C, ?_⟩
          funext ⟨u, hu⟩
          have hwu := congrFun (Finset.mem_filter.mp hw0).2 ⟨u, hu⟩
          dsimp only [w']
          rw [hδ_zero0 u hu, add_zero, Equiv.symm_apply_apply]
          exact hwu
        -- Since `Fib v₀ tup₀ = Fib v₁ tup₁`, both `w` and `w'` agree on `N(v₁)`, contradicting `δ u_hit ≠ 0`!
        have hw1 : w ∈ Fib v₁ tup₁ := hFib_eq.symm ▸ hw0
        have hw'1 : w' ∈ Fib v₁ tup₁ := hFib_eq.symm ▸ hw'0
        have heq_hit : w' u_hit = w u_hit :=
          (congrFun (Finset.mem_filter.mp hw'1).2 ⟨u_hit, hu_adj⟩).trans
            (congrFun (Finset.mem_filter.mp hw1).2 ⟨u_hit, hu_adj⟩).symm
        have hπ_eq : π u_hit (w u_hit) + δ u_hit = π u_hit (w u_hit) := by
          have h := congrArg (π u_hit) heq_hit
          simpa [w'] using h
        have hδ0 : δ u_hit = 0 :=
          add_left_cancel (a := π u_hit (w u_hit)) (hπ_eq.trans (add_zero _).symm)
        exact hδ_hit hδ0
      subst hv10
      refine ⟨rfl, ?_⟩
      -- Both `tup₁` and `tup₀` are read off ANY `w ∈ Fib v₁ tup₁ = Fib v₁ tup₀`!
      have hFib0_pos : 0 < (Fib v₁ tup₀).card := by
        rw [hFib_card v₁ tup₀]; have := Fintype.card_pos (α := S); positivity
      obtain ⟨w, hw0⟩ := Finset.card_pos.mp hFib0_pos
      have hw1 : w ∈ Fib v₁ tup₁ := hFib_eq.symm ▸ hw0
      exact (Finset.mem_filter.mp hw1).2.symm.trans (Finset.mem_filter.mp hw0).2
    -- Assemble the perturbation properties for `(g_opt, v₀, tup₀)`!
    have hP_other : ∀ v : Fin 16, v ≠ v₀ → ∀ c : Fin 16 → S, g v c = g_opt v c := by
      intro v hv c; by_contra hne; exact hv (hdiff_iff v c hne).1
    have hP_same : ∀ c : Fin 16 → S, (fun u : {u : Fin 16 // clebschAdj u v₀} => c u.1) ≠ tup₀ →
        g v₀ c = g_opt v₀ c := by
      intro c hne; by_contra hdiff; exact hne (hdiff_iff v₀ c hdiff).2
    have hP_diff : ∀ c : Fin 16 → S, (fun u : {u : Fin 16 // clebschAdj u v₀} => c u.1) = tup₀ →
        g v₀ c ≠ g_opt v₀ c := by
      intro c heq
      have hnbr : ∀ y : Fin 16, clebschAdj y v₀ → c y = c₀ y := fun y hy => congrFun heq ⟨y, hy⟩
      rw [hlocal v₀ c c₀ hnbr, hgopt_loc v₀ c c₀ hnbr]
      exact hc₀_ne
    -- Step 5: Assemble joint uniqueness (`∃! g_opt`, `∃! v₀`, `∃! tup₀`)!
    have hex_ext : ∀ (v : Fin 16) (tup : {u : Fin 16 // clebschAdj u v} → S),
        ∃ c : Fin 16 → S, (fun u : {u : Fin 16 // clebschAdj u v} => c u.1) = tup := by
      intro v tup
      refine ⟨fun y => if h : clebschAdj y v then tup ⟨y, h⟩ else Classical.arbitrary S, ?_⟩
      funext ⟨u, hu⟩; simp [hu]
    refine ⟨g_opt, ⟨hgopt_loc, hWopt_card, v₀, ⟨tup₀, ⟨hP_other, hP_same, hP_diff⟩, ?_⟩, ?_⟩, ?_⟩
    · -- Uniqueness of `tup₀` for `(g_opt, v₀)`
      intro tup' ⟨_, _, hdiff'⟩
      obtain ⟨c, hc⟩ := hex_ext v₀ tup'
      exact hc.symm.trans (hdiff_iff v₀ c (hdiff' c hc)).2
    · -- Uniqueness of `v₀` for `g_opt`
      intro v' ⟨tup', ⟨_, _, hdiff'⟩, _⟩
      obtain ⟨c, hc⟩ := hex_ext v' tup'
      exact (hdiff_iff v' c (hdiff' c hc)).1
    · -- Uniqueness of `g_opt`
      intro g_opt' ⟨hloc', hopt', v', ⟨tup', ⟨hother', hsame', hdiff'⟩, _⟩, _⟩
      have hpert' := clebsch_single_perturbation_win_set hS g g_opt' hloc' hopt' v' tup'
        hother' hsame' hdiff'
      let Wopt' := Finset.univ.filter (fun c : Fin 16 → S => ∀ x, g_opt' x c = c x)
      have hrec' : ∀ x : Fin 16, ∀ c₁ ∈ Wopt', ∀ c₂ ∈ Wopt',
          (∀ y : Fin 16, clebschAdj y x → c₁ y = c₂ y) → c₁ x = c₂ x := by
        intro x c₁ hc₁ c₂ hc₂ hnbr
        rw [← (Finset.mem_filter.mp hc₁).2 x, ← (Finset.mem_filter.mp hc₂).2 x]
        exact hloc' x c₁ c₂ hnbr
      have hW'_eq : Wopt' = C_opt := hCopt_uniq Wopt' hpert'.2.1 hrec' hopt'
      exact clebsch_optimal_strategy_unique_of_win_set g_opt' g_opt hloc' hgopt_loc hopt'
        (hW'_eq.trans hWopt_eq.symm)
  · -- Direction (←): single-entry perturbation of an optimal strategy has win count `|S|^10 - |S|^5`!
    rintro ⟨g_opt, ⟨hloc_opt, hopt, v₀, ⟨tup₀, ⟨hother, hsame, hdiff⟩, _⟩, _⟩, _⟩
    exact (clebsch_single_perturbation_win_set hS g g_opt hloc_opt hopt v₀ tup₀
      hother hsame hdiff).2.2

end RunnerUpClassification

end GuessingNumbers
