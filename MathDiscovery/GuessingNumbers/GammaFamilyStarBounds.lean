import MathDiscovery.GuessingNumbers.MinimizingPairAndGammaFamily

/-!
# General-`m` (`m ≥ 5`) Star-Deleted Polymatroid Bounds & Quasigroup Local Decoders on `Γ_m`

This module proves, for EVERY `m ≥ 5`:
1. The exact graph automorphism group action on `Γ_m` (`gammaMRot`, `gammaMRefl`, `gammaMPerm`)
   acting transitively on vertices, on matching edges, and on cross edges.
2. The exact closed-form `6`-submodularity `S_{m-1}`-symmetrized polymatroid proof for matching edges
   (`gammaM_matching_F_bound`) and `11`-submodularity `(S_{m-2} × ℤ_2)`-symmetrized polymatroid proof
   for cross edges (`gammaM_cross_F_bound`), yielding `F(R) + F(R \ {u}) ≥ (2m + 3) · c` for EVERY
   edge `(v, u)` of `Γ_m` (`gammaM_star_deleted_F_bound`).
3. **Theorem (`gammaM_optimal_code_is_quasigroup`):** Every optimal recoverable code `C` of size
   `|S|^{3m - 2}` on `Γ_m` (`m ≥ 5`) has full support on every `N(v)` and every `{v} ∪ (N(v) \ {u})`,
   and induces `(m + 1)`-ary quasigroup local decoders `f v : (N(v) → S) → S` at every vertex.
4. **Master Frame Bijectivity Lemma (`frame_bijective_of_quasigroup_closure`):** Any `(3m - 2)`-subset
   `F ⊆ V(Γ_m)` whose forward/backward quasigroup closure covers `V(Γ_m)` bijects `{c // c ∈ C}`
   onto `(F → S)`.
-/

namespace GuessingNumbers

open MathDiscovery.InformationGeometryCore MathDiscovery.CausalPolymatroidZigZag
open MathDiscovery.StorageCodeRigidity

/-! ## Section 1: Automorphisms of `Γ_m` and Subgroup-Averaged Polymatroids -/

/-- Block rotation `(b, i) ↦ (b + r, i)` on `Γ_m`. -/
def gammaMRot (m : ℕ) (r : Fin 4) : Equiv.Perm (Fin 4 × Fin m) where
  toFun x := (x.1 + r, x.2)
  invFun x := (x.1 - r, x.2)
  left_inv x := Prod.ext (add_sub_cancel_right x.1 r) rfl
  right_inv x := Prod.ext (sub_add_cancel x.1 r) rfl

/-- Block reflection `(b, i) ↦ (-b, i)` swapping blocks `1 ↔ 3` and fixing `0, 2`. -/
def gammaMRefl (m : ℕ) : Equiv.Perm (Fin 4 × Fin m) where
  toFun x := (-x.1, x.2)
  invFun x := (-x.1, x.2)
  left_inv x := Prod.ext (neg_neg x.1) rfl
  right_inv x := Prod.ext (neg_neg x.1) rfl

/-- Slice permutation `(b, i) ↦ (b, σ i)` on `Γ_m`. -/
def gammaMPerm (m : ℕ) (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin 4 × Fin m) where
  toFun x := (x.1, σ x.2)
  invFun x := (x.1, σ.symm x.2)
  left_inv x := Prod.ext rfl (σ.symm_apply_apply x.2)
  right_inv x := Prod.ext rfl (σ.apply_symm_apply x.2)

/-- A permutation of `V(Γ_m)` is a graph automorphism if it preserves adjacency. -/
def IsGammaMAut (m : ℕ) (φ : Equiv.Perm (Fin 4 × Fin m)) : Prop :=
  ∀ x y : Fin 4 × Fin m, (gammaM m).Adj (φ x) (φ y) ↔ (gammaM m).Adj x y

lemma isGammaMAut_refl (m : ℕ) : IsGammaMAut m (Equiv.refl _) := fun _ _ => Iff.rfl

lemma isGammaMAut_trans {m : ℕ} {φ ψ : Equiv.Perm (Fin 4 × Fin m)}
    (hφ : IsGammaMAut m φ) (hψ : IsGammaMAut m ψ) : IsGammaMAut m (φ.trans ψ) :=
  fun x y => (hψ (φ x) (φ y)).trans (hφ x y)

lemma isGammaMAut_symm {m : ℕ} {φ : Equiv.Perm (Fin 4 × Fin m)}
    (hφ : IsGammaMAut m φ) : IsGammaMAut m φ.symm := fun x y => by
  have h := hφ (φ.symm x) (φ.symm y)
  simpa only [Equiv.apply_symm_apply] using h.symm

lemma gammaMRot_isAut (m : ℕ) (r : Fin 4) : IsGammaMAut m (gammaMRot m r) := by
  intro ⟨x1, x2⟩ ⟨y1, y2⟩
  change gammaMAdj m (x1 + r, x2) (y1 + r, y2) ↔ gammaMAdj m (x1, x2) (y1, y2)
  unfold gammaMAdj; dsimp only
  fin_cases x1 <;> fin_cases y1 <;> fin_cases r <;> simp

lemma gammaMRefl_isAut (m : ℕ) : IsGammaMAut m (gammaMRefl m) := by
  intro ⟨x1, x2⟩ ⟨y1, y2⟩
  change gammaMAdj m (-x1, x2) (-y1, y2) ↔ gammaMAdj m (x1, x2) (y1, y2)
  unfold gammaMAdj; dsimp only
  by_cases h2 : x2 = y2 <;> fin_cases x1 <;> fin_cases y1 <;> simp [h2] <;> decide

lemma gammaMPerm_isAut (m : ℕ) (σ : Equiv.Perm (Fin m)) : IsGammaMAut m (gammaMPerm m σ) := by
  intro ⟨x1, x2⟩ ⟨y1, y2⟩
  change gammaMAdj m (x1, σ x2) (y1, σ y2) ↔ gammaMAdj m (x1, x2) (y1, y2)
  unfold gammaMAdj; dsimp only
  simp [σ.injective.eq_iff]

lemma gammaMAut_neighborFinset {m : ℕ} {φ : Equiv.Perm (Fin 4 × Fin m)}
    (hφ : IsGammaMAut m φ) (v : Fin 4 × Fin m) :
    (gammaM m).neighborFinset (φ v) = ((gammaM m).neighborFinset v).image φ := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
  constructor
  · intro hadj
    refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact (hφ v (φ.symm w)).mp (by simpa only [Equiv.apply_symm_apply] using hadj)
  · rintro ⟨u, hu, rfl⟩
    rw [SimpleGraph.mem_neighborFinset] at hu
    exact (hφ v u).mpr hu

/-- Helper: given any `a ≠ b` and `c ≠ d` in `Fin m`, there exists `σ : Equiv.Perm (Fin m)`
mapping `a ↦ c` and `b ↦ d`. -/
lemma exists_perm_pair {α : Type*} [DecidableEq α] {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ : Equiv.Perm α, σ a = c ∧ σ b = d := by
  let τ₁ : Equiv.Perm α := Equiv.swap a c
  have h1 : τ₁ a = c := Equiv.swap_apply_left a c
  have hne : τ₁ b ≠ c := fun h => hab (τ₁.injective (h1.trans h.symm))
  let τ₂ : Equiv.Perm α := Equiv.swap (τ₁ b) d
  refine ⟨τ₁.trans τ₂, ?_, ?_⟩
  · change τ₂ (τ₁ a) = c
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne hne.symm hcd
  · change τ₂ (τ₁ b) = d
    exact Equiv.swap_apply_left (τ₁ b) d

/-- Any matching edge `(v, u)` (`v.2 = u.2`) is the image of `((0, 0), (1, 0))` under an automorphism. -/
lemma gammaM_exists_aut_matching {m : ℕ} (hm : 1 ≤ m) {v u : Fin 4 × Fin m}
    (hadj : (gammaM m).Adj v u) (hsame : v.2 = u.2) :
    ∃ φ : Equiv.Perm (Fin 4 × Fin m), IsGammaMAut m φ ∧
      φ (0, ⟨0, by omega⟩) = v ∧ φ (1, ⟨0, by omega⟩) = u := by
  rcases v with ⟨v1, v2⟩
  rcases u with ⟨u1, u2⟩
  dsimp only at hsame; subst hsame
  rcases hadj with ⟨_, h1 | h1⟩ | ⟨h2, _⟩
  · -- `u1 = v1 + 1`: use `gammaMRot m v1` after `gammaMPerm m (swap 0 v2)`
    let φ := (gammaMPerm m (Equiv.swap ⟨0, by omega⟩ v2)).trans (gammaMRot m v1)
    refine ⟨φ, isGammaMAut_trans (gammaMPerm_isAut m _) (gammaMRot_isAut m _), ?_, ?_⟩
    · change (0 + v1, Equiv.swap ⟨0, by omega⟩ v2 ⟨0, by omega⟩) = (v1, v2)
      simp
    · change (1 + v1, Equiv.swap ⟨0, by omega⟩ v2 ⟨0, by omega⟩) = (u1, v2)
      dsimp only at h1; rw [h1, add_comm]; simp
  · -- `v1 = u1 + 1` (so `u1 = v1 - 1 = (-1) + v1`): compose `gammaMRefl` then `gammaMRot v1`!
    let φ := ((gammaMRefl m).trans (gammaMPerm m (Equiv.swap ⟨0, by omega⟩ v2))).trans (gammaMRot m v1)
    refine ⟨φ, isGammaMAut_trans (isGammaMAut_trans (gammaMRefl_isAut m) (gammaMPerm_isAut m _))
        (gammaMRot_isAut m _), ?_, ?_⟩
    · change (-0 + v1, Equiv.swap ⟨0, by omega⟩ v2 ⟨0, by omega⟩) = (v1, v2)
      simp
    · change (-(1 : Fin 4) + v1, Equiv.swap ⟨0, by omega⟩ v2 ⟨0, by omega⟩) = (u1, v2)
      dsimp only at h1
      apply Prod.ext
      · rw [h1]; change -(1 : Fin 4) + (u1 + 1) = u1; fin_cases u1 <;> decide
      · simp
  · exact absurd rfl h2

/-- Any cross edge `(v, u)` (`v.2 ≠ u.2`) is the image of `((0, 0), (2, 1))` under an automorphism. -/
lemma gammaM_exists_aut_cross {m : ℕ} (hm : 2 ≤ m) {v u : Fin 4 × Fin m}
    (hadj : (gammaM m).Adj v u) (hdiff : v.2 ≠ u.2) :
    ∃ φ : Equiv.Perm (Fin 4 × Fin m), IsGammaMAut m φ ∧
      φ (0, ⟨0, by omega⟩) = v ∧ φ (2, ⟨1, by omega⟩) = u := by
  rcases v with ⟨v1, v2⟩
  rcases u with ⟨u1, u2⟩
  dsimp only at hdiff
  rcases hadj with ⟨h2, _⟩ | ⟨_, h1⟩
  · exact absurd h2 hdiff
  · have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
    obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_pair h01 hdiff
    let φ := (gammaMPerm m σ).trans (gammaMRot m v1)
    refine ⟨φ, isGammaMAut_trans (gammaMPerm_isAut m σ) (gammaMRot_isAut m v1), ?_, ?_⟩
    · change (0 + v1, σ ⟨0, by omega⟩) = (v1, v2)
      rw [hσ0, zero_add]
    · change (2 + v1, σ ⟨1, by omega⟩) = (u1, u2)
      exact Prod.ext (by rw [add_comm, h1]) hσ1

/-- Pullback of a polymatroid along a graph automorphism `φ`. -/
def pullPolymatroid {m : ℕ} (φ : Equiv.Perm (Fin 4 × Fin m))
    (F : Finset (Fin 4 × Fin m) → ℝ) (A : Finset (Fin 4 × Fin m)) : ℝ :=
  F (A.image φ)

lemma pullPolymatroid_spec {m : ℕ} {φ : Equiv.Perm (Fin 4 × Fin m)} (hφ : IsGammaMAut m φ)
    {F : Finset (Fin 4 × Fin m) → ℝ} {c : ℝ}
    (hpoly : IsPolymatroid F)
    (hgain : ∀ (v : Fin 4 × Fin m) (A : Finset (Fin 4 × Fin m)),
      v ∉ A → (∀ u ∈ A, ¬ (gammaM m).Adj u v) → F (insert v A) - F A = c) :
    IsPolymatroid (pullPolymatroid φ F) ∧
    (∀ (v : Fin 4 × Fin m) (A : Finset (Fin 4 × Fin m)),
      v ∉ A → (∀ u ∈ A, ¬ (gammaM m).Adj u v) →
      pullPolymatroid φ F (insert v A) - pullPolymatroid φ F A = c) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · unfold pullPolymatroid; rw [Finset.image_empty, hpoly.empty_eq]
  · intro A B hAB; exact hpoly.mono (Finset.image_subset_image hAB)
  · intro A B
    unfold pullPolymatroid
    rw [Finset.image_union, Finset.image_inter _ _ φ.injective]
    exact hpoly.submod (A.image φ) (B.image φ)
  · intro v A hv hno
    unfold pullPolymatroid
    rw [Finset.image_insert]
    refine hgain (φ v) (A.image φ) ?_ ?_
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨u, hu, heq⟩
      exact hv (φ.injective heq ▸ hu)
    · intro w hw hadj
      rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      exact hno u hu ((hφ u v).mp hadj)

/-- Generic finite-group average of a polymatroid over a subgroup `H` acting by graph automorphisms. -/
noncomputable def groupAvg {H : Type*} [Fintype H] [Group H] {m : ℕ}
    (act : H → Equiv.Perm (Fin 4 × Fin m))
    (F : Finset (Fin 4 × Fin m) → ℝ) (A : Finset (Fin 4 × Fin m)) : ℝ :=
  (∑ g : H, F (A.image (act g))) / (Fintype.card H : ℝ)

lemma groupAvg_spec {H : Type*} [Fintype H] [Group H] {m : ℕ}
    (act : H → Equiv.Perm (Fin 4 × Fin m))
    (hact_mul : ∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x))
    (hact_aut : ∀ g : H, IsGammaMAut m (act g))
    {F : Finset (Fin 4 × Fin m) → ℝ} {c : ℝ}
    (hpoly : IsPolymatroid F)
    (hgain : ∀ (v : Fin 4 × Fin m) (A : Finset (Fin 4 × Fin m)),
      v ∉ A → (∀ u ∈ A, ¬ (gammaM m).Adj u v) → F (insert v A) - F A = c) :
    IsPolymatroid (groupAvg act F) ∧
    (∀ (v : Fin 4 × Fin m) (A : Finset (Fin 4 × Fin m)),
      v ∉ A → (∀ u ∈ A, ¬ (gammaM m).Adj u v) →
      groupAvg act F (insert v A) - groupAvg act F A = c) ∧
    (∀ (h : H) (A : Finset (Fin 4 × Fin m)),
      groupAvg act F (A.image (act h)) = groupAvg act F A) ∧
    (∀ A : Finset (Fin 4 × Fin m), (∀ g : H, A.image (act g) = A) → groupAvg act F A = F A) := by
  have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hH_ne : (Fintype.card H : ℝ) ≠ 0 := ne_of_gt hH_pos
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold groupAvg
    simp [Finset.image_empty, hpoly.empty_eq]
  · intro A B hAB
    unfold groupAvg
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun g _ => hpoly.mono (Finset.image_subset_image hAB)) hH_pos.le
  · intro A B
    unfold groupAvg
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hH_pos.le
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [Finset.image_union, Finset.image_inter _ _ (act g).injective]
    exact hpoly.submod (A.image (act g)) (B.image (act g))
  · intro v A hv hno
    unfold groupAvg
    rw [← sub_div, ← Finset.sum_sub_distrib]
    have hterm : ∀ g : H, F ((insert v A).image (act g)) - F (A.image (act g)) = c := fun g =>
      (pullPolymatroid_spec (hact_aut g) hpoly hgain).2 v A hv hno
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ c hH_ne
  · intro h A
    unfold groupAvg
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
    congr 1
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, hact_mul g h z⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨act h z, ⟨z, hz, rfl⟩, (hact_mul g h z).symm⟩
  · intro A hinv
    unfold groupAvg
    simp_rw [hinv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ (F A) hH_ne

/-! ## Section 2: Exact Closed-Form Star-Deleted `F`-Bounds for ALL `m ≥ 5` -/

/-- Helper: `F`-polymatroid bulk gain when adjoining an independent set `I` with no edges to `S`. -/
lemma gammaM_gain_set {m : ℕ} {f : Finset (Fin 4 × Fin m) → ℝ} {c : ℝ}
    (hgain : ∀ (v : Fin 4 × Fin m) (A : Finset (Fin 4 × Fin m)),
      v ∉ A → (∀ u ∈ A, ¬ (gammaM m).Adj u v) → f (insert v A) - f A = c)
    (S I : Finset (Fin 4 × Fin m)) (hdisj : Disjoint S I)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ (gammaM m).Adj x y)
    (hcross : ∀ x ∈ I, ∀ u ∈ S, ¬ (gammaM m).Adj u x) :
    f (S ∪ I) = f S + (I.card : ℝ) * c :=
  polymatroid_union_indep_eq (gammaM m) f c hgain S I hdisj hind hcross

/-- Helper: single-block range finset `{(b, i) | lo ≤ i.val ∧ i.val < hi}`. -/
def blkRange (m : ℕ) (b : Fin 4) (lo hi : ℕ) : Finset (Fin 4 × Fin m) :=
  Finset.univ.filter (fun x => x.1 = b ∧ lo ≤ x.2.val ∧ x.2.val < hi)

@[simp] lemma mem_blkRange {m : ℕ} {b : Fin 4} {lo hi : ℕ} {x : Fin 4 × Fin m} :
    x ∈ blkRange m b lo hi ↔ x.1 = b ∧ lo ≤ x.2.val ∧ x.2.val < hi := by
  simp [blkRange]

lemma blkRange_card (m : ℕ) (b : Fin 4) (lo hi : ℕ) (_hlo : lo ≤ hi) (hhi : hi ≤ m) :
    (blkRange m b lo hi).card = hi - lo := by
  have heq : blkRange m b lo hi =
      (Finset.Ico lo hi).attach.image (fun k => (b, ⟨k.1, by have := (Finset.mem_Ico.mp k.2).2; omega⟩)) := by
    ext ⟨b', i⟩
    simp only [mem_blkRange, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_Ico, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h1, h2⟩
      exact ⟨i.val, ⟨h1, h2⟩, rfl, rfl⟩
    · rintro ⟨k, ⟨h1, h2⟩, rfl, hk⟩
      subst hk
      exact ⟨rfl, h1, h2⟩
  rw [heq, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Nat.card_Ico]
  · intro x y h
    have h2 := congrArg (fun p : Fin 4 × Fin m => p.2.val) h
    exact Subtype.ext h2

lemma blkRange_indep (m : ℕ) (b : Fin 4) (lo hi : ℕ) :
    ∀ x ∈ blkRange m b lo hi, ∀ y ∈ blkRange m b lo hi, ¬ (gammaM m).Adj x y := by
  rintro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy hadj
  rw [mem_blkRange] at hx hy
  have hx1 : x1 = b := hx.1
  have hy1 : y1 = b := hy.1
  rw [hx1, hy1] at hadj
  rcases hadj with ⟨_, h1 | h1⟩ | ⟨_, h1⟩ <;> (dsimp only at h1; fin_cases b <;> simp at h1)

set_option maxHeartbeats 1200000 in
/-- Core algebraic verification of the `S_{m-1}`-invariant matching-edge `F`-bound (opaque `f`). -/
private lemma gammaM_matching_F_core (m : ℕ) (hm : 5 ≤ m)
    (f : Finset (Fin 4 × Fin m) → ℝ) (c : ℝ)
    (hf_poly : IsPolymatroid f)
    (hf_gain : ∀ (v : Fin 4 × Fin m) (A : Finset (Fin 4 × Fin m)),
      v ∉ A → (∀ u ∈ A, ¬ (gammaM m).Adj u v) → f (insert v A) - f A = c)
    (hf_inv : ∀ (σ : Equiv.Perm (Fin m)), σ ⟨0, by omega⟩ = ⟨0, by omega⟩ →
      ∀ A : Finset (Fin 4 × Fin m), f (A.image (gammaMPerm m σ)) = f A) :
    let i0 : Fin m := ⟨0, by omega⟩
    let R : Finset (Fin 4 × Fin m) :=
      Finset.univ \ (insert (0, i0) (insert (3, i0) (blkRange m 2 1 m)))
    ((2 * m + 3 : ℕ) : ℝ) * c ≤ f R + f (R.erase (1, i0)) := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩
  let i3 : Fin m := ⟨3, by omega⟩
  let iL : Fin m := ⟨m - 1, by omega⟩
  let R : Finset (Fin 4 × Fin m) :=
    Finset.univ \ (insert (0, i0) (insert (3, i0) (blkRange m 2 1 m)))
  let Ru : Finset (Fin 4 × Fin m) := R.erase (1, i0)
  let A (i : Fin m) : Fin 4 × Fin m := (0, i)
  let B (i : Fin m) : Fin 4 × Fin m := (1, i)
  let D (i : Fin m) : Fin 4 × Fin m := (3, i)
  let BKp := blkRange m 1 1 (m - 1)
  let BK  := blkRange m 1 1 m
  let BM  := blkRange m 1 3 (m - 1)
  let DKp := blkRange m 3 1 (m - 1)
  let DK  := blkRange m 3 1 m
  let DM  := blkRange m 3 3 (m - 1)
  have hsym : ∀ (σ : Equiv.Perm (Fin m)) (hσ : σ i0 = i0) (X Y : Finset (Fin 4 × Fin m)),
      X.image (gammaMPerm m σ) = Y → f Y = f X := fun σ hσ X Y h => by
    rw [← h]; exact hf_inv σ hσ X
  have hsub : ∀ X Y : Finset (Fin 4 × Fin m), f (X ∪ Y) + f (X ∩ Y) ≤ f X + f Y :=
    hf_poly.submod
  have hmono : ∀ X Y : Finset (Fin 4 × Fin m), X ⊆ Y → f X ≤ f Y := fun _ _ h => hf_poly.mono h
  have hsingle : ∀ (v : Fin 4 × Fin m) (S : Finset (Fin 4 × Fin m)),
      v ∉ S → (∀ u ∈ S, ¬ (gammaM m).Adj u v) → f (insert v S) = f S + c := fun v S hv hno => by
    have h := hf_gain v S hv hno; linarith
  let X_core := ({A i1, A i2, B i0} : Finset _) ∪ BKp ∪ DKp
  let X_BLDKp := ({A i1, A i2, B iL} : Finset _) ∪ DKp
  let X_B0DLBKp := ({A i1, A i2, B i0, D iL} : Finset _) ∪ BKp
  let X_ALBKpDK := ({A i1, A i2, A iL} : Finset _) ∪ BKp ∪ DK
  let X_B0BKpDK := ({A i1, A i2, B i0} : Finset _) ∪ BKp ∪ DK
  -- 6 Submodularity inequalities:
  have hs1 := hsub X_core X_BLDKp
  have hs2 := hsub X_core X_B0DLBKp
  have hs3 := hsub X_ALBKpDK X_B0BKpDK
  have hs4 := hsub ({A i1, A i2, B i1, B i2} : Finset _) ({A i2, B i1, D i2} : Finset _)
  have hs5 := hsub ({A i2, B i2, D i1} : Finset _) ({A i2, D i1, D i2} : Finset _)
  have hs6 := hsub ({A i1, A i2, D i1, D i2} : Finset _) ({A i1, B i1, D i1, D i2} : Finset _)
  have hs1U : X_core ∪ X_BLDKp = ({A i1, A i2, B i0} : Finset _) ∪ BK ∪ DKp := by
    ext ⟨b, i⟩; fin_cases b <;>
      simp [X_core, X_BLDKp, A, B, BKp, BK, DKp, i0, i1, i2, iL, Fin.ext_iff]; omega
  have hs1I : X_core ∩ X_BLDKp = ({A i1, A i2} : Finset _) ∪ DKp := by
    ext ⟨b, i⟩; fin_cases b <;>
      simp [X_core, X_BLDKp, A, B, BKp, DKp, i0, i1, i2, iL, Fin.ext_iff]; omega
  have hs2U : X_core ∪ X_B0DLBKp = X_B0BKpDK := by
    ext ⟨b, i⟩; fin_cases b <;>
      simp [X_core, X_B0DLBKp, X_B0BKpDK, A, B, D, BKp, DKp, DK, i0, i1, i2, iL, Fin.ext_iff]; omega
  have hs2I : X_core ∩ X_B0DLBKp = ({A i1, A i2, B i0} : Finset _) ∪ BKp := by
    ext ⟨b, i⟩; fin_cases b <;>
      simp [X_core, X_B0DLBKp, A, B, D, BKp, DKp, i0, i1, i2, iL, Fin.ext_iff]
  have hs3U : X_ALBKpDK ∪ X_B0BKpDK = ({A i1, A i2, A iL, B i0} : Finset _) ∪ BKp ∪ DK := by
    ext ⟨b, i⟩; fin_cases b <;>
      simp [X_ALBKpDK, X_B0BKpDK, A, B, BKp, DK, i0, i1, i2, iL, Fin.ext_iff]
  have hs3I : X_ALBKpDK ∩ X_B0BKpDK = ({A i1, A i2} : Finset _) ∪ BKp ∪ DK := by
    ext ⟨b, i⟩; fin_cases b <;>
      simp [X_ALBKpDK, X_B0BKpDK, A, B, BKp, DK, i0, i1, i2, iL, Fin.ext_iff]
  have hs4U : ({A i1, A i2, B i1, B i2} : Finset _) ∪ ({A i2, B i1, D i2} : Finset _) =
      {A i1, A i2, B i1, B i2, D i2} := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
  have hs4I : ({A i1, A i2, B i1, B i2} : Finset _) ∩ ({A i2, B i1, D i2} : Finset _) =
      {A i2, B i1} := by
    ext ⟨b, i⟩; fin_cases b <;> simp [A, B, D, i1, i2, Fin.ext_iff]
  have hs5U : ({A i2, B i2, D i1} : Finset _) ∪ ({A i2, D i1, D i2} : Finset _) =
      {A i2, B i2, D i1, D i2} := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
  have hs5I : ({A i2, B i2, D i1} : Finset _) ∩ ({A i2, D i1, D i2} : Finset _) =
      {A i2, D i1} := by
    ext ⟨b, i⟩; fin_cases b <;> simp [A, B, D, i1, i2, Fin.ext_iff]
  have hs6U : ({A i1, A i2, D i1, D i2} : Finset _) ∪ ({A i1, B i1, D i1, D i2} : Finset _) =
      {A i1, A i2, B i1, D i1, D i2} := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
  have hs6I : ({A i1, A i2, D i1, D i2} : Finset _) ∩ ({A i1, B i1, D i1, D i2} : Finset _) =
      {A i1, D i1, D i2} := by
    ext ⟨b, i⟩; fin_cases b <;> simp [A, B, D, i1, i2, Fin.ext_iff]
  rw [hs1U, hs1I] at hs1; rw [hs2U, hs2I] at hs2; rw [hs3U, hs3I] at hs3
  rw [hs4U, hs4I] at hs4; rw [hs5U, hs5I] at hs5; rw [hs6U, hs6I] at hs6
  -- 10 Gain equations:
  have hg1 : f (insert (A iL) X_core) = f X_core + c := by
    refine hsingle (A iL) X_core ?_ ?_
    · simp [X_core, A, B, BKp, DKp, i0, i1, i2, iL, Fin.ext_iff]; omega
    · rintro ⟨b, i⟩ hu hadj
      fin_cases b <;> simp [X_core, A, B, BKp, DKp, i0, i1, i2, Fin.ext_iff] at hu <;>
        rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;>
        simp [A, iL, Fin.ext_iff] at h1 h2 <;> omega
  have hg2 : f (insert (D iL) X_BLDKp) = f X_BLDKp + c := by
    refine hsingle (D iL) X_BLDKp ?_ ?_
    · simp [X_BLDKp, A, B, D, DKp, i1, i2, iL, Fin.ext_iff]
    · rintro ⟨b, i⟩ hu hadj
      fin_cases b <;> simp [X_BLDKp, A, B, DKp, i1, i2, iL, Fin.ext_iff] at hu <;>
        rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;>
        simp [D, iL, Fin.ext_iff] at h1 h2 <;> omega
  have hg3 : f (insert (B iL) X_B0DLBKp) = f X_B0DLBKp + c := by
    refine hsingle (B iL) X_B0DLBKp ?_ ?_
    · simp [X_B0DLBKp, A, B, D, BKp, i0, i1, i2, iL, Fin.ext_iff]; omega
    · rintro ⟨b, i⟩ hu hadj
      fin_cases b <;> simp [X_B0DLBKp, A, B, D, BKp, i0, i1, i2, iL, Fin.ext_iff] at hu <;>
        rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;>
        simp [B, iL, Fin.ext_iff] at h1 h2 <;> omega
  have hg4 : f (({A i1, A i2, B i0} : Finset _) ∪ BKp) =
      f ({A i1, A i2, B i1, B i2} : Finset _) + ((m - 3 : ℕ) : ℝ) * c := by
    have hun : ({A i1, A i2, B i1, B i2} : Finset _) ∪ insert (B i0) BM =
        ({A i1, A i2, B i0} : Finset _) ∪ BKp := by
      ext ⟨b, i⟩; fin_cases b <;>
        simp [A, B, BM, BKp, i0, i1, i2, Fin.ext_iff]; omega
    rw [← hun]
    have hcard : (insert (B i0) BM).card = m - 3 := by
      rw [Finset.card_insert_of_notMem (by simp [B, BM, i0]), blkRange_card m 1 3 (m - 1) (by omega) (by omega)]
      omega
    rw [← hcard]
    refine gammaM_gain_set hf_gain _ _ ?_ ?_ ?_
    · rw [Finset.disjoint_left]; rintro ⟨b, i⟩ hx hy
      fin_cases b <;> simp [A, B, BM, i0, i1, i2, Fin.ext_iff] at hx hy; omega
    · rintro ⟨b1, j1⟩ hx ⟨b2, j2⟩ hy hadj
      fin_cases b1 <;> fin_cases b2 <;> simp [B, BM, i0] at hx hy;
        rcases hadj with ⟨_, h1 | h1⟩ | ⟨_, h1⟩ <;> simp at h1
    · rintro ⟨b1, j1⟩ hx ⟨b2, j2⟩ hu hadj
      fin_cases b1 <;> fin_cases b2 <;> simp [A, B, BM, i0, i1, i2, Fin.ext_iff] at hx hu <;>
        rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;> simp [Fin.ext_iff] at h1 h2; omega
  have hg5 : f (({A i1, A i2} : Finset _) ∪ DKp) =
      f ({A i1, A i2, D i1, D i2} : Finset _) + ((m - 4 : ℕ) : ℝ) * c := by
    have hun : ({A i1, A i2, D i1, D i2} : Finset _) ∪ DM = ({A i1, A i2} : Finset _) ∪ DKp := by
      ext ⟨b, i⟩; fin_cases b <;> simp [A, D, DM, DKp, i1, i2, Fin.ext_iff]; omega
    rw [← hun]
    have hcard : DM.card = m - 4 := by
      rw [blkRange_card m 3 3 (m - 1) (by omega) (by omega)]; omega
    rw [← hcard]
    refine gammaM_gain_set hf_gain _ _ ?_ (blkRange_indep m 3 3 (m - 1)) ?_
    · rw [Finset.disjoint_left]; rintro ⟨b, i⟩ hx hy
      fin_cases b <;> simp [A, D, DM, i1, i2, Fin.ext_iff] at hx hy; omega
    · rintro ⟨b1, j1⟩ hx ⟨b2, j2⟩ hu hadj
      fin_cases b1 <;> fin_cases b2 <;> simp [A, D, DM, i1, i2, Fin.ext_iff] at hx hu <;>
        rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;> simp [Fin.ext_iff] at h1 h2; omega
  have hg6 : f ({A i1} : Finset _) = c := by
    have h := hsingle (A i1) ∅ (Finset.notMem_empty _) (fun _ h => absurd h (Finset.notMem_empty _))
    rw [hf_poly.empty_eq, zero_add] at h; exact h
  have hg7 : f ({A i1, B i2} : Finset _) = f ({A i1} : Finset _) + c := by
    have heq : insert (B i2) ({A i1} : Finset _) = {A i1, B i2} := by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [← heq]
    refine hsingle (B i2) {A i1} (by simp [A, B]) ?_
    intro u hu hadj; rw [Finset.mem_singleton] at hu; subst hu
    rcases hadj with ⟨h2, _⟩ | ⟨_, h1⟩
    · simp [A, B, i1, i2, Fin.ext_iff] at h2
    · simp [A, B] at h1
  have hg8 : f ({A i1, D i2} : Finset _) = f ({A i1} : Finset _) + c := by
    have heq : insert (D i2) ({A i1} : Finset _) = {A i1, D i2} := by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [← heq]
    refine hsingle (D i2) {A i1} (by simp [A, D]) ?_
    intro u hu hadj; rw [Finset.mem_singleton] at hu; subst hu
    rcases hadj with ⟨h2, _⟩ | ⟨_, h1⟩
    · simp [A, D, i1, i2, Fin.ext_iff] at h2
    · simp [A, D] at h1
  have hg9 : f ({A i1, B i2, D i1, D i2} : Finset _) = f ({A i1, B i2, D i1} : Finset _) + c := by
    have heq : insert (D i2) ({A i1, B i2, D i1} : Finset _) = {A i1, B i2, D i1, D i2} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [← heq]
    refine hsingle (D i2) {A i1, B i2, D i1} (by simp [A, B, D, i1, i2, Fin.ext_iff]) ?_
    intro u hu hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;>
      rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;>
      simp [A, B, D, i1, i2, Fin.ext_iff] at h1 h2
  have hg10 : f ({A i2, B i1, B i2, D i1} : Finset _) = f ({A i2, B i2, D i1} : Finset _) + c := by
    have heq : insert (B i1) ({A i2, B i2, D i1} : Finset _) = {A i2, B i1, B i2, D i1} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [← heq]
    refine hsingle (B i1) {A i2, B i2, D i1} (by simp [A, B, D, i1, i2, Fin.ext_iff]) ?_
    intro u hu hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;>
      rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;>
      simp [A, B, D, i1, i2, Fin.ext_iff] at h1 h2
  -- 7 Monotonicity inequalities:
  have hm1 : f (insert (A iL) X_core) ≤ f R := hmono _ _ (by
    rintro ⟨b, i⟩ hx; fin_cases b <;>
      simp [X_core, R, A, B, BKp, DKp, i0, i1, i2, iL, Fin.ext_iff] at hx ⊢ <;> omega)
  have hm2 : f (insert (A iL) X_core) ≤ f (({A i1, A i2, A iL, B i0} : Finset _) ∪ BKp ∪ DK) :=
    hmono _ _ (by
      rintro ⟨b, i⟩ hx; fin_cases b <;>
        simp [X_core, A, B, BKp, DKp, DK, i0, i1, i2, iL, Fin.ext_iff] at hx ⊢ <;> omega)
  have hm3 : f X_ALBKpDK ≤ f Ru := hmono _ _ (by
    rintro ⟨b, i⟩ hx; fin_cases b <;>
      simp [X_ALBKpDK, Ru, R, A, BKp, DK, i0, i1, i2, iL, Fin.ext_iff] at hx ⊢ <;> omega)
  have hm4 : f (({A i2, A i3, B i1} : Finset _) ∪ DK) ≤ f (({A i2, A i3} : Finset _) ∪ BKp ∪ DK) :=
    hmono _ _ (by
      rintro ⟨b, i⟩ hx; fin_cases b <;>
        simp [A, B, BKp, DK, i1, i2, i3, Fin.ext_iff] at hx ⊢ <;> omega)
  have hm5 : f (({A i1, A i2, B i0, D i3} : Finset _) ∪ BK) ≤
      f (({A i1, A i2, B i0} : Finset _) ∪ BK ∪ DKp) :=
    hmono _ _ (by
      rintro ⟨b, i⟩ hx; fin_cases b <;>
        simp [A, B, D, BK, DKp, i0, i1, i2, i3, Fin.ext_iff] at hx ⊢ <;> omega)
  have hm6 : f ({A i2, B i1, B i2, D i1} : Finset _) ≤ f ({A i1, A i2, B i1, B i2, D i1} : Finset _) :=
    hmono _ _ (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; grind only)
  have hm7 : f ({A i2, B i1, D i1, D i2} : Finset _) ≤ f ({A i1, A i2, B i1, D i1, D i2} : Finset _) :=
    hmono _ _ (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; grind only)
  -- 10 Orbit equalities via explicit permutations fixing `i0`:
  let sw12 : Equiv.Perm (Fin m) := Equiv.swap i1 i2
  have hsw12 : sw12 i0 = i0 := Equiv.swap_apply_of_ne_of_ne (by simp [i0, i1, Fin.ext_iff]) (by simp [i0, i2, Fin.ext_iff])
  let sw13 : Equiv.Perm (Fin m) := Equiv.swap i1 i3
  have hsw13 : sw13 i0 = i0 := Equiv.swap_apply_of_ne_of_ne (by simp [i0, i1, Fin.ext_iff]) (by simp [i0, i3, Fin.ext_iff])
  let sw3L : Equiv.Perm (Fin m) := Equiv.swap i3 iL
  have hsw3L : sw3L i0 = i0 := Equiv.swap_apply_of_ne_of_ne (by simp [i0, i3, Fin.ext_iff]) (by simp [i0, iL, Fin.ext_iff]; omega)
  let cyc : Equiv.Perm (Fin m) := sw3L.trans sw13
  have hcyc : cyc i0 = i0 := by change sw13 (sw3L i0) = i0; rw [hsw3L, hsw13]
  have hsw13_val : ∀ j : Fin m, (sw13 j).val = if j = i1 then 3 else if j = i3 then 1 else j.val := by
    intro j
    by_cases h1 : j = i1
    · subst h1; simp [sw13, i1, i3]
    · by_cases h3 : j = i3
      · subst h3; simp [sw13, h1, i1, i3]
      · simp [sw13, Equiv.swap_apply_of_ne_of_ne h1 h3, h1, h3]
  have hoe1 : f (({A i2, A i3} : Finset _) ∪ BKp ∪ DK) = f (({A i1, A i2} : Finset _) ∪ BKp ∪ DK) :=
    hsym sw13 hsw13 _ _ (by
      ext x
      simp only [Finset.mem_image, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, (((rfl | rfl) | hy) | hy), rfl⟩
        · left; left; right; exact Prod.ext rfl (Equiv.swap_apply_left i1 i3)
        · left; left; left; exact Prod.ext rfl (Equiv.swap_apply_of_ne_of_ne (by simp [i1, i2, Fin.ext_iff] : i2 ≠ i1) (by simp [i2, i3, Fin.ext_iff] : i2 ≠ i3))
        · rcases y with ⟨b', j⟩; rw [mem_blkRange] at hy; rcases hy with ⟨rfl, h1, h2⟩
          dsimp only at h1 h2
          left; right; rw [mem_blkRange]; refine ⟨rfl, ?_, ?_⟩ <;>
            (dsimp only [gammaMPerm, Equiv.coe_fn_mk]; rw [hsw13_val]; split_ifs <;> omega)
        · rcases y with ⟨b', j⟩; rw [mem_blkRange] at hy; rcases hy with ⟨rfl, h1, h2⟩
          dsimp only at h1 h2
          right; rw [mem_blkRange]; refine ⟨rfl, ?_, (sw13 j).isLt⟩
          dsimp only [gammaMPerm, Equiv.coe_fn_mk]; rw [hsw13_val]; split_ifs <;> omega
      · rintro (((rfl | rfl) | hx) | hx)
        · exact ⟨A i2, by simp, Prod.ext rfl (Equiv.swap_apply_of_ne_of_ne (by simp [i1, i2, Fin.ext_iff] : i2 ≠ i1) (by simp [i2, i3, Fin.ext_iff] : i2 ≠ i3))⟩
        · exact ⟨A i1, by simp, Prod.ext rfl (Equiv.swap_apply_left i1 i3)⟩
        · rcases x with ⟨b, i⟩; rw [mem_blkRange] at hx; rcases hx with ⟨rfl, h1, h2⟩
          dsimp only at h1 h2
          refine ⟨(1, sw13 i), Or.inl (Or.inr ?_), Prod.ext rfl (Equiv.swap_apply_self i1 i3 i)⟩
          rw [mem_blkRange]; refine ⟨rfl, ?_, ?_⟩ <;>
            (dsimp only; rw [hsw13_val]; split_ifs <;> omega)
        · rcases x with ⟨b, i⟩; rw [mem_blkRange] at hx; rcases hx with ⟨rfl, h1, h2⟩
          dsimp only at h1 h2
          refine ⟨(3, sw13 i), Or.inr ?_, Prod.ext rfl (Equiv.swap_apply_self i1 i3 i)⟩
          rw [mem_blkRange]; refine ⟨rfl, ?_, (sw13 i).isLt⟩
          dsimp only; rw [hsw13_val]; split_ifs <;> omega)
  have hoe2 : f ({A i1, B i2, D i1} : Finset _) = f ({A i2, B i1, D i2} : Finset _) :=
    hsym sw12 hsw12 _ _ (by
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, (rfl | rfl | rfl), rfl⟩ <;>
          simp [gammaMPerm, sw12, A, B, D, Equiv.swap_apply_left, Equiv.swap_apply_right]
      · rintro (rfl | rfl | rfl)
        · exact ⟨A i2, by simp, Prod.ext rfl (Equiv.swap_apply_right i1 i2)⟩
        · exact ⟨B i1, by simp, Prod.ext rfl (Equiv.swap_apply_left i1 i2)⟩
        · exact ⟨D i2, by simp, Prod.ext rfl (Equiv.swap_apply_right i1 i2)⟩)
  have hoe3 : f ({A i1, A i2, B i1, B i2, D i1} : Finset _) =
      f ({A i1, A i2, B i1, B i2, D i2} : Finset _) :=
    hsym sw12 hsw12 _ _ (by
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, (rfl | rfl | rfl | rfl | rfl), rfl⟩ <;>
          simp [gammaMPerm, sw12, A, B, D, Equiv.swap_apply_left, Equiv.swap_apply_right]
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨A i2, by simp, Prod.ext rfl (Equiv.swap_apply_right i1 i2)⟩
        · exact ⟨A i1, by simp, Prod.ext rfl (Equiv.swap_apply_left i1 i2)⟩
        · exact ⟨B i2, by simp, Prod.ext rfl (Equiv.swap_apply_right i1 i2)⟩
        · exact ⟨B i1, by simp, Prod.ext rfl (Equiv.swap_apply_left i1 i2)⟩
        · exact ⟨D i2, by simp, Prod.ext rfl (Equiv.swap_apply_right i1 i2)⟩)
  have hoe4 : f ({A i1, B i2} : Finset _) = f ({A i2, B i1} : Finset _) :=
    hsym sw12 hsw12 _ _ (by
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, (rfl | rfl), rfl⟩ <;>
          simp [gammaMPerm, sw12, A, B, Equiv.swap_apply_left, Equiv.swap_apply_right]
      · rintro (rfl | rfl)
        · exact ⟨A i2, by simp, Prod.ext rfl (Equiv.swap_apply_right i1 i2)⟩
        · exact ⟨B i1, by simp, Prod.ext rfl (Equiv.swap_apply_left i1 i2)⟩)
  have hoe5 : f ({A i1, D i1, D i2} : Finset _) = f ({A i2, D i1, D i2} : Finset _) :=
    hsym sw12 hsw12 _ _ (by
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, (rfl | rfl | rfl), rfl⟩ <;>
          simp [gammaMPerm, sw12, A, D, Equiv.swap_apply_left, Equiv.swap_apply_right]
      · rintro (rfl | rfl | rfl)
        · exact ⟨A i2, by simp, Prod.ext rfl (Equiv.swap_apply_right i1 i2)⟩
        · exact ⟨D i2, by simp, Prod.ext rfl (Equiv.swap_apply_right i1 i2)⟩
        · exact ⟨D i1, by simp, Prod.ext rfl (Equiv.swap_apply_left i1 i2)⟩)
  have hoe6 : f ({A i1, B i1, D i1, D i2} : Finset _) = f ({A i2, B i2, D i1, D i2} : Finset _) :=
    hsym sw12 hsw12 _ _ (by
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, (rfl | rfl | rfl | rfl), rfl⟩ <;>
          simp [gammaMPerm, sw12, A, B, D, Equiv.swap_apply_left, Equiv.swap_apply_right]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨A i2, by simp, Prod.ext rfl (Equiv.swap_apply_right i1 i2)⟩
        · exact ⟨B i2, by simp, Prod.ext rfl (Equiv.swap_apply_right i1 i2)⟩
        · exact ⟨D i2, by simp, Prod.ext rfl (Equiv.swap_apply_right i1 i2)⟩
        · exact ⟨D i1, by simp, Prod.ext rfl (Equiv.swap_apply_left i1 i2)⟩)
  have hoe7 : f ({A i1, D i2} : Finset _) = f ({A i2, D i1} : Finset _) :=
    hsym sw12 hsw12 _ _ (by
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, (rfl | rfl), rfl⟩ <;>
          simp [gammaMPerm, sw12, A, D, Equiv.swap_apply_left, Equiv.swap_apply_right]
      · rintro (rfl | rfl)
        · exact ⟨A i2, by simp, Prod.ext rfl (Equiv.swap_apply_right i1 i2)⟩
        · exact ⟨D i1, by simp, Prod.ext rfl (Equiv.swap_apply_left i1 i2)⟩)
  have hoe8 : f (({A i2, A i3, B i1} : Finset _) ∪ DK) = f (insert (D iL) X_BLDKp) := by
    have hD_eq : insert (D iL) X_BLDKp = ({A i1, A i2, B iL} : Finset _) ∪ DK := by
      ext ⟨b, i⟩; fin_cases b <;>
        simp [X_BLDKp, A, B, D, DKp, DK, i1, i2, iL, Fin.ext_iff]; omega
    rw [hD_eq]
    have h3L1 : sw3L i1 = i1 := Equiv.swap_apply_of_ne_of_ne (by simp [i1, i3, Fin.ext_iff]) (by simp [i1, iL, Fin.ext_iff]; omega)
    have h3L2 : sw3L i2 = i2 := Equiv.swap_apply_of_ne_of_ne (by simp [i2, i3, Fin.ext_iff]) (by simp [i2, iL, Fin.ext_iff]; omega)
    have hcyc1 : cyc i1 = i3 := by
      change sw13 (sw3L i1) = i3; rw [h3L1]; exact Equiv.swap_apply_left i1 i3
    have hcyc2 : cyc i2 = i2 := by
      change sw13 (sw3L i2) = i2; rw [h3L2]
      exact Equiv.swap_apply_of_ne_of_ne (by simp [i1, i2, Fin.ext_iff]) (by simp [i2, i3, Fin.ext_iff])
    have hcycL : cyc iL = i1 := by
      change sw13 (sw3L iL) = i1
      rw [Equiv.swap_apply_right i3 iL, Equiv.swap_apply_right i1 i3]
    exact hsym cyc hcyc _ _ (by
      ext x
      simp only [Finset.mem_image, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, ((rfl | rfl | rfl) | hy), rfl⟩
        · left; right; left; exact Prod.ext rfl hcyc1
        · left; left; exact Prod.ext rfl hcyc2
        · left; right; right; exact Prod.ext rfl hcycL
        · rcases y with ⟨b', j⟩; rw [mem_blkRange] at hy; rcases hy with ⟨rfl, h1, h2⟩
          dsimp only at h1 h2
          right; rw [mem_blkRange]; refine ⟨rfl, ?_, (cyc j).isLt⟩
          dsimp only [gammaMPerm, Equiv.coe_fn_mk]
          by_contra hlt; push Not at hlt
          have h0 : cyc j = i0 := Fin.ext (by dsimp [i0]; omega)
          have hj0 : j = i0 := cyc.injective (h0.trans hcyc.symm)
          subst hj0; dsimp [i0] at h1; omega
      · rintro ((rfl | rfl | rfl) | hx)
        · exact ⟨A i2, by simp, Prod.ext rfl hcyc2⟩
        · exact ⟨A i1, by simp, Prod.ext rfl hcyc1⟩
        · exact ⟨B iL, by simp, Prod.ext rfl hcycL⟩
        · rcases x with ⟨b, i⟩; rw [mem_blkRange] at hx; rcases hx with ⟨rfl, h1, h2⟩
          dsimp only at h1 h2
          refine ⟨(3, cyc.symm i), Or.inr ?_, Prod.ext rfl (cyc.apply_symm_apply i)⟩
          rw [mem_blkRange]; refine ⟨rfl, ?_, (cyc.symm i).isLt⟩
          dsimp only
          by_contra hlt; push Not at hlt
          have h0 : cyc.symm i = i0 := Fin.ext (by dsimp [i0]; omega)
          have hi0 : i = i0 := by rw [← cyc.apply_symm_apply i, h0, hcyc]
          subst hi0; dsimp [i0] at h1; omega)
  have hoe9 : f (({A i1, A i2, B i0, D i3} : Finset _) ∪ BK) = f (insert (B iL) X_B0DLBKp) := by
    have hB_eq : insert (B iL) X_B0DLBKp = ({A i1, A i2, B i0, D iL} : Finset _) ∪ BK := by
      ext ⟨b, i⟩; fin_cases b <;>
        simp [X_B0DLBKp, A, B, D, BKp, BK, i0, i1, i2, iL, Fin.ext_iff]; omega
    rw [hB_eq]
    have h3L1 : sw3L i1 = i1 := Equiv.swap_apply_of_ne_of_ne (by simp [i1, i3, Fin.ext_iff]) (by simp [i1, iL, Fin.ext_iff]; omega)
    have h3L2 : sw3L i2 = i2 := Equiv.swap_apply_of_ne_of_ne (by simp [i2, i3, Fin.ext_iff]) (by simp [i2, iL, Fin.ext_iff]; omega)
    exact hsym sw3L hsw3L _ _ (by
      ext x
      simp only [Finset.mem_image, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, ((rfl | rfl | rfl | rfl) | hy), rfl⟩
        · left; left; exact Prod.ext rfl h3L1
        · left; right; left; exact Prod.ext rfl h3L2
        · left; right; right; left; exact Prod.ext rfl hsw3L
        · left; right; right; right; exact Prod.ext rfl (Equiv.swap_apply_right i3 iL)
        · rcases y with ⟨b', j⟩; rw [mem_blkRange] at hy; rcases hy with ⟨rfl, h1, h2⟩
          dsimp only at h1 h2
          right; rw [mem_blkRange]; refine ⟨rfl, ?_, (sw3L j).isLt⟩
          dsimp only [gammaMPerm, Equiv.coe_fn_mk]
          by_contra hlt; push Not at hlt
          have h0 : sw3L j = i0 := Fin.ext (by dsimp [i0]; omega)
          have hj0 : j = i0 := sw3L.injective (h0.trans hsw3L.symm)
          subst hj0; dsimp [i0] at h1; omega
      · rintro ((rfl | rfl | rfl | rfl) | hx)
        · exact ⟨A i1, by simp, Prod.ext rfl h3L1⟩
        · exact ⟨A i2, by simp, Prod.ext rfl h3L2⟩
        · exact ⟨B i0, by simp, Prod.ext rfl hsw3L⟩
        · exact ⟨D iL, by simp, Prod.ext rfl (Equiv.swap_apply_right i3 iL)⟩
        · rcases x with ⟨b, i⟩; rw [mem_blkRange] at hx; rcases hx with ⟨rfl, h1, h2⟩
          dsimp only at h1 h2
          refine ⟨(1, sw3L i), Or.inr ?_, Prod.ext rfl (Equiv.swap_apply_self i3 iL i)⟩
          rw [mem_blkRange]; refine ⟨rfl, ?_, (sw3L i).isLt⟩
          dsimp only
          by_contra hlt; push Not at hlt
          have h0 : sw3L i = i0 := Fin.ext (by dsimp [i0]; omega)
          have hi0 : i = i0 := by rw [← Equiv.swap_apply_self i3 iL i, h0, hsw3L]
          subst hi0; dsimp [i0] at h1; omega)
  have hoe10 : f ({A i2, B i1, D i1, D i2} : Finset _) = f ({A i1, B i2, D i1, D i2} : Finset _) :=
    hsym sw12 hsw12 _ _ (by
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, (rfl | rfl | rfl | rfl), rfl⟩ <;>
          simp [gammaMPerm, sw12, A, B, D, Equiv.swap_apply_left, Equiv.swap_apply_right]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨A i1, by simp, Prod.ext rfl (Equiv.swap_apply_left i1 i2)⟩
        · exact ⟨B i2, by simp, Prod.ext rfl (Equiv.swap_apply_right i1 i2)⟩
        · exact ⟨D i2, by simp, Prod.ext rfl (Equiv.swap_apply_right i1 i2)⟩
        · exact ⟨D i1, by simp, Prod.ext rfl (Equiv.swap_apply_left i1 i2)⟩)
  have hcast : ((2 * m + 3 : ℕ) : ℝ) = ((m - 3 : ℕ) : ℝ) + ((m - 4 : ℕ) : ℝ) + 10 := by
    have : 2 * m + 3 = (m - 3) + (m - 4) + 10 := by omega
    exact_mod_cast this
  rw [hcast]
  linarith only [hs1, hs2, hs3, hs4, hs5, hs6,
    hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10,
    hm1, hm2, hm3, hm4, hm5, hm6, hm7,
    hoe1, hoe2, hoe3, hoe4, hoe5, hoe6, hoe7, hoe8, hoe9, hoe10]

/-- **Matching-Edge Star-Deleted Polymatroid Bound (`m ≥ 5`):**
For the canonical matching edge `(A_0, B_0) = ((0, 0), (1, 0))` in `Γ_m` (`m ≥ 5`),
with `R = V \ ({A_0, D_0} ∪ {C_1, ..., C_{m-1}})`, ANY polymatroid `F` with exact non-neighbor
gain `c` satisfies `F(R) + F(R \ {B_0}) ≥ (2m + 3) · c`.
Proof: Exact `6`-submodularity, `10`-gain, `7`-monotonicity `S_{m-1}`-symmetrized certificate. -/
theorem gammaM_matching_F_bound (m : ℕ) (hm : 5 ≤ m)
    (F : Finset (Fin 4 × Fin m) → ℝ) (c : ℝ)
    (hpoly : IsPolymatroid F)
    (hgain : ∀ (v : Fin 4 × Fin m) (A : Finset (Fin 4 × Fin m)),
      v ∉ A → (∀ u ∈ A, ¬ (gammaM m).Adj u v) → F (insert v A) - F A = c) :
    let i0 : Fin m := ⟨0, by omega⟩
    let R : Finset (Fin 4 × Fin m) :=
      Finset.univ \ (insert (0, i0) (insert (3, i0) (blkRange m 2 1 m)))
    ((2 * m + 3 : ℕ) : ℝ) * c ≤ F R + F (R.erase (1, i0)) := by
  classical
  let i0 : Fin m := ⟨0, by omega⟩
  let R : Finset (Fin 4 × Fin m) :=
    Finset.univ \ (insert (0, i0) (insert (3, i0) (blkRange m 2 1 m)))
  let Ru : Finset (Fin 4 × Fin m) := R.erase (1, i0)
  let H := {σ : Equiv.Perm (Fin m) // σ i0 = i0}
  let _instH : Group H :=
    { mul := fun σ τ => ⟨τ.1.trans σ.1, by change σ.1 (τ.1 i0) = i0; rw [τ.2, σ.2]⟩
      one := ⟨Equiv.refl _, rfl⟩
      inv := fun σ => ⟨σ.1.symm, by rw [Equiv.symm_apply_eq]; exact σ.2.symm⟩
      mul_assoc := fun a b c => Subtype.ext (Equiv.ext fun _ => rfl)
      one_mul := fun a => Subtype.ext (Equiv.ext fun _ => rfl)
      mul_one := fun a => Subtype.ext (Equiv.ext fun _ => rfl)
      inv_mul_cancel := fun a => Subtype.ext (Equiv.ext fun x => a.1.symm_apply_apply x) }
  let act : H → Equiv.Perm (Fin 4 × Fin m) := fun σ => gammaMPerm m σ.1
  have hact_mul : ∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x) := fun _ _ _ => rfl
  have hact_aut : ∀ g : H, IsGammaMAut m (act g) := fun g => gammaMPerm_isAut m g.1
  obtain ⟨hf_poly, hf_gain, hf_inv, hf_fix⟩ := groupAvg_spec act hact_mul hact_aut hpoly hgain
  have hR_inv : ∀ g : H, R.image (act g) = R := by
    intro g
    have hmem_iff : ∀ y : Fin 4 × Fin m, y ∈ R ↔
        ¬ ((y.1 = 0 ∧ y.2 = i0) ∨ (y.1 = 3 ∧ y.2 = i0) ∨ (y.1 = 2 ∧ 1 ≤ y.2.val ∧ y.2.val < m)) := by
      intro ⟨b', j⟩; simp [R, Prod.mk.injEq]
    have hpres : ∀ y : Fin 4 × Fin m, act g y ∈ R ↔ y ∈ R := by
      intro ⟨b', j⟩
      rw [hmem_iff, hmem_iff]
      change ¬ (((b' = 0 ∧ g.1 j = i0) ∨ (b' = 3 ∧ g.1 j = i0) ∨
        (b' = 2 ∧ 1 ≤ (g.1 j).val ∧ (g.1 j).val < m))) ↔ _
      have hg0 : g.1 j = i0 ↔ j = i0 := ⟨fun h => g.1.injective (h.trans g.2.symm), fun h => h ▸ g.2⟩
      have hge1 : 1 ≤ (g.1 j).val ↔ 1 ≤ j.val := by
        have hiff : g.1 j ≠ i0 ↔ j ≠ i0 := not_congr hg0
        have h1 : ∀ k : Fin m, 1 ≤ k.val ↔ k ≠ i0 := fun k => by
          constructor
          · intro hk h; subst h; dsimp [i0] at hk; omega
          · intro hk; by_contra hlt; exact hk (Fin.ext (by dsimp [i0]; omega))
        rw [h1, h1, hiff]
      simp [hg0, hge1]
    ext x; rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hyR, rfl⟩; exact (hpres y).mpr hyR
    · intro hxR
      exact ⟨(act g).symm x, (hpres _).mp (by simpa using hxR), (act g).apply_symm_apply x⟩
  have hRu_inv : ∀ g : H, Ru.image (act g) = Ru := by
    intro g; ext x
    have hact_B0 : act g (1, i0) = (1, i0) := Prod.ext rfl g.2
    simp only [Ru, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨y, ⟨hne, hyR⟩, rfl⟩
      refine ⟨fun h => hne ((act g).injective (h.trans hact_B0.symm)), ?_⟩
      rw [← hR_inv g]; exact Finset.mem_image_of_mem _ hyR
    · rintro ⟨hne, hxR⟩
      rw [← hR_inv g] at hxR
      rcases Finset.mem_image.mp hxR with ⟨y, hyR, rfl⟩
      exact ⟨y, ⟨fun h => hne (by rw [h, hact_B0]), hyR⟩, rfl⟩
  have hcore := gammaM_matching_F_core m hm (groupAvg act F) c hf_poly hf_gain
    (fun σ hσ A => hf_inv ⟨σ, hσ⟩ A)
  dsimp only at hcore ⊢
  rwa [hf_fix R hR_inv, hf_fix Ru hRu_inv] at hcore

set_option maxHeartbeats 800000 in
/-- Core algebraic verification of the `(S_{m-2} × ℤ_2)`-invariant cross-edge `F`-bound (opaque `f`). -/
private lemma gammaM_cross_F_core (m : ℕ) (hm : 5 ≤ m)
    (f : Finset (Fin 4 × Fin m) → ℝ) (c : ℝ)
    (hf_poly : IsPolymatroid f)
    (hf_gain : ∀ (v : Fin 4 × Fin m) (A : Finset (Fin 4 × Fin m)),
      v ∉ A → (∀ u ∈ A, ¬ (gammaM m).Adj u v) → f (insert v A) - f A = c)
    (hf_inv : ∀ (fl : Bool) (σ : Equiv.Perm (Fin m)),
      σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → σ ⟨1, by omega⟩ = ⟨1, by omega⟩ →
      ∀ A : Finset (Fin 4 × Fin m),
        f (A.image (if fl then (gammaMPerm m σ).trans (gammaMRefl m) else gammaMPerm m σ)) = f A) :
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    let R : Finset (Fin 4 × Fin m) :=
      Finset.univ \ (insert (0, i0) (insert (1, i0) (insert (3, i0) (blkRange m 2 2 m))))
    ((2 * m + 3 : ℕ) : ℝ) * c ≤ f R + f (R.erase (2, i1)) := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩
  let i3 : Fin m := ⟨3, by omega⟩
  let iL : Fin m := ⟨m - 1, by omega⟩
  let R : Finset (Fin 4 × Fin m) :=
    Finset.univ \ (insert (0, i0) (insert (1, i0) (insert (3, i0) (blkRange m 2 2 m))))
  let Ru : Finset (Fin 4 × Fin m) := R.erase (2, i1)
  let A (i : Fin m) : Fin 4 × Fin m := (0, i)
  let B (i : Fin m) : Fin 4 × Fin m := (1, i)
  let C (i : Fin m) : Fin 4 × Fin m := (2, i)
  let D (i : Fin m) : Fin 4 × Fin m := (3, i)
  let AT := blkRange m 0 3 m
  let BT := blkRange m 1 3 m
  let Amid := blkRange m 0 3 (m - 1)
  let Bmid3 := blkRange m 1 3 (m - 1)
  let Bmid4 := blkRange m 1 4 (m - 1)
  have hsub : ∀ X Y : Finset (Fin 4 × Fin m), f (X ∪ Y) + f (X ∩ Y) ≤ f X + f Y := hf_poly.submod
  have hmono : ∀ X Y : Finset (Fin 4 × Fin m), X ⊆ Y → f X ≤ f Y := fun _ _ h => hf_poly.mono h
  have hsingle : ∀ (v : Fin 4 × Fin m) (S : Finset (Fin 4 × Fin m)),
      v ∉ S → (∀ u ∈ S, ¬ (gammaM m).Adj u v) → f (insert v S) = f S + c := fun v S hv hno => by
    have h := hf_gain v S hv hno; linarith
  have hsym : ∀ (fl : Bool) (σ : Equiv.Perm (Fin m)) (h0 : σ i0 = i0) (h1 : σ i1 = i1)
      (X Y : Finset (Fin 4 × Fin m)),
      X.image (if fl then (gammaMPerm m σ).trans (gammaMRefl m) else gammaMPerm m σ) = Y →
      f Y = f X := fun fl σ h0 h1 X Y h => by rw [← h]; exact hf_inv fl σ h0 h1 X
  have hs1 := hsub ({A i1, A i2, B i1, B i2, C i0, C i1, D iL} : Finset _) ({A i1, A i2, B i1, C i0, D i2} : Finset _)
  have hs2 := hsub ({A i1, A i2, A i3, B i1, B i2, B i3, C i0, C i1} : Finset _) ({A i1, A i2, B i1, B i2, B i3, C i0, C i1, D i2} : Finset _)
  have hs3 := hsub ({A i1, A i2, B i1, B i2, C i0, C i1, D i1, D i2} : Finset _) ({A i1, A i2, B i1, B i2, C i0, C i1, D i2, D iL} : Finset _)
  have hs4 := hsub ({A i1, B i1} : Finset _) ({A i1, C i0} : Finset _)
  have hs5 := hsub ({A i1, B i1, C i0} : Finset _) ({B i1, C i0, D i2} : Finset _)
  have hs6 := hsub ({A i1, A i2, B i1, C i0} : Finset _) ({A i1, A i2, B i1, D i2} : Finset _)
  have hs7 := hsub ({A i1, A i2, B i1, B i2, C i0, C i1} : Finset _) ({A i1, B i2, C i0, C i1, D i1} : Finset _)
  have hs8 := hsub ({A i1, B i2, C i0, D i1} : Finset _) ({A i2, B i2, C i0, D i1} : Finset _)
  have hs9 := hsub ({A i1, A i2, B i2, C i0, D i1} : Finset _) ({A i1, A i2, B i2, D i1, D i2} : Finset _)
  have hs10 := hsub ({A i1, A i2, B i1, B i2, C i0, D i2} : Finset _) ({A i1, A i2, B i1, B i2, D i1, D i2} : Finset _)
  have hs11 := hsub ({A i1, A i2, B i1, B i2, C i0, C i1, D i1} : Finset _) ({A i1, A i2, B i1, B i2, C i0, D i1, D i2} : Finset _)
  have hne01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hne02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have hne03 : i0 ≠ i3 := by simp [i0, i3, Fin.ext_iff]
  have hne0L : i0 ≠ iL := by simp [i0, iL, Fin.ext_iff]; omega
  have hne12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have hne13 : i1 ≠ i3 := by simp [i1, i3, Fin.ext_iff]
  have hne1L : i1 ≠ iL := by simp [i1, iL, Fin.ext_iff]; omega
  have hne23 : i2 ≠ i3 := by simp [i2, i3, Fin.ext_iff]
  have hne2L : i2 ≠ iL := by simp [i2, iL, Fin.ext_iff]; omega
  have hne3L : i3 ≠ iL := by simp [i3, iL, Fin.ext_iff]; omega
  have hs1U : ({A i1, A i2, B i1, B i2, C i0, C i1, D iL} : Finset _) ∪ {A i1, A i2, B i1, C i0, D i2} =
      {A i1, A i2, B i1, B i2, C i0, C i1, D i2, D iL} := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
  have hs1I : ({A i1, A i2, B i1, B i2, C i0, C i1, D iL} : Finset _) ∩ {A i1, A i2, B i1, C i0, D i2} =
      {A i1, A i2, B i1, C i0} := by
    ext ⟨b, i⟩; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, A, B, C, D, Prod.mk.injEq]; grind only
  have hs2U : ({A i1, A i2, A i3, B i1, B i2, B i3, C i0, C i1} : Finset _) ∪ {A i1, A i2, B i1, B i2, B i3, C i0, C i1, D i2} =
      {A i1, A i2, A i3, B i1, B i2, B i3, C i0, C i1, D i2} := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
  have hs2I : ({A i1, A i2, A i3, B i1, B i2, B i3, C i0, C i1} : Finset _) ∩ {A i1, A i2, B i1, B i2, B i3, C i0, C i1, D i2} =
      {A i1, A i2, B i1, B i2, B i3, C i0, C i1} := by
    ext ⟨b, i⟩; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, A, B, C, D, Prod.mk.injEq]; grind only
  have hs3U : ({A i1, A i2, B i1, B i2, C i0, C i1, D i1, D i2} : Finset _) ∪ {A i1, A i2, B i1, B i2, C i0, C i1, D i2, D iL} =
      {A i1, A i2, B i1, B i2, C i0, C i1, D i1, D i2, D iL} := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
  have hs3I : ({A i1, A i2, B i1, B i2, C i0, C i1, D i1, D i2} : Finset _) ∩ {A i1, A i2, B i1, B i2, C i0, C i1, D i2, D iL} =
      {A i1, A i2, B i1, B i2, C i0, C i1, D i2} := by
    ext ⟨b, i⟩; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, A, B, C, D, Prod.mk.injEq]; grind only
  have hs4U : ({A i1, B i1} : Finset _) ∪ {A i1, C i0} = {A i1, B i1, C i0} := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
  have hs4I : ({A i1, B i1} : Finset _) ∩ {A i1, C i0} = {A i1} := by
    ext ⟨b, i⟩; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, A, B, C, Prod.mk.injEq]; grind only
  have hs5U : ({A i1, B i1, C i0} : Finset _) ∪ {B i1, C i0, D i2} = {A i1, B i1, C i0, D i2} := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
  have hs5I : ({A i1, B i1, C i0} : Finset _) ∩ {B i1, C i0, D i2} = {B i1, C i0} := by
    ext ⟨b, i⟩; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, A, B, C, D, Prod.mk.injEq]; grind only
  have hs6U : ({A i1, A i2, B i1, C i0} : Finset _) ∪ {A i1, A i2, B i1, D i2} = {A i1, A i2, B i1, C i0, D i2} := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
  have hs6I : ({A i1, A i2, B i1, C i0} : Finset _) ∩ {A i1, A i2, B i1, D i2} = {A i1, A i2, B i1} := by
    ext ⟨b, i⟩; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, A, B, C, D, Prod.mk.injEq]; grind only
  have hs7U : ({A i1, A i2, B i1, B i2, C i0, C i1} : Finset _) ∪ {A i1, B i2, C i0, C i1, D i1} =
      {A i1, A i2, B i1, B i2, C i0, C i1, D i1} := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
  have hs7I : ({A i1, A i2, B i1, B i2, C i0, C i1} : Finset _) ∩ {A i1, B i2, C i0, C i1, D i1} =
      {A i1, B i2, C i0, C i1} := by
    ext ⟨b, i⟩; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, A, B, C, D, Prod.mk.injEq]; grind only
  have hs8U : ({A i1, B i2, C i0, D i1} : Finset _) ∪ {A i2, B i2, C i0, D i1} =
      {A i1, A i2, B i2, C i0, D i1} := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
  have hs8I : ({A i1, B i2, C i0, D i1} : Finset _) ∩ {A i2, B i2, C i0, D i1} =
      {B i2, C i0, D i1} := by
    ext ⟨b, i⟩; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, A, B, C, D, Prod.mk.injEq]; grind only
  have hs9U : ({A i1, A i2, B i2, C i0, D i1} : Finset _) ∪ {A i1, A i2, B i2, D i1, D i2} =
      {A i1, A i2, B i2, C i0, D i1, D i2} := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
  have hs9I : ({A i1, A i2, B i2, C i0, D i1} : Finset _) ∩ {A i1, A i2, B i2, D i1, D i2} =
      {A i1, A i2, B i2, D i1} := by
    ext ⟨b, i⟩; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, A, B, C, D, Prod.mk.injEq]; grind only
  have hs10U : ({A i1, A i2, B i1, B i2, C i0, D i2} : Finset _) ∪ {A i1, A i2, B i1, B i2, D i1, D i2} =
      {A i1, A i2, B i1, B i2, C i0, D i1, D i2} := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
  have hs10I : ({A i1, A i2, B i1, B i2, C i0, D i2} : Finset _) ∩ {A i1, A i2, B i1, B i2, D i1, D i2} =
      {A i1, A i2, B i1, B i2, D i2} := by
    ext ⟨b, i⟩; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, A, B, C, D, Prod.mk.injEq]; grind only
  have hs11U : ({A i1, A i2, B i1, B i2, C i0, C i1, D i1} : Finset _) ∪ {A i1, A i2, B i1, B i2, C i0, D i1, D i2} =
      {A i1, A i2, B i1, B i2, C i0, C i1, D i1, D i2} := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
  have hs11I : ({A i1, A i2, B i1, B i2, C i0, C i1, D i1} : Finset _) ∩ {A i1, A i2, B i1, B i2, C i0, D i1, D i2} =
      {A i1, A i2, B i1, B i2, C i0, D i1} := by
    ext ⟨b, i⟩; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, A, B, C, D, Prod.mk.injEq]; grind only
  rw [hs1U, hs1I] at hs1; rw [hs2U, hs2I] at hs2; rw [hs3U, hs3I] at hs3
  rw [hs4U, hs4I] at hs4; rw [hs5U, hs5I] at hs5; rw [hs6U, hs6I] at hs6
  rw [hs7U, hs7I] at hs7; rw [hs8U, hs8I] at hs8; rw [hs9U, hs9I] at hs9
  rw [hs10U, hs10I] at hs10; rw [hs11U, hs11I] at hs11
  -- 13 Gain equations:
  have hg1 : f ({A i1} : Finset _) = c := by
    have h := hsingle (A i1) ∅ (Finset.notMem_empty _) (fun _ h => absurd h (Finset.notMem_empty _))
    rw [hf_poly.empty_eq, zero_add] at h; exact h
  have hg2 : f ({C i0} : Finset _) = c := by
    have h := hsingle (C i0) ∅ (Finset.notMem_empty _) (fun _ h => absurd h (Finset.notMem_empty _))
    rw [hf_poly.empty_eq, zero_add] at h; exact h
  have hg3 : f ({A i1, A i2, B i1} : Finset _) = f ({A i1, B i1} : Finset _) + c := by
    have heq : insert (A i2) ({A i1, B i1} : Finset _) = {A i1, A i2, B i1} := by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [← heq]; refine hsingle (A i2) _ (by simp [A, B, i1, i2, Fin.ext_iff]) ?_
    intro u hu hadj; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;> simp [A, B, i1, i2, Fin.ext_iff] at h1 h2
  have hg4 : f ({B i1, C i0} : Finset _) = f ({C i0} : Finset _) + c := by
    have heq : insert (B i1) ({C i0} : Finset _) = {B i1, C i0} := by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [← heq]; refine hsingle (B i1) _ (by simp [B, C]) ?_
    intro u hu hadj; rw [Finset.mem_singleton] at hu; subst hu
    rcases hadj with ⟨h2, _⟩ | ⟨_, h1⟩
    · simp [B, C, i0, i1, Fin.ext_iff] at h2
    · simp [B, C] at h1
  have hg5 : f ({A i1, C i0, C i1} : Finset _) = f ({A i1, C i0} : Finset _) + c := by
    have heq : insert (C i1) ({A i1, C i0} : Finset _) = {A i1, C i0, C i1} := by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [← heq]; refine hsingle (C i1) _ (by simp [A, C, i0, i1, Fin.ext_iff]) ?_
    intro u hu hadj; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;> simp [A, C, i1, Fin.ext_iff] at h1 h2
  have hg6 : f ({A i1, B i2, C i0, C i1} : Finset _) = f ({A i1, C i0, C i1} : Finset _) + c := by
    have heq : insert (B i2) ({A i1, C i0, C i1} : Finset _) = {A i1, B i2, C i0, C i1} := by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [← heq]; refine hsingle (B i2) _ (by simp [A, B, C]) ?_
    intro u hu hadj; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;> simp [A, B, C, i0, i1, i2, Fin.ext_iff] at h1 h2
  have hg7 : f ({A i1, A i2, B i1, B i2, B i3, C i0, C i1} : Finset _) =
      f ({A i1, A i2, B i1, B i2, C i0, C i1} : Finset _) + c := by
    have heq : insert (B i3) ({A i1, A i2, B i1, B i2, C i0, C i1} : Finset _) =
        {A i1, A i2, B i1, B i2, B i3, C i0, C i1} := by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [← heq]; refine hsingle (B i3) _ (by simp [A, B, C, i1, i2, i3, Fin.ext_iff]) ?_
    intro u hu hadj; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;> simp [A, B, C, i0, i1, i2, i3, Fin.ext_iff] at h1 h2
  have hg8 : f ({A i2, B i1, B i2, C i0, D i1} : Finset _) =
      f ({A i2, B i2, C i0, D i1} : Finset _) + c := by
    have heq : insert (B i1) ({A i2, B i2, C i0, D i1} : Finset _) =
        {A i2, B i1, B i2, C i0, D i1} := by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [← heq]; refine hsingle (B i1) _ (by simp [A, B, C, D, i1, i2, Fin.ext_iff]) ?_
    intro u hu hadj; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;>
      rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;> simp [A, B, C, D, i0, i1, i2, Fin.ext_iff] at h1 h2
  have hg9 : f ({A i1, B i2, C i0, C i1, D i1, D i2} : Finset _) =
      f ({A i1, B i2, C i0, C i1, D i1} : Finset _) + c := by
    have heq : insert (D i2) ({A i1, B i2, C i0, C i1, D i1} : Finset _) =
        {A i1, B i2, C i0, C i1, D i1, D i2} := by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [← heq]; refine hsingle (D i2) _ (by simp [A, B, C, D, i1, i2, Fin.ext_iff]) ?_
    intro u hu hadj; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;> simp [A, B, C, D, i0, i1, i2, Fin.ext_iff] at h1 h2
  have hg10 : f (({A i1, A i2, B i1, B i2, D i1, D i2} : Finset _) ∪ AT) =
      f ({A i1, A i2, B i1, B i2, D i1, D i2} : Finset _) + ((m - 3 : ℕ) : ℝ) * c := by
    have hcard : AT.card = m - 3 := blkRange_card m 0 3 m (by omega) le_rfl
    rw [← hcard]
    refine gammaM_gain_set hf_gain _ _ ?_ (blkRange_indep m 0 3 m) ?_
    · rw [Finset.disjoint_left]; rintro ⟨b, i⟩ hx hy
      fin_cases b <;> simp [A, B, D, AT, i1, i2, Fin.ext_iff] at hx hy; omega
    · rintro ⟨b1, j1⟩ hx ⟨b2, j2⟩ hu hadj
      fin_cases b1 <;> fin_cases b2 <;> simp [A, B, D, AT, i1, i2, Fin.ext_iff] at hx hu <;>
        rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;> simp [Fin.ext_iff] at h1 h2 <;> omega
  have hg11 : f ({A i1, A i3, B i1, B i2, B i3, C i0, C i1, D i2} : Finset _) =
      f ({A i1, A i3, B i1, B i3, C i0, C i1, D i2} : Finset _) + c := by
    have heq : insert (B i2) ({A i1, A i3, B i1, B i3, C i0, C i1, D i2} : Finset _) =
        {A i1, A i3, B i1, B i2, B i3, C i0, C i1, D i2} := by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [← heq]; refine hsingle (B i2) _ (by simp [A, B, C, D, i1, i2, i3, Fin.ext_iff]) ?_
    intro u hu hadj; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;> simp [A, B, C, D, i0, i1, i2, i3, Fin.ext_iff] at h1 h2
  have hg12 : f (({A i1, A i2, A i3, B i1, B i2, B i3, C i0, C i1} : Finset _) ∪ Bmid4) =
      f ({A i1, A i2, A i3, B i1, B i2, B i3, C i0, C i1} : Finset _) + ((m - 5 : ℕ) : ℝ) * c := by
    have hcard : Bmid4.card = m - 5 := by
      rw [blkRange_card m 1 4 (m - 1) (by omega) (by omega)]; omega
    rw [← hcard]
    refine gammaM_gain_set hf_gain _ _ ?_ (blkRange_indep m 1 4 (m - 1)) ?_
    · rw [Finset.disjoint_left]; rintro ⟨b, i⟩ hx hy
      fin_cases b <;> simp [A, B, C, Bmid4, i0, i1, i2, i3, Fin.ext_iff] at hx hy; omega
    · rintro ⟨b1, j1⟩ hx ⟨b2, j2⟩ hu hadj
      fin_cases b1 <;> fin_cases b2 <;> simp [A, B, C, Bmid4, i0, i1, i2, i3, Fin.ext_iff] at hx hu <;>
        rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;> simp [Fin.ext_iff] at h1 h2 <;> omega
  have hg13 : f (({A i1, B i1, B i2, C i0, C i1, D i2} : Finset _) ∪ AT ∪ BT) =
      f (({A i1, B i1, C i0, C i1, D i2} : Finset _) ∪ AT ∪ BT) + c := by
    have heq : insert (B i2) (({A i1, B i1, C i0, C i1, D i2} : Finset _) ∪ AT ∪ BT) =
        ({A i1, B i1, B i2, C i0, C i1, D i2} : Finset _) ∪ AT ∪ BT := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind only
    rw [← heq]
    refine hsingle (B i2) _ (by simp [A, B, C, D, AT, BT, i0, i1, i2, Fin.ext_iff]) ?_
    rintro ⟨b, i⟩ hu hadj
    fin_cases b <;> simp [A, B, C, D, AT, BT, i0, i1, i2, Fin.ext_iff] at hu <;>
      rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;> simp [B, i2, Fin.ext_iff] at h1 h2 <;> omega
  -- 7 Monotonicity inequalities:
  have hm1 : f ({A i1, A i3, B i1, B i2, B i3, C i0, C i1, D i2} : Finset _) ≤
      f ({A i1, A i2, A i3, B i1, B i2, B i3, C i0, C i1, D i2} : Finset _) :=
    hmono _ _ (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; grind only)
  have hm2 : f (({A i1, A i2, A i3, B i1, B i2, B i3, C i0, C i1} : Finset _) ∪ Bmid4) ≤
      f (({A i1, A i2, B i1, B i2, C i0, C i1, D iL} : Finset _) ∪ Amid ∪ Bmid3) :=
    hmono _ _ (by
      rintro ⟨b, i⟩ hx; fin_cases b <;>
        simp [A, B, C, D, Bmid4, Amid, Bmid3, i0, i1, i2, i3, iL, Fin.ext_iff] at hx ⊢ <;> omega)
  have hm3 : f (({A i1, B i1, B i2, C i0, C i1, D i2} : Finset _) ∪ AT ∪ BT) ≤ f R :=
    hmono _ _ (by
      rintro ⟨b, i⟩ hx; fin_cases b <;>
        simp [R, A, B, C, D, AT, BT, i0, i1, i2, Fin.ext_iff] at hx ⊢ <;> omega)
  have hm4 : f ({A i1, A i2, B i1, B i2, B i3, C i0, C i1, D i2} : Finset _) ≤
      f ({A i1, A i2, B i1, B i2, B i3, C i0, C i1, D i1, D i2} : Finset _) :=
    hmono _ _ (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; grind only)
  have hm5 : f ({A i2, B i1, B i2, C i0, D i1} : Finset _) ≤
      f ({A i1, A i2, B i1, B i2, C i0, D i1} : Finset _) :=
    hmono _ _ (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; grind only)
  have hm6 : f ({A i1, B i1, B i2, C i0, C i1, D i2} : Finset _) ≤
      f ({A i1, A i2, B i1, B i2, C i0, C i1, D i2} : Finset _) :=
    hmono _ _ (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; grind only)
  have hm7 : f (({A i1, A i2, B i1, B i2, D i1, D i2} : Finset _) ∪ AT) ≤ f Ru :=
    hmono _ _ (by
      rintro ⟨b, i⟩ hx; fin_cases b <;>
        simp [Ru, R, A, B, D, AT, i0, i1, i2, Fin.ext_iff] at hx ⊢ <;> omega)
  -- 9 Orbit equalities:
  let sw2L_perm : Equiv.Perm (Fin m) := Equiv.swap i2 iL
  have hsw2L0 : sw2L_perm i0 = i0 := Equiv.swap_apply_of_ne_of_ne hne02 hne0L
  have hsw2L1 : sw2L_perm i1 = i1 := Equiv.swap_apply_of_ne_of_ne hne12 hne1L
  let sw3L_perm : Equiv.Perm (Fin m) := Equiv.swap i3 iL
  have hsw3L0 : sw3L_perm i0 = i0 := Equiv.swap_apply_of_ne_of_ne hne03 hne0L
  have hsw3L1 : sw3L_perm i1 = i1 := Equiv.swap_apply_of_ne_of_ne hne13 hne1L
  let sw23_perm : Equiv.Perm (Fin m) := Equiv.swap i2 i3
  let cyc23L_perm : Equiv.Perm (Fin m) := sw3L_perm.trans sw23_perm
  have hcyc0 : cyc23L_perm i0 = i0 := by
    change sw23_perm (sw3L_perm i0) = i0; rw [hsw3L0]
    exact Equiv.swap_apply_of_ne_of_ne hne02 hne03
  have hcyc1 : cyc23L_perm i1 = i1 := by
    change sw23_perm (sw3L_perm i1) = i1; rw [hsw3L1]
    exact Equiv.swap_apply_of_ne_of_ne hne12 hne13
  have hneg : -(0 : Fin 4) = 0 ∧ -(1 : Fin 4) = 3 ∧ -(2 : Fin 4) = 2 ∧ -(3 : Fin 4) = 1 := by decide
  let actBD : Equiv.Perm (Fin 4 × Fin m) := (gammaMPerm m (Equiv.refl _)).trans (gammaMRefl m)
  have hBD : ∀ i : Fin m, actBD (A i) = A i ∧ actBD (B i) = D i ∧
      actBD (C i) = C i ∧ actBD (D i) = B i :=
    fun _ => ⟨Prod.ext hneg.1 rfl, Prod.ext hneg.2.1 rfl,
      Prod.ext hneg.2.2.1 rfl, Prod.ext hneg.2.2.2 rfl⟩
  have hoe_BD5 : f ({B i2, C i0, D i1} : Finset _) = f ({B i1, C i0, D i2} : Finset _) :=
    hsym true (Equiv.refl _) rfl rfl _ _ (by
      change Finset.image actBD _ = _
      ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, (rfl | rfl | rfl), rfl⟩ <;> simp [hBD]
      · rintro (rfl | rfl | rfl)
        · exact ⟨D i2, by simp, (hBD i2).2.2.2⟩
        · exact ⟨C i0, by simp, (hBD i0).2.2.1⟩
        · exact ⟨B i1, by simp, (hBD i1).2.1⟩)
  have hoe_BD5U : f ({A i1, B i2, C i0, D i1} : Finset _) = f ({A i1, B i1, C i0, D i2} : Finset _) :=
    hsym true (Equiv.refl _) rfl rfl _ _ (by
      change Finset.image actBD _ = _
      ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, (rfl | rfl | rfl | rfl), rfl⟩ <;> simp [hBD]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨A i1, by simp, (hBD i1).1⟩
        · exact ⟨D i2, by simp, (hBD i2).2.2.2⟩
        · exact ⟨C i0, by simp, (hBD i0).2.2.1⟩
        · exact ⟨B i1, by simp, (hBD i1).2.1⟩)
  have hoe_BD6 : f ({A i1, A i2, B i2, D i1} : Finset _) = f ({A i1, A i2, B i1, D i2} : Finset _) :=
    hsym true (Equiv.refl _) rfl rfl _ _ (by
      change Finset.image actBD _ = _
      ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, (rfl | rfl | rfl | rfl), rfl⟩ <;> simp [hBD]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨A i1, by simp, (hBD i1).1⟩
        · exact ⟨A i2, by simp, (hBD i2).1⟩
        · exact ⟨D i2, by simp, (hBD i2).2.2.2⟩
        · exact ⟨B i1, by simp, (hBD i1).2.1⟩)
  have hoe_BD9Y : f ({A i1, A i2, B i1, B i2, D i2} : Finset _) = f ({A i1, A i2, B i2, D i1, D i2} : Finset _) :=
    hsym true (Equiv.refl _) rfl rfl _ _ (by
      change Finset.image actBD _ = _
      ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, (rfl | rfl | rfl | rfl | rfl), rfl⟩ <;> simp [hBD]
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨A i1, by simp, (hBD i1).1⟩
        · exact ⟨A i2, by simp, (hBD i2).1⟩
        · exact ⟨D i1, by simp, (hBD i1).2.2.2⟩
        · exact ⟨D i2, by simp, (hBD i2).2.2.2⟩
        · exact ⟨B i2, by simp, (hBD i2).2.1⟩)
  have hoe_BD9U : f ({A i1, A i2, B i1, B i2, C i0, D i2} : Finset _) =
      f ({A i1, A i2, B i2, C i0, D i1, D i2} : Finset _) :=
    hsym true (Equiv.refl _) rfl rfl _ _ (by
      change Finset.image actBD _ = _
      ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, (rfl | rfl | rfl | rfl | rfl | rfl), rfl⟩ <;> simp [hBD]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨A i1, by simp, (hBD i1).1⟩
        · exact ⟨A i2, by simp, (hBD i2).1⟩
        · exact ⟨D i1, by simp, (hBD i1).2.2.2⟩
        · exact ⟨D i2, by simp, (hBD i2).2.2.2⟩
        · exact ⟨C i0, by simp, (hBD i0).2.2.1⟩
        · exact ⟨B i2, by simp, (hBD i2).2.1⟩)
  have hoe_BDG9 : f ({A i1, B i1, B i2, C i0, C i1, D i2} : Finset _) =
      f ({A i1, B i2, C i0, C i1, D i1, D i2} : Finset _) :=
    hsym true (Equiv.refl _) rfl rfl _ _ (by
      change Finset.image actBD _ = _
      ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, (rfl | rfl | rfl | rfl | rfl | rfl), rfl⟩ <;> simp [hBD]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨A i1, by simp, (hBD i1).1⟩
        · exact ⟨D i1, by simp, (hBD i1).2.2.2⟩
        · exact ⟨D i2, by simp, (hBD i2).2.2.2⟩
        · exact ⟨C i0, by simp, (hBD i0).2.2.1⟩
        · exact ⟨C i1, by simp, (hBD i1).2.2.1⟩
        · exact ⟨B i2, by simp, (hBD i2).2.1⟩)
  have hoe_S3 : f ({A i1, A i2, B i1, B i2, B i3, C i0, C i1, D i1, D i2} : Finset _) =
      f ({A i1, A i2, B i1, B i2, C i0, C i1, D i1, D i2, D iL} : Finset _) := by
    have hsw2 : sw3L_perm i2 = i2 := Equiv.swap_apply_of_ne_of_ne hne23 hne2L
    have hswL : sw3L_perm iL = i3 := Equiv.swap_apply_right i3 iL
    exact hsym true sw3L_perm hsw3L0 hsw3L1 _ _ (by
      ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl), rfl⟩ <;>
          simp [gammaMPerm, gammaMRefl, A, B, C, D, hneg.1, hneg.2.1, hneg.2.2.1, hneg.2.2.2, hsw3L0, hsw3L1, hsw2, hswL]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨A i1, by simp, by simp [gammaMPerm, gammaMRefl, A, hneg.1, hsw3L1]⟩
        · exact ⟨A i2, by simp, by simp [gammaMPerm, gammaMRefl, A, hneg.1, hsw2]⟩
        · exact ⟨D i1, by simp, by simp [gammaMPerm, gammaMRefl, B, D, hneg.2.2.2, hsw3L1]⟩
        · exact ⟨D i2, by simp, by simp [gammaMPerm, gammaMRefl, B, D, hneg.2.2.2, hsw2]⟩
        · exact ⟨D iL, by simp, by simp [gammaMPerm, gammaMRefl, B, D, hneg.2.2.2, hswL]⟩
        · exact ⟨C i0, by simp, by simp [gammaMPerm, gammaMRefl, C, hneg.2.2.1, hsw3L0]⟩
        · exact ⟨C i1, by simp, by simp [gammaMPerm, gammaMRefl, C, hneg.2.2.1, hsw3L1]⟩
        · exact ⟨B i1, by simp, by simp [gammaMPerm, gammaMRefl, B, D, hneg.2.1, hsw3L1]⟩
        · exact ⟨B i2, by simp, by simp [gammaMPerm, gammaMRefl, B, D, hneg.2.1, hsw2]⟩)
  have hoe_S1 : f ({A i1, A i3, B i1, B i3, C i0, C i1, D i2} : Finset _) =
      f ({A i1, A i2, B i1, B i2, C i0, C i1, D iL} : Finset _) := by
    have hcyc2 : cyc23L_perm i2 = i3 := by
      change sw23_perm (sw3L_perm i2) = i3
      rw [Equiv.swap_apply_of_ne_of_ne hne23 hne2L]
      exact Equiv.swap_apply_left i2 i3
    have hcycL : cyc23L_perm iL = i2 := by
      change sw23_perm (sw3L_perm iL) = i2
      rw [Equiv.swap_apply_right i3 iL, Equiv.swap_apply_right i2 i3]
    exact hsym false cyc23L_perm hcyc0 hcyc1 _ _ (by
      ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, (rfl | rfl | rfl | rfl | rfl | rfl | rfl), rfl⟩ <;>
          simp [gammaMPerm, A, B, C, D, hcyc0, hcyc1, hcyc2, hcycL]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨A i1, by simp, by simp [gammaMPerm, A, hcyc1]⟩
        · exact ⟨A i2, by simp, by simp [gammaMPerm, A, hcyc2]⟩
        · exact ⟨B i1, by simp, by simp [gammaMPerm, B, hcyc1]⟩
        · exact ⟨B i2, by simp, by simp [gammaMPerm, B, hcyc2]⟩
        · exact ⟨C i0, by simp, by simp [gammaMPerm, C, hcyc0]⟩
        · exact ⟨C i1, by simp, by simp [gammaMPerm, C, hcyc1]⟩
        · exact ⟨D iL, by simp, by simp [gammaMPerm, D, hcycL]⟩)
  have hoe_M2 : f (({A i1, B i1, C i0, C i1, D i2} : Finset _) ∪ AT ∪ BT) =
      f (({A i1, A i2, B i1, B i2, C i0, C i1, D iL} : Finset _) ∪ Amid ∪ Bmid3) :=
    hsym false sw2L_perm hsw2L0 hsw2L1 _ _ (by
      change Finset.image (gammaMPerm m sw2L_perm) _ = _
      ext x
      simp only [Finset.mem_image, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, (((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hy) | hy), rfl⟩
        · left; left; left; exact Prod.ext rfl hsw2L1
        · left; right; rw [mem_blkRange]; refine ⟨rfl, ?_, (sw2L_perm i2).isLt⟩
          dsimp only [gammaMPerm, Equiv.coe_fn_mk, A, sw2L_perm]
          rw [Equiv.swap_apply_left]; dsimp [iL]; omega
        · left; left; right; left; exact Prod.ext rfl hsw2L1
        · right; rw [mem_blkRange]; refine ⟨rfl, ?_, (sw2L_perm i2).isLt⟩
          dsimp only [gammaMPerm, Equiv.coe_fn_mk, B, sw2L_perm]
          rw [Equiv.swap_apply_left]; dsimp [iL]; omega
        · left; left; right; right; left; exact Prod.ext rfl hsw2L0
        · left; left; right; right; right; left; exact Prod.ext rfl hsw2L1
        · left; left; right; right; right; right; exact Prod.ext rfl (Equiv.swap_apply_right i2 iL)
        · rcases y with ⟨b', j⟩; rw [mem_blkRange] at hy; rcases hy with ⟨rfl, h1, h2⟩
          dsimp only at h1 h2
          left; right; rw [mem_blkRange]; refine ⟨rfl, ?_, (sw2L_perm j).isLt⟩
          dsimp only [gammaMPerm, Equiv.coe_fn_mk, sw2L_perm]
          have hj2 : j ≠ i2 := fun h => by subst h; dsimp [i2] at h1; omega
          have hjL : j ≠ iL := fun h => by subst h; dsimp [iL] at h2; omega
          rw [Equiv.swap_apply_of_ne_of_ne hj2 hjL]; exact h1
        · rcases y with ⟨b', j⟩; rw [mem_blkRange] at hy; rcases hy with ⟨rfl, h1, h2⟩
          dsimp only at h1 h2
          right; rw [mem_blkRange]; refine ⟨rfl, ?_, (sw2L_perm j).isLt⟩
          dsimp only [gammaMPerm, Equiv.coe_fn_mk, sw2L_perm]
          have hj2 : j ≠ i2 := fun h => by subst h; dsimp [i2] at h1; omega
          have hjL : j ≠ iL := fun h => by subst h; dsimp [iL] at h2; omega
          rw [Equiv.swap_apply_of_ne_of_ne hj2 hjL]; exact h1
      · rintro (((rfl | rfl | rfl | rfl | rfl) | hx) | hx)
        · exact ⟨A i1, by simp, Prod.ext rfl hsw2L1⟩
        · exact ⟨B i1, by simp, Prod.ext rfl hsw2L1⟩
        · exact ⟨C i0, by simp, Prod.ext rfl hsw2L0⟩
        · exact ⟨C i1, by simp, Prod.ext rfl hsw2L1⟩
        · exact ⟨D iL, by simp, Prod.ext rfl (Equiv.swap_apply_right i2 iL)⟩
        · rcases x with ⟨b, i⟩; rw [mem_blkRange] at hx; rcases hx with ⟨rfl, h1, h2⟩
          dsimp only at h1 h2
          by_cases hiL : i = iL
          · subst hiL; exact ⟨A i2, by simp, Prod.ext rfl (Equiv.swap_apply_left i2 iL)⟩
          · refine ⟨(0, i), Or.inl (Or.inr ?_), Prod.ext rfl ?_⟩
            · rw [mem_blkRange]; refine ⟨rfl, h1, ?_⟩
              dsimp only; have : i.val ≠ m - 1 := fun h => hiL (Fin.ext h); omega
            · exact Equiv.swap_apply_of_ne_of_ne (fun h => by subst h; dsimp [i2] at h1; omega) hiL
        · rcases x with ⟨b, i⟩; rw [mem_blkRange] at hx; rcases hx with ⟨rfl, h1, h2⟩
          dsimp only at h1 h2
          by_cases hiL : i = iL
          · subst hiL; exact ⟨B i2, by simp, Prod.ext rfl (Equiv.swap_apply_left i2 iL)⟩
          · refine ⟨(1, i), Or.inr ?_, Prod.ext rfl ?_⟩
            · rw [mem_blkRange]; refine ⟨rfl, h1, ?_⟩
              dsimp only; have : i.val ≠ m - 1 := fun h => hiL (Fin.ext h); omega
            · exact Equiv.swap_apply_of_ne_of_ne (fun h => by subst h; dsimp [i2] at h1; omega) hiL)
  have hcast : ((2 * m + 3 : ℕ) : ℝ) = ((m - 3 : ℕ) : ℝ) + ((m - 5 : ℕ) : ℝ) + 11 := by
    have : 2 * m + 3 = (m - 3) + (m - 5) + 11 := by omega
    exact_mod_cast this
  rw [hcast]
  linarith

/-- **Cross-Edge Star-Deleted Polymatroid Bound (`m ≥ 5`):**
For the canonical cross edge `(A_0, C_1) = ((0, 0), (2, 1))` in `Γ_m` (`m ≥ 5`),
with `R = V \ ({A_0, B_0, D_0} ∪ {C_2, ..., C_{m-1}})`, ANY polymatroid `F` with exact non-neighbor
gain `c` satisfies `F(R) + F(R \ {C_1}) ≥ (2m + 3) · c`.
Proof: Exact `11`-submodularity, `13`-gain, `7`-monotonicity `(S_{m-2} × ℤ_2)`-symmetrized certificate. -/
theorem gammaM_cross_F_bound (m : ℕ) (hm : 5 ≤ m)
    (F : Finset (Fin 4 × Fin m) → ℝ) (c : ℝ)
    (hpoly : IsPolymatroid F)
    (hgain : ∀ (v : Fin 4 × Fin m) (A : Finset (Fin 4 × Fin m)),
      v ∉ A → (∀ u ∈ A, ¬ (gammaM m).Adj u v) → F (insert v A) - F A = c) :
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    let R : Finset (Fin 4 × Fin m) :=
      Finset.univ \ (insert (0, i0) (insert (1, i0) (insert (3, i0) (blkRange m 2 2 m))))
    ((2 * m + 3 : ℕ) : ℝ) * c ≤ F R + F (R.erase (2, i1)) := by
  classical
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let R : Finset (Fin 4 × Fin m) :=
    Finset.univ \ (insert (0, i0) (insert (1, i0) (insert (3, i0) (blkRange m 2 2 m))))
  let Ru : Finset (Fin 4 × Fin m) := R.erase (2, i1)
  let PSub := {σ : Equiv.Perm (Fin m) // σ i0 = i0 ∧ σ i1 = i1}
  let H := Bool × PSub
  let _instH : Group H :=
    { mul := fun a b => (xor a.1 b.1, ⟨b.2.1.trans a.2.1,
        ⟨by change a.2.1 (b.2.1 i0) = i0; rw [b.2.2.1, a.2.2.1],
         by change a.2.1 (b.2.1 i1) = i1; rw [b.2.2.2, a.2.2.2]⟩⟩)
      one := (false, ⟨Equiv.refl _, rfl, rfl⟩)
      inv := fun a => (a.1, ⟨a.2.1.symm,
        ⟨(Equiv.symm_apply_eq a.2.1).mpr a.2.2.1.symm,
         (Equiv.symm_apply_eq a.2.1).mpr a.2.2.2.symm⟩⟩)
      mul_assoc := fun a b c => Prod.ext (Bool.xor_assoc a.1 b.1 c.1) (Subtype.ext (Equiv.ext fun _ => rfl))
      one_mul := fun a => Prod.ext (Bool.false_xor a.1) (Subtype.ext (Equiv.ext fun _ => rfl))
      mul_one := fun a => Prod.ext (Bool.xor_false a.1) (Subtype.ext (Equiv.ext fun _ => rfl))
      inv_mul_cancel := fun a => Prod.ext (Bool.xor_self a.1) (Subtype.ext (Equiv.ext fun x => a.2.1.symm_apply_apply x)) }
  let act : H → Equiv.Perm (Fin 4 × Fin m) := fun g =>
    if g.1 then (gammaMPerm m g.2.1).trans (gammaMRefl m) else gammaMPerm m g.2.1
  have hact_mul : ∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x) := by
    intro ⟨b1, σ1⟩ ⟨b2, σ2⟩ ⟨blk, idx⟩
    cases b1 <;> cases b2 <;> apply Prod.ext <;>
      simp [act, gammaMPerm, gammaMRefl, HMul.hMul] <;> rfl
  have hact_aut : ∀ g : H, IsGammaMAut m (act g) := fun ⟨b, σ⟩ => by
    cases b
    · exact gammaMPerm_isAut m σ.1
    · exact isGammaMAut_trans (gammaMPerm_isAut m σ.1) (gammaMRefl_isAut m)
  obtain ⟨hf_poly, hf_gain, hf_inv, hf_fix⟩ := groupAvg_spec act hact_mul hact_aut hpoly hgain
  have hR_inv : ∀ g : H, R.image (act g) = R := by
    intro ⟨fl, σ⟩
    have hact_eq : ∀ y : Fin 4 × Fin m, act (fl, σ) y = (if fl then -y.1 else y.1, σ.1 y.2) := by
      intro y; cases fl <;> rfl
    have hmem_iff : ∀ y : Fin 4 × Fin m, y ∈ R ↔
        ¬ ((y.1 = 0 ∧ y.2 = i0) ∨ (y.1 = 1 ∧ y.2 = i0) ∨ (y.1 = 3 ∧ y.2 = i0) ∨
           (y.1 = 2 ∧ 2 ≤ y.2.val ∧ y.2.val < m)) := by
      intro ⟨b', j⟩; simp [R, Prod.mk.injEq]
    have hpres : ∀ y : Fin 4 × Fin m, act (fl, σ) y ∈ R ↔ y ∈ R := by
      intro ⟨b', j⟩
      rw [hact_eq, hmem_iff, hmem_iff]
      have hσ0 : σ.1 j = i0 ↔ j = i0 := ⟨fun h => σ.1.injective (h.trans σ.2.1.symm), fun h => h ▸ σ.2.1⟩
      have hσ1 : σ.1 j = i1 ↔ j = i1 := ⟨fun h => σ.1.injective (h.trans σ.2.2.symm), fun h => h ▸ σ.2.2⟩
      have hge2 : 2 ≤ (σ.1 j).val ↔ 2 ≤ j.val := by
        constructor <;> intro h
        · by_contra hlt; push Not at hlt
          have h01 : j = i0 ∨ j = i1 := by
            by_cases hj0 : j.val = 0
            · left; exact Fin.ext hj0
            · right; exact Fin.ext (by dsimp [i1]; omega)
          rcases h01 with rfl | rfl
          · rw [σ.2.1] at h; dsimp [i0] at h; omega
          · rw [σ.2.2] at h; dsimp [i1] at h; omega
        · by_contra hlt; push Not at hlt
          have h01 : σ.1 j = i0 ∨ σ.1 j = i1 := by
            by_cases hj0 : (σ.1 j).val = 0
            · left; exact Fin.ext hj0
            · right; exact Fin.ext (by dsimp [i1]; omega)
          rcases h01 with h0 | h1
          · rw [hσ0.mp h0] at h; dsimp [i0] at h; omega
          · rw [hσ1.mp h1] at h; dsimp [i1] at h; omega
      have hn1 : -(1 : Fin 4) = 3 := by decide
      have hn2 : -(2 : Fin 4) = 2 := by decide
      have hn3 : -(3 : Fin 4) = 1 := by decide
      cases fl <;> fin_cases b' <;> simp [hσ0, hge2, hn1, hn2, hn3]
    ext x; rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hyR, rfl⟩; exact (hpres y).mpr hyR
    · intro hxR
      exact ⟨(act (fl, σ)).symm x, (hpres _).mp (by simpa using hxR), (act (fl, σ)).apply_symm_apply x⟩
  have hRu_inv : ∀ g : H, Ru.image (act g) = Ru := by
    intro g; ext x
    have hact_C1 : act g (2, i1) = (2, i1) := by
      rcases g with ⟨fl, σ⟩
      have hn2 : -(2 : Fin 4) = 2 := by decide
      cases fl <;> simp [act, gammaMPerm, gammaMRefl, σ.2.2, hn2]
    simp only [Ru, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨y, ⟨hne, hyR⟩, rfl⟩
      refine ⟨fun h => hne ((act g).injective (h.trans hact_C1.symm)), ?_⟩
      rw [← hR_inv g]; exact Finset.mem_image_of_mem _ hyR
    · rintro ⟨hne, hxR⟩
      rw [← hR_inv g] at hxR
      rcases Finset.mem_image.mp hxR with ⟨y, hyR, rfl⟩
      exact ⟨y, ⟨fun h => hne (by rw [h, hact_C1]), hyR⟩, rfl⟩
  have hcore := gammaM_cross_F_core m hm (groupAvg act F) c hf_poly hf_gain
    (fun fl σ h0 h1 A => by
      have h := hf_inv (fl, ⟨σ, h0, h1⟩) A
      cases fl <;> exact h)
  dsimp only at hcore ⊢
  rwa [hf_fix R hR_inv, hf_fix Ru hRu_inv] at hcore

/-- **Unified Star-Deleted Polymatroid Bound on EVERY Edge `(v, u)` of `Γ_m` (`m ≥ 5`):** -/
theorem gammaM_star_deleted_F_bound (m : ℕ) (hm : 5 ≤ m)
    (F : Finset (Fin 4 × Fin m) → ℝ) (c : ℝ)
    (hpoly : IsPolymatroid F)
    (hgain : ∀ (v : Fin 4 × Fin m) (A : Finset (Fin 4 × Fin m)),
      v ∉ A → (∀ u ∈ A, ¬ (gammaM m).Adj u v) → F (insert v A) - F A = c)
    (v u : Fin 4 × Fin m) (hadj : (gammaM m).Adj v u) :
    let R : Finset (Fin 4 × Fin m) :=
      Finset.univ \ insert v (((gammaM m).neighborFinset v).erase u)
    ((2 * m + 3 : ℕ) : ℝ) * c ≤ F R + F (R.erase u) := by
  classical
  dsimp only
  rcases eq_or_ne v.2 u.2 with hsame | hdiff
  · obtain ⟨φ, hφ, hv, hu⟩ := gammaM_exists_aut_matching (by omega) hadj hsame
    obtain ⟨hp, hg⟩ := pullPolymatroid_spec hφ hpoly hgain
    have hbound := gammaM_matching_F_bound m hm (pullPolymatroid φ F) c hp hg
    dsimp only at hbound
    let i0 : Fin m := ⟨0, by omega⟩
    let R0 : Finset (Fin 4 × Fin m) :=
      Finset.univ \ (insert (0, i0) (insert (3, i0) (blkRange m 2 1 m)))
    have hR0_eq : R0 = Finset.univ \ insert (0, i0) (((gammaM m).neighborFinset (0, i0)).erase (1, i0)) := by
      ext ⟨b, i⟩
      rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert,
          Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset, mem_blkRange]
      fin_cases b <;> simp [gammaM, gammaMAdj, i0, Fin.ext_iff] <;> omega
    have himR : R0.image φ = Finset.univ \ insert v (((gammaM m).neighborFinset v).erase u) := by
      rw [hR0_eq]; ext x
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset, not_or]
      constructor
      · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
        refine ⟨fun h => h1 (φ.injective (h.trans hv.symm)), fun ⟨hne, hadj'⟩ => h2 ⟨?_, ?_⟩⟩
        · exact fun h => hne (by rw [h, hu])
        · exact (hφ (0, i0) y).mp (by rwa [hv])
      · rintro ⟨h1, h2⟩
        refine ⟨φ.symm x, ⟨fun h => h1 (by rw [← φ.apply_symm_apply x, h, hv]),
          fun ⟨hne, hadj'⟩ => h2 ⟨fun h => hne (φ.injective (by rw [φ.apply_symm_apply, h, hu])), ?_⟩⟩,
          φ.apply_symm_apply x⟩
        have := (hφ (0, i0) (φ.symm x)).mpr hadj'
        rwa [hv, φ.apply_symm_apply] at this
    have himRu : (R0.erase (1, i0)).image φ =
        (Finset.univ \ insert v (((gammaM m).neighborFinset v).erase u)).erase u := by
      rw [← himR, ← hu]
      ext x; simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨y, ⟨hne, hy⟩, rfl⟩; exact ⟨fun h => hne (φ.injective h), ⟨y, hy, rfl⟩⟩
      · rintro ⟨hne, ⟨y, hy, rfl⟩⟩; exact ⟨y, ⟨fun h => hne (by rw [h]), hy⟩, rfl⟩
    unfold pullPolymatroid at hbound
    rwa [himR, himRu] at hbound
  · -- Cross edge: map `((0, 0), (2, 1))` to `(v, u)`
    have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
    obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_pair h01 hdiff
    let φ := (gammaMPerm m σ).trans (gammaMRot m v.1)
    have hφ : IsGammaMAut m φ := isGammaMAut_trans (gammaMPerm_isAut m σ) (gammaMRot_isAut m v.1)
    have hv : φ (0, ⟨0, by omega⟩) = v := by
      change (0 + v.1, σ ⟨0, by omega⟩) = v; exact Prod.ext (zero_add v.1) hσ0
    have hu : φ (2, ⟨1, by omega⟩) = u := by
      change (2 + v.1, σ ⟨1, by omega⟩) = u
      rcases hadj with ⟨h2, _⟩ | ⟨_, h1⟩
      · exact absurd h2 hdiff
      · exact Prod.ext (by rw [add_comm, h1]) hσ1
    obtain ⟨hp, hg⟩ := pullPolymatroid_spec hφ hpoly hgain
    have hbound := gammaM_cross_F_bound m hm (pullPolymatroid φ F) c hp hg
    dsimp only at hbound
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    let R0 : Finset (Fin 4 × Fin m) :=
      Finset.univ \ (insert (0, i0) (insert (1, i0) (insert (3, i0) (blkRange m 2 2 m))))
    have hR0_eq : R0 = Finset.univ \ insert (0, i0) (((gammaM m).neighborFinset (0, i0)).erase (2, i1)) := by
      ext ⟨b, i⟩
      rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert,
          Finset.mem_insert, Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset, mem_blkRange]
      fin_cases b <;> simp [gammaM, gammaMAdj, i0, i1, Fin.ext_iff] <;> omega
    have himR : R0.image φ = Finset.univ \ insert v (((gammaM m).neighborFinset v).erase u) := by
      rw [hR0_eq]; ext x
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset, not_or]
      constructor
      · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
        refine ⟨fun h => h1 (φ.injective (h.trans hv.symm)), fun ⟨hne, hadj'⟩ => h2 ⟨?_, ?_⟩⟩
        · exact fun h => hne (by rw [h, hu])
        · exact (hφ (0, i0) y).mp (by rwa [hv])
      · rintro ⟨h1, h2⟩
        refine ⟨φ.symm x, ⟨fun h => h1 (by rw [← φ.apply_symm_apply x, h, hv]),
          fun ⟨hne, hadj'⟩ => h2 ⟨fun h => hne (φ.injective (by rw [φ.apply_symm_apply, h, hu])), ?_⟩⟩,
          φ.apply_symm_apply x⟩
        have := (hφ (0, i0) (φ.symm x)).mpr hadj'
        rwa [hv, φ.apply_symm_apply] at this
    have himRu : (R0.erase (2, i1)).image φ =
        (Finset.univ \ insert v (((gammaM m).neighborFinset v).erase u)).erase u := by
      rw [← himR, ← hu]
      ext x; simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨y, ⟨hne, hy⟩, rfl⟩; exact ⟨fun h => hne (φ.injective h), ⟨y, hy, rfl⟩⟩
      · rintro ⟨hne, ⟨y, hy, rfl⟩⟩; exact ⟨y, ⟨fun h => hne (by rw [h]), hy⟩, rfl⟩
    unfold pullPolymatroid at hbound
    rwa [himR, himRu] at hbound

/-! ## Section 3: Quasigroup Local Decoders & Master Frame Bijectivity Lemma -/

/-- **Theorem (`gammaM_optimal_code_is_quasigroup`, ALL `m ≥ 5`):**
Every optimal recoverable code `C` of size `|S|^{3m - 2}` on `Γ_m` (`m ≥ 5`) induces an `(m + 1)`-ary
quasigroup local decoder `f v : (N(v) → S) → S` at every vertex `v`, realizing every tuple on `N(v)`. -/
theorem gammaM_optimal_code_is_quasigroup (m : ℕ) (hm : 5 ≤ m)
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (C : Finset ((Fin 4 × Fin m) → S))
    (hrec : IsRecoverableCode (gammaM m) C)
    (hopt : C.card = (Fintype.card S) ^ (3 * m - 2)) :
    ∃ f : ∀ v : Fin 4 × Fin m, ({u // u ∈ (gammaM m).neighborFinset v} → S) → S,
      (∀ v, IsQuasigroupOp (f v)) ∧
      (∀ c ∈ C, ∀ v, f v (fun u => c u.1) = c v) ∧
      (∀ (v : Fin 4 × Fin m) (x : {u // u ∈ (gammaM m).neighborFinset v} → S),
        ∃ c ∈ C, ∀ u, c u.1 = x u) := by
  classical
  have hS_pos : 0 < Fintype.card S := Fintype.card_pos
  have hC_pos : 0 < C.card := by rw [hopt]; positivity
  have hC_ne : C.Nonempty := Finset.card_pos.mp hC_pos
  have : Nonempty {c // c ∈ C} := ⟨⟨hC_ne.choose, hC_ne.choose_spec⟩⟩
  let P : FinDist {c // c ∈ C} := uniformFinDist {c // c ∈ C}
  let X : ∀ _ : Fin 4 × Fin m, {c // c ∈ C} → S := fun v c => c.1 v
  let H : Finset (Fin 4 × Fin m) → ℝ := fun A => P.H (restrictX X A)
  have hH_univ : H Finset.univ = ((3 * m - 2 : ℕ) : ℝ) * Real.log (Fintype.card S : ℝ) := by
    change P.H (restrictX X Finset.univ) = _
    rw [uniformCode_entropy_univ C, hopt, Nat.cast_pow, Real.log_pow]
  have hH_loc : ∀ (x : Fin 4 × Fin m) (A : Finset (Fin 4 × Fin m)),
      (∀ y : Fin 4 × Fin m, (gammaM m).Adj y x → y ∈ A) → H (insert x A) = H A :=
    rvRestrictEntropy_local_recovery (gammaM m).Adj P X
      (fun x c1 c2 _ _ hn => hrec x c1.1 c1.2 c2.1 c2.2 hn)
  obtain ⟨hF_poly, _, hF_gain⟩ :=
    dualCodePolymatroid_spec (gammaM m).Adj (fun v => (gammaM m).loopless.irrefl v) C hrec
  -- For EVERY edge `(v, u)`, BOTH `N(v)` and `insert v (N(v).erase u)` have full entropy `(m + 1) log |S|`!
  have hsurj_pair : ∀ (v u : Fin 4 × Fin m), (gammaM m).Adj v u →
      Function.Surjective (restrictX X ((gammaM m).neighborFinset v)) ∧
      Function.Surjective (restrictX X (insert v (((gammaM m).neighborFinset v).erase u))) := by
    intro v u hadj
    have hbound := gammaM_star_deleted_F_bound m hm (dualCodePolymatroid C)
      (Real.log (Fintype.card S : ℝ)) hF_poly hF_gain v u hadj
    dsimp only at hbound
    let L : Finset (Fin 4 × Fin m) := insert v (((gammaM m).neighborFinset v).erase u)
    let R : Finset (Fin 4 × Fin m) := Finset.univ \ L
    have huN : u ∈ (gammaM m).neighborFinset v := ((gammaM m).mem_neighborFinset v u).mpr hadj
    have hvN : v ∉ (gammaM m).neighborFinset v := by simp
    have hL_card : L.card = m + 1 := by
      rw [Finset.card_insert_of_notMem (fun h => hvN (Finset.mem_erase.mp h).2),
          Finset.card_erase_of_mem huN, gammaM_degree m (by omega) v]
      omega
    have hR_card : R.card = 3 * m - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ L), Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin, hL_card]
      omega
    have huR : u ∈ R := by
      simp only [R, L, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase, not_or]
      exact ⟨fun h => (gammaM m).loopless.irrefl v (h ▸ hadj), fun h => h.1 rfl⟩
    have hRu_card : (R.erase u).card = 3 * m - 2 := by
      rw [Finset.card_erase_of_mem huR, hR_card]; omega
    have hcompl_R : Finset.univ \ R = L := Finset.sdiff_sdiff_eq_self (Finset.subset_univ L)
    have hcompl_Ru : Finset.univ \ (R.erase u) = insert v ((gammaM m).neighborFinset v) := by
      ext x
      simp only [R, L, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
        Finset.mem_insert]
      by_cases hxu : x = u <;> by_cases hxv : x = v <;>
        by_cases hxN : x ∈ (gammaM m).neighborFinset v <;> simp [hxu, hxv, hxN, huN]
    have hH_Ru : H (Finset.univ \ (R.erase u)) = H ((gammaM m).neighborFinset v) := by
      rw [hcompl_Ru]
      exact hH_loc v _ (fun y hy => ((gammaM m).mem_neighborFinset v y).mpr ((gammaM m).symm.symm _ _ hy))
    have hFR : dualCodePolymatroid C R =
        ((3 * m - 1 : ℕ) : ℝ) * Real.log (Fintype.card S : ℝ) + H L - H Finset.univ := by
      unfold dualCodePolymatroid; rw [hR_card, hcompl_R]
    have hFRu : dualCodePolymatroid C (R.erase u) =
        ((3 * m - 2 : ℕ) : ℝ) * Real.log (Fintype.card S : ℝ) +
          H ((gammaM m).neighborFinset v) - H Finset.univ := by
      unfold dualCodePolymatroid; rw [hRu_card]
      change _ + H (Finset.univ \ R.erase u) - H Finset.univ = _
      rw [hH_Ru]
    rw [hFR, hFRu, hH_univ] at hbound
    have hHL_le : H L ≤ ((m + 1 : ℕ) : ℝ) * Real.log (Fintype.card S : ℝ) := by
      have h1 := H_le_log_card P (restrictX X L)
      have h2 : Fintype.card (∀ _ : L, S) = (Fintype.card S) ^ (m + 1) := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hL_card]
      rw [h2, Nat.cast_pow, Real.log_pow] at h1
      simpa [H] using h1
    have hHN_le : H ((gammaM m).neighborFinset v) ≤ ((m + 1 : ℕ) : ℝ) * Real.log (Fintype.card S : ℝ) := by
      have h1 := H_le_log_card P (restrictX X ((gammaM m).neighborFinset v))
      have h2 : Fintype.card (∀ _ : (gammaM m).neighborFinset v, S) = (Fintype.card S) ^ (m + 1) := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
            gammaM_degree m (by omega) v]
      rw [h2, Nat.cast_pow, Real.log_pow] at h1
      simpa [H] using h1
    have hsum_nat : (3 * m - 1) + (3 * m - 2) + 2 * (m + 1) = 2 * (3 * m - 2) + (2 * m + 3) := by omega
    have hsum_cast : ((3 * m - 1 : ℕ) : ℝ) + ((3 * m - 2 : ℕ) : ℝ) + 2 * ((m + 1 : ℕ) : ℝ) =
        2 * ((3 * m - 2 : ℕ) : ℝ) + ((2 * m + 3 : ℕ) : ℝ) := by exact_mod_cast hsum_nat
    have hHL_eq : H L = (L.card : ℝ) * Real.log (Fintype.card S : ℝ) := by
      rw [hL_card]
      have hmul : (((3 * m - 1 : ℕ) : ℝ) + ((3 * m - 2 : ℕ) : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) *
            Real.log (Fintype.card S : ℝ) =
          (2 * ((3 * m - 2 : ℕ) : ℝ) + ((2 * m + 3 : ℕ) : ℝ)) * Real.log (Fintype.card S : ℝ) := by
        rw [hsum_cast]
      linarith
    have hHN_eq : H ((gammaM m).neighborFinset v) =
        (((gammaM m).neighborFinset v).card : ℝ) * Real.log (Fintype.card S : ℝ) := by
      rw [gammaM_degree m (by omega) v]
      have hmul : (((3 * m - 1 : ℕ) : ℝ) + ((3 * m - 2 : ℕ) : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) *
            Real.log (Fintype.card S : ℝ) =
          (2 * ((3 * m - 2 : ℕ) : ℝ) + ((2 * m + 3 : ℕ) : ℝ)) * Real.log (Fintype.card S : ℝ) := by
        rw [hsum_cast]
      linarith
    exact ⟨restrictX_surjective_of_H_eq_card_mul_log P X _ hHN_eq,
           restrictX_surjective_of_H_eq_card_mul_log P X _ hHL_eq⟩
  -- Every vertex `v` has a neighbor `u_v` (degree `m + 1 ≥ 6 > 0`), giving surjectivity on `N(v)`.
  have hsurj_N : ∀ (v : Fin 4 × Fin m) (x : {u // u ∈ (gammaM m).neighborFinset v} → S),
      ∃ c ∈ C, ∀ u, c u.1 = x u := by
    intro v x
    have hne : ((gammaM m).neighborFinset v).Nonempty :=
      Finset.card_pos.mp (by rw [gammaM_degree m (by omega) v]; omega)
    obtain ⟨u0, hu0⟩ := hne
    have hadj : (gammaM m).Adj v u0 := ((gammaM m).mem_neighborFinset v u0).mp hu0
    obtain ⟨⟨c, hc⟩, hcx⟩ := (hsurj_pair v u0 hadj).1 x
    exact ⟨c, hc, fun u => congrFun hcx u⟩
  -- Define `f v x` by choosing a codeword realizing `x` on `N(v)` and evaluating at `v`.
  let f : ∀ v : Fin 4 × Fin m, ({u // u ∈ (gammaM m).neighborFinset v} → S) → S :=
    fun v x => (hsurj_N v x).choose v
  have hf_code : ∀ c ∈ C, ∀ v, f v (fun u => c u.1) = c v := by
    intro c hc v
    have hspec := (hsurj_N v (fun u => c u.1)).choose_spec
    exact hrec v _ hspec.1 c hc (fun u hu =>
      hspec.2 ⟨u, ((gammaM m).mem_neighborFinset v u).mpr ((gammaM m).symm.symm _ _ hu)⟩)
  refine ⟨f, ?_, hf_code, hsurj_N⟩
  -- Quasigroup property: surjectivity of `restrictX X (insert v (N(v).erase u))` => `x ↦ f v (update ctx u x)` is surjective => bijective!
  intro v u ctx
  have hadj : (gammaM m).Adj v u.1 := ((gammaM m).mem_neighborFinset v u.1).mp u.2
  have hsurjL := (hsurj_pair v u.1 hadj).2
  have hsurj_slot : Function.Surjective (fun a : S => f v (Function.update ctx u a)) := by
    intro target
    let L := insert v (((gammaM m).neighborFinset v).erase u.1)
    let y : L → S := fun w =>
      if hwv : w.1 = v then target
      else ctx ⟨w.1, (Finset.mem_erase.mp ((Finset.mem_insert.mp w.2).resolve_left hwv)).2⟩
    obtain ⟨⟨c, hc⟩, hcy⟩ := hsurjL y
    refine ⟨c u.1, ?_⟩
    have hupd : Function.update ctx u (c u.1) = fun w => c w.1 := by
      funext w
      by_cases hwu : w = u
      · subst hwu; simp
      · rw [Function.update_of_ne hwu]
        have hwL : w.1 ∈ L := Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨fun h => hwu (Subtype.ext h), w.2⟩)
        have hwne : w.1 ≠ v := fun h => by
          have ha := ((gammaM m).mem_neighborFinset v w.1).mp w.2
          rw [h] at ha
          exact (gammaM m).loopless.irrefl v ha
        have hval := congrFun hcy ⟨w.1, hwL⟩
        dsimp only [restrictX, X, y] at hval
        simp only [hwne, ↓reduceDIte] at hval
        exact hval.symm
    dsimp only
    rw [hupd, hf_code c hc v]
    have hvL : v ∈ L := Finset.mem_insert_self v _
    have hval := congrFun hcy ⟨v, hvL⟩
    dsimp only [restrictX, X, y] at hval
    simp only [↓reduceDIte] at hval
    exact hval
  exact ⟨Finite.injective_iff_surjective.mpr hsurj_slot, hsurj_slot⟩

/-- Forward/backward quasigroup closure predicate for a subset `A ⊆ V(Γ_m)`. -/
def IsQuasiClosed (m : ℕ) (A : Finset (Fin 4 × Fin m)) : Prop :=
  (∀ v : Fin 4 × Fin m, (gammaM m).neighborFinset v ⊆ A → v ∈ A) ∧
  (∀ p w : Fin 4 × Fin m, p ∈ A → (gammaM m).Adj p w →
    ((gammaM m).neighborFinset p).erase w ⊆ A → w ∈ A)

/-- **Master Frame Bijectivity Lemma (`frame_bijective_of_quasigroup_closure`):**
If `C` is an optimal code (`|C| = |S|^{3m - 2}`) on `Γ_m` with quasigroup local decoders `f`,
and `F` is a `(3m - 2)`-vertex set such that every `IsQuasiClosed` superset of `F` equals `univ`,
then restricting codewords to `F` gives a bijection `{c // c ∈ C} ≃ (F → S)`! -/
theorem frame_bijective_of_quasigroup_closure (m : ℕ)
    {S : Type*} [Fintype S] [DecidableEq S]
    (C : Finset ((Fin 4 × Fin m) → S))
    (hrec : IsRecoverableCode (gammaM m) C)
    (hopt : C.card = (Fintype.card S) ^ (3 * m - 2))
    (f : ∀ v : Fin 4 × Fin m, ({u // u ∈ (gammaM m).neighborFinset v} → S) → S)
    (hf_q : ∀ v, IsQuasigroupOp (f v))
    (hf_code : ∀ c ∈ C, ∀ v, f v (fun u => c u.1) = c v)
    (F : Finset (Fin 4 × Fin m)) (hF_card : F.card = 3 * m - 2)
    (hF_close : ∀ A : Finset (Fin 4 × Fin m), F ⊆ A → IsQuasiClosed m A → A = Finset.univ) :
    Function.Bijective (fun (c : {c // c ∈ C}) (x : F) => c.1 x.1) := by
  classical
  have hinj : Function.Injective (fun (c : {c // c ∈ C}) (x : F) => c.1 x.1) := by
    intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
    apply Subtype.ext
    let A : Finset (Fin 4 × Fin m) := Finset.univ.filter (fun v => c₁ v = c₂ v)
    have hFA : F ⊆ A := fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, congrFun heq ⟨v, hv⟩⟩
    have hcl : IsQuasiClosed m A := by
      refine ⟨?_, ?_⟩
      · intro v hsub
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, hrec v c₁ hc₁ c₂ hc₂ fun u hu => ?_⟩
        exact (Finset.mem_filter.mp (hsub (((gammaM m).mem_neighborFinset v u).mpr ((gammaM m).symm.symm _ _ hu)))).2
      · intro p w hp hadj hsub
        have hp_eq : c₁ p = c₂ p := (Finset.mem_filter.mp hp).2
        have hwN : w ∈ (gammaM m).neighborFinset p := ((gammaM m).mem_neighborFinset p w).mpr hadj
        let ctx : {u // u ∈ (gammaM m).neighborFinset p} → S := fun u => c₁ u.1
        have h1 : (fun u : {u // u ∈ (gammaM m).neighborFinset p} => c₁ u.1) =
            Function.update ctx ⟨w, hwN⟩ (c₁ w) := by
          funext u; by_cases h : u = ⟨w, hwN⟩ <;> simp [ctx, h]
        have h2 : (fun u : {u // u ∈ (gammaM m).neighborFinset p} => c₂ u.1) =
            Function.update ctx ⟨w, hwN⟩ (c₂ w) := by
          funext u
          by_cases h : u = ⟨w, hwN⟩
          · subst h; simp
          · rw [Function.update_of_ne h]
            have hu_er : u.1 ∈ ((gammaM m).neighborFinset p).erase w :=
              Finset.mem_erase.mpr ⟨fun he => h (Subtype.ext he), u.2⟩
            exact (Finset.mem_filter.mp (hsub hu_er)).2.symm
        have hfeq : f p (Function.update ctx ⟨w, hwN⟩ (c₁ w)) =
            f p (Function.update ctx ⟨w, hwN⟩ (c₂ w)) := by
          rw [← h1, ← h2, hf_code c₁ hc₁ p, hf_code c₂ hc₂ p, hp_eq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (hf_q p ⟨w, hwN⟩ ctx).1 hfeq⟩
    have hA_univ : A = Finset.univ := hF_close A hFA hcl
    funext v
    have hv : v ∈ A := hA_univ ▸ Finset.mem_univ v
    exact (Finset.mem_filter.mp hv).2
  have hcard : Fintype.card {c // c ∈ C} = Fintype.card (F → S) := by
    rw [Fintype.card_coe, hopt, Fintype.card_fun, Fintype.card_coe, hF_card]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

end GuessingNumbers
