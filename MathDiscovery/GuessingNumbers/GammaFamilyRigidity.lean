import Mathlib.GroupTheory.Perm.Cycle.Type
import MathDiscovery.GuessingNumbers.GammaFamilyStarBounds

/-!
# Global Abelian Rigidity & Exact Prime-Alphabet Separation on the Infinite Family `Γ_m` (`m ≥ 4`)

This module proves the centerpiece structural discovery of our campaign:

1. **Theorem (`gammaM_optimal_code_abelian_rigidity`, ALL `m ≥ 4`):**
   Every optimal recoverable code `C ⊆ (V(Γ_m) → S)` of size `|S|^{3m - 2}` (linear or nonlinear,
   over ANY finite alphabet `S`) is coordinatewise bijectively equivalent to the neighbor-sum abelian
   group code `C_G(Γ_m)` for some finite abelian group `G` on `S` satisfying the exact torsion law
   `∀ x : G, ((m : ℤ) - 4) • x = 0`!
2. **Theorem (`gammaM_optimal_iff_rad_dvd`, ALL `m ≥ 5`):**
   For every `m ≥ 5` and every finite alphabet `S` (`|S| ≥ 1`), an optimal recoverable code of size
   `|S|^{3m - 2}` exists on `Γ_m` **if and only if** every prime divisor `p` of `|S|` divides `m - 4`:
   `M_q(Γ_m) = q^{3m - 2} ↔ rad(q) ∣ (m - 4)`.
3. **Headline Bidirectional Prime-Alphabet Separations (Nonlinear):**
   - `gamma6_binary_beats_ternary`: On `Γ_6` (`24` vertices, `7`-regular, triangle-free),
     `M_2(Γ_6) = 2^{16}` (`gn_2 = 16`) while `M_3(Γ_6) < 3^{16}` (`gn_3 < 16`).
   - `gamma7_ternary_beats_binary`: On `Γ_7` (`28` vertices, `8`-regular, triangle-free),
     `M_3(Γ_7) = 3^{19}` (`gn_3 = 19`) while `M_2(Γ_7) < 2^{19}` (`gn_2 < 19`).
   - `gamma5_never_attains_13`: On `Γ_5` (`20` vertices, `6`-regular, triangle-free),
     `M_q(Γ_5) < q^{13}` for EVERY finite alphabet `q ≥ 2` (strict gap below `3m - 2` at all finite `q`).
   - `gammaM_prescribed_prime_set`: For EVERY finite set of primes `P`, taking `m = 4 + ∏ p ∈ P, p`,
     a prime alphabet `ZMod q` attains `q^{3m - 2}` on `Γ_m` if and only if `q ∈ P`.
-/

namespace GuessingNumbers

open MathDiscovery.InformationGeometryCore MathDiscovery.CausalPolymatroidZigZag
open MathDiscovery.StorageCodeRigidity

/-! ## Section 1: Local Abelian Group Law from Partial Pair-Fiber Constancy (`Type 1 + Type 2`) -/

/-- Context-independent pair fibers for a single ordered pair of slots `(i, j)`. -/
def ConstPairFibersAt {I S : Type*} [DecidableEq I] (f : (I → S) → S) (i j : I) : Prop :=
  ∀ (ctx₁ ctx₂ : I → S) (a b a' b' : S),
    f (Function.update (Function.update ctx₁ i a) j b) =
      f (Function.update (Function.update ctx₁ i a') j b') →
    f (Function.update (Function.update ctx₂ i a) j b) =
      f (Function.update (Function.update ctx₂ i a') j b')

/-- **Partial-Star Quasigroup-to-Abelian Lemma:**
Unlike `quasigroup_fiber_to_abelian` (which assumes constant pair fibers for ALL pairs of slots),
it suffices that one distinguished slot `i0` has constant pair fibers with EVERY other slot `j ≠ i0`,
and a second slot `i1 ≠ i0` has constant pair fibers with JUST ONE third slot `i2 ∉ {i0, i1}`!
This matches `Γ_m` exactly: `i0 = B_v`, `i1 = D_v` (matching neighbors), and `i2 = A_w` (cross neighbor)
require ONLY Type 1 (`match+match`) and Type 2 (`match+cross`) frames! -/
theorem partial_const_pair_fibers_to_abelian
    {I S : Type*} [Fintype I] [DecidableEq I] [DecidableEq S]
    (i0 i1 i2 : I) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (f : (I → S) → S) (hf_q : IsQuasigroupOp f) (z0 : I → S)
    (hfib0 : ∀ j : I, j ≠ i0 → ConstPairFibersAt f i0 j)
    (hfib12 : ConstPairFibersAt f i1 i2) :
    let B : I → S → S := fun i x => f (Function.update z0 i x)
    ∃ (inst : AddCommGroup S),
      @Zero.zero S inst.toZero = f z0 ∧
      (∀ i : I, Function.Bijective (B i)) ∧
      (∀ i : I, B i (z0 i) = @Zero.zero S inst.toZero) ∧
      ∀ x : I → S, f x = @Finset.sum I S inst.toAddCommMonoid Finset.univ (fun i => B i (x i)) := by
  classical
  let o : S := f z0
  let B : I → S → S := fun i x => f (Function.update z0 i x)
  have hB_bij : ∀ i : I, Function.Bijective (B i) := fun i => hf_q i z0
  let e : I → Equiv.Perm S := fun i => Equiv.ofBijective (B i) (hB_bij i)
  have he_z0 : ∀ i : I, e i (z0 i) = o := fun i => by simp [e, B, o]
  have he_symm_o : ∀ i : I, (e i).symm o = z0 i := fun i => by
    rw [Equiv.symm_apply_eq]; exact (he_z0 i).symm
  let F : (I → S) → S := fun y => f (fun i => (e i).symm (y i))
  have hF_zero : F (fun _ => o) = o := by
    dsimp only [F]; congr 1; funext i; exact he_symm_o i
  have hF_unit : ∀ (i : I) (a : S), F (Function.update (fun _ => o) i a) = a := by
    intro i a; dsimp only [F]
    have hupd : (fun j => (e j).symm (Function.update (fun _ => o) i a j)) =
        Function.update z0 i ((e i).symm a) := by
      funext j; by_cases hj : j = i
      · subst hj; simp
      · simp [hj, he_symm_o j]
    rw [hupd]; exact (e i).apply_symm_apply a
  have hF_q : IsQuasigroupOp F := by
    intro i ctx
    have hcomp : (fun x : S => F (Function.update ctx i x)) =
        (fun x => f (Function.update (fun j => (e j).symm (ctx j)) i x)) ∘ (e i).symm := by
      funext x; dsimp only [F, Function.comp_apply]; congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hcomp]
    exact (hf_q i _).comp (e i).symm.bijective
  have hF_fib : ∀ (r t : I), ConstPairFibersAt f r t → ConstPairFibersAt F r t := by
    intro r t hrt ctx₁ ctx₂ a b a' b' heq
    have hconv : ∀ (ctx : I → S) (u v : S),
        F (Function.update (Function.update ctx r u) t v) =
          f (Function.update (Function.update (fun j => (e j).symm (ctx j)) r ((e r).symm u)) t ((e t).symm v)) := by
      intro ctx u v; dsimp only [F]; congr 1; funext j
      by_cases hjt : j = t
      · subst hjt; simp
      · by_cases hjr : j = r
        · subst hjr; simp [hjt]
        · simp [hjt, hjr]
    rw [hconv ctx₁ a b, hconv ctx₁ a' b'] at heq
    rw [hconv ctx₂ a b, hconv ctx₂ a' b']
    exact hrt _ _ _ _ _ _ heq
  have hF_fib0 : ∀ j : I, j ≠ i0 → ConstPairFibersAt F i0 j := fun j hj => hF_fib i0 j (hfib0 j hj)
  have hF_fib12 : ConstPairFibersAt F i1 i2 := hF_fib i1 i2 hfib12
  -- Binary operations `g r t a b := F (update (update (fun _ => o) r a) t b)`
  let g (r t : I) (a b : S) : S := F (Function.update (Function.update (fun _ => o) r a) t b)
  let add (a b : S) : S := g i0 i1 a b
  have hg_zero_r : ∀ {r t : I}, r ≠ t → ∀ a : S, g r t a o = a := by
    intro r t hrt a; dsimp only [g]
    have h1 : Function.update (Function.update (fun _ : I => o) r a) t o =
        Function.update (fun _ : I => o) r a := by
      funext k; by_cases hk : k = t <;> simp [hk, hrt.symm]
    rw [h1, hF_unit r a]
  have hg_zero_l : ∀ {r t : I}, r ≠ t → ∀ b : S, g r t o b = b := by
    intro r t hrt b; dsimp only [g]
    have h1 : Function.update (Function.update (fun _ : I => o) r o) t b =
        Function.update (fun _ : I => o) t b := by
      funext k; by_cases hkt : k = t
      · subst hkt; simp
      · by_cases hkr : k = r <;> simp [hkt, hkr]
    rw [h1, hF_unit t b]
  have hmerge : ∀ {r t : I}, r ≠ t → ConstPairFibersAt F r t → ∀ (ctx : I → S) (a b : S),
      F (Function.update (Function.update ctx r a) t b) =
        F (Function.update (Function.update ctx r (g r t a b)) t o) := by
    intro r t hrt hfib ctx a b
    exact hfib (fun _ => o) ctx a b (g r t a b) o (hg_zero_r hrt (g r t a b)).symm
  -- Key 3-slot identity for any `j ∉ {i0, i1}`: `(add a b) ⊕_j c = add (a ⊕_j c) b`!
  have h3slot : ∀ (j : I), j ≠ i0 → j ≠ i1 → ∀ a b c : S,
      g i0 j (add a b) c = add (g i0 j a c) b := by
    intro j hj0 hj1 a b c
    let v3 : I → S := Function.update (Function.update (Function.update (fun _ => o) j c) i0 a) i1 b
    have hL : F v3 = g i0 j (add a b) c := by
      rw [hmerge h01 (hF_fib0 i1 h01.symm) (Function.update (fun _ => o) j c) a b]
      dsimp only [g]
      congr 1; funext k; simp only [Function.update_apply]; split_ifs <;> grind
    have hR : F v3 = add (g i0 j a c) b := by
      have hv : v3 = Function.update (Function.update (Function.update (fun _ => o) i1 b) i0 a) j c := by
        funext k; dsimp only [v3]; simp only [Function.update_apply]; split_ifs <;> grind
      rw [hv, hmerge hj0.symm (hF_fib0 j hj0) (Function.update (fun _ => o) i1 b) a c]
      dsimp only [add, g]
      congr 1; funext k; simp only [Function.update_apply]; split_ifs <;> grind
    exact hL.symm.trans hR
  -- Setting `a = o` in `h3slot`: `g i0 j b c = add c b` for EVERY `j ∉ {i0, i1}`!
  have hg_rev : ∀ (j : I), j ≠ i0 → j ≠ i1 → ∀ b c : S, g i0 j b c = add c b := by
    intro j hj0 hj1 b c
    have h := h3slot j hj0 hj1 o b c
    rw [show add o b = b from hg_zero_l h01 b, hg_zero_l hj0.symm c] at h
    exact h
  -- Plugging `hg_rev` into `h3slot` at `j = i2` gives associativity of `add`!
  have hadd_assoc_rev : ∀ a b c : S, add c (add a b) = add (add c a) b := by
    intro a b c
    have h := h3slot i2 h02.symm h12.symm a b c
    rwa [hg_rev i2 h02.symm h12.symm, hg_rev i2 h02.symm h12.symm] at h
  -- Using `hF_fib12` ONCE on `(i0 ↦ a, i1 ↦ o, i2 ↦ c)` gives commutativity `add a c = add c a`!
  have hadd_comm : ∀ a c : S, add a c = add c a := by
    intro a c
    let w3 : I → S := Function.update (Function.update (Function.update (fun _ => o) i0 a) i1 o) i2 c
    have h1 : F w3 = add c a := by
      have hw : w3 = Function.update (Function.update (fun _ => o) i0 a) i2 c := by
        funext k; dsimp only [w3]; simp only [Function.update_apply]; split_ifs <;> grind
      rw [hw]; exact hg_rev i2 h02.symm h12.symm a c
    have h2 : F w3 = add a c := by
      rw [hmerge h12 hF_fib12 (Function.update (fun _ => o) i0 a) o c, hg_zero_l h12 c]
      dsimp only [add, g]; congr 1; funext k; simp only [Function.update_apply]; split_ifs <;> grind
    exact h2.symm.trans h1
  -- Clean proof of associativity:
  have hadd_assoc' : ∀ a b c : S, add (add a b) c = add a (add b c) := fun a b c => by
    calc add (add a b) c = add c (add a b) := hadd_comm _ _
      _ = add (add c a) b := hadd_assoc_rev a b c
      _ = add b (add a c) := by rw [hadd_comm c a, hadd_comm (add a c) b]
      _ = add (add b a) c := hadd_assoc_rev a c b
      _ = add a (add b c) := by
        have h := hadd_assoc_rev b c a
        rw [hadd_comm b a, hadd_comm (add a b) c, hadd_assoc_rev a b c, hadd_comm c a]
        calc add (add a c) b = add b (add c a) := by rw [hadd_comm a c, hadd_comm _ b]
          _ = add (add b c) a := hadd_assoc_rev c a b
          _ = add a (add b c) := hadd_comm _ _
  -- Therefore `g i0 j a b = add a b` for EVERY `j ≠ i0`!
  have hg0_eq : ∀ (j : I), j ≠ i0 → ∀ a b : S, g i0 j a b = add a b := by
    intro j hj0 a b
    by_cases hj1 : j = i1
    · subst hj1; rfl
    · rw [hg_rev j hj0 hj1, hadd_comm]
  -- Existence of additive inverses via quasigroup bijectivity in slot `i0`:
  have hex_neg : ∀ a : S, ∃ b : S, add b a = o := by
    intro a
    obtain ⟨b, hb⟩ := (hF_q i0 (Function.update (fun _ => o) i1 a)).2 o
    refine ⟨b, ?_⟩
    dsimp only [add, g]
    have hsw : Function.update (Function.update (fun _ : I => o) i0 b) i1 a =
        Function.update (Function.update (fun _ : I => o) i1 a) i0 b := by
      funext k; simp only [Function.update_apply]; split_ifs <;> grind
    rw [hsw]; exact hb
  let neg : S → S := fun a => (hex_neg a).choose
  let instZero : Zero S := ⟨o⟩
  let instAdd : Add S := ⟨add⟩
  let instNeg : Neg S := ⟨neg⟩
  let inst : AddCommGroup S :=
    { add := add
      add_assoc := hadd_assoc'
      zero := o
      zero_add := fun b => hg_zero_l h01 b
      add_zero := fun a => hg_zero_r h01 a
      nsmul := @nsmulRec S instZero instAdd
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      neg := neg
      zsmul := @zsmulRec S instZero instAdd instNeg (@nsmulRec S instZero instAdd)
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      neg_add_cancel := fun a => (hex_neg a).choose_spec
      add_comm := hadd_comm }
  refine ⟨inst, rfl, hB_bij, he_z0, ?_⟩
  let : AddCommGroup S := inst
  -- Prove `F y = ∑ i : I, y i` by induction on a finset `s ⊆ univ.erase i0` containing `{j ≠ i0 | y j ≠ o}`!
  have hF_sum : ∀ (s : Finset I), i0 ∉ s → ∀ (y : I → S),
      (∀ j : I, j ≠ i0 → j ∉ s → y j = o) →
      F y = y i0 + ∑ j ∈ s, y j := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _ y hy
      have hy_eq : y = Function.update (fun _ => o) i0 (y i0) := by
        funext j; by_cases hj : j = i0
        · subst hj; simp
        · rw [Function.update_of_ne hj]; exact hy j hj (Finset.notMem_empty j)
      conv_lhs => rw [hy_eq]
      rw [hF_unit i0 (y i0), Finset.sum_empty, add_zero]
    | @insert k s' hks ih =>
      intro hi0 y hy
      have hk0 : k ≠ i0 := fun h => hi0 (h ▸ Finset.mem_insert_self k s')
      have hi0' : i0 ∉ s' := fun h => hi0 (Finset.mem_insert_of_mem h)
      let y' : I → S := Function.update (Function.update y i0 (y i0 + y k)) k o
      have hmerge_step : F y = F y' := by
        have hy_orig : y = Function.update (Function.update y i0 (y i0)) k (y k) := by
          funext j; by_cases hjk : j = k
          · subst hjk; simp
          · by_cases hj0 : j = i0
            · subst hj0; simp [hjk]
            · simp [hjk]
        conv_lhs => rw [hy_orig]
        rw [hmerge hk0.symm (hF_fib0 k hk0) y (y i0) (y k), hg0_eq k hk0]; rfl
      have hy' : ∀ j : I, j ≠ i0 → j ∉ s' → y' j = o := by
        intro j hj0 hjs
        by_cases hjk : j = k
        · subst hjk; simp [y']
        · simp only [y', Function.update_of_ne hjk, Function.update_of_ne hj0]
          exact hy j hj0 (fun h => (Finset.mem_insert.mp h).elim hjk hjs)
      have hrec := ih hi0' y' hy'
      rw [hmerge_step, hrec, Finset.sum_insert hks]
      have hy'i0 : y' i0 = y i0 + y k := by simp [y', hk0.symm]
      have hsum_eq : ∑ j ∈ s', y' j = ∑ j ∈ s', y j := Finset.sum_congr rfl fun j hj => by
        have hjk : j ≠ k := fun h => hks (h ▸ hj)
        have hj0 : j ≠ i0 := fun h => hi0' (h ▸ hj)
        simp [y', hjk, hj0]
      rw [hy'i0, hsum_eq]; abel
  intro x
  have hFx : f x = F (fun i => B i (x i)) := by
    dsimp only [F]; congr 1; funext i; exact ((e i).symm_apply_apply (x i)).symm
  rw [hFx]
  have hstep := hF_sum (Finset.univ.erase i0) (Finset.notMem_erase i0 _) (fun i => B i (x i))
    (fun j hj hn => absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hn)
  rw [hstep, Finset.add_sum_erase Finset.univ (fun i => B i (x i)) (Finset.mem_univ i0)]

/-! ## Section 2: Four Explicit Bijective `(3m - 2)`-Frames on `Γ_m` (`m ≥ 5`) -/

/-- Pullback of a code `C` along a graph automorphism `φ`. -/
def pullCode {m : ℕ} {S : Type*} [DecidableEq S]
    (φ : Equiv.Perm (Fin 4 × Fin m)) (C : Finset ((Fin 4 × Fin m) → S)) :
    Finset ((Fin 4 × Fin m) → S) :=
  C.image (fun c x => c (φ x))

lemma pullCode_spec {m : ℕ} {S : Type*} [DecidableEq S]
    {φ : Equiv.Perm (Fin 4 × Fin m)} (hφ : IsGammaMAut m φ)
    {C : Finset ((Fin 4 × Fin m) → S)} (hrec : IsRecoverableCode (gammaM m) C) :
    IsRecoverableCode (gammaM m) (pullCode φ C) ∧ (pullCode φ C).card = C.card := by
  have hinj : Function.Injective (fun (c : (Fin 4 × Fin m) → S) (x : Fin 4 × Fin m) => c (φ x)) := by
    intro c₁ c₂ h; funext y
    have := congrFun h (φ.symm y)
    simpa only [Equiv.apply_symm_apply] using this
  refine ⟨?_, Finset.card_image_of_injective C hinj⟩
  intro v c₁ hc₁ c₂ hc₂ hnbr
  rcases Finset.mem_image.mp hc₁ with ⟨d₁, hd₁, rfl⟩
  rcases Finset.mem_image.mp hc₂ with ⟨d₂, hd₂, rfl⟩
  refine hrec (φ v) d₁ hd₁ d₂ hd₂ fun u hu => ?_
  have h1 := hnbr (φ.symm u) ((hφ (φ.symm u) v).mp (by simpa only [Equiv.apply_symm_apply] using hu))
  simpa only [Equiv.apply_symm_apply] using h1

/-- Frame 1 context `S1` (size `3m - 4`) for Type 1 (`v = C1, w = A1, pair = {B1, D1}`). -/
def gammaM_S1 (m : ℕ) (hm : 5 ≤ m) : Finset (Fin 4 × Fin m) :=
  (blkRange m 0 0 m).erase (0, ⟨1, by omega⟩) ∪
  (blkRange m 2 0 m).erase (2, ⟨1, by omega⟩) ∪
  {(1, ⟨0, by omega⟩)} ∪ blkRange m 1 2 (m - 1)

/-- Frame 2 context `S2` (size `3m - 4`) for Type 2 (`v = C1, w = D0, pair = {B1, A0}`). -/
def gammaM_S2 (m : ℕ) (hm : 5 ≤ m) : Finset (Fin 4 × Fin m) :=
  insert (0, ⟨1, by omega⟩) (blkRange m 0 2 m) ∪
  blkRange m 1 2 m ∪
  insert (2, ⟨0, by omega⟩) (blkRange m 2 2 (m - 1)) ∪
  {(3, ⟨1, by omega⟩)}

private lemma gammaM_S2_mem (m : ℕ) (hm : 5 ≤ m) (b : Fin 4) (i : Fin m)
    (h : (b = 0 ∧ 1 ≤ i.val) ∨ (b = 1 ∧ 2 ≤ i.val) ∨
         (b = 2 ∧ (i.val = 0 ∨ 2 ≤ i.val ∧ i.val < m - 1)) ∨ (b = 3 ∧ i.val = 1)) :
    (b, i) ∈ gammaM_S2 m hm := by
  have hi_lt := i.isLt
  rcases h with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩
  · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
    rw [Finset.mem_insert, mem_blkRange]
    by_cases h1 : i.val = 1
    · left; exact Prod.ext rfl (Fin.ext h1)
    · right; exact ⟨rfl, show 2 ≤ i.val by omega, hi_lt⟩
  · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
    rw [mem_blkRange]; exact ⟨rfl, hi, hi_lt⟩
  · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    rw [Finset.mem_insert, mem_blkRange]
    rcases hi with h0 | ⟨h2, hlt⟩
    · left; exact Prod.ext rfl (Fin.ext h0)
    · right; exact ⟨rfl, h2, hlt⟩
  · refine Finset.mem_union_right _ ?_
    rw [Finset.mem_singleton]; exact Prod.ext rfl (Fin.ext hi)

/-- Frame 3 context `S3` (size `3m - 4`) for Type 3 (`v = C1, w = C2, pair = {A0, A3}`). -/
def gammaM_S3 (m : ℕ) (hm : 5 ≤ m) : Finset (Fin 4 × Fin m) :=
  {(0, ⟨1, by omega⟩), (0, ⟨2, by omega⟩)} ∪ blkRange m 0 4 m ∪
  {(1, ⟨0, by omega⟩), (1, ⟨1, by omega⟩)} ∪ blkRange m 1 4 m ∪
  insert (2, ⟨0, by omega⟩) (blkRange m 2 3 m) ∪
  {(3, ⟨1, by omega⟩), (3, ⟨2, by omega⟩)}

/-- Frame 4 (`FC0`, size `3m - 2`) for the 5-line `Φ_v = id` elimination. -/
def gammaM_FC0 (m : ℕ) : Finset (Fin 4 × Fin m) :=
  blkRange m 0 0 m ∪ blkRange m 1 1 m ∪ blkRange m 3 1 m

/-- Helper: cardinality of a finset `F ⊆ Fin 4 × Fin m` split by block `0, 1, 2, 3`. -/
private lemma card_eq_sum_blocks {m : ℕ} (F : Finset (Fin 4 × Fin m)) :
    F.card = (F.filter (fun x => x.1 = 0)).card + (F.filter (fun x => x.1 = 1)).card +
      (F.filter (fun x => x.1 = 2)).card + (F.filter (fun x => x.1 = 3)).card := by
  have hpart : F = F.filter (fun x => x.1 = 0) ∪ F.filter (fun x => x.1 = 1) ∪
      F.filter (fun x => x.1 = 2) ∪ F.filter (fun x => x.1 = 3) := by
    ext ⟨b, i⟩; fin_cases b <;> simp
  conv_lhs => rw [hpart]
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · rw [Finset.disjoint_left]; rintro ⟨b, i⟩ h1 h2; simp at h1 h2; grind
  · rw [Finset.disjoint_left]; rintro ⟨b, i⟩ h1 h2; simp at h1 h2; grind
  · rw [Finset.disjoint_left]; rintro ⟨b, i⟩ h1 h2; simp at h1 h2; grind

/-- Helper: distinct `Fin 4` first coordinates force distinct vertices in `Γ_m`. -/
private lemma mk_ne_fst {m : ℕ} {a b : Fin 4} {i j : Fin m} (h : a ≠ b) :
    (a, i) ≠ (b, j) := fun he => h (congrArg Prod.fst he)

lemma gammaM_F1_card (m : ℕ) (hm : 5 ≤ m) :
    (insert (1, ⟨1, by omega⟩) (insert (3, ⟨1, by omega⟩) (gammaM_S1 m hm))).card = 3 * m - 2 := by
  let F := insert (1, ⟨1, by omega⟩) (insert (3, ⟨1, by omega⟩) (gammaM_S1 m hm))
  change F.card = 3 * m - 2
  rw [card_eq_sum_blocks F]
  have h0 : F.filter (fun x => x.1 = 0) = (blkRange m 0 0 m).erase (0, ⟨1, by omega⟩) := by
    ext ⟨b, i⟩; fin_cases b <;>
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Finset.mem_erase,
        Finset.mem_singleton, mem_blkRange, F, gammaM_S1, Prod.mk.injEq, Fin.ext_iff] <;>
      (norm_num)
  have h1 : F.filter (fun x => x.1 = 1) = blkRange m 1 0 (m - 1) := by
    ext ⟨b, i⟩; fin_cases b <;>
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Finset.mem_erase,
        Finset.mem_singleton, mem_blkRange, F, gammaM_S1, Prod.mk.injEq, Fin.ext_iff] <;>
      (norm_num); omega
  have h2 : F.filter (fun x => x.1 = 2) = (blkRange m 2 0 m).erase (2, ⟨1, by omega⟩) := by
    ext ⟨b, i⟩; fin_cases b <;>
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Finset.mem_erase,
        Finset.mem_singleton, mem_blkRange, F, gammaM_S1, Prod.mk.injEq, Fin.ext_iff] <;>
      (norm_num)
  have h3 : F.filter (fun x => x.1 = 3) = {(3, ⟨1, by omega⟩)} := by
    ext ⟨b, i⟩; fin_cases b <;>
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Finset.mem_erase,
        Finset.mem_singleton, mem_blkRange, F, gammaM_S1, Prod.mk.injEq, Fin.ext_iff] <;>
      (norm_num)
  rw [h0, h1, h2, h3,
      Finset.card_erase_of_mem (by rw [mem_blkRange]; refine ⟨rfl, by simp, by simp; omega⟩),
      Finset.card_erase_of_mem (by rw [mem_blkRange]; refine ⟨rfl, by simp, by simp; omega⟩),
      blkRange_card m 0 0 m (by omega) le_rfl, blkRange_card m 1 0 (m - 1) (by omega) (by omega),
      blkRange_card m 2 0 m (by omega) le_rfl, Finset.card_singleton]
  omega

lemma gammaM_F1_close (m : ℕ) (hm : 5 ≤ m) (A : Finset (Fin 4 × Fin m))
    (hsub : insert (1, ⟨1, by omega⟩) (insert (3, ⟨1, by omega⟩) (gammaM_S1 m hm)) ⊆ A)
    (hcl : IsQuasiClosed m A) : A = Finset.univ := by
  let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩; let iL : Fin m := ⟨m - 1, by omega⟩
  have hmemF : ∀ x, x ∈ insert (1, i1) (insert (3, i1) (gammaM_S1 m hm)) → x ∈ A := fun _ hx => hsub hx
  have hA1 : (0, i1) ∈ A := hcl.1 (0, i1) (fun u hu => by
    rcases u with ⟨b, j⟩; rw [SimpleGraph.mem_neighborFinset] at hu
    apply hmemF; fin_cases b <;> rcases hu with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;>
      simp [gammaM_S1, i1, Fin.ext_iff] at h1 h2 ⊢ <;> omega)
  have hC1 : (2, i1) ∈ A := hcl.1 (2, i1) (fun u hu => by
    rcases u with ⟨b, j⟩; rw [SimpleGraph.mem_neighborFinset] at hu
    apply hmemF; fin_cases b <;> rcases hu with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;>
      simp [gammaM_S1, i1, Fin.ext_iff] at h1 h2 ⊢ <;> omega)
  have hA_all : ∀ j : Fin m, (0, j) ∈ A := fun j => by
    by_cases hj : j = i1
    · exact hj ▸ hA1
    · apply hmemF; simp [gammaM_S1, i1, hj]
  have hC_all : ∀ j : Fin m, (2, j) ∈ A := fun j => by
    by_cases hj : j = i1
    · exact hj ▸ hC1
    · apply hmemF; simp [gammaM_S1, i1, hj]
  have hD_lt : ∀ j : Fin m, j.val < m - 1 → (3, j) ∈ A := fun j hj => by
    by_cases hj1 : j = i1
    · exact hj1 ▸ hmemF (3, i1) (by simp)
    · refine hcl.2 (0, j) (3, j) (hA_all j) (Or.inl ⟨rfl, Or.inr rfl⟩) fun u hu => ?_
      rcases u with ⟨b, k⟩; rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hu
      rcases hu with ⟨hne, hadj⟩
      fin_cases b <;> rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;>
        simp at h1 h2
      · subst h2; apply hmemF; simp [gammaM_S1, i1, Fin.ext_iff]; omega
      · exact hC_all k
      · subst h2; exact absurd rfl hne
  have hBL : (1, iL) ∈ A := by
    refine hcl.2 (3, i0) (1, iL) (hD_lt i0 (by dsimp [i0]; omega))
      (Or.inr ⟨by simp [i0, iL, Fin.ext_iff]; omega, rfl⟩) fun u hu => ?_
    rcases u with ⟨b, k⟩; rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hu
    rcases hu with ⟨hne, hadj⟩
    fin_cases b <;> rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;>
      simp [Fin.ext_iff] at h1 h2
    · exact hA_all k
    · apply hmemF; simp [gammaM_S1, i1, iL, Fin.ext_iff] at hne ⊢; omega
    · exact hC_all k
  have hB_all : ∀ j : Fin m, (1, j) ∈ A := fun j => by
    by_cases hjL : j = iL
    · exact hjL ▸ hBL
    · apply hmemF; simp [gammaM_S1, i1, iL, Fin.ext_iff] at hjL ⊢; omega
  have hDL : (3, iL) ∈ A := by
    refine hcl.2 (0, iL) (3, iL) (hA_all iL) (Or.inl ⟨rfl, Or.inr rfl⟩) fun u hu => ?_
    rcases u with ⟨b, k⟩; rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hu
    rcases hu with ⟨hne, hadj⟩
    fin_cases b <;> rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;>
      simp at h1 h2
    · exact hB_all k
    · exact hC_all k
    · subst h2; exact absurd rfl hne
  ext ⟨b, j⟩; simp only [Finset.mem_univ, iff_true]
  fin_cases b
  · exact hA_all j
  · exact hB_all j
  · exact hC_all j
  · by_cases hj : j.val < m - 1
    · exact hD_lt j hj
    · exact (show j = iL from Fin.ext (by dsimp [iL]; omega)) ▸ hDL

lemma gammaM_F2_card (m : ℕ) (hm : 5 ≤ m) :
    (insert (1, ⟨1, by omega⟩) (insert (0, ⟨0, by omega⟩) (gammaM_S2 m hm))).card = 3 * m - 2 := by
  let F := insert (1, ⟨1, by omega⟩) (insert (0, ⟨0, by omega⟩) (gammaM_S2 m hm))
  change F.card = 3 * m - 2
  rw [card_eq_sum_blocks F]
  have h0 : F.filter (fun x => x.1 = 0) = blkRange m 0 0 m := by
    ext ⟨b, i⟩; fin_cases b <;>
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union,
        Finset.mem_singleton, mem_blkRange, F, gammaM_S2, Prod.mk.injEq, Fin.ext_iff] <;>
      (norm_num); omega
  have h1 : F.filter (fun x => x.1 = 1) = blkRange m 1 1 m := by
    ext ⟨b, i⟩; fin_cases b <;>
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union,
        Finset.mem_singleton, mem_blkRange, F, gammaM_S2, Prod.mk.injEq, Fin.ext_iff] <;>
      (norm_num); omega
  have h2 : F.filter (fun x => x.1 = 2) = insert (2, ⟨0, by omega⟩) (blkRange m 2 2 (m - 1)) := by
    ext ⟨b, i⟩; fin_cases b <;>
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union,
        Finset.mem_singleton, mem_blkRange, F, gammaM_S2, Prod.mk.injEq, Fin.ext_iff] <;>
      (norm_num)
  have h3 : F.filter (fun x => x.1 = 3) = {(3, ⟨1, by omega⟩)} := by
    ext ⟨b, i⟩; fin_cases b <;>
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union,
        Finset.mem_singleton, mem_blkRange, F, gammaM_S2, Prod.mk.injEq, Fin.ext_iff] <;>
      (norm_num)
  rw [h0, h1, h2, h3, Finset.card_insert_of_notMem (by simp),
      blkRange_card m 0 0 m (by omega) le_rfl, blkRange_card m 1 1 m (by omega) le_rfl,
      blkRange_card m 2 2 (m - 1) (by omega) (by omega), Finset.card_singleton]
  omega

lemma gammaM_F2_close (m : ℕ) (hm : 5 ≤ m) (A : Finset (Fin 4 × Fin m))
    (hsub : insert (1, ⟨1, by omega⟩) (insert (0, ⟨0, by omega⟩) (gammaM_S2 m hm)) ⊆ A)
    (hcl : IsQuasiClosed m A) : A = Finset.univ := by
  let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩; let iL : Fin m := ⟨m - 1, by omega⟩
  have hmemF : ∀ x, x ∈ insert (1, i1) (insert (0, i0) (gammaM_S2 m hm)) → x ∈ A := fun _ hx => hsub hx
  have hA_all : ∀ j : Fin m, (0, j) ∈ A := fun j => by
    apply hmemF; simp [gammaM_S2, i0, i1, Fin.ext_iff]; omega
  have hB_ge1 : ∀ j : Fin m, 1 ≤ j.val → (1, j) ∈ A := fun j hj => by
    apply hmemF; simp [gammaM_S2, i1, Fin.ext_iff]; omega
  have hC1 : (2, i1) ∈ A := hcl.1 (2, i1) (fun u hu => by
    rcases u with ⟨b, j⟩; rw [SimpleGraph.mem_neighborFinset] at hu
    apply hmemF; fin_cases b <;> rcases hu with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;>
      simp [gammaM_S2, i0, i1, Fin.ext_iff] at h1 h2 ⊢ <;> omega)
  have hD0 : (3, i0) ∈ A := hcl.1 (3, i0) (fun u hu => by
    rcases u with ⟨b, j⟩; rw [SimpleGraph.mem_neighborFinset] at hu
    apply hmemF; fin_cases b <;> rcases hu with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;>
      simp [gammaM_S2, i0, i1, Fin.ext_iff] at h1 h2 ⊢ <;> omega)
  have hCL : (2, iL) ∈ A := by
    refine hcl.2 (0, i1) (2, iL) (hA_all i1)
      (Or.inr ⟨by simp [i1, iL, Fin.ext_iff]; omega, rfl⟩) fun u hu => ?_
    rcases u with ⟨b, k⟩; rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hu
    rcases hu with ⟨hne, hadj⟩
    fin_cases b <;> rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;>
      simp at h1 h2
    · subst h2; apply hmemF; simp [gammaM_S2, i1]
    · by_cases hk1 : k = i1
      · exact absurd hk1.symm h2
      · apply hmemF; simp [gammaM_S2, i0, i1, iL, Fin.ext_iff] at hne hk1 ⊢; omega
    · subst h2; apply hmemF; simp [gammaM_S2, i1]
  have hC_all : ∀ j : Fin m, (2, j) ∈ A := fun j => by
    by_cases hj1 : j = i1
    · exact hj1 ▸ hC1
    · by_cases hjL : j = iL
      · exact hjL ▸ hCL
      · apply hmemF; simp [gammaM_S2, i0, i1, iL, Fin.ext_iff] at hj1 hjL ⊢; omega
  have hB0 : (1, i0) ∈ A := by
    refine hcl.2 (0, i0) (1, i0) (hA_all i0) (Or.inl ⟨rfl, Or.inl rfl⟩) fun u hu => ?_
    rcases u with ⟨b, k⟩; rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hu
    rcases hu with ⟨hne, hadj⟩
    fin_cases b <;> rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;>
      simp at h1 h2
    · subst h2; exact absurd rfl hne
    · exact hC_all k
    · subst h2; exact hD0
  have hD_ge2 : ∀ j : Fin m, 2 ≤ j.val → (3, j) ∈ A := fun j hj => by
    refine hcl.2 (0, j) (3, j) (hA_all j) (Or.inl ⟨rfl, Or.inr rfl⟩) fun u hu => ?_
    rcases u with ⟨b, k⟩; rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hu
    rcases hu with ⟨hne, hadj⟩
    fin_cases b <;> rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;>
      simp at h1 h2
    · subst h2; exact hB_ge1 j (by omega)
    · exact hC_all k
    · subst h2; exact absurd rfl hne
  ext ⟨b, j⟩; simp only [Finset.mem_univ, iff_true]
  fin_cases b
  · exact hA_all j
  · by_cases hj0 : j = i0
    · exact hj0 ▸ hB0
    · exact hB_ge1 j (by simp [i0, Fin.ext_iff] at hj0; omega)
  · exact hC_all j
  · by_cases hj0 : j = i0
    · exact hj0 ▸ hD0
    · by_cases hj1 : j = i1
      · exact hj1 ▸ hmemF (3, i1) (by simp [gammaM_S2, i1])
      · exact hD_ge2 j (by simp [i0, i1, Fin.ext_iff] at hj0 hj1; omega)

lemma gammaM_F3_card (m : ℕ) (hm : 5 ≤ m) :
    (insert (0, ⟨0, by omega⟩) (insert (0, ⟨3, by omega⟩) (gammaM_S3 m hm))).card = 3 * m - 2 := by
  let F := insert (0, ⟨0, by omega⟩) (insert (0, ⟨3, by omega⟩) (gammaM_S3 m hm))
  change F.card = 3 * m - 2
  rw [card_eq_sum_blocks F]
  have h0 : F.filter (fun x => x.1 = 0) = blkRange m 0 0 m := by
    ext ⟨b, i⟩; fin_cases b <;>
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union,
        Finset.mem_singleton, mem_blkRange, F, gammaM_S3, Prod.mk.injEq, Fin.ext_iff] <;>
      (norm_num); omega
  have h1 : F.filter (fun x => x.1 = 1) = {(1, ⟨0, by omega⟩), (1, ⟨1, by omega⟩)} ∪ blkRange m 1 4 m := by
    ext ⟨b, i⟩; fin_cases b <;>
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union,
        Finset.mem_singleton, mem_blkRange, F, gammaM_S3, Prod.mk.injEq, Fin.ext_iff] <;>
      (norm_num)
  have h2 : F.filter (fun x => x.1 = 2) = insert (2, ⟨0, by omega⟩) (blkRange m 2 3 m) := by
    ext ⟨b, i⟩; fin_cases b <;>
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union,
        Finset.mem_singleton, mem_blkRange, F, gammaM_S3, Prod.mk.injEq, Fin.ext_iff] <;>
      (norm_num)
  have h3 : F.filter (fun x => x.1 = 3) = {(3, ⟨1, by omega⟩), (3, ⟨2, by omega⟩)} := by
    ext ⟨b, i⟩; fin_cases b <;>
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union,
        Finset.mem_singleton, mem_blkRange, F, gammaM_S3, Prod.mk.injEq, Fin.ext_iff] <;>
      (norm_num)
  have h1_disj : Disjoint ({(1, ⟨0, by omega⟩), (1, ⟨1, by omega⟩)} : Finset (Fin 4 × Fin m)) (blkRange m 1 4 m) := by
    rw [Finset.disjoint_left]; rintro ⟨b, i⟩ ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton, mem_blkRange, Prod.mk.injEq, Fin.ext_iff] at ha hb
    omega
  rw [h0, h1, h2, h3, Finset.card_union_of_disjoint h1_disj,
      Finset.card_pair (by simp [Fin.ext_iff]), Finset.card_pair (by simp [Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp),
      blkRange_card m 0 0 m (by omega) le_rfl, blkRange_card m 1 4 m (by omega) le_rfl,
      blkRange_card m 2 3 m (by omega) le_rfl]
  omega

lemma gammaM_F3_close (m : ℕ) (hm : 5 ≤ m) (A : Finset (Fin 4 × Fin m))
    (hsub : insert (0, ⟨0, by omega⟩) (insert (0, ⟨3, by omega⟩) (gammaM_S3 m hm)) ⊆ A)
    (hcl : IsQuasiClosed m A) : A = Finset.univ := by
  let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩; let i3 : Fin m := ⟨3, by omega⟩
  have hmemF : ∀ x, x ∈ insert (0, i0) (insert (0, i3) (gammaM_S3 m hm)) → x ∈ A := fun _ hx => hsub hx
  have hA_all : ∀ j : Fin m, (0, j) ∈ A := fun j => by
    apply hmemF; simp [gammaM_S3, i0, i3, Fin.ext_iff]; omega
  have hC1 : (2, i1) ∈ A := hcl.1 (2, i1) (fun u hu => by
    rcases u with ⟨b, j⟩; rw [SimpleGraph.mem_neighborFinset] at hu
    apply hmemF; fin_cases b <;> rcases hu with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;>
      simp [gammaM_S3, i0, i1, i3, Fin.ext_iff] at h1 h2 ⊢ <;> omega)
  have hC2 : (2, i2) ∈ A := by
    refine hcl.2 (0, i1) (2, i2) (hA_all i1) (Or.inr ⟨by simp [i1, i2, Fin.ext_iff], rfl⟩) fun u hu => ?_
    rcases u with ⟨b, k⟩; rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hu
    rcases hu with ⟨hne, hadj⟩
    fin_cases b <;> rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;>
      simp at h1 h2
    · subst h2; apply hmemF; simp [gammaM_S3, i1]
    · by_cases hk1 : k = i1
      · exact absurd hk1.symm h2
      · apply hmemF; simp [gammaM_S3, i0, i1, i2, Fin.ext_iff] at hne hk1 ⊢; omega
    · subst h2; apply hmemF; simp [gammaM_S3, i1]
  have hC_all : ∀ j : Fin m, (2, j) ∈ A := fun j => by
    by_cases hj1 : j = i1
    · exact hj1 ▸ hC1
    · by_cases hj2 : j = i2
      · exact hj2 ▸ hC2
      · apply hmemF; simp [gammaM_S3, i0, i1, i2, Fin.ext_iff] at hj1 hj2 ⊢; omega
  have hB2 : (1, i2) ∈ A := by
    refine hcl.2 (0, i2) (1, i2) (hA_all i2) (Or.inl ⟨rfl, Or.inl rfl⟩) fun u hu => ?_
    rcases u with ⟨b, k⟩; rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hu
    rcases hu with ⟨hne, hadj⟩
    fin_cases b <;> rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;>
      simp at h1 h2
    · subst h2; exact absurd rfl hne
    · exact hC_all k
    · subst h2; apply hmemF; simp [gammaM_S3, i2]
  have hD0 : (3, i0) ∈ A := by
    refine hcl.2 (0, i0) (3, i0) (hA_all i0) (Or.inl ⟨rfl, Or.inr rfl⟩) fun u hu => ?_
    rcases u with ⟨b, k⟩; rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hu
    rcases hu with ⟨hne, hadj⟩
    fin_cases b <;> rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;>
      simp at h1 h2
    · subst h2; apply hmemF; simp [gammaM_S3, i0]
    · exact hC_all k
    · subst h2; exact absurd rfl hne
  have hB3 : (1, i3) ∈ A := by
    refine hcl.2 (3, i0) (1, i3) hD0 (Or.inr ⟨by simp [i0, i3, Fin.ext_iff], rfl⟩) fun u hu => ?_
    rcases u with ⟨b, k⟩; rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hu
    rcases hu with ⟨hne, hadj⟩
    fin_cases b <;> rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;>
      simp [Fin.ext_iff] at h1 h2
    · exact hA_all k
    · by_cases hk2 : k = i2
      · exact hk2 ▸ hB2
      · apply hmemF; simp [gammaM_S3, i0, i2, i3, Fin.ext_iff] at hne hk2 ⊢; omega
    · exact hC_all k
  have hB_all : ∀ j : Fin m, (1, j) ∈ A := fun j => by
    by_cases hj2 : j = i2
    · exact hj2 ▸ hB2
    · by_cases hj3 : j = i3
      · exact hj3 ▸ hB3
      · apply hmemF
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, mem_blkRange,
          gammaM_S3, Prod.mk.injEq, i0, i2, i3, Fin.ext_iff] at hj2 hj3 ⊢
        (norm_num); omega
  have hD_ge3 : ∀ j : Fin m, 3 ≤ j.val → (3, j) ∈ A := fun j hj => by
    refine hcl.2 (0, j) (3, j) (hA_all j) (Or.inl ⟨rfl, Or.inr rfl⟩) fun u hu => ?_
    rcases u with ⟨b, k⟩; rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hu
    rcases hu with ⟨hne, hadj⟩
    fin_cases b <;> rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;>
      simp at h1 h2
    · exact hB_all k
    · exact hC_all k
    · subst h2; exact absurd rfl hne
  ext ⟨b, j⟩; simp only [Finset.mem_univ, iff_true]
  fin_cases b
  · exact hA_all j
  · exact hB_all j
  · exact hC_all j
  · by_cases hj0 : j = i0
    · exact hj0 ▸ hD0
    · by_cases hj1 : j = i1
      · exact hj1 ▸ hmemF (3, i1) (by simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, gammaM_S3, i1]; tauto)
      · by_cases hj2 : j = i2
        · exact hj2 ▸ hmemF (3, i2) (by simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, gammaM_S3, i2]; tauto)
        · exact hD_ge3 j (by simp [i0, i1, i2, Fin.ext_iff] at hj0 hj1 hj2; omega)

lemma gammaM_FC0_card (m : ℕ) (hm : 1 ≤ m) :
    (gammaM_FC0 m).card = 3 * m - 2 := by
  rw [card_eq_sum_blocks (gammaM_FC0 m)]
  have h0 : (gammaM_FC0 m).filter (fun x => x.1 = 0) = blkRange m 0 0 m := by
    ext ⟨b, i⟩; fin_cases b <;> simp [gammaM_FC0]
  have h1 : (gammaM_FC0 m).filter (fun x => x.1 = 1) = blkRange m 1 1 m := by
    ext ⟨b, i⟩; fin_cases b <;> simp [gammaM_FC0]
  have h2 : (gammaM_FC0 m).filter (fun x => x.1 = 2) = ∅ := by
    ext ⟨b, i⟩; fin_cases b <;> simp [gammaM_FC0]
  have h3 : (gammaM_FC0 m).filter (fun x => x.1 = 3) = blkRange m 3 1 m := by
    ext ⟨b, i⟩; fin_cases b <;> simp [gammaM_FC0]
  rw [h0, h1, h2, h3, blkRange_card m 0 0 m (by omega) le_rfl,
      blkRange_card m 1 1 m (by omega) le_rfl, Finset.card_empty,
      blkRange_card m 3 1 m (by omega) le_rfl]
  omega

lemma gammaM_FC0_close (m : ℕ) (hm : 2 ≤ m) (A : Finset (Fin 4 × Fin m))
    (hsub : gammaM_FC0 m ⊆ A) (hcl : IsQuasiClosed m A) : A = Finset.univ := by
  let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
  have hA_all : ∀ j : Fin m, (0, j) ∈ A := fun j => hsub (by simp [gammaM_FC0])
  have hB_ge1 : ∀ j : Fin m, 1 ≤ j.val → (1, j) ∈ A := fun j hj => hsub (by simp [gammaM_FC0, hj])
  have hD_ge1 : ∀ j : Fin m, 1 ≤ j.val → (3, j) ∈ A := fun j hj => hsub (by simp [gammaM_FC0, hj])
  have hC_ge1 : ∀ j : Fin m, 1 ≤ j.val → (2, j) ∈ A := fun j hj =>
    hcl.1 (2, j) (fun u hu => by
      rcases u with ⟨b, k⟩; rw [SimpleGraph.mem_neighborFinset] at hu
      fin_cases b <;> rcases hu with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;> simp at h1 h2
      · exact hA_all k
      · subst h2; exact hB_ge1 j hj
      · subst h2; exact hD_ge1 j hj)
  have hC0 : (2, i0) ∈ A := by
    refine hcl.2 (0, i1) (2, i0) (hA_all i1) (Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩) fun u hu => ?_
    rcases u with ⟨b, k⟩; rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hu
    rcases hu with ⟨hne, hadj⟩
    fin_cases b <;> rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;> simp at h1 h2
    · subst h2; exact hB_ge1 i1 (by dsimp [i1]; omega)
    · exact hC_ge1 k (by simp [i0, Fin.ext_iff] at hne; omega)
    · subst h2; exact hD_ge1 i1 (by dsimp [i1]; omega)
  have hC_all : ∀ j : Fin m, (2, j) ∈ A := fun j => by
    by_cases hj0 : j = i0
    · exact hj0 ▸ hC0
    · exact hC_ge1 j (by simp [i0, Fin.ext_iff] at hj0; omega)
  have hB0 : (1, i0) ∈ A := hcl.1 (1, i0) (fun u hu => by
    rcases u with ⟨b, k⟩; rw [SimpleGraph.mem_neighborFinset] at hu
    fin_cases b <;> rcases hu with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;> simp [Fin.ext_iff] at h1 h2
    · exact hA_all k
    · exact hC_all k
    · exact hD_ge1 k (by simp [i0] at h2; omega))
  have hD0 : (3, i0) ∈ A := hcl.1 (3, i0) (fun u hu => by
    rcases u with ⟨b, k⟩; rw [SimpleGraph.mem_neighborFinset] at hu
    fin_cases b <;> rcases hu with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;> simp [Fin.ext_iff] at h1 h2
    · exact hA_all k
    · exact hB_ge1 k (by simp [i0] at h2; omega)
    · exact hC_all k)
  ext ⟨b, j⟩; simp only [Finset.mem_univ, iff_true]
  fin_cases b
  · exact hA_all j
  · by_cases hj0 : j = i0
    · exact hj0 ▸ hB0
    · exact hB_ge1 j (by simp [i0, Fin.ext_iff] at hj0; omega)
  · exact hC_all j
  · by_cases hj0 : j = i0
    · exact hj0 ▸ hD0
    · exact hD_ge1 j (by simp [i0, Fin.ext_iff] at hj0; omega)

/-! ## Section 3: Local Abelian Law & Universal Square Law on `Γ_m` (`m ≥ 5`) -/

/-- Helper: given a quasigroup decoder `f` and a pivot `p` whose neighbors except `u, w` all agree
between `c₁, c₂ ∈ C` and `c₁ p = c₂ p`, `c₁ u = c₂ u ↔ c₁ w = c₂ w`! -/
private lemma quasigroup_two_var_iff {m : ℕ} {S : Type*} [DecidableEq S]
    {C : Finset ((Fin 4 × Fin m) → S)}
    {f : ∀ v : Fin 4 × Fin m, ({x // x ∈ (gammaM m).neighborFinset v} → S) → S}
    (hf_q : ∀ v, IsQuasigroupOp (f v))
    (hf_code : ∀ c ∈ C, ∀ v, f v (fun x => c x.1) = c v)
    {p u w : Fin 4 × Fin m} (hu : (gammaM m).Adj p u) (hw : (gammaM m).Adj p w)
    {c₁ c₂ : (Fin 4 × Fin m) → S} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hp : c₁ p = c₂ p)
    (hother : ∀ z : Fin 4 × Fin m, (gammaM m).Adj p z → z ≠ u → z ≠ w → c₁ z = c₂ z) :
    c₁ u = c₂ u ↔ c₁ w = c₂ w := by
  have huN : u ∈ (gammaM m).neighborFinset p := ((gammaM m).mem_neighborFinset p u).mpr hu
  have hwN : w ∈ (gammaM m).neighborFinset p := ((gammaM m).mem_neighborFinset p w).mpr hw
  constructor
  · intro heq_u
    let ctx : {x // x ∈ (gammaM m).neighborFinset p} → S := fun x => c₁ x.1
    have h1 : (fun x : {x // x ∈ (gammaM m).neighborFinset p} => c₁ x.1) =
        Function.update ctx ⟨w, hwN⟩ (c₁ w) := by
      funext x; by_cases h : x = ⟨w, hwN⟩ <;> simp [ctx, h]
    have h2 : (fun x : {x // x ∈ (gammaM m).neighborFinset p} => c₂ x.1) =
        Function.update ctx ⟨w, hwN⟩ (c₂ w) := by
      funext x; by_cases h : x = ⟨w, hwN⟩
      · subst h; simp
      · rw [Function.update_of_ne h]
        by_cases hxu : x.1 = u
        · simp [ctx, hxu, heq_u]
        · exact (hother x.1 (((gammaM m).mem_neighborFinset p x.1).mp x.2) hxu (fun h' => h (Subtype.ext h'))).symm
    exact (hf_q p ⟨w, hwN⟩ ctx).1 (by dsimp only; rw [← h1, ← h2, hf_code c₁ hc₁ p, hf_code c₂ hc₂ p, hp])
  · intro heq_w
    let ctx : {x // x ∈ (gammaM m).neighborFinset p} → S := fun x => c₁ x.1
    have h1 : (fun x : {x // x ∈ (gammaM m).neighborFinset p} => c₁ x.1) =
        Function.update ctx ⟨u, huN⟩ (c₁ u) := by
      funext x; by_cases h : x = ⟨u, huN⟩ <;> simp [ctx, h]
    have h2 : (fun x : {x // x ∈ (gammaM m).neighborFinset p} => c₂ x.1) =
        Function.update ctx ⟨u, huN⟩ (c₂ u) := by
      funext x; by_cases h : x = ⟨u, huN⟩
      · subst h; simp
      · rw [Function.update_of_ne h]
        by_cases hxw : x.1 = w
        · simp [ctx, hxw, heq_w]
        · exact (hother x.1 (((gammaM m).mem_neighborFinset p x.1).mp x.2) (fun h' => h (Subtype.ext h')) hxw).symm
    exact (hf_q p ⟨u, huN⟩ ctx).1 (by dsimp only; rw [← h1, ← h2, hf_code c₁ hc₁ p, hf_code c₂ hc₂ p, hp])

/-- Canonical Type 1 constant pair fibers at `v = C1` for `{B1, D1}`, proved via `F1` and pivots `A0, C0`. -/
private lemma gammaM_canonical_fibers_type1 (m : ℕ) (hm : 5 ≤ m)
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (C : Finset ((Fin 4 × Fin m) → S)) (hrec : IsRecoverableCode (gammaM m) C)
    (hopt : C.card = (Fintype.card S) ^ (3 * m - 2))
    (f : ∀ v : Fin 4 × Fin m, ({x // x ∈ (gammaM m).neighborFinset v} → S) → S)
    (hf_q : ∀ v, IsQuasigroupOp (f v)) (hf_code : ∀ c ∈ C, ∀ v, f v (fun x => c x.1) = c v) :
    let v : Fin 4 × Fin m := (2, ⟨1, by omega⟩)
    let u1 : {x // x ∈ (gammaM m).neighborFinset v} := ⟨(1, ⟨1, by omega⟩), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inl ⟨rfl, Or.inr rfl⟩⟩
    let u2 : {x // x ∈ (gammaM m).neighborFinset v} := ⟨(3, ⟨1, by omega⟩), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inl ⟨rfl, Or.inl rfl⟩⟩
    ConstPairFibersAt (f v) u1 u2 := by
  classical
  dsimp only
  let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
  let v : Fin 4 × Fin m := (2, i1)
  let w : Fin 4 × Fin m := (0, i1)
  let u1 : {x // x ∈ (gammaM m).neighborFinset v} := ⟨(1, i1), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inl ⟨rfl, Or.inr rfl⟩⟩
  let u2 : {x // x ∈ (gammaM m).neighborFinset v} := ⟨(3, i1), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inl ⟨rfl, Or.inl rfl⟩⟩
  let S1 := gammaM_S1 m hm
  let F1 := insert (1, i1) (insert (3, i1) S1)
  have hbij := frame_bijective_of_quasigroup_closure m C hrec hopt f hf_q hf_code F1
    (gammaM_F1_card m hm) (gammaM_F1_close m hm)
  let o : S := Classical.arbitrary S
  -- For ANY `ctx : N(v) → S` and `(a, b) : S × S`, build the codeword on `F1` using `ctx` on `N(v)\{B1,D1}` and `o` elsewhere in `S1`!
  have hiff_w : ∀ (ctx : {x // x ∈ (gammaM m).neighborFinset v} → S) (a b a' b' : S),
      f v (Function.update (Function.update ctx u1 a) u2 b) =
        f v (Function.update (Function.update ctx u1 a') u2 b') ↔
      f w (Function.update (Function.update (fun _ => o)
        ⟨(1, i1), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inl ⟨rfl, Or.inl rfl⟩⟩ a)
        ⟨(3, i1), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inl ⟨rfl, Or.inr rfl⟩⟩ b) =
      f w (Function.update (Function.update (fun _ => o)
        ⟨(1, i1), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inl ⟨rfl, Or.inl rfl⟩⟩ a')
        ⟨(3, i1), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inl ⟨rfl, Or.inr rfl⟩⟩ b') := by
    intro ctx a b a' b'
    let assign (x y : S) : F1 → S := fun z =>
      if hz1 : z.1 = (1, i1) then x
      else if hz2 : z.1 = (3, i1) then y
      else if hzn : z.1 ∈ (gammaM m).neighborFinset v then ctx ⟨z.1, hzn⟩
      else o
    obtain ⟨⟨c1, hc1⟩, h1⟩ := hbij.2 (assign a b)
    obtain ⟨⟨c2, hc2⟩, h2⟩ := hbij.2 (assign a' b')
    have hc1_F1 : ∀ z (hz : z ∈ F1), c1 z = assign a b ⟨z, hz⟩ := fun z hz => congrFun h1 ⟨z, hz⟩
    have hc2_F1 : ∀ z (hz : z ∈ F1), c2 z = assign a' b' ⟨z, hz⟩ := fun z hz => congrFun h2 ⟨z, hz⟩
    have hS1_eq : ∀ z ∈ S1, c1 z = c2 z := fun z hz => by
      have hzF : z ∈ F1 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
      have hne1 : z ≠ (1, i1) := by rintro rfl; simp [S1, gammaM_S1, i1, Fin.ext_iff] at hz
      have hne2 : z ≠ (3, i1) := by rintro rfl; simp [S1, gammaM_S1] at hz
      rw [hc1_F1 z hzF, hc2_F1 z hzF]
      simp [assign, hne1, hne2]
    -- `c1 v = f v (update (update ctx u1 a) u2 b)` and similarly for `c2 v`, `c1 w`, `c2 w`!
    have hv1 : c1 v = f v (Function.update (Function.update ctx u1 a) u2 b) := by
      rw [← hf_code c1 hc1 v]; congr 1; funext z
      by_cases hz2 : z = u2
      · subst hz2; simp [u2, hc1_F1 (3, i1) (by simp [F1]), assign]
      · rw [Function.update_of_ne hz2]
        by_cases hz1 : z = u1
        · subst hz1; simp [u1, hc1_F1 (1, i1) (by simp [F1]), assign]
        · rw [Function.update_of_ne hz1]
          have hne1 : z.1 ≠ (1, i1) := fun h => hz1 (Subtype.ext h)
          have hne2 : z.1 ≠ (3, i1) := fun h => hz2 (Subtype.ext h)
          have hzF : z.1 ∈ F1 := by
            have ha := ((gammaM m).mem_neighborFinset v z.1).mp z.2
            rcases z with ⟨⟨zb, zi⟩, _⟩
            fin_cases zb <;> rcases ha with ⟨h2', h1' | h1'⟩ | ⟨h2', h1'⟩ <;>
              simp [F1, S1, gammaM_S1, v, i1, Fin.ext_iff] at h1' h2' hne1 hne2 ⊢ <;> omega
          rw [hc1_F1 z.1 hzF]
          dsimp only [assign]; rw [dite_eq_right hne1, dite_eq_right hne2, dite_eq_left z.2]
    have hv2 : c2 v = f v (Function.update (Function.update ctx u1 a') u2 b') := by
      rw [← hf_code c2 hc2 v]; congr 1; funext z
      by_cases hz2 : z = u2
      · subst hz2; simp [u2, hc2_F1 (3, i1) (by simp [F1]), assign]
      · rw [Function.update_of_ne hz2]
        by_cases hz1 : z = u1
        · subst hz1; simp [u1, hc2_F1 (1, i1) (by simp [F1]), assign]
        · rw [Function.update_of_ne hz1]
          have hne1 : z.1 ≠ (1, i1) := fun h => hz1 (Subtype.ext h)
          have hne2 : z.1 ≠ (3, i1) := fun h => hz2 (Subtype.ext h)
          have hzF : z.1 ∈ F1 := by
            have ha := ((gammaM m).mem_neighborFinset v z.1).mp z.2
            rcases z with ⟨⟨zb, zi⟩, _⟩
            fin_cases zb <;> rcases ha with ⟨h2', h1' | h1'⟩ | ⟨h2', h1'⟩ <;>
              simp [F1, S1, gammaM_S1, v, i1, Fin.ext_iff] at h1' h2' hne1 hne2 ⊢ <;> omega
          rw [hc2_F1 z.1 hzF]
          dsimp only [assign]; rw [dite_eq_right hne1, dite_eq_right hne2, dite_eq_left z.2]
    let w1 : {x // x ∈ (gammaM m).neighborFinset w} := ⟨(1, i1), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inl ⟨rfl, Or.inl rfl⟩⟩
    let w2 : {x // x ∈ (gammaM m).neighborFinset w} := ⟨(3, i1), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inl ⟨rfl, Or.inr rfl⟩⟩
    have hw_eval : ∀ (c : (Fin 4 × Fin m) → S) (hc : c ∈ C) (x y : S),
        (∀ z (hz : z ∈ F1), c z = assign x y ⟨z, hz⟩) →
        c w = f w (Function.update (Function.update (fun _ => o) w1 x) w2 y) := by
      intro c hc x y hcF
      rw [← hf_code c hc w]; congr 1; funext z
      by_cases hz2 : z = w2
      · subst hz2; simp [w2, hcF (3, i1) (by simp [F1]), assign]
      · rw [Function.update_of_ne hz2]
        by_cases hz1 : z = w1
        · subst hz1; simp [w1, hcF (1, i1) (by simp [F1]), assign]
        · rw [Function.update_of_ne hz1]
          have ha := ((gammaM m).mem_neighborFinset w z.1).mp z.2
          rcases z with ⟨⟨zb, zi⟩, _⟩
          have hne1 : (zb, zi) ≠ (1, i1) := fun h => hz1 (Subtype.ext h)
          have hne2 : (zb, zi) ≠ (3, i1) := fun h => hz2 (Subtype.ext h)
          have hzF : (zb, zi) ∈ F1 := by
            fin_cases zb <;> rcases ha with ⟨h2', h1' | h1'⟩ | ⟨h2', h1'⟩ <;>
              simp [F1, S1, gammaM_S1, w, i1, Fin.ext_iff] at h1' h2' hne1 hne2 ⊢ <;> omega
          have hnotNv : (zb, zi) ∉ (gammaM m).neighborFinset v := by
            rw [SimpleGraph.mem_neighborFinset]
            fin_cases zb <;> rcases ha with ⟨h2', h1' | h1'⟩ | ⟨h2', h1'⟩ <;>
              simp [v, w, i1, Fin.ext_iff] at h1' h2' hne1 hne2 ⊢ <;> (try omega)
            intro hadj; rcases hadj with ⟨_, h' | h'⟩ | ⟨_, h'⟩ <;> simp at h'
          rw [hcF (zb, zi) hzF]
          dsimp only [assign]; rw [dite_eq_right hne1, dite_eq_right hne2, dite_eq_right hnotNv]
    rw [← hv1, ← hv2, ← hw_eval c1 hc1 a b hc1_F1, ← hw_eval c2 hc2 a' b' hc2_F1]
    -- Pivot chain `v = C1 ↔ D0` (via `A0 ∈ S1`) and `D0 ↔ A1 = w` (via `C0 ∈ S1`)!
    have hchain1 : c1 v = c2 v ↔ c1 (3, i0) = c2 (3, i0) :=
      quasigroup_two_var_iff hf_q hf_code (p := (0, i0)) (u := v) (w := (3, i0))
        (Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩)
        hc1 hc2 (hS1_eq (0, i0) (by simp [S1, gammaM_S1, i0, Fin.ext_iff]; omega))
        (fun z hz hzv hzd => hS1_eq z (by
          rcases z with ⟨zb, zi⟩
          fin_cases zb <;> rcases hz with ⟨h2', h1' | h1'⟩ | ⟨h2', h1'⟩ <;>
            simp [S1, gammaM_S1, v, i0, i1, Fin.ext_iff] at h1' h2' hzv hzd ⊢ <;> omega))
    have hchain2 : c1 (3, i0) = c2 (3, i0) ↔ c1 w = c2 w :=
      quasigroup_two_var_iff hf_q hf_code (p := (2, i0)) (u := (3, i0)) (w := w)
        (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩)
        hc1 hc2 (hS1_eq (2, i0) (by simp [S1, gammaM_S1, i0, Fin.ext_iff]; omega))
        (fun z hz hzd hzw => hS1_eq z (by
          rcases z with ⟨zb, zi⟩
          fin_cases zb <;> rcases hz with ⟨h2', h1' | h1'⟩ | ⟨h2', h1'⟩ <;>
            simp [S1, gammaM_S1, w, i0, i1, Fin.ext_iff] at h1' h2' hzd hzw ⊢ <;> omega))
    exact hchain1.trans hchain2
  intro ctx₁ ctx₂ a b a' b' heq
  exact (hiff_w ctx₂ a b a' b').mpr ((hiff_w ctx₁ a b a' b').mp heq)

/-- Canonical Type 2 constant pair fibers at `v = C1` for `{B1, A0}`, proved via `F2` and pivots `D1, C0`. -/
private lemma gammaM_canonical_fibers_type2 (m : ℕ) (hm : 5 ≤ m)
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (C : Finset ((Fin 4 × Fin m) → S)) (hrec : IsRecoverableCode (gammaM m) C)
    (hopt : C.card = (Fintype.card S) ^ (3 * m - 2))
    (f : ∀ v : Fin 4 × Fin m, ({x // x ∈ (gammaM m).neighborFinset v} → S) → S)
    (hf_q : ∀ v, IsQuasigroupOp (f v)) (hf_code : ∀ c ∈ C, ∀ v, f v (fun x => c x.1) = c v) :
    let v : Fin 4 × Fin m := (2, ⟨1, by omega⟩)
    let u1 : {x // x ∈ (gammaM m).neighborFinset v} := ⟨(1, ⟨1, by omega⟩), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inl ⟨rfl, Or.inr rfl⟩⟩
    let u2 : {x // x ∈ (gammaM m).neighborFinset v} := ⟨(0, ⟨0, by omega⟩), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inr ⟨by simp [Fin.ext_iff], rfl⟩⟩
    ConstPairFibersAt (f v) u1 u2 := by
  classical
  dsimp only
  let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
  let v : Fin 4 × Fin m := (2, i1)
  let w : Fin 4 × Fin m := (3, i0)
  let u1 : {x // x ∈ (gammaM m).neighborFinset v} := ⟨(1, i1), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inl ⟨rfl, Or.inr rfl⟩⟩
  let u2 : {x // x ∈ (gammaM m).neighborFinset v} := ⟨(0, i0), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩⟩
  let S2 := gammaM_S2 m hm
  let F2 := insert (1, i1) (insert (0, i0) S2)
  have hbij := frame_bijective_of_quasigroup_closure m C hrec hopt f hf_q hf_code F2
    (gammaM_F2_card m hm) (gammaM_F2_close m hm)
  let o : S := Classical.arbitrary S
  let w1 : {x // x ∈ (gammaM m).neighborFinset w} := ⟨(1, i1), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩⟩
  let w2 : {x // x ∈ (gammaM m).neighborFinset w} := ⟨(0, i0), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inl ⟨rfl, Or.inl rfl⟩⟩
  have hiff_w : ∀ (ctx : {x // x ∈ (gammaM m).neighborFinset v} → S) (a b a' b' : S),
      f v (Function.update (Function.update ctx u1 a) u2 b) =
        f v (Function.update (Function.update ctx u1 a') u2 b') ↔
      f w (Function.update (Function.update (fun _ => o) w1 a) w2 b) =
        f w (Function.update (Function.update (fun _ => o) w1 a') w2 b') := by
    intro ctx a b a' b'
    let assign (x y : S) : F2 → S := fun z =>
      if hz1 : z.1 = (1, i1) then x
      else if hz2 : z.1 = (0, i0) then y
      else if hzn : z.1 ∈ (gammaM m).neighborFinset v then ctx ⟨z.1, hzn⟩
      else o
    obtain ⟨⟨c1, hc1⟩, h1⟩ := hbij.2 (assign a b)
    obtain ⟨⟨c2, hc2⟩, h2⟩ := hbij.2 (assign a' b')
    have hc1_F2 : ∀ z (hz : z ∈ F2), c1 z = assign a b ⟨z, hz⟩ := fun z hz => congrFun h1 ⟨z, hz⟩
    have hc2_F2 : ∀ z (hz : z ∈ F2), c2 z = assign a' b' ⟨z, hz⟩ := fun z hz => congrFun h2 ⟨z, hz⟩
    have hS2_eq : ∀ z ∈ S2, c1 z = c2 z := fun z hz => by
      have hzF : z ∈ F2 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
      have hne1 : z ≠ (1, i1) := by rintro rfl; simp [S2, gammaM_S2, i1, Fin.ext_iff] at hz
      have hne2 : z ≠ (0, i0) := by rintro rfl; simp [S2, gammaM_S2, i0, Fin.ext_iff] at hz
      rw [hc1_F2 z hzF, hc2_F2 z hzF]; simp [assign, hne1, hne2]
    have hv_eval : ∀ (c : (Fin 4 × Fin m) → S) (hc : c ∈ C) (x y : S),
        (∀ z (hz : z ∈ F2), c z = assign x y ⟨z, hz⟩) →
        c v = f v (Function.update (Function.update ctx u1 x) u2 y) := by
      intro c hc x y hcF
      rw [← hf_code c hc v]; congr 1; funext z
      by_cases hz2 : z = u2
      · subst hz2; simp [u2, hcF (0, i0) (by simp [F2]), assign]
      · rw [Function.update_of_ne hz2]
        by_cases hz1 : z = u1
        · subst hz1; simp [u1, hcF (1, i1) (by simp [F2]), assign]
        · rw [Function.update_of_ne hz1]
          have hne1 : z.1 ≠ (1, i1) := fun h => hz1 (Subtype.ext h)
          have hne2 : z.1 ≠ (0, i0) := fun h => hz2 (Subtype.ext h)
          have hz_mem : z.1 ∈ (gammaM m).neighborFinset v := z.2
          have hzF : z.1 ∈ F2 := by
            have ha := ((gammaM m).mem_neighborFinset v z.1).mp z.2
            rcases z with ⟨⟨zb, zi⟩, _⟩
            fin_cases zb <;> rcases ha with ⟨h2', h1' | h1'⟩ | ⟨h2', h1'⟩ <;>
              simp [F2, S2, gammaM_S2, v, i0, i1, Fin.ext_iff] at h1' h2' hne1 hne2 ⊢ <;> omega
          rw [hcF z.1 hzF]; dsimp only [assign]; rw [dite_eq_right hne1, dite_eq_right hne2, dite_eq_left hz_mem]
    have hw_eval : ∀ (c : (Fin 4 × Fin m) → S) (hc : c ∈ C) (x y : S),
        (∀ z (hz : z ∈ F2), c z = assign x y ⟨z, hz⟩) →
        c w = f w (Function.update (Function.update (fun _ => o) w1 x) w2 y) := by
      intro c hc x y hcF
      rw [← hf_code c hc w]; congr 1; funext z
      by_cases hz2 : z = w2
      · subst hz2; simp [w2, hcF (0, i0) (by simp [F2]), assign]
      · rw [Function.update_of_ne hz2]
        by_cases hz1 : z = w1
        · subst hz1; simp [w1, hcF (1, i1) (by simp [F2]), assign]
        · rw [Function.update_of_ne hz1]
          have ha := ((gammaM m).mem_neighborFinset w z.1).mp z.2
          rcases z with ⟨⟨zb, zi⟩, _⟩
          have hne1 : (zb, zi) ≠ (1, i1) := fun h => hz1 (Subtype.ext h)
          have hne2 : (zb, zi) ≠ (0, i0) := fun h => hz2 (Subtype.ext h)
          have hzF : (zb, zi) ∈ F2 := by
            fin_cases zb <;> rcases ha with ⟨h2', h1' | h1'⟩ | ⟨h2', h1'⟩ <;>
              simp [F2, S2, gammaM_S2, w, i0, i1, Fin.ext_iff] at h1' h2' hne1 hne2 ⊢ <;> omega
          have hnotNv : (zb, zi) ∉ (gammaM m).neighborFinset v := by
            rw [SimpleGraph.mem_neighborFinset]
            fin_cases zb <;> rcases ha with ⟨h2', h1' | h1'⟩ | ⟨h2', h1'⟩ <;>
              simp [v, w, i0, i1, Fin.ext_iff] at h1' h2' hne1 hne2 ⊢ <;>
              (intro hadj; rcases hadj with ⟨h2'', h1'' | h1''⟩ | ⟨h2'', h1''⟩ <;>
                simp [Fin.ext_iff] at h1'' h2'')
            all_goals omega
          rw [hcF (zb, zi) hzF]; dsimp only [assign]; rw [dite_eq_right hne1, dite_eq_right hne2, dite_eq_right hnotNv]
    rw [← hv_eval c1 hc1 a b hc1_F2, ← hv_eval c2 hc2 a' b' hc2_F2,
        ← hw_eval c1 hc1 a b hc1_F2, ← hw_eval c2 hc2 a' b' hc2_F2]
    -- Pivot chain `v = C1 ↔ B0` (via `D1 ∈ S2`) and `B0 ↔ D0 = w` (via `C0 ∈ S2`)!
    have hchain1 : c1 v = c2 v ↔ c1 (1, i0) = c2 (1, i0) :=
      quasigroup_two_var_iff hf_q hf_code (p := (3, i1)) (u := v) (w := (1, i0))
        (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩)
        hc1 hc2 (hS2_eq (3, i1) (by simp only [S2, gammaM_S2, i1, Finset.mem_union, Finset.mem_singleton]; tauto))
        (fun z hz hzv hzb => hS2_eq z (by
          rcases z with ⟨zb, zi⟩
          apply gammaM_S2_mem m hm zb zi
          rcases hz with ⟨h2', h1' | h1'⟩ | ⟨h2', h1'⟩
          · dsimp only at h1' h2'; subst h2'
            left; exact ⟨h1', by simp [i1]⟩
          · dsimp only at h1' h2'; exfalso; apply hzv
            exact Prod.ext (by dsimp only [v]; fin_cases zb <;> simp at h1' ⊢) h2'.symm
          · dsimp only at h1' h2'; right; left
            refine ⟨h1', ?_⟩
            have hne0 : zi ≠ i0 := fun h => hzb (Prod.ext h1' h)
            have hne1 : zi ≠ i1 := h2'.symm
            have h0 : zi.val ≠ 0 := fun h => hne0 (Fin.ext h)
            have h1 : zi.val ≠ 1 := fun h => hne1 (Fin.ext h)
            omega))
    have hchain2 : c1 (1, i0) = c2 (1, i0) ↔ c1 w = c2 w :=
      quasigroup_two_var_iff hf_q hf_code (p := (2, i0)) (u := (1, i0)) (w := w)
        (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩)
        hc1 hc2 (hS2_eq (2, i0) (by simp only [S2, gammaM_S2, i0, Finset.mem_union, Finset.mem_insert]; tauto))
        (fun z hz hzb hzw => hS2_eq z (by
          rcases z with ⟨zb, zi⟩
          apply gammaM_S2_mem m hm zb zi
          rcases hz with ⟨h2', h1' | h1'⟩ | ⟨h2', h1'⟩
          · dsimp only at h1' h2'; exfalso; apply hzw; exact Prod.ext h1' h2'.symm
          · dsimp only at h1' h2'; exfalso; apply hzb
            exact Prod.ext (by fin_cases zb <;> simp at h1' ⊢) h2'.symm
          · dsimp only at h1' h2'; left
            refine ⟨h1', ?_⟩
            have h0 : zi.val ≠ 0 := fun h => h2' (Fin.ext h.symm)
            omega))
    exact hchain1.trans hchain2
  intro ctx₁ ctx₂ a b a' b' heq
  exact (hiff_w ctx₂ a b a' b').mpr ((hiff_w ctx₁ a b a' b').mp heq)

/-- Transporting `ConstPairFibersAt` along a graph automorphism `φ`. -/
private lemma constPairFibers_of_aut {m : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {C : Finset ((Fin 4 × Fin m) → S)}
    {f : ∀ v : Fin 4 × Fin m, ({x // x ∈ (gammaM m).neighborFinset v} → S) → S}
    (hf_code : ∀ c ∈ C, ∀ v, f v (fun x => c x.1) = c v)
    (_hsurj_N : ∀ v (x : {x // x ∈ (gammaM m).neighborFinset v} → S), ∃ c ∈ C, ∀ u, c u.1 = x u)
    {φ : Equiv.Perm (Fin 4 × Fin m)} (hφ : IsGammaMAut m φ)
    {v₀ u1₀ u2₀ : Fin 4 × Fin m}
    (hu1₀ : u1₀ ∈ (gammaM m).neighborFinset v₀) (hu2₀ : u2₀ ∈ (gammaM m).neighborFinset v₀)
    (hcanon : ∀ (f' : ∀ v, ({x // x ∈ (gammaM m).neighborFinset v} → S) → S),
      (∀ v, IsQuasigroupOp (f' v)) →
      (∀ c ∈ pullCode φ C, ∀ v, f' v (fun x => c x.1) = c v) →
      ConstPairFibersAt (f' v₀) ⟨u1₀, hu1₀⟩ ⟨u2₀, hu2₀⟩)
    (hf_q : ∀ v, IsQuasigroupOp (f v)) :
    ConstPairFibersAt (f (φ v₀))
      ⟨φ u1₀, by rw [gammaMAut_neighborFinset hφ]; exact Finset.mem_image_of_mem _ hu1₀⟩
      ⟨φ u2₀, by rw [gammaMAut_neighborFinset hφ]; exact Finset.mem_image_of_mem _ hu2₀⟩ := by
  -- Define pulled-back decoder `f' z x := f (φ z) (x ∘ φ⁻¹)`
  let eN (z : Fin 4 × Fin m) : {x // x ∈ (gammaM m).neighborFinset z} ≃
      {x // x ∈ (gammaM m).neighborFinset (φ z)} :=
    { toFun := fun x => ⟨φ x.1, by rw [gammaMAut_neighborFinset hφ]; exact Finset.mem_image_of_mem _ x.2⟩
      invFun := fun y => ⟨φ.symm y.1, by
        rw [SimpleGraph.mem_neighborFinset]
        exact (hφ z (φ.symm y.1)).mp (by simpa only [Equiv.apply_symm_apply] using ((gammaM m).mem_neighborFinset _ _).mp y.2)⟩
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1) }
  let f' : ∀ z, ({x // x ∈ (gammaM m).neighborFinset z} → S) → S :=
    fun z x => f (φ z) (fun y => x ((eN z).symm y))
  have hf'_q : ∀ z, IsQuasigroupOp (f' z) := by
    intro z u ctx
    have hcomp : (fun a => f' z (Function.update ctx u a)) =
        (fun a => f (φ z) (Function.update (fun y => ctx ((eN z).symm y)) (eN z u) a)) := by
      funext a; dsimp only [f']; congr 1; funext y
      by_cases hy : y = eN z u
      · subst hy; simp
      · have hne : (eN z).symm y ≠ u := fun h => hy (by rw [← h, (eN z).apply_symm_apply])
        simp [hy, hne]
    rw [hcomp]; exact hf_q (φ z) (eN z u) _
  have hf'_code : ∀ c ∈ pullCode φ C, ∀ z, f' z (fun x => c x.1) = c z := by
    intro c hc z
    rcases Finset.mem_image.mp hc with ⟨d, hd, rfl⟩
    dsimp only [f']
    have harg : (fun y : {x // x ∈ (gammaM m).neighborFinset (φ z)} => d (φ ((eN z).symm y).1)) =
        (fun y => d y.1) := by funext y; exact congrArg d (φ.apply_symm_apply y.1)
    rw [harg]; exact hf_code d hd (φ z)
  have hfib := hcanon f' hf'_q hf'_code
  intro ctx₁ ctx₂ a b a' b' heq
  have hconv : ∀ (ctx : {x // x ∈ (gammaM m).neighborFinset (φ v₀)} → S) (x y : S),
      f (φ v₀) (Function.update (Function.update ctx (eN v₀ ⟨u1₀, hu1₀⟩) x) (eN v₀ ⟨u2₀, hu2₀⟩) y) =
      f' v₀ (Function.update (Function.update (fun z => ctx (eN v₀ z)) ⟨u1₀, hu1₀⟩ x) ⟨u2₀, hu2₀⟩ y) := by
    intro ctx x y; dsimp only [f']; congr 1; funext z
    by_cases hz2 : z = eN v₀ ⟨u2₀, hu2₀⟩
    · subst hz2; simp
    · have hz2' : (eN v₀).symm z ≠ ⟨u2₀, hu2₀⟩ := fun h => hz2 (by rw [← h, (eN v₀).apply_symm_apply])
      rw [Function.update_of_ne hz2, Function.update_of_ne hz2']
      by_cases hz1 : z = eN v₀ ⟨u1₀, hu1₀⟩
      · subst hz1; simp
      · have hz1' : (eN v₀).symm z ≠ ⟨u1₀, hu1₀⟩ := fun h => hz1 (by rw [← h, (eN v₀).apply_symm_apply])
        simp [hz1, hz1']
  dsimp only [eN, Equiv.coe_fn_mk] at hconv
  rw [hconv ctx₁ a b, hconv ctx₁ a' b'] at heq
  rw [hconv ctx₂ a b, hconv ctx₂ a' b']
  exact hfib _ _ a b a' b' heq

private lemma constPairFibers_eq_cast {m : ℕ} {S : Type*}
    {f : ∀ v : Fin 4 × Fin m, ({x // x ∈ (gammaM m).neighborFinset v} → S) → S}
    {v v' : Fin 4 × Fin m} (hv : v = v')
    {u1 u2 : {x // x ∈ (gammaM m).neighborFinset v}}
    {u1' u2' : {x // x ∈ (gammaM m).neighborFinset v'}}
    (h1 : u1.1 = u1'.1) (h2 : u2.1 = u2'.1)
    (h : ConstPairFibersAt (f v) u1 u2) : ConstPairFibersAt (f v') u1' u2' := by
  subst hv
  have he1 : u1 = u1' := Subtype.ext h1
  have he2 : u2 = u2' := Subtype.ext h2
  subst he1; subst he2; exact h

/-- **Local Abelian Group Law at EVERY Vertex of `Γ_m` (`m ≥ 5`):**
Centered at any chosen base codeword `c0 ∈ C`, every vertex `v` carries an abelian group `G v`
on `S` with `0 = c0 v` and bijections `B v u : S ≃ S` (`B v u (c0 u) = 0`) such that
`c v = ∑_{u ∈ N(v)}^{(G v)} B v u (c u)` for EVERY `c ∈ C`! -/
theorem gammaM_local_abelian_law (m : ℕ) (hm : 5 ≤ m)
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (C : Finset ((Fin 4 × Fin m) → S)) (hrec : IsRecoverableCode (gammaM m) C)
    (hopt : C.card = (Fintype.card S) ^ (3 * m - 2))
    (f : ∀ v : Fin 4 × Fin m, ({x // x ∈ (gammaM m).neighborFinset v} → S) → S)
    (hf_q : ∀ v, IsQuasigroupOp (f v))
    (hf_code : ∀ c ∈ C, ∀ v, f v (fun x => c x.1) = c v)
    (hsurj_N : ∀ v (x : {x // x ∈ (gammaM m).neighborFinset v} → S), ∃ c ∈ C, ∀ u, c u.1 = x u)
    (c0 : (Fin 4 × Fin m) → S) (hc0 : c0 ∈ C) :
    ∃ (G : (Fin 4 × Fin m) → AddCommGroup S)
      (B : ∀ v u : Fin 4 × Fin m, (gammaM m).Adj v u → (S ≃ S)),
      (∀ v, @Zero.zero S (G v).toZero = c0 v) ∧
      (∀ v u (h : (gammaM m).Adj v u), B v u h (c0 u) = c0 v) ∧
      (∀ c ∈ C, ∀ v,
        c v = @Finset.sum _ S (G v).toAddCommMonoid ((gammaM m).neighborFinset v).attach
          (fun u => B v u.1 (((gammaM m).mem_neighborFinset v u.1).mp u.2) (c u.1))) := by
  classical
  let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
  have hex_at : ∀ v : Fin 4 × Fin m,
      ∃ (inst : AddCommGroup S) (Bv : ∀ u : {x // x ∈ (gammaM m).neighborFinset v}, S ≃ S),
        @Zero.zero S inst.toZero = c0 v ∧
        (∀ u, Bv u (c0 u.1) = c0 v) ∧
        (∀ x : {x // x ∈ (gammaM m).neighborFinset v} → S,
          f v x = @Finset.sum _ S inst.toAddCommMonoid Finset.univ (fun u => Bv u (x u))) := by
    intro ⟨vb, vi⟩
    let v : Fin 4 × Fin m := (vb, vi)
    -- Two matching neighbors `m1 = (vb + 3, vi)` and `m2 = (vb + 1, vi)` and one cross neighbor `cr = (vb + 2, j0)`!
    let m1 : {x // x ∈ (gammaM m).neighborFinset v} :=
      ⟨(vb + 3, vi), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inl ⟨rfl, Or.inr (by fin_cases vb <;> rfl)⟩⟩
    let m2 : {x // x ∈ (gammaM m).neighborFinset v} :=
      ⟨(vb + 1, vi), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inl ⟨rfl, Or.inl rfl⟩⟩
    have hj0_ex : ∃ j : Fin m, j ≠ vi := by
      by_cases hvi : vi = i0
      · exact ⟨i1, by rw [hvi]; simp [i0, i1, Fin.ext_iff]⟩
      · exact ⟨i0, Ne.symm hvi⟩
    obtain ⟨j0, hj0⟩ := hj0_ex
    let cr : {x // x ∈ (gammaM m).neighborFinset v} :=
      ⟨(vb + 2, j0), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inr ⟨hj0.symm, rfl⟩⟩
    have hm12 : m1 ≠ m2 := fun h => by
      have h1 := congrArg (fun x => x.1.1) h; dsimp only [m1, m2] at h1; fin_cases vb <;> simp at h1
    have hm1c : m1 ≠ cr := fun h => by
      have h1 := congrArg (fun x => x.1.1) h; dsimp only [m1, cr] at h1; fin_cases vb <;> simp at h1
    have hm2c : m2 ≠ cr := fun h => by
      have h1 := congrArg (fun x => x.1.1) h; dsimp only [m2, cr] at h1; fin_cases vb <;> simp at h1
    -- Automorphism sending `(2, i1) ↦ (vb, vi)`, `(1, i1) ↦ (vb+3, vi)`, `(3, i1) ↦ (vb+1, vi)`
    have hfib_m1_m2 : ConstPairFibersAt (f v) m1 m2 := by
      let φ := (gammaMPerm m (Equiv.swap i1 vi)).trans (gammaMRot m (vb - 2))
      have hφ : IsGammaMAut m φ := isGammaMAut_trans (gammaMPerm_isAut m _) (gammaMRot_isAut m _)
      have hv0 : φ (2, i1) = v := by
        change (2 + (vb - 2), Equiv.swap i1 vi i1) = (vb, vi)
        exact Prod.ext (by fin_cases vb <;> rfl) (Equiv.swap_apply_left i1 vi)
      have hu1 : φ (1, i1) = m1.1 := by
        change (1 + (vb - 2), Equiv.swap i1 vi i1) = (vb + 3, vi)
        exact Prod.ext (by fin_cases vb <;> rfl) (Equiv.swap_apply_left i1 vi)
      have hu2 : φ (3, i1) = m2.1 := by
        change (3 + (vb - 2), Equiv.swap i1 vi i1) = (vb + 1, vi)
        exact Prod.ext (by fin_cases vb <;> rfl) (Equiv.swap_apply_left i1 vi)
      have hraw := constPairFibers_of_aut hf_code hsurj_N hφ
        (v₀ := (2, i1)) (u1₀ := (1, i1)) (u2₀ := (3, i1))
        (by rw [SimpleGraph.mem_neighborFinset]; exact Or.inl ⟨rfl, Or.inr rfl⟩)
        (by rw [SimpleGraph.mem_neighborFinset]; exact Or.inl ⟨rfl, Or.inl rfl⟩)
        (fun f' hf'q hf'c => by
          obtain ⟨hrec', hcard'⟩ := pullCode_spec hφ hrec
          exact gammaM_canonical_fibers_type1 m hm (pullCode φ C) hrec' (hcard'.trans hopt) f' hf'q hf'c)
        hf_q
      exact constPairFibers_eq_cast hv0 hu1 hu2 hraw
    -- Automorphism sending `(2, i1) ↦ (vb, vi)`, `(1, i1) ↦ (vb+3, vi)`, `(0, i0) ↦ (vb+2, k)` (`k ≠ vi`)!
    have hfib_m1_cr : ∀ (k : Fin m) (hk : k ≠ vi),
        ConstPairFibersAt (f v) m1 ⟨(vb + 2, k), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inr ⟨hk.symm, rfl⟩⟩ := by
      intro k hk
      obtain ⟨σ, hσ1, hσ0⟩ := exists_perm_pair (by simp [i0, i1, Fin.ext_iff] : i1 ≠ i0) hk.symm
      let φ := (gammaMPerm m σ).trans (gammaMRot m (vb - 2))
      have hφ : IsGammaMAut m φ := isGammaMAut_trans (gammaMPerm_isAut m σ) (gammaMRot_isAut m _)
      have hv0 : φ (2, i1) = v := Prod.ext (by change 2 + (vb - 2) = vb; fin_cases vb <;> rfl) hσ1
      have hu1 : φ (1, i1) = m1.1 := Prod.ext (by change 1 + (vb - 2) = vb + 3; fin_cases vb <;> rfl) hσ1
      have hu2 : φ (0, i0) = (vb + 2, k) := Prod.ext (by change 0 + (vb - 2) = vb + 2; fin_cases vb <;> rfl) hσ0
      have hraw := constPairFibers_of_aut hf_code hsurj_N hφ
        (v₀ := (2, i1)) (u1₀ := (1, i1)) (u2₀ := (0, i0))
        (by rw [SimpleGraph.mem_neighborFinset]; exact Or.inl ⟨rfl, Or.inr rfl⟩)
        (by rw [SimpleGraph.mem_neighborFinset]; exact Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩)
        (fun f' hf'q hf'c => by
          obtain ⟨hrec', hcard'⟩ := pullCode_spec hφ hrec
          exact gammaM_canonical_fibers_type2 m hm (pullCode φ C) hrec' (hcard'.trans hopt) f' hf'q hf'c)
        hf_q
      exact constPairFibers_eq_cast hv0 hu1 hu2 hraw
    -- Automorphism sending `(2, i1) ↦ (vb, vi)`, `(1, i1) ↦ (vb+1, vi)`, `(0, i0) ↦ (vb+2, j0)` using `gammaMRefl`!
    have hfib_m2_cr : ConstPairFibersAt (f v) m2 cr := by
      obtain ⟨σ, hσ1, hσ0⟩ := exists_perm_pair (by simp [i0, i1, Fin.ext_iff] : i1 ≠ i0) hj0.symm
      let φ := ((gammaMRefl m).trans (gammaMPerm m σ)).trans (gammaMRot m (vb - 2))
      have hφ : IsGammaMAut m φ :=
        isGammaMAut_trans (isGammaMAut_trans (gammaMRefl_isAut m) (gammaMPerm_isAut m σ)) (gammaMRot_isAut m _)
      have hv0 : φ (2, i1) = v := Prod.ext (by change -(2 : Fin 4) + (vb - 2) = vb; fin_cases vb <;> rfl) hσ1
      have hu1 : φ (1, i1) = m2.1 := Prod.ext (by change -(1 : Fin 4) + (vb - 2) = vb + 1; fin_cases vb <;> rfl) hσ1
      have hu2 : φ (0, i0) = cr.1 := Prod.ext (by change -(0 : Fin 4) + (vb - 2) = vb + 2; fin_cases vb <;> rfl) hσ0
      have hraw := constPairFibers_of_aut hf_code hsurj_N hφ
        (v₀ := (2, i1)) (u1₀ := (1, i1)) (u2₀ := (0, i0))
        (by rw [SimpleGraph.mem_neighborFinset]; exact Or.inl ⟨rfl, Or.inr rfl⟩)
        (by rw [SimpleGraph.mem_neighborFinset]; exact Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩)
        (fun f' hf'q hf'c => by
          obtain ⟨hrec', hcard'⟩ := pullCode_spec hφ hrec
          exact gammaM_canonical_fibers_type2 m hm (pullCode φ C) hrec' (hcard'.trans hopt) f' hf'q hf'c)
        hf_q
      exact constPairFibers_eq_cast hv0 hu1 hu2 hraw
    have hfib0 : ∀ u : {x // x ∈ (gammaM m).neighborFinset v}, u ≠ m1 → ConstPairFibersAt (f v) m1 u := by
      intro ⟨⟨ub, ui⟩, hu⟩ hne
      have hadj := ((gammaM m).mem_neighborFinset v (ub, ui)).mp hu
      rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩
      · dsimp only [v] at h1 h2; subst h2
        have heq : (⟨(ub, vi), hu⟩ : {x // x ∈ (gammaM m).neighborFinset v}) = m2 :=
          Subtype.ext (Prod.ext h1 rfl)
        rw [heq]; exact hfib_m1_m2
      · dsimp only [v] at h1 h2; subst h2
        exfalso; apply hne; apply Subtype.ext
        exact Prod.ext (by subst h1; fin_cases ub <;> rfl) rfl
      · dsimp only [v] at h1 h2
        have heq : (⟨(ub, ui), hu⟩ : {x // x ∈ (gammaM m).neighborFinset v}) =
            ⟨(vb + 2, ui), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inr ⟨h2, rfl⟩⟩ :=
          Subtype.ext (Prod.ext h1 rfl)
        rw [heq]; exact hfib_m1_cr ui h2.symm
    obtain ⟨inst, hzero, hB_bij, hB_zero, hsum⟩ :=
      partial_const_pair_fibers_to_abelian m1 m2 cr hm12 hm1c hm2c (f v) (hf_q v)
        (fun u => c0 u.1) hfib0 hfib_m2_cr
    have hf0 : f v (fun u => c0 u.1) = c0 v := hf_code c0 hc0 v
    rw [hf0] at hzero
    refine ⟨inst, fun u => Equiv.ofBijective _ (hB_bij u), hzero, fun u => (hB_zero u).trans hzero, hsum⟩
  refine ⟨fun v => (hex_at v).choose,
    fun v u hadj => (hex_at v).choose_spec.choose ⟨u, ((gammaM m).mem_neighborFinset v u).mpr hadj⟩,
    fun v => (hex_at v).choose_spec.choose_spec.1,
    fun v u hadj => (hex_at v).choose_spec.choose_spec.2.1 ⟨u, ((gammaM m).mem_neighborFinset v u).mpr hadj⟩,
    fun c hc v => ?_⟩
  have h1 := (hex_at v).choose_spec.choose_spec.2.2 (fun u => c u.1)
  rw [hf_code c hc v] at h1
  exact h1

/-- Helper: if two abelian group operations satisfy `ψ (B1 a + B2 b) = B1' a + B2' b` for all `a, b`
with `B1, B2` bijective and `B1 a0 = 0`, `B2 b0 = 0`, `B1' a0 = 0`, `B2' b0 = 0`, then
`ψ = B1' ∘ B1⁻¹ = B2' ∘ B2⁻¹` and `ψ` is an additive homomorphism! -/
private lemma square_comm_iso {S : Type*} (G₁ G₂ : AddCommGroup S)
    (B1 B2 B1' B2' : S ≃ S) (a0 b0 : S)
    (h1 : B1 a0 = @Zero.zero S G₁.toZero) (h2 : B2 b0 = @Zero.zero S G₁.toZero)
    (h1' : B1' a0 = @Zero.zero S G₂.toZero) (h2' : B2' b0 = @Zero.zero S G₂.toZero)
    (ψ : S → S)
    (hψ : ∀ a b : S, ψ (@HAdd.hAdd S S S (@instHAdd S G₁.toAdd) (B1 a) (B2 b)) =
      @HAdd.hAdd S S S (@instHAdd S G₂.toAdd) (B1' a) (B2' b)) :
    (∀ s : S, B1' (B1.symm s) = B2' (B2.symm s)) ∧
    (∀ x y : S, B1' (B1.symm (@HAdd.hAdd S S S (@instHAdd S G₁.toAdd) x y)) =
      @HAdd.hAdd S S S (@instHAdd S G₂.toAdd) (B1' (B1.symm x)) (B1' (B1.symm y))) := by
  have hψ1 : ∀ a : S, ψ (B1 a) = B1' a := fun a => by
    have := hψ a b0; rw [h2, h2'] at this
    erw [@add_zero S G₁.toAddZeroClass, @add_zero S G₂.toAddZeroClass] at this; exact this
  have hψ2 : ∀ b : S, ψ (B2 b) = B2' b := fun b => by
    have := hψ a0 b; rw [h1, h1'] at this
    erw [@zero_add S G₁.toAddZeroClass, @zero_add S G₂.toAddZeroClass] at this; exact this
  have hψ_eq1 : ∀ s : S, ψ s = B1' (B1.symm s) := fun s => by
    simpa only [Equiv.apply_symm_apply] using hψ1 (B1.symm s)
  have hψ_eq2 : ∀ s : S, ψ s = B2' (B2.symm s) := fun s => by
    simpa only [Equiv.apply_symm_apply] using hψ2 (B2.symm s)
  refine ⟨fun s => (hψ_eq1 s).symm.trans (hψ_eq2 s), fun x y => ?_⟩
  rw [← hψ_eq1, ← hψ_eq1, ← hψ_eq1]
  have := hψ (B1.symm x) (B2.symm y)
  simp only [Equiv.apply_symm_apply] at this
  rw [this, ← hψ2 (B2.symm y), Equiv.apply_symm_apply, ← hψ1 (B1.symm x), Equiv.apply_symm_apply]

/-- Helper: evaluate a local abelian sum when all neighbors of `v` EXCEPT `x, y` (distinct) equal `c0`. -/
private lemma local_sum_two_vars {m : ℕ} {S : Type*} [DecidableEq S]
    {v : Fin 4 × Fin m}
    (G : AddCommGroup S) (B : ∀ u : Fin 4 × Fin m, (gammaM m).Adj v u → (S ≃ S))
    (c0 c : (Fin 4 × Fin m) → S)
    (hB0 : ∀ u h, B u h (c0 u) = @Zero.zero S G.toZero)
    {x y : Fin 4 × Fin m} (hx : (gammaM m).Adj v x) (hy : (gammaM m).Adj v y) (hxy : x ≠ y)
    (hrest : ∀ u, (gammaM m).Adj v u → u ≠ x → u ≠ y → c u = c0 u) :
    @Finset.sum _ S G.toAddCommMonoid ((gammaM m).neighborFinset v).attach
      (fun u => B u.1 (((gammaM m).mem_neighborFinset v u.1).mp u.2) (c u.1)) =
    @HAdd.hAdd S S S (@instHAdd S G.toAdd) (B x hx (c x)) (B y hy (c y)) := by
  let : AddCommGroup S := G
  let hxN : x ∈ (gammaM m).neighborFinset v := ((gammaM m).mem_neighborFinset v x).mpr hx
  let hyN : y ∈ (gammaM m).neighborFinset v := ((gammaM m).mem_neighborFinset v y).mpr hy
  let ux : {u // u ∈ (gammaM m).neighborFinset v} := ⟨x, hxN⟩
  let uy : {u // u ∈ (gammaM m).neighborFinset v} := ⟨y, hyN⟩
  have hne : ux ≠ uy := fun h => hxy (congrArg Subtype.val h)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ ux)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_attach _ uy⟩)]
  have hzero : ∑ u ∈ (((gammaM m).neighborFinset v).attach.erase ux).erase uy,
      B u.1 (((gammaM m).mem_neighborFinset v u.1).mp u.2) (c u.1) = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    have huy : u ≠ uy := (Finset.mem_erase.mp hu).1
    have hux : u ≠ ux := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    have hadj := ((gammaM m).mem_neighborFinset v u.1).mp u.2
    rw [hrest u.1 hadj (fun h => hux (Subtype.ext h)) (fun h => huy (Subtype.ext h))]
    exact hB0 u.1 hadj
  rw [hzero, add_zero]

private lemma square_law_eq_cast {m : ℕ} {S : Type*}
    {G : (Fin 4 × Fin m) → AddCommGroup S}
    {B : ∀ v u, (gammaM m).Adj v u → (S ≃ S)}
    {v w x y v' w' x' y' : Fin 4 × Fin m}
    (hv : v = v') (hw : w = w') (hx : x = x') (hy : y = y')
    {hvx : (gammaM m).Adj v x} {hvy : (gammaM m).Adj v y}
    {hwx : (gammaM m).Adj w x} {hwy : (gammaM m).Adj w y}
    {hvx' : (gammaM m).Adj v' x'} {hvy' : (gammaM m).Adj v' y'}
    {hwx' : (gammaM m).Adj w' x'} {hwy' : (gammaM m).Adj w' y'}
    (h : (∀ s, B w x hwx ((B v x hvx).symm s) = B w y hwy ((B v y hvy).symm s)) ∧
      (∀ a b, B w x hwx ((B v x hvx).symm (@HAdd.hAdd S S S (@instHAdd S (G v).toAdd) a b)) =
        @HAdd.hAdd S S S (@instHAdd S (G w).toAdd)
          (B w x hwx ((B v x hvx).symm a)) (B w x hwx ((B v x hvx).symm b)))) :
    (∀ s, B w' x' hwx' ((B v' x' hvx').symm s) = B w' y' hwy' ((B v' y' hvy').symm s)) ∧
    (∀ a b, B w' x' hwx' ((B v' x' hvx').symm (@HAdd.hAdd S S S (@instHAdd S (G v').toAdd) a b)) =
      @HAdd.hAdd S S S (@instHAdd S (G w').toAdd)
        (B w' x' hwx' ((B v' x' hvx').symm a)) (B w' x' hwx' ((B v' x' hvx').symm b))) := by
  subst hv; subst hw; subst hx; subst hy; exact h

private lemma exists_perm_four {m : ℕ} (hm : 5 ≤ m) (vi wi xi yi : Fin m)
    (h12 : vi ≠ wi) (h13 : xi ≠ vi) (h23 : xi ≠ wi)
    (h14 : yi ≠ vi) (h24 : yi ≠ wi) (h34 : xi ≠ yi) :
    ∃ σ : Equiv.Perm (Fin m),
      σ ⟨1, by omega⟩ = vi ∧ σ ⟨2, by omega⟩ = wi ∧
      σ ⟨0, by omega⟩ = xi ∧ σ ⟨3, by omega⟩ = yi := by
  let f4 : Fin 4 → Fin m := ![xi, vi, wi, yi]
  have hf4_inj : Function.Injective f4 := by
    intro a b hab; fin_cases a <;> fin_cases b <;>
      simp [f4] at hab ⊢ <;>
      first | exact absurd hab h12 | exact absurd hab h12.symm |
              exact absurd hab h13 | exact absurd hab h13.symm |
              exact absurd hab h23 | exact absurd hab h23.symm |
              exact absurd hab h14 | exact absurd hab h14.symm |
              exact absurd hab h24 | exact absurd hab h24.symm |
              exact absurd hab h34 | exact absurd hab h34.symm
  let g4 : Fin 4 → Fin m := fun k => ⟨k.val, by omega⟩
  have hg4_inj : Function.Injective g4 := fun a b hab => Fin.ext (congrArg (Fin.val (n := m)) hab)
  let S_dom : Finset (Fin m) := Finset.univ.image g4
  let S_cod : Finset (Fin m) := Finset.univ.image f4
  have hcard_eq : (Finset.univ \ S_dom).card = (Finset.univ \ S_cod).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_image_of_injective _ hg4_inj, Finset.card_image_of_injective _ hf4_inj]
  let eRest : {t // t ∈ Finset.univ \ S_dom} ≃ {t // t ∈ Finset.univ \ S_cod} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcard_eq)
  let eDom : Fin 4 ≃ {t // t ∈ S_dom} :=
    Equiv.ofBijective (fun k => ⟨g4 k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
      ⟨fun _ _ h => hg4_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
        rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩⟩
  let eCod : Fin 4 ≃ {t // t ∈ S_cod} :=
    Equiv.ofBijective (fun k => ⟨f4 k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
      ⟨fun _ _ h => hf4_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
        rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩⟩
  let toF (t : Fin m) : Fin m :=
    if ht : t ∈ S_dom then (eCod (eDom.symm ⟨t, ht⟩)).1
    else (eRest ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩⟩).1
  let invF (t : Fin m) : Fin m :=
    if ht : t ∈ S_cod then (eDom (eCod.symm ⟨t, ht⟩)).1
    else (eRest.symm ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩⟩).1
  have hleft : Function.LeftInverse invF toF := fun t => by
    dsimp only [toF, invF]
    by_cases ht : t ∈ S_dom
    · rw [dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true (eCod (eDom.symm ⟨t, ht⟩)).2)]
      simp [Equiv.symm_apply_apply]
    · rw [dite_eq_right_of_eq_false (eq_false ht)]
      have hnot : (eRest ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩⟩).1 ∉ S_cod :=
        (Finset.mem_sdiff.mp (eRest _).2).2
      rw [dite_eq_right_of_eq_false (eq_false hnot)]; simp [Equiv.symm_apply_apply]
  have hright : Function.RightInverse invF toF := fun t => by
    dsimp only [toF, invF]
    by_cases ht : t ∈ S_cod
    · rw [dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true (eDom (eCod.symm ⟨t, ht⟩)).2)]
      simp [Equiv.symm_apply_apply]
    · rw [dite_eq_right_of_eq_false (eq_false ht)]
      have hnot : (eRest.symm ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩⟩).1 ∉ S_dom :=
        (Finset.mem_sdiff.mp (eRest.symm _).2).2
      rw [dite_eq_right_of_eq_false (eq_false hnot)]; simp
  let σ : Equiv.Perm (Fin m) := ⟨toF, invF, hleft, hright⟩
  have hσ_val : ∀ k : Fin 4, σ (g4 k) = f4 k := fun k => by
    change toF (g4 k) = f4 k
    have hk : g4 k ∈ S_dom := Finset.mem_image_of_mem _ (Finset.mem_univ k)
    dsimp only [toF]; rw [dite_eq_left_of_eq_true (eq_true hk)]
    have h1 : eDom.symm ⟨g4 k, hk⟩ = k := eDom.symm_apply_apply k
    rw [h1]; rfl
  exact ⟨σ, hσ_val 1, hσ_val 2, hσ_val 0, hσ_val 3⟩

set_option maxHeartbeats 1000000 in
/-- **Universal Square Law on EVERY 4-Cycle of `B(Γ_m)` (`m ≥ 5`):**
For ANY two distinct vertices `v ≠ w` and ANY two distinct common neighbors `x ≠ y` in `N(v) ∩ N(w)`,
the transition bijection `B_{w, x} ∘ B_{v, x}^{-1} : S ≃ S` equals `B_{w, y} ∘ B_{v, y}^{-1}` AND is an
additive group isomorphism from `G v` to `G w`! -/
theorem gammaM_square_law (m : ℕ) (hm : 5 ≤ m)
    {S : Type*} [Fintype S] [DecidableEq S]
    (C : Finset ((Fin 4 × Fin m) → S)) (hrec : IsRecoverableCode (gammaM m) C)
    (hopt : C.card = (Fintype.card S) ^ (3 * m - 2))
    (f : ∀ v : Fin 4 × Fin m, ({x // x ∈ (gammaM m).neighborFinset v} → S) → S)
    (hf_q : ∀ v, IsQuasigroupOp (f v)) (hf_code : ∀ c ∈ C, ∀ v, f v (fun x => c x.1) = c v)
    (c0 : (Fin 4 × Fin m) → S) (hc0 : c0 ∈ C)
    (G : (Fin 4 × Fin m) → AddCommGroup S)
    (B : ∀ v u : Fin 4 × Fin m, (gammaM m).Adj v u → (S ≃ S))
    (hG0 : ∀ v, @Zero.zero S (G v).toZero = c0 v)
    (hB0 : ∀ v u (h : (gammaM m).Adj v u), B v u h (c0 u) = c0 v)
    (hsum : ∀ c ∈ C, ∀ v,
      c v = @Finset.sum _ S (G v).toAddCommMonoid ((gammaM m).neighborFinset v).attach
        (fun u => B v u.1 (((gammaM m).mem_neighborFinset v u.1).mp u.2) (c u.1))) :
    ∀ (v w x y : Fin 4 × Fin m), v ≠ w → x ≠ y →
      ∀ (hvx : (gammaM m).Adj v x) (hvy : (gammaM m).Adj v y)
        (hwx : (gammaM m).Adj w x) (hwy : (gammaM m).Adj w y),
      (∀ s : S, B w x hwx ((B v x hvx).symm s) = B w y hwy ((B v y hvy).symm s)) ∧
      (∀ a b : S, B w x hwx ((B v x hvx).symm (@HAdd.hAdd S S S (@instHAdd S (G v).toAdd) a b)) =
        @HAdd.hAdd S S S (@instHAdd S (G w).toAdd)
          (B w x hwx ((B v x hvx).symm a)) (B w x hwx ((B v x hvx).symm b))) := by
  classical
  -- Step 1: Prove the 3 canonical squares (Type 1 on `F1`, Type 2 on `F2`, Type 3 on `F3`) for ANY
  -- `(C', f', c0', G', B')`, then apply to the automorphism pullback of `(C, f, c0, G, B)`!
  have hcanon_via_aut :
      ∀ (φ : Equiv.Perm (Fin 4 × Fin m)) (hφ : IsGammaMAut m φ)
        (v₀ w₀ x₀ y₀ : Fin 4 × Fin m)
        (hvx₀ : (gammaM m).Adj v₀ x₀) (hvy₀ : (gammaM m).Adj v₀ y₀)
        (hwx₀ : (gammaM m).Adj w₀ x₀) (hwy₀ : (gammaM m).Adj w₀ y₀),
        (∀ (C' : Finset ((Fin 4 × Fin m) → S)) (hrec' : IsRecoverableCode (gammaM m) C')
           (hopt' : C'.card = (Fintype.card S) ^ (3 * m - 2))
           (f' : ∀ v, ({z // z ∈ (gammaM m).neighborFinset v} → S) → S)
           (hf'q : ∀ v, IsQuasigroupOp (f' v)) (hf'c : ∀ c ∈ C', ∀ v, f' v (fun z => c z.1) = c v)
           (c0' : (Fin 4 × Fin m) → S) (hc0' : c0' ∈ C')
           (G' : (Fin 4 × Fin m) → AddCommGroup S)
           (B' : ∀ v u, (gammaM m).Adj v u → (S ≃ S))
           (hG0' : ∀ v, @Zero.zero S (G' v).toZero = c0' v)
           (hB0' : ∀ v u h, B' v u h (c0' u) = c0' v)
           (hsum' : ∀ c ∈ C', ∀ v,
             c v = @Finset.sum _ S (G' v).toAddCommMonoid ((gammaM m).neighborFinset v).attach
               (fun u => B' v u.1 (((gammaM m).mem_neighborFinset v u.1).mp u.2) (c u.1))),
           (∀ s, B' w₀ x₀ hwx₀ ((B' v₀ x₀ hvx₀).symm s) = B' w₀ y₀ hwy₀ ((B' v₀ y₀ hvy₀).symm s)) ∧
           (∀ a b, B' w₀ x₀ hwx₀ ((B' v₀ x₀ hvx₀).symm (@HAdd.hAdd S S S (@instHAdd S (G' v₀).toAdd) a b)) =
             @HAdd.hAdd S S S (@instHAdd S (G' w₀).toAdd)
               (B' w₀ x₀ hwx₀ ((B' v₀ x₀ hvx₀).symm a)) (B' w₀ x₀ hwx₀ ((B' v₀ x₀ hvx₀).symm b)))) →
        (∀ s, B (φ w₀) (φ x₀) ((hφ w₀ x₀).mpr hwx₀) ((B (φ v₀) (φ x₀) ((hφ v₀ x₀).mpr hvx₀)).symm s) =
              B (φ w₀) (φ y₀) ((hφ w₀ y₀).mpr hwy₀) ((B (φ v₀) (φ y₀) ((hφ v₀ y₀).mpr hvy₀)).symm s)) ∧
        (∀ a b, B (φ w₀) (φ x₀) ((hφ w₀ x₀).mpr hwx₀)
            ((B (φ v₀) (φ x₀) ((hφ v₀ x₀).mpr hvx₀)).symm (@HAdd.hAdd S S S (@instHAdd S (G (φ v₀)).toAdd) a b)) =
          @HAdd.hAdd S S S (@instHAdd S (G (φ w₀)).toAdd)
            (B (φ w₀) (φ x₀) ((hφ w₀ x₀).mpr hwx₀) ((B (φ v₀) (φ x₀) ((hφ v₀ x₀).mpr hvx₀)).symm a))
            (B (φ w₀) (φ x₀) ((hφ w₀ x₀).mpr hwx₀) ((B (φ v₀) (φ x₀) ((hφ v₀ x₀).mpr hvx₀)).symm b))) := by
    intro φ hφ v₀ w₀ x₀ y₀ hvx₀ hvy₀ hwx₀ hwy₀ hcanon
    obtain ⟨hrec', hcard'⟩ := pullCode_spec hφ hrec
    let eN (z : Fin 4 × Fin m) : {u // u ∈ (gammaM m).neighborFinset z} ≃
        {u // u ∈ (gammaM m).neighborFinset (φ z)} :=
      { toFun := fun u => ⟨φ u.1, by rw [gammaMAut_neighborFinset hφ]; exact Finset.mem_image_of_mem _ u.2⟩
        invFun := fun u => ⟨φ.symm u.1, by
          rw [SimpleGraph.mem_neighborFinset]
          exact (hφ z (φ.symm u.1)).mp (by simpa only [Equiv.apply_symm_apply] using ((gammaM m).mem_neighborFinset _ _).mp u.2)⟩
        left_inv := fun u => Subtype.ext (φ.symm_apply_apply u.1)
        right_inv := fun u => Subtype.ext (φ.apply_symm_apply u.1) }
    let f' : ∀ z, ({u // u ∈ (gammaM m).neighborFinset z} → S) → S := fun z x => f (φ z) (fun u => x ((eN z).symm u))
    have hf'q : ∀ z, IsQuasigroupOp (f' z) := fun z u ctx => by
      have hcomp : (fun a => f' z (Function.update ctx u a)) =
          (fun a => f (φ z) (Function.update (fun y => ctx ((eN z).symm y)) (eN z u) a)) := by
        funext a; dsimp only [f']; congr 1; funext y
        by_cases hy : y = eN z u
        · subst hy; simp
        · have hne : (eN z).symm y ≠ u := fun h => hy (by rw [← h, (eN z).apply_symm_apply])
          simp [hy, hne]
      rw [hcomp]; exact hf_q (φ z) (eN z u) _
    have hf'c : ∀ c ∈ pullCode φ C, ∀ z, f' z (fun u => c u.1) = c z := by
      intro c hc z; rcases Finset.mem_image.mp hc with ⟨d, hd, rfl⟩
      dsimp only [f']
      have harg : (fun y : {x // x ∈ (gammaM m).neighborFinset (φ z)} => d (φ ((eN z).symm y).1)) =
          (fun y => d y.1) := by funext y; exact congrArg d (φ.apply_symm_apply y.1)
      rw [harg]; exact hf_code d hd (φ z)
    let c0' : (Fin 4 × Fin m) → S := fun z => c0 (φ z)
    have hc0' : c0' ∈ pullCode φ C := Finset.mem_image_of_mem _ hc0
    let G' : (Fin 4 × Fin m) → AddCommGroup S := fun z => G (φ z)
    let B' : ∀ z u, (gammaM m).Adj z u → (S ≃ S) := fun z u h => B (φ z) (φ u) ((hφ z u).mpr h)
    have hsum' : ∀ c ∈ pullCode φ C, ∀ z,
        c z = @Finset.sum _ S (G' z).toAddCommMonoid ((gammaM m).neighborFinset z).attach
          (fun u => B' z u.1 (((gammaM m).mem_neighborFinset z u.1).mp u.2) (c u.1)) := by
      intro c hc z; rcases Finset.mem_image.mp hc with ⟨d, hd, rfl⟩
      have horig := hsum d hd (φ z)
      let _ : AddCommGroup S := G (φ z)
      change d (φ z) = ∑ u ∈ ((gammaM m).neighborFinset z).attach, B (φ z) (φ u.1) _ (d (φ u.1))
      rw [horig]
      symm
      exact Finset.sum_bij (fun u _ => eN z u)
        (fun _ _ => Finset.mem_attach _ _)
        (fun _ _ _ _ h => (eN z).injective h)
        (fun u _ => ⟨(eN z).symm u, Finset.mem_attach _ _, (eN z).apply_symm_apply u⟩)
        (fun _ _ => rfl)
    exact hcanon (pullCode φ C) hrec' (hcard'.trans hopt) f' hf'q hf'c c0' hc0' G' B'
      (fun z => hG0 (φ z)) (fun z u h => hB0 (φ z) (φ u) ((hφ z u).mpr h)) hsum'
  let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩; let i3 : Fin m := ⟨3, by omega⟩
  -- Canonical Type 1 square: `v0 = C1, w0 = A1, x0 = B1, y0 = D1` via `F1`!
  have hcanon1 : ∀ (C' : Finset ((Fin 4 × Fin m) → S)) (hrec' : IsRecoverableCode (gammaM m) C')
      (hopt' : C'.card = (Fintype.card S) ^ (3 * m - 2))
      (f' : ∀ v, ({z // z ∈ (gammaM m).neighborFinset v} → S) → S)
      (hf'q : ∀ v, IsQuasigroupOp (f' v)) (hf'c : ∀ c ∈ C', ∀ v, f' v (fun z => c z.1) = c v)
      (c0' : (Fin 4 × Fin m) → S) (hc0' : c0' ∈ C')
      (G' : (Fin 4 × Fin m) → AddCommGroup S)
      (B' : ∀ v u, (gammaM m).Adj v u → (S ≃ S))
      (hG0' : ∀ v, @Zero.zero S (G' v).toZero = c0' v)
      (hB0' : ∀ v u h, B' v u h (c0' u) = c0' v)
      (hsum' : ∀ c ∈ C', ∀ v,
        c v = @Finset.sum _ S (G' v).toAddCommMonoid ((gammaM m).neighborFinset v).attach
          (fun u => B' v u.1 (((gammaM m).mem_neighborFinset v u.1).mp u.2) (c u.1))),
      let hvx : (gammaM m).Adj (2, i1) (1, i1) := Or.inl ⟨rfl, Or.inr rfl⟩
      let hvy : (gammaM m).Adj (2, i1) (3, i1) := Or.inl ⟨rfl, Or.inl rfl⟩
      let hwx : (gammaM m).Adj (0, i1) (1, i1) := Or.inl ⟨rfl, Or.inl rfl⟩
      let hwy : (gammaM m).Adj (0, i1) (3, i1) := Or.inl ⟨rfl, Or.inr rfl⟩
      (∀ s, B' (0, i1) (1, i1) hwx ((B' (2, i1) (1, i1) hvx).symm s) =
            B' (0, i1) (3, i1) hwy ((B' (2, i1) (3, i1) hvy).symm s)) ∧
      (∀ a b, B' (0, i1) (1, i1) hwx ((B' (2, i1) (1, i1) hvx).symm (@HAdd.hAdd S S S (@instHAdd S (G' (2, i1)).toAdd) a b)) =
        @HAdd.hAdd S S S (@instHAdd S (G' (0, i1)).toAdd)
          (B' (0, i1) (1, i1) hwx ((B' (2, i1) (1, i1) hvx).symm a))
          (B' (0, i1) (1, i1) hwx ((B' (2, i1) (1, i1) hvx).symm b))) := by
    intro C' hrec' hopt' f' hf'q hf'c c0' hc0' G' B' hG0' hB0' hsum'
    let S1 := gammaM_S1 m hm
    let F1 := insert (1, i1) (insert (3, i1) S1)
    have hbij := frame_bijective_of_quasigroup_closure m C' hrec' hopt' f' hf'q hf'c F1
      (gammaM_F1_card m hm) (gammaM_F1_close m hm)
    let codeAB (a b : S) : {c // c ∈ C'} :=
      (hbij.2 (fun z => if z.1 = (1, i1) then a else if z.1 = (3, i1) then b else c0' z.1)).choose
    have hcodeAB : ∀ a b (z : F1), (codeAB a b).1 z.1 =
        if z.1 = (1, i1) then a else if z.1 = (3, i1) then b else c0' z.1 :=
      fun a b z => congrFun (hbij.2 _).choose_spec z
    have hS1_c0 : ∀ a b z, z ∈ S1 → (codeAB a b).1 z = c0' z := fun a b z hz => by
      have hzF : z ∈ F1 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
      have hne1 : z ≠ (1, i1) := by rintro rfl; simp [S1, gammaM_S1, i1, Fin.ext_iff] at hz
      have hne2 : z ≠ (3, i1) := by rintro rfl; simp [S1, gammaM_S1] at hz
      rw [hcodeAB a b ⟨z, hzF⟩]; simp [hne1, hne2]
    have hv_val : ∀ a b, (codeAB a b).1 (2, i1) =
        @HAdd.hAdd S S S (@instHAdd S (G' (2, i1)).toAdd)
          (B' (2, i1) (1, i1) (Or.inl ⟨rfl, Or.inr rfl⟩) a)
          (B' (2, i1) (3, i1) (Or.inl ⟨rfl, Or.inl rfl⟩) b) := fun a b => by
      rw [hsum' _ (codeAB a b).2 (2, i1)]
      have h := local_sum_two_vars (x := (1, i1)) (y := (3, i1)) (G' (2, i1)) (B' (2, i1)) c0' (codeAB a b).1
        (fun u hu => (hB0' _ u hu).trans (hG0' _).symm)
        (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩) (mk_ne_fst (by decide))
        (fun u hu h1 h2 => hS1_c0 a b u (by
          rcases u with ⟨ub, ui⟩
          fin_cases ub <;> rcases hu with ⟨h2', h1' | h1'⟩ | ⟨h2', h1'⟩ <;>
            simp [S1, gammaM_S1, mem_blkRange, i1, Fin.ext_iff] at h1' h2' h1 h2 ⊢ <;> omega))
      rw [h, hcodeAB a b ⟨(1, i1), by simp [F1]⟩, hcodeAB a b ⟨(3, i1), by simp [F1]⟩]; simp
    have hw_val : ∀ a b, (codeAB a b).1 (0, i1) =
        @HAdd.hAdd S S S (@instHAdd S (G' (0, i1)).toAdd)
          (B' (0, i1) (1, i1) (Or.inl ⟨rfl, Or.inl rfl⟩) a)
          (B' (0, i1) (3, i1) (Or.inl ⟨rfl, Or.inr rfl⟩) b) := fun a b => by
      rw [hsum' _ (codeAB a b).2 (0, i1)]
      have h := local_sum_two_vars (x := (1, i1)) (y := (3, i1)) (G' (0, i1)) (B' (0, i1)) c0' (codeAB a b).1
        (fun u hu => (hB0' _ u hu).trans (hG0' _).symm)
        (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩) (mk_ne_fst (by decide))
        (fun u hu h1 h2 => hS1_c0 a b u (by
          rcases u with ⟨ub, ui⟩
          fin_cases ub <;> rcases hu with ⟨h2', h1' | h1'⟩ | ⟨h2', h1'⟩ <;>
            simp [S1, gammaM_S1, mem_blkRange, i1, Fin.ext_iff] at h1' h2' h1 h2 ⊢ <;> omega))
      rw [h, hcodeAB a b ⟨(1, i1), by simp [F1]⟩, hcodeAB a b ⟨(3, i1), by simp [F1]⟩]; simp
    -- Build `ψ : S → S` sending `(codeAB a b)(2, i1) ↦ (codeAB a b)(0, i1)` via `a = B_{C1,B1}^{-1}(t), b = c0'(D1)`!
    let ψ : S → S := fun t => (codeAB ((B' (2, i1) (1, i1) (Or.inl ⟨rfl, Or.inr rfl⟩)).symm t) (c0' (3, i1))).1 (0, i1)
    refine square_comm_iso (G' (2, i1)) (G' (0, i1))
      (B' (2, i1) (1, i1) _) (B' (2, i1) (3, i1) _) (B' (0, i1) (1, i1) _) (B' (0, i1) (3, i1) _)
      (c0' (1, i1)) (c0' (3, i1))
      ((hB0' _ _ _).trans (hG0' _).symm) ((hB0' _ _ _).trans (hG0' _).symm)
      ((hB0' _ _ _).trans (hG0' _).symm) ((hB0' _ _ _).trans (hG0' _).symm) ψ fun a b => ?_
    let t := @HAdd.hAdd S S S (@instHAdd S (G' (2, i1)).toAdd)
      (B' (2, i1) (1, i1) (Or.inl ⟨rfl, Or.inr rfl⟩) a)
      (B' (2, i1) (3, i1) (Or.inl ⟨rfl, Or.inl rfl⟩) b)
    let c1 := codeAB ((B' (2, i1) (1, i1) (Or.inl ⟨rfl, Or.inr rfl⟩)).symm t) (c0' (3, i1))
    let c2 := codeAB a b
    have hv_eq : c1.1 (2, i1) = c2.1 (2, i1) := by
      let : AddCommGroup S := G' (2, i1)
      have hz0 : B' (2, i1) (3, i1) (Or.inl ⟨rfl, Or.inl rfl⟩) (c0' (3, i1)) = 0 :=
        (hB0' _ _ _).trans (hG0' _).symm
      rw [hv_val, hv_val, Equiv.apply_symm_apply, hz0]; exact add_zero _
    have hD0_eq : c1.1 (3, i0) = c2.1 (3, i0) :=
      (quasigroup_two_var_iff hf'q hf'c (p := (0, i0)) (u := (2, i1)) (w := (3, i0))
        (Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩)
        c1.2 c2.2 (by rw [hS1_c0 _ _ (0, i0) (by simp [S1, gammaM_S1, i0, Fin.ext_iff]; omega),
          hS1_c0 _ _ (0, i0) (by simp [S1, gammaM_S1, i0, Fin.ext_iff]; omega)])
        (fun z hz hzv hzd => by
          have hzS : z ∈ S1 := by
            rcases z with ⟨zb, zi⟩; fin_cases zb <;> rcases hz with ⟨h2', h1' | h1'⟩ | ⟨h2', h1'⟩ <;>
              simp [S1, gammaM_S1, i0, i1, Fin.ext_iff] at h1' h2' hzv hzd ⊢ <;> omega
          rw [hS1_c0 _ _ z hzS, hS1_c0 _ _ z hzS])).mp hv_eq
    have hw_eq : c1.1 (0, i1) = c2.1 (0, i1) :=
      (quasigroup_two_var_iff hf'q hf'c (p := (2, i0)) (u := (3, i0)) (w := (0, i1))
        (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩)
        c1.2 c2.2 (by rw [hS1_c0 _ _ (2, i0) (by simp [S1, gammaM_S1, i0, Fin.ext_iff]; omega),
          hS1_c0 _ _ (2, i0) (by simp [S1, gammaM_S1, i0, Fin.ext_iff]; omega)])
        (fun z hz hzd hzw => by
          have hzS : z ∈ S1 := by
            rcases z with ⟨zb, zi⟩; fin_cases zb <;> rcases hz with ⟨h2', h1' | h1'⟩ | ⟨h2', h1'⟩ <;>
              simp [S1, gammaM_S1, i0, i1, Fin.ext_iff] at h1' h2' hzd hzw ⊢ <;> omega
          rw [hS1_c0 _ _ z hzS, hS1_c0 _ _ z hzS])).mp hD0_eq
    exact hw_eq.trans (hw_val a b)
  -- Canonical Type 2 square: `v0 = C1, w0 = D0, x0 = B1, y0 = A0` via `F2`!
  have hcanon2 : ∀ (C' : Finset ((Fin 4 × Fin m) → S)) (hrec' : IsRecoverableCode (gammaM m) C')
      (hopt' : C'.card = (Fintype.card S) ^ (3 * m - 2))
      (f' : ∀ v, ({z // z ∈ (gammaM m).neighborFinset v} → S) → S)
      (hf'q : ∀ v, IsQuasigroupOp (f' v)) (hf'c : ∀ c ∈ C', ∀ v, f' v (fun z => c z.1) = c v)
      (c0' : (Fin 4 × Fin m) → S) (hc0' : c0' ∈ C')
      (G' : (Fin 4 × Fin m) → AddCommGroup S)
      (B' : ∀ v u, (gammaM m).Adj v u → (S ≃ S))
      (hG0' : ∀ v, @Zero.zero S (G' v).toZero = c0' v)
      (hB0' : ∀ v u h, B' v u h (c0' u) = c0' v)
      (hsum' : ∀ c ∈ C', ∀ v,
        c v = @Finset.sum _ S (G' v).toAddCommMonoid ((gammaM m).neighborFinset v).attach
          (fun u => B' v u.1 (((gammaM m).mem_neighborFinset v u.1).mp u.2) (c u.1))),
      let hvx : (gammaM m).Adj (2, i1) (1, i1) := Or.inl ⟨rfl, Or.inr rfl⟩
      let hvy : (gammaM m).Adj (2, i1) (0, i0) := Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩
      let hwx : (gammaM m).Adj (3, i0) (1, i1) := Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩
      let hwy : (gammaM m).Adj (3, i0) (0, i0) := Or.inl ⟨rfl, Or.inl rfl⟩
      (∀ s, B' (3, i0) (1, i1) hwx ((B' (2, i1) (1, i1) hvx).symm s) =
            B' (3, i0) (0, i0) hwy ((B' (2, i1) (0, i0) hvy).symm s)) ∧
      (∀ a b, B' (3, i0) (1, i1) hwx ((B' (2, i1) (1, i1) hvx).symm (@HAdd.hAdd S S S (@instHAdd S (G' (2, i1)).toAdd) a b)) =
        @HAdd.hAdd S S S (@instHAdd S (G' (3, i0)).toAdd)
          (B' (3, i0) (1, i1) hwx ((B' (2, i1) (1, i1) hvx).symm a))
          (B' (3, i0) (1, i1) hwx ((B' (2, i1) (1, i1) hvx).symm b))) := by
    intro C' hrec' hopt' f' hf'q hf'c c0' hc0' G' B' hG0' hB0' hsum'
    let S2 := gammaM_S2 m hm
    let F2 := insert (1, i1) (insert (0, i0) S2)
    have hbij := frame_bijective_of_quasigroup_closure m C' hrec' hopt' f' hf'q hf'c F2
      (gammaM_F2_card m hm) (gammaM_F2_close m hm)
    let codeAB (a b : S) : {c // c ∈ C'} :=
      (hbij.2 (fun z => if z.1 = (1, i1) then a else if z.1 = (0, i0) then b else c0' z.1)).choose
    have hcodeAB : ∀ a b (z : F2), (codeAB a b).1 z.1 =
        if z.1 = (1, i1) then a else if z.1 = (0, i0) then b else c0' z.1 :=
      fun a b z => congrFun (hbij.2 _).choose_spec z
    have hS2_c0 : ∀ a b z, z ∈ S2 → (codeAB a b).1 z = c0' z := fun a b z hz => by
      have hzF : z ∈ F2 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
      have hne1 : z ≠ (1, i1) := by rintro rfl; simp [S2, gammaM_S2, i1, Fin.ext_iff] at hz
      have hne2 : z ≠ (0, i0) := by rintro rfl; simp [S2, gammaM_S2, i0, Fin.ext_iff] at hz
      rw [hcodeAB a b ⟨z, hzF⟩]; simp [hne1, hne2]
    have hv_val : ∀ a b, (codeAB a b).1 (2, i1) =
        @HAdd.hAdd S S S (@instHAdd S (G' (2, i1)).toAdd)
          (B' (2, i1) (1, i1) (Or.inl ⟨rfl, Or.inr rfl⟩) a)
          (B' (2, i1) (0, i0) (Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩) b) := fun a b => by
      rw [hsum' _ (codeAB a b).2 (2, i1)]
      have h := local_sum_two_vars (x := (1, i1)) (y := (0, i0)) (G' (2, i1)) (B' (2, i1)) c0' (codeAB a b).1
        (fun u hu => (hB0' _ u hu).trans (hG0' _).symm)
        (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩) (mk_ne_fst (by decide))
        (fun u hu h1 h2 => hS2_c0 a b u (by
          rcases u with ⟨ub, ui⟩
          fin_cases ub <;> rcases hu with ⟨h2', h1' | h1'⟩ | ⟨h2', h1'⟩ <;>
            simp [S2, gammaM_S2, mem_blkRange, i0, i1, Fin.ext_iff] at h1' h2' h1 h2 ⊢ <;> omega))
      rw [h, hcodeAB a b ⟨(1, i1), by simp [F2]⟩, hcodeAB a b ⟨(0, i0), by simp [F2]⟩]; simp
    have hw_val : ∀ a b, (codeAB a b).1 (3, i0) =
        @HAdd.hAdd S S S (@instHAdd S (G' (3, i0)).toAdd)
          (B' (3, i0) (1, i1) (Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩) a)
          (B' (3, i0) (0, i0) (Or.inl ⟨rfl, Or.inl rfl⟩) b) := fun a b => by
      rw [hsum' _ (codeAB a b).2 (3, i0)]
      have h := local_sum_two_vars (x := (1, i1)) (y := (0, i0)) (G' (3, i0)) (B' (3, i0)) c0' (codeAB a b).1
        (fun u hu => (hB0' _ u hu).trans (hG0' _).symm)
        (Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩) (mk_ne_fst (by decide))
        (fun u hu h1 h2 => hS2_c0 a b u (by
          rcases u with ⟨ub, ui⟩
          fin_cases ub <;> rcases hu with ⟨h2', h1' | h1'⟩ | ⟨h2', h1'⟩ <;>
            simp [S2, gammaM_S2, mem_blkRange, i0, i1, Fin.ext_iff] at h1' h2' h1 h2 ⊢ <;> omega))
      rw [h, hcodeAB a b ⟨(1, i1), by simp [F2]⟩, hcodeAB a b ⟨(0, i0), by simp [F2]⟩]; simp
    let ψ : S → S := fun t => (codeAB ((B' (2, i1) (1, i1) (Or.inl ⟨rfl, Or.inr rfl⟩)).symm t) (c0' (0, i0))).1 (3, i0)
    refine square_comm_iso (G' (2, i1)) (G' (3, i0))
      (B' (2, i1) (1, i1) _) (B' (2, i1) (0, i0) _) (B' (3, i0) (1, i1) _) (B' (3, i0) (0, i0) _)
      (c0' (1, i1)) (c0' (0, i0))
      ((hB0' _ _ _).trans (hG0' _).symm) ((hB0' _ _ _).trans (hG0' _).symm)
      ((hB0' _ _ _).trans (hG0' _).symm) ((hB0' _ _ _).trans (hG0' _).symm) ψ fun a b => ?_
    let t := @HAdd.hAdd S S S (@instHAdd S (G' (2, i1)).toAdd)
      (B' (2, i1) (1, i1) (Or.inl ⟨rfl, Or.inr rfl⟩) a)
      (B' (2, i1) (0, i0) (Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩) b)
    let c1 := codeAB ((B' (2, i1) (1, i1) (Or.inl ⟨rfl, Or.inr rfl⟩)).symm t) (c0' (0, i0))
    let c2 := codeAB a b
    have hv_eq : c1.1 (2, i1) = c2.1 (2, i1) := by
      let : AddCommGroup S := G' (2, i1)
      have hz0 : B' (2, i1) (0, i0) (Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩) (c0' (0, i0)) = 0 :=
        (hB0' _ _ _).trans (hG0' _).symm
      rw [hv_val, hv_val, Equiv.apply_symm_apply, hz0]; exact add_zero _
    have hB0_eq : c1.1 (1, i0) = c2.1 (1, i0) :=
      (quasigroup_two_var_iff hf'q hf'c (p := (3, i1)) (u := (2, i1)) (w := (1, i0))
        (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩)
        c1.2 c2.2 (by rw [hS2_c0 _ _ (3, i1) (by simp only [S2, gammaM_S2, i1, Finset.mem_union, Finset.mem_singleton]; tauto),
          hS2_c0 _ _ (3, i1) (by simp only [S2, gammaM_S2, i1, Finset.mem_union, Finset.mem_singleton]; tauto)])
        (fun z hz hzv hzb => by
          have hzS : z ∈ S2 := by
            rcases z with ⟨zb, zi⟩; fin_cases zb <;> rcases hz with ⟨h2', h1' | h1'⟩ | ⟨h2', h1'⟩ <;>
              simp [S2, gammaM_S2, mem_blkRange, i0, i1, Fin.ext_iff] at h1' h2' hzv hzb ⊢ <;> omega
          rw [hS2_c0 _ _ z hzS, hS2_c0 _ _ z hzS])).mp hv_eq
    have hw_eq : c1.1 (3, i0) = c2.1 (3, i0) :=
      (quasigroup_two_var_iff hf'q hf'c (p := (2, i0)) (u := (1, i0)) (w := (3, i0))
        (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩)
        c1.2 c2.2 (by rw [hS2_c0 _ _ (2, i0) (by simp only [S2, gammaM_S2, i0, Finset.mem_union, Finset.mem_insert]; tauto),
          hS2_c0 _ _ (2, i0) (by simp only [S2, gammaM_S2, i0, Finset.mem_union, Finset.mem_insert]; tauto)])
        (fun z hz hzb hzw => by
          have hzS : z ∈ S2 := by
            rcases z with ⟨zb, zi⟩; fin_cases zb <;> rcases hz with ⟨h2', h1' | h1'⟩ | ⟨h2', h1'⟩ <;>
              simp [S2, gammaM_S2, mem_blkRange, i0, Fin.ext_iff] at h1' h2' hzb hzw ⊢ <;> omega
          rw [hS2_c0 _ _ z hzS, hS2_c0 _ _ z hzS])).mp hB0_eq
    exact hw_eq.trans (hw_val a b)
  -- Canonical Type 3 square: `v0 = C1, w0 = C2, x0 = A0, y0 = A3` via `F3`!
  -- Here `A1 ∈ S3` fixes `c(C2) = c0'(C2) = 0_{C2}` identically, while `A2 ∈ S3` links `c(C1) ↔ c(B2)`,
  -- and at `C2`: `B_{C2,A0}(a) + B_{C2,A3}(b) = - B_{C2,B2}(c(B2))`!
  have hcanon3 : ∀ (C' : Finset ((Fin 4 × Fin m) → S)) (hrec' : IsRecoverableCode (gammaM m) C')
      (hopt' : C'.card = (Fintype.card S) ^ (3 * m - 2))
      (f' : ∀ v, ({z // z ∈ (gammaM m).neighborFinset v} → S) → S)
      (hf'q : ∀ v, IsQuasigroupOp (f' v)) (hf'c : ∀ c ∈ C', ∀ v, f' v (fun z => c z.1) = c v)
      (c0' : (Fin 4 × Fin m) → S) (hc0' : c0' ∈ C')
      (G' : (Fin 4 × Fin m) → AddCommGroup S)
      (B' : ∀ v u, (gammaM m).Adj v u → (S ≃ S))
      (hG0' : ∀ v, @Zero.zero S (G' v).toZero = c0' v)
      (hB0' : ∀ v u h, B' v u h (c0' u) = c0' v)
      (hsum' : ∀ c ∈ C', ∀ v,
        c v = @Finset.sum _ S (G' v).toAddCommMonoid ((gammaM m).neighborFinset v).attach
          (fun u => B' v u.1 (((gammaM m).mem_neighborFinset v u.1).mp u.2) (c u.1))),
      let hvx : (gammaM m).Adj (2, i1) (0, i0) := Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩
      let hvy : (gammaM m).Adj (2, i1) (0, i3) := Or.inr ⟨by simp [i1, i3, Fin.ext_iff], rfl⟩
      let hwx : (gammaM m).Adj (2, i2) (0, i0) := Or.inr ⟨by simp [i0, i2, Fin.ext_iff], rfl⟩
      let hwy : (gammaM m).Adj (2, i2) (0, i3) := Or.inr ⟨by simp [i2, i3, Fin.ext_iff], rfl⟩
      (∀ s, B' (2, i2) (0, i0) hwx ((B' (2, i1) (0, i0) hvx).symm s) =
            B' (2, i2) (0, i3) hwy ((B' (2, i1) (0, i3) hvy).symm s)) ∧
      (∀ a b, B' (2, i2) (0, i0) hwx ((B' (2, i1) (0, i0) hvx).symm (@HAdd.hAdd S S S (@instHAdd S (G' (2, i1)).toAdd) a b)) =
        @HAdd.hAdd S S S (@instHAdd S (G' (2, i2)).toAdd)
          (B' (2, i2) (0, i0) hwx ((B' (2, i1) (0, i0) hvx).symm a))
          (B' (2, i2) (0, i0) hwx ((B' (2, i1) (0, i0) hvx).symm b))) := by
    intro C' hrec' hopt' f' hf'q hf'c c0' hc0' G' B' hG0' hB0' hsum'
    let S3 := gammaM_S3 m hm
    let F3 := insert (0, i0) (insert (0, i3) S3)
    have hbij := frame_bijective_of_quasigroup_closure m C' hrec' hopt' f' hf'q hf'c F3
      (gammaM_F3_card m hm) (gammaM_F3_close m hm)
    let codeAB (a b : S) : {c // c ∈ C'} :=
      (hbij.2 (fun z => if z.1 = (0, i0) then a else if z.1 = (0, i3) then b else c0' z.1)).choose
    have hcodeAB : ∀ a b (z : F3), (codeAB a b).1 z.1 =
        if z.1 = (0, i0) then a else if z.1 = (0, i3) then b else c0' z.1 :=
      fun a b z => congrFun (hbij.2 _).choose_spec z
    have hS3_c0 : ∀ a b z, z ∈ S3 → (codeAB a b).1 z = c0' z := fun a b z hz => by
      have hzF : z ∈ F3 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
      have hne1 : z ≠ (0, i0) := by rintro rfl; simp [S3, gammaM_S3, i0, Fin.ext_iff] at hz
      have hne2 : z ≠ (0, i3) := by rintro rfl; simp [S3, gammaM_S3, i3, Fin.ext_iff] at hz
      rw [hcodeAB a b ⟨z, hzF⟩]; simp [hne1, hne2]
    -- `A1 ∈ S3` has ALL neighbors except `C2` in `S3`, so `(codeAB a b)(C2) = c0'(C2) = 0_{C2}`!
    have hC2_const : ∀ a b, (codeAB a b).1 (2, i2) = c0' (2, i2) := fun a b => by
      -- Direct quasigroup injectivity at `p = (0, i1)`, slot `u = (2, i2)`:
      let uC2 : {x // x ∈ (gammaM m).neighborFinset (0, i1)} :=
        ⟨(2, i2), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inr ⟨by simp [i1, i2, Fin.ext_iff], rfl⟩⟩
      let ctx : {x // x ∈ (gammaM m).neighborFinset (0, i1)} → S := fun x => c0' x.1
      have heq1 : (fun x : {x // x ∈ (gammaM m).neighborFinset (0, i1)} => (codeAB a b).1 x.1) =
          Function.update ctx uC2 ((codeAB a b).1 (2, i2)) := by
        funext x; by_cases hx : x = uC2
        · subst hx; simp [uC2]
        · rw [Function.update_of_ne hx]
          exact hS3_c0 a b x.1 (by
            have ha := ((gammaM m).mem_neighborFinset (0, i1) x.1).mp x.2
            rcases x with ⟨⟨xb, xi⟩, _⟩
            have hne : (xb, xi) ≠ (2, i2) := fun h' => hx (Subtype.ext h')
            fin_cases xb <;> rcases ha with ⟨h2', h1' | h1'⟩ | ⟨h2', h1'⟩ <;>
              simp [S3, gammaM_S3, mem_blkRange, i1, i2, Fin.ext_iff] at h1' h2' hne ⊢ <;> omega)
      have heq2 : (fun x : {x // x ∈ (gammaM m).neighborFinset (0, i1)} => c0' x.1) =
          Function.update ctx uC2 (c0' (2, i2)) := by
        funext x; by_cases hx : x = uC2 <;> simp [ctx, uC2, hx]
      exact (hf'q (0, i1) uC2 ctx).1 (by
        dsimp only; rw [← heq1, ← heq2, hf'c _ (codeAB a b).2 (0, i1), hf'c c0' hc0' (0, i1)]
        exact hS3_c0 a b (0, i1) (by simp only [S3, gammaM_S3, i1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto))
    have hv_val : ∀ a b, (codeAB a b).1 (2, i1) =
        @HAdd.hAdd S S S (@instHAdd S (G' (2, i1)).toAdd)
          (B' (2, i1) (0, i0) (Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩) a)
          (B' (2, i1) (0, i3) (Or.inr ⟨by simp [i1, i3, Fin.ext_iff], rfl⟩) b) := fun a b => by
      rw [hsum' _ (codeAB a b).2 (2, i1)]
      have h := local_sum_two_vars (x := (0, i0)) (y := (0, i3)) (G' (2, i1)) (B' (2, i1)) c0' (codeAB a b).1
        (fun u hu => (hB0' _ u hu).trans (hG0' _).symm)
        (Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩)
        (Or.inr ⟨by simp [i1, i3, Fin.ext_iff], rfl⟩) (by simp [i0, i3, Fin.ext_iff])
        (fun u hu h1 h2 => hS3_c0 a b u (by
          rcases u with ⟨ub, ui⟩
          fin_cases ub <;> rcases hu with ⟨h2', h1' | h1'⟩ | ⟨h2', h1'⟩ <;>
            simp [S3, gammaM_S3, mem_blkRange, i0, i1, i3, Fin.ext_iff] at h1' h2' h1 h2 ⊢ <;> omega))
      rw [h, hcodeAB a b ⟨(0, i0), by simp [F3]⟩, hcodeAB a b ⟨(0, i3), by simp [F3]⟩]
      simp [i0, i3, Fin.ext_iff]
    -- At `C2`: `0_{C2} = B_{C2,A0}(a) + B_{C2,A3}(b) + B_{C2,B2}(c(B2))`, so `-B_{C2,B2}(c(B2)) = B_{C2,A0}(a) + B_{C2,A3}(b)`!
    have hw_val : ∀ a b,
        @Neg.neg S (G' (2, i2)).toNeg (B' (2, i2) (1, i2) (Or.inl ⟨rfl, Or.inr rfl⟩) ((codeAB a b).1 (1, i2))) =
        @HAdd.hAdd S S S (@instHAdd S (G' (2, i2)).toAdd)
          (B' (2, i2) (0, i0) (Or.inr ⟨by simp [i0, i2, Fin.ext_iff], rfl⟩) a)
          (B' (2, i2) (0, i3) (Or.inr ⟨by simp [i2, i3, Fin.ext_iff], rfl⟩) b) := fun a b => by
      let : AddCommGroup S := G' (2, i2)
      have hC2_sum := hsum' _ (codeAB a b).2 (2, i2)
      rw [hC2_const a b, ← hG0' (2, i2)] at hC2_sum
      let uA0 : {u // u ∈ (gammaM m).neighborFinset (2, i2)} :=
        ⟨(0, i0), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inr ⟨by simp [i0, i2, Fin.ext_iff], rfl⟩⟩
      let uA3 : {u // u ∈ (gammaM m).neighborFinset (2, i2)} :=
        ⟨(0, i3), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inr ⟨by simp [i2, i3, Fin.ext_iff], rfl⟩⟩
      let uB2 : {u // u ∈ (gammaM m).neighborFinset (2, i2)} :=
        ⟨(1, i2), by rw [SimpleGraph.mem_neighborFinset]; exact Or.inl ⟨rfl, Or.inr rfl⟩⟩
      have hne1 : uA3 ≠ uA0 := fun h => by
        have := congrArg (fun z => z.1.2.val) h; dsimp [uA0, uA3, i0, i3] at this; omega
      have hne2 : uB2 ≠ uA0 := fun h => by
        have := congrArg (fun z => z.1.1) h; dsimp [uA0, uB2] at this; exact absurd this (by decide)
      have hne3 : uB2 ≠ uA3 := fun h => by
        have := congrArg (fun z => z.1.1) h; dsimp [uA3, uB2] at this; exact absurd this (by decide)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ uA0)] at hC2_sum
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne1, Finset.mem_attach _ uA3⟩)] at hC2_sum
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne3, Finset.mem_erase.mpr ⟨hne2, Finset.mem_attach _ uB2⟩⟩)] at hC2_sum
      have hrest0 : ∑ u ∈ ((((gammaM m).neighborFinset (2, i2)).attach.erase uA0).erase uA3).erase uB2,
          B' (2, i2) u.1 (((gammaM m).mem_neighborFinset (2, i2) u.1).mp u.2) ((codeAB a b).1 u.1) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have h1 := (Finset.mem_erase.mp hu).1
        have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        have h3 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2).1
        have hadj := ((gammaM m).mem_neighborFinset (2, i2) u.1).mp u.2
        have huS : u.1 ∈ S3 := by
          rcases u with ⟨⟨ub, ui⟩, _⟩
          have hneB2 : (ub, ui) ≠ (1, i2) := fun h => h1 (Subtype.ext h)
          have hneA3 : (ub, ui) ≠ (0, i3) := fun h => h2 (Subtype.ext h)
          have hneA0 : (ub, ui) ≠ (0, i0) := fun h => h3 (Subtype.ext h)
          fin_cases ub <;> rcases hadj with ⟨h2', h1' | h1'⟩ | ⟨h2', h1'⟩ <;>
            simp [S3, gammaM_S3, mem_blkRange, i0, i2, i3, Fin.ext_iff] at h1' h2' hneB2 hneA3 hneA0 ⊢ <;> omega
        rw [hS3_c0 a b u.1 huS, hB0', ← hG0']; rfl
      rw [hrest0, add_zero] at hC2_sum
      have ha_eq : (codeAB a b).1 (0, i0) = a := by rw [hcodeAB a b ⟨(0, i0), by simp [F3]⟩]; simp
      have hb_eq : (codeAB a b).1 (0, i3) = b := by rw [hcodeAB a b ⟨(0, i3), by simp [F3]⟩]; simp [i0, i3, Fin.ext_iff]
      change (0 : S) = B' (2, i2) (0, i0) _ ((codeAB a b).1 (0, i0)) +
          (B' (2, i2) (0, i3) _ ((codeAB a b).1 (0, i3)) +
            B' (2, i2) (1, i2) _ ((codeAB a b).1 (1, i2))) at hC2_sum
      rw [ha_eq, hb_eq] at hC2_sum
      calc -(B' (2, i2) (1, i2) (Or.inl ⟨rfl, Or.inr rfl⟩) ((codeAB a b).1 (1, i2)))
          = -(B' (2, i2) (1, i2) (Or.inl ⟨rfl, Or.inr rfl⟩) ((codeAB a b).1 (1, i2))) + 0 := (add_zero _).symm
        _ = -(B' (2, i2) (1, i2) (Or.inl ⟨rfl, Or.inr rfl⟩) ((codeAB a b).1 (1, i2))) +
              (B' (2, i2) (0, i0) _ a + (B' (2, i2) (0, i3) _ b + B' (2, i2) (1, i2) _ ((codeAB a b).1 (1, i2)))) := by
            rw [hC2_sum]
        _ = B' (2, i2) (0, i0) _ a + B' (2, i2) (0, i3) _ b := by abel
    let ψ : S → S := fun t =>
      @Neg.neg S (G' (2, i2)).toNeg
        (B' (2, i2) (1, i2) (Or.inl ⟨rfl, Or.inr rfl⟩)
          ((codeAB ((B' (2, i1) (0, i0) (Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩)).symm t) (c0' (0, i3))).1 (1, i2)))
    refine square_comm_iso (G' (2, i1)) (G' (2, i2))
      (B' (2, i1) (0, i0) _) (B' (2, i1) (0, i3) _) (B' (2, i2) (0, i0) _) (B' (2, i2) (0, i3) _)
      (c0' (0, i0)) (c0' (0, i3))
      ((hB0' _ _ _).trans (hG0' _).symm) ((hB0' _ _ _).trans (hG0' _).symm)
      ((hB0' _ _ _).trans (hG0' _).symm) ((hB0' _ _ _).trans (hG0' _).symm) ψ fun a b => ?_
    let t := @HAdd.hAdd S S S (@instHAdd S (G' (2, i1)).toAdd)
      (B' (2, i1) (0, i0) (Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩) a)
      (B' (2, i1) (0, i3) (Or.inr ⟨by simp [i1, i3, Fin.ext_iff], rfl⟩) b)
    let c1 := codeAB ((B' (2, i1) (0, i0) (Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩)).symm t) (c0' (0, i3))
    let c2 := codeAB a b
    have hv_eq : c1.1 (2, i1) = c2.1 (2, i1) := by
      let : AddCommGroup S := G' (2, i1)
      have hz0 : B' (2, i1) (0, i3) (Or.inr ⟨by simp [i1, i3, Fin.ext_iff], rfl⟩) (c0' (0, i3)) = 0 :=
        (hB0' _ _ _).trans (hG0' _).symm
      rw [hv_val, hv_val, Equiv.apply_symm_apply, hz0]; exact add_zero _
    -- Pivot `A2 ∈ S3`: `N(A2) \ S3 = {B2, C1}`!
    have hB2_eq : c1.1 (1, i2) = c2.1 (1, i2) :=
      (quasigroup_two_var_iff hf'q hf'c (p := (0, i2)) (u := (2, i1)) (w := (1, i2))
        (Or.inr ⟨by simp [i1, i2, Fin.ext_iff], rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩)
        c1.2 c2.2 (by rw [hS3_c0 _ _ (0, i2) (by simp only [S3, gammaM_S3, i2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto),
          hS3_c0 _ _ (0, i2) (by simp only [S3, gammaM_S3, i2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto)])
        (fun z hz hzv hzb => by
          have hzS : z ∈ S3 := by
            rcases z with ⟨zb, zi⟩; fin_cases zb <;> rcases hz with ⟨h2', h1' | h1'⟩ | ⟨h2', h1'⟩ <;>
              simp [S3, gammaM_S3, mem_blkRange, i1, i2, Fin.ext_iff] at h1' h2' hzv hzb ⊢ <;> omega
          rw [hS3_c0 _ _ z hzS, hS3_c0 _ _ z hzS])).mp hv_eq
    dsimp only [ψ]
    rw [hB2_eq]
    exact hw_val a b
  -- Step 2: Classify ANY `(v, w, x, y)` into Type 1, Type 2, or Type 3 and apply `hcanon_via_aut`!
  rintro ⟨vb, vi⟩ ⟨wb, wi⟩ ⟨xb, xi⟩ ⟨yb, yi⟩ hvw hxy hvx hvy hwx hwy
  -- Helper: check if `(x, y)` is symmetric when we swap `x ↔ y`
  have hsym_res : ∀ (v w x y : Fin 4 × Fin m) (hvx : (gammaM m).Adj v x) (hvy : (gammaM m).Adj v y)
      (hwx : (gammaM m).Adj w x) (hwy : (gammaM m).Adj w y),
      ((∀ s, B w y hwy ((B v y hvy).symm s) = B w x hwx ((B v x hvx).symm s)) ∧
       (∀ a b, B w y hwy ((B v y hvy).symm (@HAdd.hAdd S S S (@instHAdd S (G v).toAdd) a b)) =
         @HAdd.hAdd S S S (@instHAdd S (G w).toAdd)
           (B w y hwy ((B v y hvy).symm a)) (B w y hwy ((B v y hvy).symm b)))) →
      ((∀ s, B w x hwx ((B v x hvx).symm s) = B w y hwy ((B v y hvy).symm s)) ∧
       (∀ a b, B w x hwx ((B v x hvx).symm (@HAdd.hAdd S S S (@instHAdd S (G v).toAdd) a b)) =
         @HAdd.hAdd S S S (@instHAdd S (G w).toAdd)
           (B w x hwx ((B v x hvx).symm a)) (B w x hwx ((B v x hvx).symm b)))) := by
    intro v w x y hvx hvy hwx hwy ⟨h1, h2⟩
    refine ⟨fun s => (h1 s).symm, fun a b => ?_⟩
    rw [← h1, ← h1, ← h1]; exact h2 a b
  rcases eq_or_ne vi wi with hsame | hdiff
  · -- Same slice `vi = wi` => nonadjacent with common neighbors => `wb = vb + 2`, `{x, y} = {(vb+3, vi), (vb+1, vi)}`!
    subst hsame
    have hwb : wb = vb + 2 := by
      have hne : vb ≠ wb := fun h => hvw (Prod.ext h rfl)
      have hnadj : ¬ (gammaM m).Adj (vb, vi) (wb, vi) := fun h => gammaM_triangle_free m _ _ _ h hwx hvx
      fin_cases vb <;> fin_cases wb
      all_goals
        first
        | rfl
        | exact absurd rfl hne
        | exact absurd (Or.inl ⟨rfl, Or.inl rfl⟩) hnadj
        | exact absurd (Or.inl ⟨rfl, Or.inr rfl⟩) hnadj
    subst hwb
    have hxy_form : ((xb, xi) = (vb + 3, vi) ∧ (yb, yi) = (vb + 1, vi)) ∨
        ((xb, xi) = (vb + 1, vi) ∧ (yb, yi) = (vb + 3, vi)) := by
      have hcommon : ∀ (zb : Fin 4) (zi : Fin m),
          (gammaM m).Adj (vb, vi) (zb, zi) → (gammaM m).Adj (vb + 2, vi) (zb, zi) →
          (zb, zi) = (vb + 3, vi) ∨ (zb, zi) = (vb + 1, vi) := by
        intro zb zi h1 h2
        rcases h1 with ⟨h1e, h1b | h1b⟩ | ⟨hne, h1b⟩
        · dsimp only at h1e h1b; exact Or.inr (Prod.ext h1b h1e.symm)
        · dsimp only at h1e h1b; exact Or.inl (Prod.ext (by rw [h1b]; fin_cases zb <;> rfl) h1e.symm)
        · dsimp only at hne h1b; exfalso
          rcases h2 with ⟨h2e, _⟩ | ⟨_, h2b⟩
          · exact hne h2e
          · dsimp only at h2b; clear *- h1b h2b; fin_cases vb <;> fin_cases zb <;> simp at h1b h2b
      have h1 := hcommon xb xi hvx hwx
      have h2 := hcommon yb yi hvy hwy
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hxy
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) hxy
    let φ := (gammaMPerm m (Equiv.swap i1 vi)).trans (gammaMRot m (vb - 2))
    have hφ : IsGammaMAut m φ := isGammaMAut_trans (gammaMPerm_isAut m _) (gammaMRot_isAut m _)
    have hφv : φ (2, i1) = (vb, vi) := Prod.ext (by change 2 + (vb - 2) = vb; fin_cases vb <;> rfl) (Equiv.swap_apply_left i1 vi)
    have hφw : φ (0, i1) = (vb + 2, vi) := Prod.ext (by change 0 + (vb - 2) = vb + 2; fin_cases vb <;> rfl) (Equiv.swap_apply_left i1 vi)
    have hφx : φ (1, i1) = (vb + 3, vi) := Prod.ext (by change 1 + (vb - 2) = vb + 3; fin_cases vb <;> rfl) (Equiv.swap_apply_left i1 vi)
    have hφy : φ (3, i1) = (vb + 1, vi) := Prod.ext (by change 3 + (vb - 2) = vb + 1; fin_cases vb <;> rfl) (Equiv.swap_apply_left i1 vi)
    have hres := hcanon_via_aut φ hφ (2, i1) (0, i1) (1, i1) (3, i1)
      (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩)
      (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩) hcanon1
    rcases hxy_form with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact square_law_eq_cast hφv hφw (hφx.trans hx.symm) (hφy.trans hy.symm) hres
    · exact hsym_res _ _ _ _ hvx hvy hwx hwy (square_law_eq_cast hφv hφw (hφx.trans hy.symm) (hφy.trans hx.symm) hres)
  · -- Different slices `vi ≠ wi` => nonadjacent => `wb = vb` (Type 3) OR `wb = vb + 1` or `vb + 3` (Type 2)!
    have hnadj : ¬ (gammaM m).Adj (vb, vi) (wb, wi) :=
      fun h => gammaM_triangle_free m _ _ _ h hwx hvx
    have hwb_cases : wb = vb ∨ wb = vb + 1 ∨ wb = vb + 3 := by
      have hne2 : wb ≠ vb + 2 := fun h => hnadj (Or.inr ⟨hdiff, h⟩)
      fin_cases vb <;> fin_cases wb
      all_goals
        first
        | left; rfl
        | right; left; rfl
        | right; right; rfl
        | exact absurd rfl hne2
    rcases hwb_cases with hwb | hwb | hwb
    · -- Type 3: `wb = vb`, `vi ≠ wi`, so `x = (vb + 2, xi)` and `y = (vb + 2, yi)` with `xi, yi ∉ {vi, wi}`!
      subst wb
      have hcommon : ∀ (zb : Fin 4) (zi : Fin m),
          (gammaM m).Adj (vb, vi) (zb, zi) → (gammaM m).Adj (vb, wi) (zb, zi) →
          zb = vb + 2 ∧ zi ≠ vi ∧ zi ≠ wi := by
        intro zb zi h1 h2
        rcases h1 with ⟨h1e, h1b | h1b⟩ | ⟨hne1, h1b⟩
        · dsimp only at h1e h1b; exfalso
          rcases h2 with ⟨h2e, _⟩ | ⟨_, h2b⟩
          · dsimp only at h2e; exact hdiff (h1e.trans h2e.symm)
          · dsimp only at h2b; clear *- h1b h2b; fin_cases vb <;> fin_cases zb <;> simp at h1b h2b
        · dsimp only at h1e h1b; exfalso
          rcases h2 with ⟨h2e, _⟩ | ⟨_, h2b⟩
          · dsimp only at h2e; exact hdiff (h1e.trans h2e.symm)
          · dsimp only at h2b; clear *- h1b h2b; fin_cases vb <;> fin_cases zb <;> simp at h1b h2b
        · dsimp only at hne1 h1b
          rcases h2 with ⟨_, h2b | h2b⟩ | ⟨hne2, _⟩
          · dsimp only at h2b; exfalso; clear *- h1b h2b; fin_cases vb <;> fin_cases zb <;> simp at h1b h2b
          · dsimp only at h2b; exfalso; clear *- h1b h2b; fin_cases vb <;> fin_cases zb <;> simp at h1b h2b
          · exact ⟨h1b, hne1.symm, hne2.symm⟩
      have hx_form : xb = vb + 2 ∧ xi ≠ vi ∧ xi ≠ wi := hcommon xb xi hvx hwx
      have hy_form : yb = vb + 2 ∧ yi ≠ vi ∧ yi ≠ wi := hcommon yb yi hvy hwy
      have hxi_ne_yi : xi ≠ yi := fun h => hxy (Prod.ext (hx_form.1.trans hy_form.1.symm) h)
      -- Construct permutation `σ` of `Fin m` sending `i1 ↦ vi, i2 ↦ wi, i0 ↦ xi, i3 ↦ yi`!
      obtain ⟨σ, hσ1, hσ2, hσ0, hσ3⟩ :=
        exists_perm_four hm vi wi xi yi hdiff hx_form.2.1 hx_form.2.2 hy_form.2.1 hy_form.2.2 hxi_ne_yi
      let φ := (gammaMPerm m σ).trans (gammaMRot m (vb - 2))
      have hφ : IsGammaMAut m φ := isGammaMAut_trans (gammaMPerm_isAut m σ) (gammaMRot_isAut m _)
      have hφv : φ (2, i1) = (vb, vi) := Prod.ext (by change 2 + (vb - 2) = vb; fin_cases vb <;> rfl) hσ1
      have hφw : φ (2, i2) = (vb, wi) := Prod.ext (by change 2 + (vb - 2) = vb; fin_cases vb <;> rfl) hσ2
      have hφx : φ (0, i0) = (xb, xi) := Prod.ext (by rw [hx_form.1]; change 0 + (vb - 2) = vb + 2; fin_cases vb <;> rfl) hσ0
      have hφy : φ (0, i3) = (yb, yi) := Prod.ext (by rw [hy_form.1]; change 0 + (vb - 2) = vb + 2; fin_cases vb <;> rfl) hσ3
      have hres := hcanon_via_aut φ hφ (2, i1) (2, i2) (0, i0) (0, i3)
        (Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩) (Or.inr ⟨by simp [i1, i3, Fin.ext_iff], rfl⟩)
        (Or.inr ⟨by simp [i0, i2, Fin.ext_iff], rfl⟩) (Or.inr ⟨by simp [i2, i3, Fin.ext_iff], rfl⟩) hcanon3
      exact square_law_eq_cast hφv hφw hφx hφy hres
    · -- Type 2a: `wb = vb + 1`, `vi ≠ wi` => `{x, y} = {(vb + 3, vi), (vb + 2, wi)}`!
      subst wb
      have hxy_form : ((xb, xi) = (vb + 3, vi) ∧ (yb, yi) = (vb + 2, wi)) ∨
          ((xb, xi) = (vb + 2, wi) ∧ (yb, yi) = (vb + 3, vi)) := by
        have hcommon : ∀ (zb : Fin 4) (zi : Fin m),
            (gammaM m).Adj (vb, vi) (zb, zi) → (gammaM m).Adj (vb + 1, wi) (zb, zi) →
            (zb, zi) = (vb + 3, vi) ∨ (zb, zi) = (vb + 2, wi) := by
          intro zb zi h1 h2
          rcases h1 with ⟨h1e, h1b | h1b⟩ | ⟨_, h1b⟩
          · dsimp only at h1e h1b; exfalso
            rcases h2 with ⟨h2e, _⟩ | ⟨_, h2b⟩
            · dsimp only at h2e; exact hdiff (h1e.trans h2e.symm)
            · dsimp only at h2b; clear *- h1b h2b; fin_cases vb <;> fin_cases zb <;> simp at h1b h2b
          · dsimp only at h1e h1b; exact Or.inl (Prod.ext (by rw [h1b]; fin_cases zb <;> rfl) h1e.symm)
          · dsimp only at h1b
            rcases h2 with ⟨h2e, _⟩ | ⟨_, h2b⟩
            · dsimp only at h2e; exact Or.inr (Prod.ext h1b h2e.symm)
            · dsimp only at h2b; exfalso; clear *- h1b h2b; fin_cases vb <;> fin_cases zb <;> simp at h1b h2b
        have h1 := hcommon xb xi hvx hwx
        have h2 := hcommon yb yi hvy hwy
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hxy
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd (h1.trans h2.symm) hxy
      obtain ⟨σ, hσ1, hσ0⟩ := exists_perm_pair (by simp [i0, i1, Fin.ext_iff] : i1 ≠ i0) hdiff
      let φ := (gammaMPerm m σ).trans (gammaMRot m (vb - 2))
      have hφ : IsGammaMAut m φ := isGammaMAut_trans (gammaMPerm_isAut m σ) (gammaMRot_isAut m _)
      have hφv : φ (2, i1) = (vb, vi) := Prod.ext (by change 2 + (vb - 2) = vb; fin_cases vb <;> rfl) hσ1
      have hφw : φ (3, i0) = (vb + 1, wi) := Prod.ext (by change 3 + (vb - 2) = vb + 1; fin_cases vb <;> rfl) hσ0
      have hφx : φ (1, i1) = (vb + 3, vi) := Prod.ext (by change 1 + (vb - 2) = vb + 3; fin_cases vb <;> rfl) hσ1
      have hφy : φ (0, i0) = (vb + 2, wi) := Prod.ext (by change 0 + (vb - 2) = vb + 2; fin_cases vb <;> rfl) hσ0
      have hres := hcanon_via_aut φ hφ (2, i1) (3, i0) (1, i1) (0, i0)
        (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩)
        (Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩) hcanon2
      rcases hxy_form with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact square_law_eq_cast hφv hφw (hφx.trans hx.symm) (hφy.trans hy.symm) hres
      · exact hsym_res _ _ _ _ hvx hvy hwx hwy (square_law_eq_cast hφv hφw (hφx.trans hy.symm) (hφy.trans hx.symm) hres)
    · -- Type 2b: `wb = vb + 3`, `vi ≠ wi` => `{x, y} = {(vb + 1, vi), (vb + 2, wi)}` (via `gammaMRefl`)!
      subst wb
      have hxy_form : ((xb, xi) = (vb + 1, vi) ∧ (yb, yi) = (vb + 2, wi)) ∨
          ((xb, xi) = (vb + 2, wi) ∧ (yb, yi) = (vb + 1, vi)) := by
        have hcommon : ∀ (zb : Fin 4) (zi : Fin m),
            (gammaM m).Adj (vb, vi) (zb, zi) → (gammaM m).Adj (vb + 3, wi) (zb, zi) →
            (zb, zi) = (vb + 1, vi) ∨ (zb, zi) = (vb + 2, wi) := by
          intro zb zi h1 h2
          rcases h1 with ⟨h1e, h1b | h1b⟩ | ⟨_, h1b⟩
          · dsimp only at h1e h1b; exact Or.inl (Prod.ext h1b h1e.symm)
          · dsimp only at h1e h1b; exfalso
            rcases h2 with ⟨h2e, _⟩ | ⟨_, h2b⟩
            · dsimp only at h2e; exact hdiff (h1e.trans h2e.symm)
            · dsimp only at h2b; clear *- h1b h2b; fin_cases vb <;> fin_cases zb <;> simp at h1b h2b
          · dsimp only at h1b
            rcases h2 with ⟨h2e, _⟩ | ⟨_, h2b⟩
            · dsimp only at h2e; exact Or.inr (Prod.ext h1b h2e.symm)
            · dsimp only at h2b; exfalso; clear *- h1b h2b; fin_cases vb <;> fin_cases zb <;> simp at h1b h2b
        have h1 := hcommon xb xi hvx hwx
        have h2 := hcommon yb yi hvy hwy
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hxy
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd (h1.trans h2.symm) hxy
      obtain ⟨σ, hσ1, hσ0⟩ := exists_perm_pair (by simp [i0, i1, Fin.ext_iff] : i1 ≠ i0) hdiff
      let φ := ((gammaMRefl m).trans (gammaMPerm m σ)).trans (gammaMRot m (vb - 2))
      have hφ : IsGammaMAut m φ :=
        isGammaMAut_trans (isGammaMAut_trans (gammaMRefl_isAut m) (gammaMPerm_isAut m σ)) (gammaMRot_isAut m _)
      have hφv : φ (2, i1) = (vb, vi) := Prod.ext (by change -(2 : Fin 4) + (vb - 2) = vb; fin_cases vb <;> rfl) hσ1
      have hφw : φ (3, i0) = (vb + 3, wi) := Prod.ext (by change -(3 : Fin 4) + (vb - 2) = vb + 3; fin_cases vb <;> rfl) hσ0
      have hφx : φ (1, i1) = (vb + 1, vi) := Prod.ext (by change -(1 : Fin 4) + (vb - 2) = vb + 1; fin_cases vb <;> rfl) hσ1
      have hφy : φ (0, i0) = (vb + 2, wi) := Prod.ext (by change -(0 : Fin 4) + (vb - 2) = vb + 2; fin_cases vb <;> rfl) hσ0
      have hres := hcanon_via_aut φ hφ (2, i1) (3, i0) (1, i1) (0, i0)
        (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩)
        (Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩) hcanon2
      rcases hxy_form with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact square_law_eq_cast hφv hφw (hφx.trans hx.symm) (hφy.trans hy.symm) hres
      · exact hsym_res _ _ _ _ hvx hvy hwx hwy (square_law_eq_cast hφv hφw (hφx.trans hy.symm) (hφy.trans hx.symm) hres)

/-! ## Section 4: Explicit 12-Rule Cocycle Trivialization & 5-Line `Φ_v = id` Elimination -/

/-- **Explicit 12-Rule Cocycle Trivialization on `B(Γ_m)` (`m ≥ 5`):**
From the Universal Square Law on all 4-cycles of `B(Γ_m)`, explicitly constructs group isomorphisms
`α v : G v ≃+ G(C0)` and coordinate bijections `τ u : S ≃ S` (`τ u (c0 u) = 0`) such that
`α v (B v u h s) = τ u s` on EVERY directed edge `(v, u)` of `Γ_m`! -/
theorem gammaM_cocycle_trivialization (m : ℕ) (hm : 5 ≤ m)
    {S : Type*} (c0 : (Fin 4 × Fin m) → S)
    (G : (Fin 4 × Fin m) → AddCommGroup S)
    (B : ∀ v u : Fin 4 × Fin m, (gammaM m).Adj v u → (S ≃ S))
    (_hG0 : ∀ v, @Zero.zero S (G v).toZero = c0 v)
    (hB0 : ∀ v u h, B v u h (c0 u) = c0 v)
    (hsq : ∀ (v w x y : Fin 4 × Fin m), v ≠ w → x ≠ y →
      ∀ (hvx : (gammaM m).Adj v x) (hvy : (gammaM m).Adj v y)
        (hwx : (gammaM m).Adj w x) (hwy : (gammaM m).Adj w y),
      (∀ s : S, B w x hwx ((B v x hvx).symm s) = B w y hwy ((B v y hvy).symm s)) ∧
      (∀ a b : S, B w x hwx ((B v x hvx).symm (@HAdd.hAdd S S S (@instHAdd S (G v).toAdd) a b)) =
        @HAdd.hAdd S S S (@instHAdd S (G w).toAdd)
          (B w x hwx ((B v x hvx).symm a)) (B w x hwx ((B v x hvx).symm b)))) :
    let r : Fin 4 × Fin m := (2, ⟨0, by omega⟩)
    ∃ (α τ : (Fin 4 × Fin m) → (S ≃ S)),
      (∀ v a b, α v (@HAdd.hAdd S S S (@instHAdd S (G v).toAdd) a b) =
        @HAdd.hAdd S S S (@instHAdd S (G r).toAdd) (α v a) (α v b)) ∧
      (∀ v, α v (c0 v) = c0 r) ∧
      (∀ u, τ u (c0 u) = c0 r) ∧
      (∀ v u (h : (gammaM m).Adj v u) s, α v (B v u h s) = τ u s) := by
  classical
  let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩; let i3 : Fin m := ⟨3, by omega⟩
  let r : Fin 4 × Fin m := (2, i0)
  have hne01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hne02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have hne03 : i0 ≠ i3 := by simp [i0, i3, Fin.ext_iff]
  have hne12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have hne13 : i1 ≠ i3 := by simp [i1, i3, Fin.ext_iff]
  have hne23 : i2 ≠ i3 := by simp [i2, i3, Fin.ext_iff]
  -- Helper: transition `tr v w x hvx hwx := B w x ∘ (B v x)⁻¹ : S ≃ S`
  let tr (v w x : Fin 4 × Fin m) (hvx : (gammaM m).Adj v x) (hwx : (gammaM m).Adj w x) : S ≃ S :=
    (B v x hvx).symm.trans (B w x hwx)
  have htr_zero : ∀ v w x hvx hwx, tr v w x hvx hwx (c0 v) = c0 w := fun v w x hvx hwx => by
    dsimp only [tr, Equiv.trans_apply]
    have hinv : (B v x hvx).symm (c0 v) = c0 x := (Equiv.symm_apply_eq _).mpr (hB0 v x hvx).symm
    rw [hinv, hB0 w x hwx]
  have htr_add : ∀ v w x y (hvw : v ≠ w) (hxy : x ≠ y) hvx hvy hwx hwy a b,
      tr v w x hvx hwx (@HAdd.hAdd S S S (@instHAdd S (G v).toAdd) a b) =
        @HAdd.hAdd S S S (@instHAdd S (G w).toAdd) (tr v w x hvx hwx a) (tr v w x hvx hwx b) :=
    fun v w x y hvw hxy hvx hvy hwx hwy a b => (hsq v w x y hvw hxy hvx hvy hwx hwy).2 a b
  -- Step 1: Define `α_base` for `{C0, A0, C_i (i≥1), B_i (i≥1), D_i (i≥1)}` (1 hop to `C0`),
  -- and then `α` for `{B0, D0, A_i (i≥1)}` (2 hops to `C0`)!
  let αA0 : S ≃ S := tr (0, i0) r (1, i0) (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩)
  let αC1 : S ≃ S := tr (2, i1) r (0, i2) (Or.inr ⟨hne12, rfl⟩) (Or.inr ⟨hne02, rfl⟩)
  let αCge2 (i : Fin m) (hi : i ≠ i1) (hi0 : i ≠ i0) : S ≃ S :=
    tr (2, i) r (0, i1) (Or.inr ⟨hi, rfl⟩) (Or.inr ⟨hne01, rfl⟩)
  let αBge1 (i : Fin m) (hi0 : i ≠ i0) : S ≃ S :=
    tr (1, i) r (3, i0) (Or.inr ⟨hi0, rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩)
  let αDge1 (i : Fin m) (hi0 : i ≠ i0) : S ≃ S :=
    tr (3, i) r (1, i0) (Or.inr ⟨hi0, rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩)
  -- 2-hop definitions for `B0`, `D0`, `A_i (i ≥ 1)`:
  let αB0 : S ≃ S :=
    (tr (1, i0) (1, i2) (3, i1) (Or.inr ⟨hne01, rfl⟩) (Or.inr ⟨hne12.symm, rfl⟩)).trans (αBge1 i2 hne02.symm)
  let αD0 : S ≃ S :=
    (tr (3, i0) (3, i2) (1, i1) (Or.inr ⟨hne01, rfl⟩) (Or.inr ⟨hne12.symm, rfl⟩)).trans (αDge1 i2 hne02.symm)
  let αAge1 (i : Fin m) (hi0 : i ≠ i0) : S ≃ S :=
    if hi1 : i = i1 then
      (tr (0, i) (3, i2) (1, i) (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨by rw [hi1]; exact hne12.symm, rfl⟩)).trans (αDge1 i2 hne02.symm)
    else
      (tr (0, i) (3, i1) (1, i) (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨Ne.symm hi1, rfl⟩)).trans (αDge1 i1 hne01.symm)
  let α : (Fin 4 × Fin m) → (S ≃ S) := fun ⟨b, i⟩ =>
    match b with
    | ⟨0, _⟩ => if hi0 : i = i0 then αA0 else αAge1 i hi0
    | ⟨1, _⟩ => if hi0 : i = i0 then αB0 else αBge1 i hi0
    | ⟨2, _⟩ => if hi0 : i = i0 then Equiv.refl S else if hi1 : i = i1 then αC1 else αCge2 i hi1 hi0
    | ⟨3, _⟩ => if hi0 : i = i0 then αD0 else αDge1 i hi0
  -- Define `τ : V → (S ≃ S)` on the spanning tree edges!
  let τ : (Fin 4 × Fin m) → (S ≃ S) := fun ⟨b, i⟩ =>
    match b with
    | ⟨0, _⟩ => if hi0 : i = i0 then (B (2, i1) (0, i0) (Or.inr ⟨hne01.symm, rfl⟩)).trans (α (2, i1))
                else (B r (0, i) (Or.inr ⟨Ne.symm hi0, rfl⟩)).trans (α r)
    | ⟨1, _⟩ => if hi0 : i = i0 then (B r (1, i0) (Or.inl ⟨rfl, Or.inr rfl⟩)).trans (α r)
                else if hi1 : i = i1 then (B (3, i2) (1, i1) (Or.inr ⟨hne12.symm, rfl⟩)).trans (α (3, i2))
                else (B (3, i1) (1, i) (Or.inr ⟨Ne.symm hi1, rfl⟩)).trans (α (3, i1))
    | ⟨2, _⟩ => if hi0 : i = i0 then (B (1, i0) (2, i0) (Or.inl ⟨rfl, Or.inl rfl⟩)).trans (α (1, i0))
                else (B (0, i0) (2, i) (Or.inr ⟨Ne.symm hi0, rfl⟩)).trans (α (0, i0))
    | ⟨3, _⟩ => if hi0 : i = i0 then (B r (3, i0) (Or.inl ⟨rfl, Or.inl rfl⟩)).trans (α r)
                else if hi1 : i = i1 then (B (1, i2) (3, i1) (Or.inr ⟨hne12.symm, rfl⟩)).trans (α (1, i2))
                else (B (1, i1) (3, i) (Or.inr ⟨Ne.symm hi1, rfl⟩)).trans (α (1, i1))
  -- Additivity of `α v` for EVERY `v`:
  have hα_add : ∀ v a b, α v (@HAdd.hAdd S S S (@instHAdd S (G v).toAdd) a b) =
      @HAdd.hAdd S S S (@instHAdd S (G r).toAdd) (α v a) (α v b) := by
    rintro ⟨vb, vi⟩ a b
    have hA0_add : ∀ x y, αA0 (@HAdd.hAdd S S S (@instHAdd S (G (0, i0)).toAdd) x y) =
        @HAdd.hAdd S S S (@instHAdd S (G r).toAdd) (αA0 x) (αA0 y) :=
      htr_add (0, i0) r (1, i0) (3, i0) (mk_ne_fst (by decide)) (mk_ne_fst (by decide)) _ (Or.inl ⟨rfl, Or.inr rfl⟩) _ (Or.inl ⟨rfl, Or.inl rfl⟩)
    have hC1_add : ∀ x y, αC1 (@HAdd.hAdd S S S (@instHAdd S (G (2, i1)).toAdd) x y) =
        @HAdd.hAdd S S S (@instHAdd S (G r).toAdd) (αC1 x) (αC1 y) :=
      htr_add (2, i1) r (0, i2) (0, i3) (by simp [r, i0, i1, Fin.ext_iff]) (by simp [i2, i3, Fin.ext_iff])
        _ (Or.inr ⟨hne13, rfl⟩) _ (Or.inr ⟨hne03, rfl⟩)
    have hCge2_add : ∀ i hi1 hi0 x y, αCge2 i hi1 hi0 (@HAdd.hAdd S S S (@instHAdd S (G (2, i)).toAdd) x y) =
        @HAdd.hAdd S S S (@instHAdd S (G r).toAdd) (αCge2 i hi1 hi0 x) (αCge2 i hi1 hi0 y) := by
      intro i hi1 hi0 x y
      have hk : ∃ k : Fin m, k ≠ i0 ∧ k ≠ i1 ∧ k ≠ i := by
        by_cases hi2 : i = i2
        · exact ⟨i3, hne03.symm, hne13.symm, hi2 ▸ hne23.symm⟩
        · exact ⟨i2, hne02.symm, hne12.symm, Ne.symm hi2⟩
      obtain ⟨k, hk0, hk1, hki⟩ := hk
      exact htr_add (2, i) r (0, i1) (0, k) (by simp [r, hi0]) (by simp [hk1.symm])
        _ (Or.inr ⟨hki.symm, rfl⟩) _ (Or.inr ⟨hk0.symm, rfl⟩) x y
    have hBge1_add : ∀ i hi0 x y, αBge1 i hi0 (@HAdd.hAdd S S S (@instHAdd S (G (1, i)).toAdd) x y) =
        @HAdd.hAdd S S S (@instHAdd S (G r).toAdd) (αBge1 i hi0 x) (αBge1 i hi0 y) := fun i hi0 =>
      htr_add (1, i) r (3, i0) (0, i) (mk_ne_fst (by decide)) (mk_ne_fst (by decide)) _ (Or.inl ⟨rfl, Or.inr rfl⟩) _ (Or.inr ⟨hi0.symm, rfl⟩)
    have hDge1_add : ∀ i hi0 x y, αDge1 i hi0 (@HAdd.hAdd S S S (@instHAdd S (G (3, i)).toAdd) x y) =
        @HAdd.hAdd S S S (@instHAdd S (G r).toAdd) (αDge1 i hi0 x) (αDge1 i hi0 y) := fun i hi0 =>
      htr_add (3, i) r (1, i0) (0, i) (mk_ne_fst (by decide)) (mk_ne_fst (by decide)) _ (Or.inl ⟨rfl, Or.inl rfl⟩) _ (Or.inr ⟨hi0.symm, rfl⟩)
    fin_cases vb
    · dsimp only [α]; split_ifs with h0
      · subst h0; exact hA0_add a b
      · dsimp only [αAge1]; split_ifs with h1
        · subst h1
          have hstep := htr_add (0, i1) (3, i2) (1, i1) (2, i2) (mk_ne_fst (by decide)) (mk_ne_fst (by decide))
            (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨hne12, rfl⟩) (Or.inr ⟨hne12.symm, rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩) a b
          exact (congrArg (αDge1 i2 hne02.symm) hstep).trans (hDge1_add i2 hne02.symm _ _)
        · have hstep := htr_add (0, vi) (3, i1) (1, vi) (2, i1) (mk_ne_fst (by decide)) (mk_ne_fst (by decide))
            (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨h1, rfl⟩) (Or.inr ⟨Ne.symm h1, rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩) a b
          exact (congrArg (αDge1 i1 hne01.symm) hstep).trans (hDge1_add i1 hne01.symm _ _)
    · dsimp only [α]; split_ifs with h0
      · subst h0
        have hstep := htr_add (1, i0) (1, i2) (3, i1) (3, i3) (by simp [hne02]) (by simp [hne13])
          (Or.inr ⟨hne01, rfl⟩) (Or.inr ⟨hne03, rfl⟩) (Or.inr ⟨hne12.symm, rfl⟩) (Or.inr ⟨hne23, rfl⟩) a b
        exact (congrArg (αBge1 i2 hne02.symm) hstep).trans (hBge1_add i2 hne02.symm _ _)
      · exact hBge1_add vi h0 a b
    · dsimp only [α]; split_ifs with h0 h1
      · subst h0; rfl
      · subst h1; exact hC1_add a b
      · exact hCge2_add vi h1 h0 a b
    · dsimp only [α]; split_ifs with h0
      · subst h0
        have hstep := htr_add (3, i0) (3, i2) (1, i1) (1, i3) (by simp [hne02]) (by simp [hne13])
          (Or.inr ⟨hne01, rfl⟩) (Or.inr ⟨hne03, rfl⟩) (Or.inr ⟨hne12.symm, rfl⟩) (Or.inr ⟨hne23, rfl⟩) a b
        exact (congrArg (αDge1 i2 hne02.symm) hstep).trans (hDge1_add i2 hne02.symm _ _)
      · exact hDge1_add vi h0 a b
  -- Zero preservation `α v (c0 v) = c0 r` (automatic from `htr_zero`!):
  have hα0 : ∀ v, α v (c0 v) = c0 r := by
    rintro ⟨vb, vi⟩; fin_cases vb
    · dsimp only [α]; split_ifs with h0
      · subst h0; exact htr_zero _ _ _ _ _
      · dsimp only [αAge1]; split_ifs with h1
        · subst h1; exact (congrArg (αDge1 i2 hne02.symm) (htr_zero _ _ _ _ _)).trans (htr_zero _ _ _ _ _)
        · exact (congrArg (αDge1 i1 hne01.symm) (htr_zero _ _ _ _ _)).trans (htr_zero _ _ _ _ _)
    · dsimp only [α]; split_ifs with h0
      · subst h0; exact (congrArg (αBge1 i2 hne02.symm) (htr_zero _ _ _ _ _)).trans (htr_zero _ _ _ _ _)
      · exact htr_zero _ _ _ _ _
    · dsimp only [α]; split_ifs with h0 h1
      · subst h0; rfl
      · subst h1; exact htr_zero _ _ _ _ _
      · exact htr_zero _ _ _ _ _
    · dsimp only [α]; split_ifs with h0
      · subst h0; exact (congrArg (αDge1 i2 hne02.symm) (htr_zero _ _ _ _ _)).trans (htr_zero _ _ _ _ _)
      · exact htr_zero _ _ _ _ _
  have hτ0 : ∀ u, τ u (c0 u) = c0 r := by
    have step : ∀ (v u : Fin 4 × Fin m) (h : (gammaM m).Adj v u),
        ((B v u h).trans (α v)) (c0 u) = c0 r := fun v u h => by
      rw [Equiv.trans_apply, hB0 v u h, hα0 v]
    rintro ⟨ub, ui⟩; fin_cases ub <;> dsimp only [τ]
    · split_ifs with h0
      · subst h0; exact step (2, i1) (0, i0) _
      · exact step r (0, ui) _
    · split_ifs with h0 h1
      · subst h0; exact step r (1, i0) _
      · subst h1; exact step (3, i2) (1, i1) _
      · exact step (3, i1) (1, ui) _
    · split_ifs with h0
      · subst h0; exact step (1, i0) (2, i0) _
      · exact step (0, i0) (2, ui) _
    · split_ifs with h0 h1
      · subst h0; exact step r (3, i0) _
      · subst h1; exact step (1, i2) (3, i1) _
      · exact step (1, i1) (3, ui) _
  -- Master 4-cycle deduction rule: if edges `(w, u)`, `(v, x)`, `(w, x)` satisfy `α · (B · · s) = τ · s`,
  -- then `(v, u)` also satisfies `α v (B v u s) = τ u s`!
  let Good (v u : Fin 4 × Fin m) : Prop :=
    ∀ (h : (gammaM m).Adj v u) (s : S), α v (B v u h s) = τ u s
  have deduce : ∀ (v u w x : Fin 4 × Fin m), v ≠ w → u ≠ x →
      (gammaM m).Adj v u → (gammaM m).Adj w u → (gammaM m).Adj v x → (gammaM m).Adj w x →
      Good w u → Good v x → Good w x → Good v u := by
    intro v u w x hvw hux hvu hwu hvx hwx gwu gvx gwx h s
    let t := B v u h s
    have hsq_eq := (hsq v w u x hvw hux h hvx hwu hwx).1 t
    simp only [t, Equiv.symm_apply_apply] at hsq_eq
    have hw_eq : α w (B w u hwu s) = α w (B w x hwx ((B v x hvx).symm t)) := congrArg (α w) hsq_eq
    rw [gwu hwu s, gwx hwx _, ← gvx hvx _, Equiv.apply_symm_apply] at hw_eq
    exact hw_eq.symm
  -- Base spanning-tree edges (`Good` holds directly by definition of `α` and `τ`!):
  have gC0_B0 : Good r (1, i0) := fun _ s => by simp [τ, α, r]
  have gC0_D0 : Good r (3, i0) := fun _ s => by simp [τ, α, r]
  have gC0_Age1 : ∀ i, i ≠ i0 → Good r (0, i) := fun i hi0 _ s => by simp [τ, α, r, hi0]
  have gA0_B0 : Good (0, i0) (1, i0) := fun _ s => by
    simp [α, τ, r, αA0, tr, Equiv.trans_apply]
  have gC1_A2 : Good (2, i1) (0, i2) := fun _ s => by
    simp [α, τ, r, αC1, tr, hne01.symm, hne02.symm, Equiv.trans_apply]
  have gCge2_A1 : ∀ i, i ≠ i0 → i ≠ i1 → Good (2, i) (0, i1) := fun i hi0 hi1 _ s => by
    simp [α, τ, r, αCge2, tr, hi0, hi1, hne01.symm, Equiv.trans_apply]
  have gBge1_D0 : ∀ i, i ≠ i0 → Good (1, i) (3, i0) := fun i hi0 _ s => by
    simp [α, τ, r, αBge1, tr, hi0, Equiv.trans_apply]
  have gDge1_B0 : ∀ i, i ≠ i0 → Good (3, i) (1, i0) := fun i hi0 _ s => by
    simp [α, τ, r, αDge1, tr, hi0, Equiv.trans_apply]
  have gC1_A0 : Good (2, i1) (0, i0) := fun _ s => by simp [τ]
  have gA0_Cge1 : ∀ i, i ≠ i0 → Good (0, i0) (2, i) := fun i hi0 _ s => by simp [τ, hi0]
  have gD2_B1 : Good (3, i2) (1, i1) := fun _ s => by simp [τ, hne01.symm]
  have gD1_Bge2 : ∀ i, i ≠ i0 → i ≠ i1 → Good (3, i1) (1, i) := fun i hi0 hi1 _ s => by simp [τ, hi0, hi1]
  have gB2_D1 : Good (1, i2) (3, i1) := fun _ s => by simp [τ, hne01.symm]
  have gB1_Dge2 : ∀ i, i ≠ i0 → i ≠ i1 → Good (1, i1) (3, i) := fun i hi0 hi1 _ s => by simp [τ, hi0, hi1]
  have gB0_D1 : Good (1, i0) (3, i1) := fun _ s => by
    simp [α, τ, αB0, tr, hne01.symm, hne02.symm, Equiv.trans_apply]
  have gD0_B1 : Good (3, i0) (1, i1) := fun _ s => by
    simp [α, τ, αD0, tr, hne01.symm, hne02.symm, Equiv.trans_apply]
  have gAge1_B : ∀ i, i ≠ i0 → Good (0, i) (1, i) := fun i hi0 _ s => by
    by_cases hi1 : i = i1
    · subst hi1; simp [α, τ, αAge1, tr, hne01.symm, hne02.symm, Equiv.trans_apply]
    · simp [α, τ, αAge1, tr, hi0, hi1, hne01.symm, Equiv.trans_apply]
  have gB0_C0 : Good (1, i0) r := fun _ s => by simp [τ, r]
  -- Now run the 12 explicit 4-cycle deduction rules!
  -- Rule 1: `(A0, D0)` via `(C0, B0)`
  have gA0_D0 : Good (0, i0) (3, i0) :=
    deduce (0, i0) (3, i0) r (1, i0) (mk_ne_fst (by decide)) (mk_ne_fst (by decide))
      (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩)
      (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩) gC0_D0 gA0_B0 gC0_B0
  -- Rule 2: `(C_i, A_j)` for all `i ≥ 1, j ≥ 1, j ≠ i`!
  have gC1_Age2 : ∀ j, j ≠ i0 → j ≠ i1 → Good (2, i1) (0, j) := fun j hj0 hj1 => by
    by_cases hj2 : j = i2
    · exact hj2 ▸ gC1_A2
    · exact deduce (2, i1) (0, j) r (0, i2) (by simp [r, hne01.symm]) (by simp [hj2])
        (Or.inr ⟨hj1.symm, rfl⟩) (Or.inr ⟨hj0.symm, rfl⟩)
        (Or.inr ⟨hne12, rfl⟩) (Or.inr ⟨hne02, rfl⟩) (gC0_Age1 j hj0) gC1_A2 (gC0_Age1 i2 hne02.symm)
  have gCge2_Age1 : ∀ i j, i ≠ i0 → i ≠ i1 → j ≠ i0 → j ≠ i → Good (2, i) (0, j) := fun i j hi0 hi1 hj0 hji => by
    by_cases hj1 : j = i1
    · exact hj1 ▸ gCge2_A1 i hi0 hi1
    · exact deduce (2, i) (0, j) r (0, i1) (by simp [r, hi0]) (by simp [hj1])
        (Or.inr ⟨hji.symm, rfl⟩) (Or.inr ⟨hj0.symm, rfl⟩)
        (Or.inr ⟨hi1, rfl⟩) (Or.inr ⟨hne01, rfl⟩) (gC0_Age1 j hj0) (gCge2_A1 i hi0 hi1) (gC0_Age1 i1 hne01.symm)
  -- Rule 3: `(C_i, A0)` for all `i ≥ 1`!
  have gCge1_A0 : ∀ i, i ≠ i0 → Good (2, i) (0, i0) := fun i hi0 => by
    by_cases hi1 : i = i1
    · exact hi1 ▸ gC1_A0
    · by_cases hi2 : i = i2
      · subst hi2
        exact deduce (2, i2) (0, i0) (2, i1) (0, i3) (by simp [hne12.symm]) (by simp [hne03])
          (Or.inr ⟨hne02.symm, rfl⟩) (Or.inr ⟨hne01.symm, rfl⟩)
          (Or.inr ⟨hne23, rfl⟩) (Or.inr ⟨hne13, rfl⟩) gC1_A0
          (gCge2_Age1 i2 i3 hne02.symm hne12.symm hne03.symm hne23.symm) (gC1_Age2 i3 hne03.symm hne13.symm)
      · exact deduce (2, i) (0, i0) (2, i1) (0, i2) (by simp [hi1]) (by simp [hne02])
          (Or.inr ⟨hi0, rfl⟩) (Or.inr ⟨hne01.symm, rfl⟩)
          (Or.inr ⟨hi2, rfl⟩) (Or.inr ⟨hne12, rfl⟩) gC1_A0
          (gCge2_Age1 i i2 hi0 hi1 hne02.symm (Ne.symm hi2)) gC1_A2
  -- Rule 4 & 5: `(B_i, A_i)` via `(C0, D0)` and `(D_i, A_i)` via `(C0, B0)` for all `i ≥ 1`!
  have gBge1_A : ∀ i, i ≠ i0 → Good (1, i) (0, i) := fun i hi0 =>
    deduce (1, i) (0, i) r (3, i0) (mk_ne_fst (by decide)) (mk_ne_fst (by decide))
      (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inr ⟨hi0.symm, rfl⟩)
      (Or.inr ⟨hi0, rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩) (gC0_Age1 i hi0) (gBge1_D0 i hi0) gC0_D0
  have gDge1_A : ∀ i, i ≠ i0 → Good (3, i) (0, i) := fun i hi0 =>
    deduce (3, i) (0, i) r (1, i0) (mk_ne_fst (by decide)) (mk_ne_fst (by decide))
      (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨hi0.symm, rfl⟩)
      (Or.inr ⟨hi0, rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩) (gC0_Age1 i hi0) (gDge1_B0 i hi0) gC0_B0
  -- Rule 6 & 7: `(B_i, D_j)` and `(D_i, B_j)` for all `i, j ≥ 1, i ≠ j`!
  have gBge2_D1 : ∀ i, i ≠ i0 → i ≠ i1 → Good (1, i) (3, i1) := fun i hi0 hi1 => by
    by_cases hi2 : i = i2
    · exact hi2 ▸ gB2_D1
    · exact deduce (1, i) (3, i1) (1, i2) (3, i0) (by simp [hi2]) (by simp [hne01.symm])
        (Or.inr ⟨hi1, rfl⟩) (Or.inr ⟨hne12.symm, rfl⟩)
        (Or.inr ⟨hi0, rfl⟩) (Or.inr ⟨hne02.symm, rfl⟩) gB2_D1 (gBge1_D0 i hi0) (gBge1_D0 i2 hne02.symm)
  have gBge1_Dge1 : ∀ i j, i ≠ i0 → j ≠ i0 → i ≠ j → Good (1, i) (3, j) := fun i j hi0 hj0 hij => by
    by_cases hj1 : j = i1
    · exact hj1 ▸ gBge2_D1 i hi0 (hj1 ▸ hij)
    · by_cases hi1 : i = i1
      · exact hi1 ▸ gB1_Dge2 j hj0 hj1
      · exact deduce (1, i) (3, j) (1, i1) (3, i0) (by simp [hi1]) (by simp [hj0])
          (Or.inr ⟨hij, rfl⟩) (Or.inr ⟨Ne.symm hj1, rfl⟩)
          (Or.inr ⟨hi0, rfl⟩) (Or.inr ⟨hne01.symm, rfl⟩) (gB1_Dge2 j hj0 hj1) (gBge1_D0 i hi0) (gBge1_D0 i1 hne01.symm)
  have gDge2_B1 : ∀ i, i ≠ i0 → i ≠ i1 → Good (3, i) (1, i1) := fun i hi0 hi1 => by
    by_cases hi2 : i = i2
    · exact hi2 ▸ gD2_B1
    · exact deduce (3, i) (1, i1) (3, i2) (1, i0) (by simp [hi2]) (by simp [hne01.symm])
        (Or.inr ⟨hi1, rfl⟩) (Or.inr ⟨hne12.symm, rfl⟩)
        (Or.inr ⟨hi0, rfl⟩) (Or.inr ⟨hne02.symm, rfl⟩) gD2_B1 (gDge1_B0 i hi0) (gDge1_B0 i2 hne02.symm)
  have gDge1_Bge1 : ∀ i j, i ≠ i0 → j ≠ i0 → i ≠ j → Good (3, i) (1, j) := fun i j hi0 hj0 hij => by
    by_cases hj1 : j = i1
    · exact hj1 ▸ gDge2_B1 i hi0 (hj1 ▸ hij)
    · by_cases hi1 : i = i1
      · exact hi1 ▸ gD1_Bge2 j hj0 hj1
      · exact deduce (3, i) (1, j) (3, i1) (1, i0) (by simp [hi1]) (by simp [hj0])
          (Or.inr ⟨hij, rfl⟩) (Or.inr ⟨Ne.symm hj1, rfl⟩)
          (Or.inr ⟨hi0, rfl⟩) (Or.inr ⟨hne01.symm, rfl⟩) (gD1_Bge2 j hj0 hj1) (gDge1_B0 i hi0) (gDge1_B0 i1 hne01.symm)
  -- Rule 8 & 9: `(B0, D_i)` and `(D0, B_i)` for all `i ≥ 1`!
  have gB0_Dge1 : ∀ i, i ≠ i0 → Good (1, i0) (3, i) := fun i hi0 => by
    by_cases hi1 : i = i1
    · exact hi1 ▸ gB0_D1
    · by_cases hi2 : i = i2
      · subst hi2
        exact deduce (1, i0) (3, i2) (1, i3) (3, i1) (by simp [hne03]) (by simp [hne12.symm])
          (Or.inr ⟨hne02, rfl⟩) (Or.inr ⟨hne23.symm, rfl⟩)
          (Or.inr ⟨hne01, rfl⟩) (Or.inr ⟨hne13.symm, rfl⟩)
          (gBge1_Dge1 i3 i2 hne03.symm hne02.symm hne23.symm) gB0_D1 (gBge2_D1 i3 hne03.symm hne13.symm)
      · exact deduce (1, i0) (3, i) (1, i2) (3, i1) (by simp [hne02]) (by simp [hi1])
          (Or.inr ⟨hi0.symm, rfl⟩) (Or.inr ⟨Ne.symm hi2, rfl⟩)
          (Or.inr ⟨hne01, rfl⟩) (Or.inr ⟨hne12.symm, rfl⟩)
          (gBge1_Dge1 i2 i hne02.symm hi0 (Ne.symm hi2)) gB0_D1 gB2_D1
  have gD0_Bge1 : ∀ i, i ≠ i0 → Good (3, i0) (1, i) := fun i hi0 => by
    by_cases hi1 : i = i1
    · exact hi1 ▸ gD0_B1
    · by_cases hi2 : i = i2
      · subst hi2
        exact deduce (3, i0) (1, i2) (3, i3) (1, i1) (by simp [hne03]) (by simp [hne12.symm])
          (Or.inr ⟨hne02, rfl⟩) (Or.inr ⟨hne23.symm, rfl⟩)
          (Or.inr ⟨hne01, rfl⟩) (Or.inr ⟨hne13.symm, rfl⟩)
          (gDge1_Bge1 i3 i2 hne03.symm hne02.symm hne23.symm) gD0_B1 (gDge2_B1 i3 hne03.symm hne13.symm)
      · exact deduce (3, i0) (1, i) (3, i2) (1, i1) (by simp [hne02]) (by simp [hi1])
          (Or.inr ⟨hi0.symm, rfl⟩) (Or.inr ⟨Ne.symm hi2, rfl⟩)
          (Or.inr ⟨hne01, rfl⟩) (Or.inr ⟨hne12.symm, rfl⟩)
          (gDge1_Bge1 i2 i hne02.symm hi0 (Ne.symm hi2)) gD0_B1 gD2_B1
  -- Rule 10: `(B_i, C_i)`, `(D_i, C_i)`, `(C_i, B_i)`, `(C_i, D_i)` for all `i ≥ 1`!
  have gBge1_C : ∀ i, i ≠ i0 → Good (1, i) (2, i) := fun i hi0 =>
    deduce (1, i) (2, i) (0, i0) (3, i0) (mk_ne_fst (by decide)) (mk_ne_fst (by decide))
      (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨hi0.symm, rfl⟩)
      (Or.inr ⟨hi0, rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩) (gA0_Cge1 i hi0) (gBge1_D0 i hi0) gA0_D0
  have gDge1_C : ∀ i, i ≠ i0 → Good (3, i) (2, i) := fun i hi0 =>
    deduce (3, i) (2, i) (0, i0) (1, i0) (mk_ne_fst (by decide)) (mk_ne_fst (by decide))
      (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inr ⟨hi0.symm, rfl⟩)
      (Or.inr ⟨hi0, rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩) (gA0_Cge1 i hi0) (gDge1_B0 i hi0) gA0_B0
  have gCge1_B : ∀ i, i ≠ i0 → Good (2, i) (1, i) := fun i hi0 => by
    by_cases hi2 : i = i2
    · subst hi2
      exact deduce (2, i2) (1, i2) (3, i1) (0, i1) (mk_ne_fst (by decide)) (mk_ne_fst (by decide))
        (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inr ⟨hne12, rfl⟩)
        (Or.inr ⟨hne12.symm, rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩)
        (gDge1_Bge1 i1 i2 hne01.symm hne02.symm hne12) (gCge2_A1 i2 hne02.symm hne12.symm) (gDge1_A i1 hne01.symm)
    · exact deduce (2, i) (1, i) (3, i2) (0, i2) (mk_ne_fst (by decide)) (mk_ne_fst (by decide))
        (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inr ⟨Ne.symm hi2, rfl⟩)
        (Or.inr ⟨hi2, rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩)
        (gDge1_Bge1 i2 i hne02.symm hi0 (Ne.symm hi2))
        (if hi1 : i = i1 then hi1 ▸ gC1_A2 else gCge2_Age1 i i2 hi0 hi1 hne02.symm (Ne.symm hi2))
        (gDge1_A i2 hne02.symm)
  have gCge1_D : ∀ i, i ≠ i0 → Good (2, i) (3, i) := fun i hi0 => by
    by_cases hi2 : i = i2
    · subst hi2
      exact deduce (2, i2) (3, i2) (1, i1) (0, i1) (mk_ne_fst (by decide)) (mk_ne_fst (by decide))
        (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨hne12, rfl⟩)
        (Or.inr ⟨hne12.symm, rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩)
        (gBge1_Dge1 i1 i2 hne01.symm hne02.symm hne12) (gCge2_A1 i2 hne02.symm hne12.symm) (gBge1_A i1 hne01.symm)
    · exact deduce (2, i) (3, i) (1, i2) (0, i2) (mk_ne_fst (by decide)) (mk_ne_fst (by decide))
        (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨Ne.symm hi2, rfl⟩)
        (Or.inr ⟨hi2, rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩)
        (gBge1_Dge1 i2 i hne02.symm hi0 (Ne.symm hi2))
        (if hi1 : i = i1 then hi1 ▸ gC1_A2 else gCge2_Age1 i i2 hi0 hi1 hne02.symm (Ne.symm hi2))
        (gBge1_A i2 hne02.symm)
  -- Rule 11: `(B0, A0)`, `(D0, A0)`, `(D0, C0)`!
  have gB0_A0 : Good (1, i0) (0, i0) :=
    deduce (1, i0) (0, i0) (2, i1) (3, i1) (mk_ne_fst (by decide)) (mk_ne_fst (by decide))
      (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inr ⟨hne01.symm, rfl⟩)
      (Or.inr ⟨hne01, rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩) gC1_A0 gB0_D1 (gCge1_D i1 hne01.symm)
  have gD0_A0 : Good (3, i0) (0, i0) :=
    deduce (3, i0) (0, i0) (2, i1) (1, i1) (mk_ne_fst (by decide)) (mk_ne_fst (by decide))
      (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨hne01.symm, rfl⟩)
      (Or.inr ⟨hne01, rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩) gC1_A0 gD0_B1 (gCge1_B i1 hne01.symm)
  have gD0_C0 : Good (3, i0) r :=
    deduce (3, i0) r (1, i0) (0, i0) (mk_ne_fst (by decide)) (mk_ne_fst (by decide))
      (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩)
      (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩) gB0_C0 gD0_A0 gB0_A0
  -- Rule 12: ALL `(A_i, *)` for `i ≥ 1` (`D_i`, `C_0`, `C_j`)!
  have gAge1_D : ∀ i, i ≠ i0 → Good (0, i) (3, i) := fun i hi0 =>
    deduce (0, i) (3, i) (2, i) (1, i) (mk_ne_fst (by decide)) (mk_ne_fst (by decide))
      (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩)
      (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩) (gCge1_D i hi0) (gAge1_B i hi0) (gCge1_B i hi0)
  have gAge1_C0 : ∀ i, i ≠ i0 → Good (0, i) r := fun i hi0 =>
    deduce (0, i) r (3, i0) (1, i) (mk_ne_fst (by decide)) (mk_ne_fst (by decide))
      (Or.inr ⟨hi0, rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩)
      (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨hi0.symm, rfl⟩) gD0_C0 (gAge1_B i hi0) (gD0_Bge1 i hi0)
  have gAge1_Cge1 : ∀ i j, i ≠ i0 → j ≠ i0 → i ≠ j → Good (0, i) (2, j) := fun i j hi0 hj0 hij =>
    deduce (0, i) (2, j) (3, j) (1, i) (mk_ne_fst (by decide)) (mk_ne_fst (by decide))
      (Or.inr ⟨hij, rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩)
      (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨hij.symm, rfl⟩)
      (gDge1_C j hj0) (gAge1_B i hi0) (gDge1_Bge1 j i hj0 hi0 hij.symm)
  -- Assemble ALL `4m(m+1)` edges!
  refine ⟨α, τ, hα_add, hα0, hτ0, ?_⟩
  rintro ⟨vb, vi⟩ ⟨ub, ui⟩ hadj s
  have hadj' := hadj
  fin_cases vb <;> fin_cases ub <;>
    rcases hadj' with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;> simp at h1
  · -- `A_i - B_i`
    dsimp only at h2; subst h2; by_cases hi0 : vi = i0
    · subst hi0; exact gA0_B0 _ s
    · exact gAge1_B vi hi0 _ s
  · -- `A_i - C_j` (`i ≠ j`)
    dsimp only at h2; by_cases hi0 : vi = i0
    · subst hi0; exact gA0_Cge1 ui (Ne.symm h2) _ s
    · by_cases hj0 : ui = i0
      · subst hj0; exact gAge1_C0 vi hi0 _ s
      · exact gAge1_Cge1 vi ui hi0 hj0 h2 _ s
  · -- `A_i - D_i`
    dsimp only at h2; subst h2; by_cases hi0 : vi = i0
    · subst hi0; exact gA0_D0 _ s
    · exact gAge1_D vi hi0 _ s
  · -- `B_i - A_i`
    dsimp only at h2; subst h2; by_cases hi0 : vi = i0
    · subst hi0; exact gB0_A0 _ s
    · exact gBge1_A vi hi0 _ s
  · -- `B_i - C_i`
    dsimp only at h2; subst h2; by_cases hi0 : vi = i0
    · subst hi0; exact gB0_C0 _ s
    · exact gBge1_C vi hi0 _ s
  · -- `B_i - D_j` (`i ≠ j`)
    dsimp only at h2; by_cases hi0 : vi = i0
    · subst hi0; exact gB0_Dge1 ui (Ne.symm h2) _ s
    · by_cases hj0 : ui = i0
      · subst hj0; exact gBge1_D0 vi hi0 _ s
      · exact gBge1_Dge1 vi ui hi0 hj0 h2 _ s
  · -- `C_i - A_j` (`i ≠ j`)
    dsimp only at h2; by_cases hi0 : vi = i0
    · subst hi0; exact gC0_Age1 ui (Ne.symm h2) _ s
    · by_cases hj0 : ui = i0
      · subst hj0; exact gCge1_A0 vi hi0 _ s
      · by_cases hi1 : vi = i1
        · subst hi1; exact gC1_Age2 ui hj0 (Ne.symm h2) _ s
        · exact gCge2_Age1 vi ui hi0 hi1 hj0 (Ne.symm h2) _ s
  · -- `C_i - B_i`
    dsimp only at h2; subst h2; by_cases hi0 : vi = i0
    · subst hi0; exact gC0_B0 _ s
    · exact gCge1_B vi hi0 _ s
  · -- `C_i - D_i`
    dsimp only at h2; subst h2; by_cases hi0 : vi = i0
    · subst hi0; exact gC0_D0 _ s
    · exact gCge1_D vi hi0 _ s
  · -- `D_i - A_i`
    dsimp only at h2; subst h2; by_cases hi0 : vi = i0
    · subst hi0; exact gD0_A0 _ s
    · exact gDge1_A vi hi0 _ s
  · -- `D_i - B_j` (`i ≠ j`)
    dsimp only at h2; by_cases hi0 : vi = i0
    · subst hi0; exact gD0_Bge1 ui (Ne.symm h2) _ s
    · by_cases hj0 : ui = i0
      · subst hj0; exact gDge1_B0 vi hi0 _ s
      · exact gDge1_Bge1 vi ui hi0 hj0 h2 _ s
  · -- `D_i - C_i`
    dsimp only at h2; subst h2; by_cases hi0 : vi = i0
    · subst hi0; exact gD0_C0 _ s
    · exact gDge1_C vi hi0 _ s

/-- **5-Line `Φ_v = id` Elimination on `F_{C0}` (`m ≥ 5`):**
If `C'` (`|C'| = |G|^{3m - 2}`) satisfies `Φ v (y v) = ∑_{u ~ v} y u` in an abelian group `G`
with bijections `Φ v : G ≃ G` fixing `0`, then `Φ v t = t` for EVERY `v ∈ V(Γ_m)` and EVERY `t : G`! -/
theorem gammaM_phi_eq_id (m : ℕ) (hm : 5 ≤ m)
    (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (C' : Finset ((Fin 4 × Fin m) → G))
    (hopt : C'.card = (Fintype.card G) ^ (3 * m - 2))
    (Φ : (Fin 4 × Fin m) → (G ≃ G))
    (hΦ0 : ∀ v, Φ v 0 = 0)
    (hEq : ∀ y ∈ C', ∀ v : Fin 4 × Fin m, Φ v (y v) = ∑ u ∈ (gammaM m).neighborFinset v, y u) :
    ∀ (v : Fin 4 × Fin m) (t : G), Φ v t = t := by
  classical
  -- First prove `Φ (2, i1) t = t` for ANY `(C', Φ)` satisfying the hypotheses, then apply to pullbacks!
  have hcanon : ∀ (C₁ : Finset ((Fin 4 × Fin m) → G)) (hopt₁ : C₁.card = (Fintype.card G) ^ (3 * m - 2))
      (Φ₁ : (Fin 4 × Fin m) → (G ≃ G)) (hΦ₁0 : ∀ v, Φ₁ v 0 = 0)
      (hEq₁ : ∀ y ∈ C₁, ∀ v, Φ₁ v (y v) = ∑ u ∈ (gammaM m).neighborFinset v, y u)
      (t : G), Φ₁ (2, ⟨1, by omega⟩) t = t := by
    intro C₁ hopt₁ Φ₁ hΦ₁0 hEq₁ t
    let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩; let i2 : Fin m := ⟨2, by omega⟩
    have hrec₁ : IsRecoverableCode (gammaM m) C₁ := by
      intro v y₁ hy₁ y₂ hy₂ hnbr
      apply (Φ₁ v).injective
      rw [hEq₁ y₁ hy₁ v, hEq₁ y₂ hy₂ v]
      exact Finset.sum_congr rfl fun u hu =>
        hnbr u ((gammaM m).symm.symm _ _ (((gammaM m).mem_neighborFinset v u).mp hu))
    let f₁ : ∀ v, ({u // u ∈ (gammaM m).neighborFinset v} → G) → G :=
      fun v x => (Φ₁ v).symm (∑ u : {u // u ∈ (gammaM m).neighborFinset v}, x u)
    have hf₁_q : ∀ v, IsQuasigroupOp (f₁ v) := by
      intro v u ctx
      have hcomp : (fun a => f₁ v (Function.update ctx u a)) =
          (Φ₁ v).symm ∘ (fun a => a + ∑ w ∈ Finset.univ.erase u, ctx w) := by
        funext a; dsimp only [f₁, Function.comp_apply]; congr 1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), Function.update_self]
        congr 1; exact Finset.sum_congr rfl fun w hw => Function.update_of_ne (Finset.mem_erase.mp hw).1 _ _
      rw [hcomp]
      exact (Φ₁ v).symm.bijective.comp (Equiv.addRight (∑ w ∈ Finset.univ.erase u, ctx w)).bijective
    have hf₁_code : ∀ y ∈ C₁, ∀ v, f₁ v (fun u => y u.1) = y v := by
      intro y hy v; dsimp only [f₁]
      rw [Equiv.symm_apply_eq, hEq₁ y hy v]
      exact Finset.sum_coe_sort ((gammaM m).neighborFinset v) y
    have hbij := frame_bijective_of_quasigroup_closure m C₁ hrec₁ hopt₁ f₁ hf₁_q hf₁_code
      (gammaM_FC0 m) (gammaM_FC0_card m (by omega)) (gammaM_FC0_close m (by omega))
    -- Pick the unique `y ∈ C₁` with `y (1, i1) = t` and `y x = 0` on `FC0 \ {(1, i1)}`!
    obtain ⟨⟨y, hy⟩, hy_spec⟩ := hbij.2 (fun z => if z.1 = (1, i1) then t else 0)
    have hyF : ∀ z (hz : z ∈ gammaM_FC0 m), y z = if z = (1, i1) then t else 0 :=
      fun z hz => congrFun hy_spec ⟨z, hz⟩
    have hyA : ∀ j : Fin m, y (0, j) = 0 := fun j => by
      rw [hyF (0, j) (by simp [gammaM_FC0])]; simp
    have hyB : ∀ j : Fin m, 1 ≤ j.val → y (1, j) = if j = i1 then t else 0 := fun j hj => by
      rw [hyF (1, j) (by simp [gammaM_FC0, hj])]; simp [Prod.mk.injEq]
    have hyD : ∀ j : Fin m, 1 ≤ j.val → y (3, j) = 0 := fun j hj => by
      rw [hyF (3, j) (by simp [gammaM_FC0, hj])]; simp
    -- Step 1: For all `j ≥ 2`, `y (2, j) = 0`!
    have hyC_ge2 : ∀ j : Fin m, 2 ≤ j.val → y (2, j) = 0 := fun j hj => by
      apply (Φ₁ (2, j)).injective
      rw [hΦ₁0, hEq₁ y hy (2, j)]
      refine Finset.sum_eq_zero fun u hu => ?_
      rcases u with ⟨ub, ui⟩
      have hadj := ((gammaM m).mem_neighborFinset (2, j) (ub, ui)).mp hu
      fin_cases ub <;> rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;> simp at h1
      · exact hyA ui
      · dsimp only at h2; subst h2; change y (1, j) = 0; rw [hyB j (by omega)]; simp [show j ≠ i1 from fun h => by subst h; dsimp [i1] at hj; omega]
      · dsimp only at h2; subst h2; exact hyD j (by omega)
    -- Step 2: At `C1`: `Φ₁ (2, i1) (y (2, i1)) = t`!
    have hC1 : Φ₁ (2, i1) (y (2, i1)) = t := by
      rw [hEq₁ y hy (2, i1)]
      have hB1N : (1, i1) ∈ (gammaM m).neighborFinset (2, i1) := by
        rw [SimpleGraph.mem_neighborFinset]; exact Or.inl ⟨rfl, Or.inr rfl⟩
      rw [← Finset.add_sum_erase _ _ hB1N, hyB i1 (by dsimp [i1]; omega), ite_eq_left rfl]
      have hrest : ∑ u ∈ ((gammaM m).neighborFinset (2, i1)).erase (1, i1), y u = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        rcases u with ⟨ub, ui⟩
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hu
        fin_cases ub <;> rcases hu.2 with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;> simp at h1
        · exact hyA ui
        · subst h2; exact absurd rfl hu.1
        · subst h2; exact hyD i1 (by dsimp [i1]; omega)
      rw [hrest, add_zero]
    -- Step 3: At `A1`: `0 = t + y (2, i0)` => `y (2, i0) = -t`!
    have hC0 : y (2, i0) = -t := by
      have hA1 := hEq₁ y hy (0, i1)
      rw [hyA i1, hΦ₁0] at hA1
      have hB1N : (1, i1) ∈ (gammaM m).neighborFinset (0, i1) := by
        rw [SimpleGraph.mem_neighborFinset]; exact Or.inl ⟨rfl, Or.inl rfl⟩
      have hC0N : (2, i0) ∈ ((gammaM m).neighborFinset (0, i1)).erase (1, i1) := by
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        exact ⟨mk_ne_fst (by decide), Or.inr ⟨by simp [i0, i1, Fin.ext_iff], rfl⟩⟩
      rw [← Finset.add_sum_erase _ _ hB1N, ← Finset.add_sum_erase _ _ hC0N,
          hyB i1 (by dsimp [i1]; omega), ite_eq_left rfl] at hA1
      have hrest : ∑ u ∈ (((gammaM m).neighborFinset (0, i1)).erase (1, i1)).erase (2, i0), y u = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        rcases u with ⟨ub, ui⟩
        rw [Finset.mem_erase, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hu
        fin_cases ub <;> rcases hu.2.2 with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;> simp at h1
        · subst h2; exact absurd rfl hu.2.1
        · exact hyC_ge2 ui (by
            have h0 : ui ≠ i0 := fun h => hu.1 (Prod.ext rfl h)
            have h1' : ui ≠ i1 := Ne.symm h2
            simp [i0, i1, Fin.ext_iff] at h0 h1'; omega)
        · subst h2; exact hyD i1 (by dsimp [i1]; omega)
      rw [hrest, add_zero] at hA1
      exact eq_neg_of_add_eq_zero_right hA1.symm
    -- Step 4: At `A2`: `0 = y (2, i0) + y (2, i1) = -t + y (2, i1)` => `y (2, i1) = t`!
    have hyC1 : y (2, i1) = t := by
      have hA2 := hEq₁ y hy (0, i2)
      rw [hyA i2, hΦ₁0] at hA2
      have hC0N : (2, i0) ∈ (gammaM m).neighborFinset (0, i2) := by
        rw [SimpleGraph.mem_neighborFinset]; exact Or.inr ⟨by simp [i0, i2, Fin.ext_iff], rfl⟩
      have hC1N : (2, i1) ∈ ((gammaM m).neighborFinset (0, i2)).erase (2, i0) := by
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        exact ⟨by simp [i0, i1, Fin.ext_iff], Or.inr ⟨by simp [i1, i2, Fin.ext_iff], rfl⟩⟩
      rw [← Finset.add_sum_erase _ _ hC0N, ← Finset.add_sum_erase _ _ hC1N, hC0] at hA2
      have hrest : ∑ u ∈ (((gammaM m).neighborFinset (0, i2)).erase (2, i0)).erase (2, i1), y u = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        rcases u with ⟨ub, ui⟩
        rw [Finset.mem_erase, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hu
        fin_cases ub <;> rcases hu.2.2 with ⟨h2, h1 | h1⟩ | ⟨h2, h1⟩ <;> simp at h1
        · dsimp only at h2; subst h2; change y (1, i2) = 0; rw [hyB i2 (by dsimp [i2]; omega)]; simp [i1, i2, Fin.ext_iff]
        · exact hyC_ge2 ui (by
            have h0 : ui ≠ i0 := fun h => hu.2.1 (Prod.ext rfl h)
            have h1' : ui ≠ i1 := fun h => hu.1 (Prod.ext rfl h)
            simp [i0, i1, Fin.ext_iff] at h0 h1'; omega)
        · dsimp only at h2; subst h2; exact hyD i2 (by dsimp [i2]; omega)
      rw [hrest, add_zero] at hA2
      calc y (2, i1) = t + (-t + y (2, i1)) := by abel
        _ = t + 0 := by rw [← hA2]
        _ = t := add_zero t
    rwa [hyC1] at hC1
  -- Transport to ANY vertex `v = (vb, vi)` via automorphism `φ` mapping `(2, i1) ↦ (vb, vi)`!
  rintro ⟨vb, vi⟩ t
  let i1 : Fin m := ⟨1, by omega⟩
  let φ := (gammaMPerm m (Equiv.swap i1 vi)).trans (gammaMRot m (vb - 2))
  have hφ : IsGammaMAut m φ := isGammaMAut_trans (gammaMPerm_isAut m _) (gammaMRot_isAut m _)
  have hφv : φ (2, i1) = (vb, vi) :=
    Prod.ext (by change 2 + (vb - 2) = vb; fin_cases vb <;> rfl) (Equiv.swap_apply_left i1 vi)
  have hrec : IsRecoverableCode (gammaM m) C' := by
    intro v y₁ hy₁ y₂ hy₂ hnbr
    apply (Φ v).injective
    rw [hEq y₁ hy₁ v, hEq y₂ hy₂ v]
    exact Finset.sum_congr rfl fun u hu =>
      hnbr u ((gammaM m).symm.symm _ _ (((gammaM m).mem_neighborFinset v u).mp hu))
  obtain ⟨_, hcard'⟩ := pullCode_spec hφ hrec
  have hEq' : ∀ y ∈ pullCode φ C', ∀ z, Φ (φ z) (y z) = ∑ u ∈ (gammaM m).neighborFinset z, y u := by
    intro y hy z
    rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
    rw [hEq d hd (φ z), gammaMAut_neighborFinset hφ z,
        Finset.sum_image (fun _ _ _ _ h => φ.injective h)]
  have h := hcanon (pullCode φ C') (hcard'.trans hopt) (fun z => Φ (φ z)) (fun z => hΦ0 (φ z)) hEq' t
  rwa [hφv] at h

/-! ## Section 5: Main Theorems — Global Abelian Rigidity (`m ≥ 4`) & Prime-Alphabet Separation (`m ≥ 5`) -/

/-- **Main Theorem 1 (Global Abelian Rigidity of `Γ_m`, ALL `m ≥ 4`):**
Every optimal recoverable code `C ⊆ (V(Γ_m) → S)` of size `|S|^{3m - 2}` (linear or nonlinear,
over ANY finite alphabet `S` with `|S| ≥ 1`) is coordinatewise bijectively equivalent to the
neighbor-sum abelian group code `C_G(Γ_m)` for some finite abelian group structure `G` on `S`
whose exponent divides `m - 4`: `∀ x : S, ((m : ℤ) - 4) • x = 0`! -/
theorem gammaM_optimal_code_abelian_rigidity (m : ℕ) (hm : 4 ≤ m)
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (C : Finset ((Fin 4 × Fin m) → S))
    (hrec : IsRecoverableCode (gammaM m) C)
    (hopt : C.card = (Fintype.card S) ^ (3 * m - 2)) :
    ∃ (inst : AddCommGroup S) (π : (Fin 4 × Fin m) → (S ≃ S)),
      (∀ x : S, inst.zsmul ((m : ℤ) - 4) x = @Zero.zero S inst.toZero) ∧
      ∀ c : (Fin 4 × Fin m) → S, c ∈ C ↔
        (fun v => π v (c v)) ∈ @gammaMGroupCode m S inst _ _ := by
  classical
  by_cases hm4 : m = 4
  · -- `m = 4`: transport via `gammaM4_iso_clebsch` to `clebsch_optimal_code_abelian_rigidity`!
    subst hm4
    let e : (Fin 4 × Fin 4) ≃ Fin 16 := Equiv.ofBijective gammaM4ToClebsch gammaM4_iso_clebsch.1
    have hadj_e : ∀ x y, (gammaM 4).Adj x y ↔ clebschAdj (e x) (e y) := gammaM4_iso_clebsch.2
    let mapC : ((Fin 4 × Fin 4) → S) → (Fin 16 → S) := fun c w => c (e.symm w)
    have hmap_inj : Function.Injective mapC := fun c₁ c₂ h => funext fun x => by
      have := congrFun h (e x); simpa [mapC] using this
    let Ccl : Finset (Fin 16 → S) := C.image mapC
    have hCcl_card : Ccl.card = (Fintype.card S) ^ 10 := by
      rw [Finset.card_image_of_injective _ hmap_inj, hopt]
    have hCcl_rec : ∀ x : Fin 16, ∀ c₁ ∈ Ccl, ∀ c₂ ∈ Ccl,
        (∀ y : Fin 16, clebschAdj y x → c₁ y = c₂ y) → c₁ x = c₂ x := by
      intro x c₁ hc₁ c₂ hc₂ hnbr
      rcases Finset.mem_image.mp hc₁ with ⟨d₁, hd₁, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨d₂, hd₂, rfl⟩
      refine hrec (e.symm x) d₁ hd₁ d₂ hd₂ fun u hu => ?_
      have hcl : clebschAdj (e u) x := by
        have := (hadj_e u (e.symm x)).mp hu; rwa [e.apply_symm_apply] at this
      have := hnbr (e u) hcl; simpa [mapC] using this
    obtain ⟨inst, πcl, hiff⟩ := clebsch_optimal_code_abelian_rigidity Ccl hCcl_rec hCcl_card
    let _ : AddCommGroup S := inst
    refine ⟨inst, fun v => πcl (e v), fun x => by change ((0 : ℤ) • x) = 0; exact zero_zsmul x, fun c => ?_⟩
    have hc_mem : c ∈ C ↔ mapC c ∈ Ccl :=
      ⟨fun h => Finset.mem_image_of_mem _ h, fun h => by
        rcases Finset.mem_image.mp h with ⟨d, hd, heq⟩; rwa [← hmap_inj heq]⟩
    rw [hc_mem, hiff]
    simp only [clebschGroupCode, gammaMGroupCode, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h v
      have hv := h (e v)
      simp only [mapC, e.symm_apply_apply] at hv
      rw [hv]
      symm
      refine Finset.sum_bij (fun u _ => e u)
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hadj_e u v).mp ((gammaM 4).symm.symm _ _ (((gammaM 4).mem_neighborFinset v u).mp hu))⟩)
        (fun _ _ _ _ heq => e.injective heq)
        (fun w hw => ⟨e.symm w, ((gammaM 4).mem_neighborFinset v _).mpr ((gammaM 4).symm.symm _ _
          ((hadj_e (e.symm w) v).mpr (by simpa using (Finset.mem_filter.mp hw).2))), e.apply_symm_apply w⟩)
        (fun u _ => by simp)
    · intro h w
      have hw := h (e.symm w)
      simp only [mapC, e.apply_symm_apply] at hw ⊢
      rw [hw]
      refine Finset.sum_bij (fun u _ => e u)
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by have := (hadj_e u (e.symm w)).mp ((gammaM 4).symm.symm _ _ (((gammaM 4).mem_neighborFinset (e.symm w) u).mp hu))
             rwa [e.apply_symm_apply] at this⟩)
        (fun _ _ _ _ heq => e.injective heq)
        (fun y hy => ⟨e.symm y, ((gammaM 4).mem_neighborFinset (e.symm w) _).mpr ((gammaM 4).symm.symm _ _
          ((hadj_e (e.symm y) (e.symm w)).mpr (by simpa using (Finset.mem_filter.mp hy).2))), e.apply_symm_apply y⟩)
        (fun u _ => by simp)
  · -- `m ≥ 5`: Full rigidity pipeline!
    have hm5 : 5 ≤ m := by omega
    obtain ⟨f, hf_q, hf_code, hsurj_N⟩ := gammaM_optimal_code_is_quasigroup m hm5 C hrec hopt
    have hC_pos : 0 < C.card := by rw [hopt]; have := Fintype.card_pos (α := S); positivity
    obtain ⟨c0, hc0⟩ := Finset.card_pos.mp hC_pos
    obtain ⟨G, B, hG0, hB0, hsum⟩ :=
      gammaM_local_abelian_law m hm5 C hrec hopt f hf_q hf_code hsurj_N c0 hc0
    have hsq := gammaM_square_law m hm5 C hrec hopt f hf_q hf_code c0 hc0 G B hG0 hB0 hsum
    obtain ⟨α, τ, hα_add, hα0, hτ0, hcoc⟩ :=
      gammaM_cocycle_trivialization m hm5 c0 G B hG0 hB0 hsq
    let r : Fin 4 × Fin m := (2, ⟨0, by omega⟩)
    let instG : AddCommGroup S := G r
    let : AddCommGroup S := instG
    -- Map `C` into `C'` via `y v = τ v (c v)` and define `Φ v := (τ v).symm.trans (α v)`!
    let mapτ : ((Fin 4 × Fin m) → S) → ((Fin 4 × Fin m) → S) := fun c v => τ v (c v)
    have hmapτ_inj : Function.Injective mapτ := fun c₁ c₂ h =>
      funext fun v => (τ v).injective (congrFun h v)
    let C' : Finset ((Fin 4 × Fin m) → S) := C.image mapτ
    have hC'_card : C'.card = (Fintype.card S) ^ (3 * m - 2) := by
      rw [Finset.card_image_of_injective _ hmapτ_inj, hopt]
    let Φ : (Fin 4 × Fin m) → (S ≃ S) := fun v => (τ v).symm.trans (α v)
    have hΦ0 : ∀ v, Φ v 0 = 0 := fun v => by
      change α v ((τ v).symm (@Zero.zero S instG.toZero)) = @Zero.zero S instG.toZero
      rw [hG0 r]
      have hinv : (τ v).symm (c0 r) = c0 v := (Equiv.symm_apply_eq _).mpr (hτ0 v).symm
      rw [hinv, hα0 v]
    have hEq : ∀ y ∈ C', ∀ v : Fin 4 × Fin m, Φ v (y v) = ∑ u ∈ (gammaM m).neighborFinset v, y u := by
      intro y hy v
      rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
      dsimp only [Φ, mapτ, Equiv.trans_apply]
      rw [Equiv.symm_apply_apply, hsum c hc v]
      -- Push additive homomorphism `α v : G v →+ G r` through `Finset.sum`!
      have hα_sum : ∀ (s : Finset {u // u ∈ (gammaM m).neighborFinset v})
          (g : {u // u ∈ (gammaM m).neighborFinset v} → S),
          α v (@Finset.sum _ S (G v).toAddCommMonoid s g) = ∑ u ∈ s, α v (g u) := by
        intro s g
        induction s using Finset.induction with
        | empty =>
          change α v (@Zero.zero S (G v).toZero) = @Zero.zero S instG.toZero
          rw [hG0 v, hG0 r, hα0 v]
        | @insert a s' ha ih =>
          have hstep : @Finset.sum _ S (G v).toAddCommMonoid (insert a s') g =
              @HAdd.hAdd S S S (@instHAdd S (G v).toAdd) (g a) (@Finset.sum _ S (G v).toAddCommMonoid s' g) := by
            let : AddCommGroup S := G v
            exact Finset.sum_insert ha
          rw [hstep, hα_add v, ih, Finset.sum_insert ha]
      rw [hα_sum]
      have hterm : ∑ u ∈ ((gammaM m).neighborFinset v).attach,
            α v (B v u.1 (((gammaM m).mem_neighborFinset v u.1).mp u.2) (c u.1)) =
          ∑ u ∈ ((gammaM m).neighborFinset v).attach, τ u.1 (c u.1) :=
        Finset.sum_congr rfl fun u _ => hcoc v u.1 _ (c u.1)
      rw [hterm, Finset.sum_attach ((gammaM m).neighborFinset v) (fun u => τ u (c u))]
    have hΦ_id := gammaM_phi_eq_id m hm5 S C' hC'_card Φ hΦ0 hEq
    -- Therefore `C' ⊆ gammaMGroupCode m S`!
    have hsub : C' ⊆ @gammaMGroupCode m S instG _ _ := by
      intro y hy
      rw [gammaMGroupCode, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun v => ?_⟩
      have := hEq y hy v
      rwa [hΦ_id v (y v)] at this
    -- Compare cardinalities: `|S|^{3m - 2} = |C'| ≤ |C_G(Γ_m)| = |G[m - 4]| · |S|^{3m - 3} ≤ |S|^{3m - 2}`!
    have hle_card : C'.card ≤ (@gammaMGroupCode m S instG _ _).card := Finset.card_le_card hsub
    have hexact := gammaMGroupCode_card_exact m (by omega) S
    have htor_le : Fintype.card {s : S // ((m : ℤ) - 4) • s = 0} ≤ Fintype.card S :=
      Fintype.card_subtype_le _
    have hS_pos : 0 < Fintype.card S := Fintype.card_pos
    have htor_eq : Fintype.card {s : S // ((m : ℤ) - 4) • s = 0} = Fintype.card S := by
      apply le_antisymm htor_le
      have hpow : (Fintype.card S) ^ (3 * m - 2) = Fintype.card S * (Fintype.card S) ^ (3 * m - 3) := by
        rw [← pow_succ']; congr 1; omega
      rw [hC'_card, hpow, hexact] at hle_card
      exact Nat.le_of_mul_le_mul_right hle_card (Nat.pow_pos hS_pos)
    have hall_tor : ∀ x : S, ((m : ℤ) - 4) • x = 0 := by
      have hfin : (Finset.univ.filter (fun s : S => ((m : ℤ) - 4) • s = 0)).card = (Finset.univ : Finset S).card := by
        rw [Finset.card_univ, ← Fintype.card_subtype]; exact htor_eq
      have heq_univ := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hfin.ge
      intro x
      have hx : x ∈ Finset.univ.filter (fun s : S => ((m : ℤ) - 4) • s = 0) := by
        rw [heq_univ]; exact Finset.mem_univ x
      exact (Finset.mem_filter.mp hx).2
    have hC'_eq : C' = @gammaMGroupCode m S instG _ _ := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [hexact, htor_eq, hC'_card, ← pow_succ']
      exact le_of_eq (congrArg (Fintype.card S ^ ·) (by omega))
    refine ⟨instG, τ, fun x => hall_tor x, fun c => ?_⟩
    · rw [← hC'_eq]
      exact ⟨fun h => Finset.mem_image_of_mem _ h, fun h => by
        rcases Finset.mem_image.mp h with ⟨d, hd, heq⟩; rwa [← hmapτ_inj heq]⟩

/-- **Main Theorem 2 (Exact Prime-Alphabet Characterization on `Γ_m`, ALL `m ≥ 5`):**
For every `m ≥ 5` and every nonempty finite alphabet `S`, an optimal recoverable code of size
`|S|^{3m - 2}` exists on `Γ_m` (linear or nonlinear!) **if and only if** every prime divisor `p`
of `|S|` divides `m - 4`:
`M_q(Γ_m) = q^{3m - 2} ↔ rad(q) ∣ (m - 4)`. -/
theorem gammaM_optimal_iff_rad_dvd (m : ℕ) (hm : 5 ≤ m)
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] :
    (∃ C : Finset ((Fin 4 × Fin m) → S),
      IsRecoverableCode (gammaM m) C ∧ C.card = (Fintype.card S) ^ (3 * m - 2)) ↔
    (∀ p : ℕ, p.Prime → p ∣ Fintype.card S → p ∣ (m - 4)) := by
  constructor
  · rintro ⟨C, hrec, hopt⟩ p hp hdvd
    obtain ⟨inst, _, htor, _⟩ := gammaM_optimal_code_abelian_rigidity m (by omega) C hrec hopt
    let : AddCommGroup S := inst
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card (G := S) p hdvd
    have hnsmul : (m - 4) • x = 0 := by
      have h1 := htor x
      have hcast : ((m - 4 : ℕ) : ℤ) = (m : ℤ) - 4 := by omega
      change ((m : ℤ) - 4) • x = 0 at h1
      rw [← hcast, natCast_zsmul] at h1
      exact h1
    have hdvd_ord : addOrderOf x ∣ (m - 4) := addOrderOf_dvd_of_nsmul_eq_zero hnsmul
    rwa [hx] at hdvd_ord
  · intro hrad
    exact gammaM_exact_attainment m (by omega) (Or.inr hrad)

/-- **Corollary A (`Γ_6` — Binary Strictly Beats Ternary, Nonlinear):**
On `Γ_6` (`24` vertices, `7`-regular, triangle-free), `M_2(Γ_6) = 2^{16}` (`gn_2 = 16`),
while EVERY recoverable ternary code has `|C| < 3^{16}` (`gn_3 < 16`). -/
theorem gamma6_binary_beats_ternary :
    (∃ C : Finset ((Fin 4 × Fin 6) → Fin 2), IsRecoverableCode (gammaM 6) C ∧ C.card = 2 ^ 16) ∧
    (∀ C : Finset ((Fin 4 × Fin 6) → Fin 3), IsRecoverableCode (gammaM 6) C → C.card < 3 ^ 16) := by
  refine ⟨?_, ?_⟩
  · have h := (gammaM_optimal_iff_rad_dvd 6 (by omega) (S := Fin 2)).mpr (fun p hp hdvd => by
      rw [Fintype.card_fin] at hdvd
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd
      subst hp2; decide)
    simpa [Fintype.card_fin] using h
  · intro C hrec
    have hle := gammaM_upper_bound 6 (by omega) C hrec
    simp only [Fintype.card_fin] at hle
    refine lt_of_le_of_ne hle fun heq => ?_
    have hrad := (gammaM_optimal_iff_rad_dvd 6 (by omega) (S := Fin 3)).mp ⟨C, hrec, by simpa using heq⟩
    have h3 : 3 ∣ (6 - 4) := hrad 3 Nat.prime_three (by simp [Fintype.card_fin])
    exact absurd h3 (by decide)

/-- **Corollary B (`Γ_7` — Ternary Strictly Beats Binary, Nonlinear):**
On `Γ_7` (`28` vertices, `8`-regular, triangle-free), `M_3(Γ_7) = 3^{19}` (`gn_3 = 19`),
while EVERY recoverable binary code has `|C| < 2^{19}` (`gn_2 < 19`). -/
theorem gamma7_ternary_beats_binary :
    (∃ C : Finset ((Fin 4 × Fin 7) → Fin 3), IsRecoverableCode (gammaM 7) C ∧ C.card = 3 ^ 19) ∧
    (∀ C : Finset ((Fin 4 × Fin 7) → Fin 2), IsRecoverableCode (gammaM 7) C → C.card < 2 ^ 19) := by
  refine ⟨?_, ?_⟩
  · have h := (gammaM_optimal_iff_rad_dvd 7 (by omega) (S := Fin 3)).mpr (fun p hp hdvd => by
      rw [Fintype.card_fin] at hdvd
      have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd
      subst hp3; decide)
    simpa [Fintype.card_fin] using h
  · intro C hrec
    have hle := gammaM_upper_bound 7 (by omega) C hrec
    simp only [Fintype.card_fin] at hle
    refine lt_of_le_of_ne hle fun heq => ?_
    have hrad := (gammaM_optimal_iff_rad_dvd 7 (by omega) (S := Fin 2)).mp ⟨C, hrec, by simpa using heq⟩
    have h2 : 2 ∣ (7 - 4) := hrad 2 Nat.prime_two (by simp [Fintype.card_fin])
    exact absurd h2 (by decide)

/-- **Corollary C (`Γ_5` — Strict Gap Below `3m - 2 = 13` for EVERY Finite Alphabet `q ≥ 2`):**
On `Γ_5` (`20` vertices, `6`-regular, triangle-free), Theorem 2.1 gives `|C| ≤ q^{13}`, yet NO
recoverable code (linear or nonlinear!) attains `q^{13}` over ANY finite alphabet of size `q ≥ 2`! -/
theorem gamma5_never_attains_13 {S : Type*} [Fintype S] [DecidableEq S]
    (hS : 2 ≤ Fintype.card S) (C : Finset ((Fin 4 × Fin 5) → S))
    (hrec : IsRecoverableCode (gammaM 5) C) :
    C.card < (Fintype.card S) ^ 13 := by
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  have hle := gammaM_upper_bound 5 (by omega) C hrec
  refine lt_of_le_of_ne hle fun heq => ?_
  have hrad := (gammaM_optimal_iff_rad_dvd 5 (by omega) (S := S)).mp ⟨C, hrec, heq⟩
  let p := (Fintype.card S).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ 1 := hrad p hp (Nat.minFac_dvd _)
  exact absurd (Nat.dvd_one.mp hdvd) hp.ne_one

/-- **Corollary D (Prescribing an Arbitrary Finite Optimal Prime Set `P`):**
For EVERY finite set of primes `P : Finset ℕ`, set `m := 4 + ∏ p ∈ P, p` (so `m ≥ 5`).
Then for EVERY prime `q`, `Γ_m` attains its exact polymatroid capacity `q^{3m - 2}` over
`ZMod q` (even among arbitrary nonlinear codes!) **if and only if** `q ∈ P`! -/
theorem gammaM_prescribed_prime_set (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    let m := 4 + ∏ p ∈ P, p
    5 ≤ m ∧ ∀ q : ℕ, q.Prime →
      ((∃ C : Finset ((Fin 4 × Fin m) → Fin q),
        IsRecoverableCode (gammaM m) C ∧ C.card = q ^ (3 * m - 2)) ↔ q ∈ P) := by
  intro m
  have hprod_pos : 1 ≤ ∏ p ∈ P, p :=
    Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).ne_zero)
  refine ⟨by omega, fun q hq => ?_⟩
  have : Nonempty (Fin q) := ⟨⟨0, hq.pos⟩⟩
  rw [show q ^ (3 * m - 2) = (Fintype.card (Fin q)) ^ (3 * m - 2) by simp,
      gammaM_optimal_iff_rad_dvd m (by omega)]
  have hm4 : m - 4 = ∏ p ∈ P, p := by dsimp [m]; omega
  rw [hm4]
  constructor
  · intro hrad
    have hq_dvd : q ∣ ∏ p ∈ P, p := hrad q hq (by simp [Fintype.card_fin])
    have hdvd_mem : ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) → q ∣ ∏ p ∈ Q, p → q ∈ Q := by
      intro Q
      induction Q using Finset.induction with
      | empty => intro _ h1; exact absurd (Nat.dvd_one.mp (by simpa using h1)) hq.ne_one
      | @insert a Q' ha ih =>
        intro hQ' hd
        rw [Finset.prod_insert ha] at hd
        rcases hq.dvd_mul.mp hd with hqa | hqQ
        · have heq : q = a := (Nat.prime_dvd_prime_iff_eq hq (hQ' a (Finset.mem_insert_self a Q'))).mp hqa
          exact heq ▸ Finset.mem_insert_self a Q'
        · exact Finset.mem_insert_of_mem (ih (fun p hp => hQ' p (Finset.mem_insert_of_mem hp)) hqQ)
    exact hdvd_mem P hP hq_dvd
  · intro hqP p hp hdvd
    rw [Fintype.card_fin] at hdvd
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd
    subst heq
    exact Finset.dvd_prod_of_mem _ hqP

end GuessingNumbers
