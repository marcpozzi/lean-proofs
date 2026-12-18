import Mathlib.FieldTheory.Finiteness
import MathDiscovery.InformationForcedAlgebra.AG34MatroidEmergence

/-!
# Pure-Graph Information-Forced `𝔽₄`-Algebra Rigidity

This module completes the proof of the **Pure-Graph `𝔽₄` Rigidity Theorem** on the
`64`-vertex, `47`-regular simple undirected non-orthogonality graph `ag34Graph` of `AG(3, 4)`.

Starting from the exact `PG(2, 4)*` code `PG24CodeSpec C'` extracted in
`MathDiscovery.InformationForcedAlgebra.AG34MatroidEmergence`, we restrict to a `10`-point
configuration `X₁₀ ⊂ PG(2, 4)` (fixing the remaining `11` points to a basepoint `o : S`) and
prove purely algebraically — with zero external solvers, zero `native_decide`, and only the
standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}`:

1. **10-Point Algebraic Extraction (`pg24_code_forces_f4_structure`):**
   Every `PG24CodeSpec C'` over a finite nonempty alphabet `S` canonically induces an abelian
   group `(S, +, 0)` of exponent `2` (`∀ x, x + x = 0`), a `GF4`-vector space structure
   `Module GF4 S`, and an additive automorphism `ω : S ≃+ S` satisfying
   `∀ x, ω (ω x) + ω x + x = 0`.
2. **Pure-Graph `𝔽₄` Rigidity (`ag34_optimal_code_forces_f4_structure`):**
   Every optimal (possibly nonlinear) recoverable code `C ⊆ (AG34Pt → S)` on `ag34Graph`
   achieving `|C| = |S|^60` over any finite nonempty alphabet `S` forces `AddCommGroup S`,
   `Module GF4 S`, `∀ x, x + x = 0`, and `ω : S ≃+ S` with `∀ x, ω (ω x) + ω x + x = 0`.
3. **Exact Power-of-Four Characterization (`ag34_optimal_code_exists_iff_pow_four`):**
   For every finite nonempty alphabet `S`, an optimal recoverable code of size `|S|^60` on
   `ag34Graph` exists if and only if `∃ d : ℕ, Fintype.card S = 4 ^ d`.
4. **Unconditional Nonlinear Same-Prime-Power Oscillation (`ag34_same_prime_power_oscillation`):**
   For every `k : ℕ`, an optimal recoverable code of size `(2^k)^60` on `ag34Graph` over
   `Fin (2 ^ k)` exists if and only if `Even k` — separating `q = 2, 8, 32, …` from
   `q = 1, 4, 16, 64, …` unconditionally over all nonlinear codes.
-/

namespace InformationForcedAlgebra
namespace PureGraphF4Rigidity

open Finset

/-! ## Section 1: Concrete 10-Point Configuration `X₁₀ ⊂ PG(2, 4)` -/

section X10Extraction

/-- The 10 points of `X₁₀ ⊂ PG(2, 4)`: dependent triple `{p1, p2, p3}`, Fano core
`{q1, q2, q3, q4}`, and `𝔽₄`-witness triple `{ptA, ptB, ptP}`. -/
private def ptP1 : PG24Pt := ⟨(1, 0, 0), by decide⟩
private def ptP2 : PG24Pt := ⟨(0, 1, 0), by decide⟩
private def ptP3 : PG24Pt := ⟨(0, 0, 1), by decide⟩
private def ptQ1 : PG24Pt := ⟨(0, 1, 1), by decide⟩
private def ptQ2 : PG24Pt := ⟨(1, 0, 1), by decide⟩
private def ptQ3 : PG24Pt := ⟨(1, 1, 0), by decide⟩
private def ptQ4 : PG24Pt := ⟨(1, 1, 1), by decide⟩
private def ptA  : PG24Pt := ⟨(1, GF4.w, 0), by decide⟩
private def ptB  : PG24Pt := ⟨(0, 1, GF4.w), by decide⟩
private def ptP  : PG24Pt := ⟨(1, GF4.w, GF4.w2), by decide⟩

private lemma nc_p1_p2_p3 : ¬ PG24Collinear ptP1 ptP2 ptP3 := by decide
private lemma nc_q2_p2_p3 : ¬ PG24Collinear ptQ2 ptP2 ptP3 := by decide
private lemma nc_q3_p2_p3 : ¬ PG24Collinear ptQ3 ptP2 ptP3 := by decide
private lemma nc_q4_p2_p3 : ¬ PG24Collinear ptQ4 ptP2 ptP3 := by decide
private lemma nc_A_p2_p3  : ¬ PG24Collinear ptA  ptP2 ptP3 := by decide
private lemma nc_P_p2_p3  : ¬ PG24Collinear ptP  ptP2 ptP3 := by decide

private lemma nc_p1_q1_p3 : ¬ PG24Collinear ptP1 ptQ1 ptP3 := by decide
private lemma nc_p1_q3_p3 : ¬ PG24Collinear ptP1 ptQ3 ptP3 := by decide
private lemma nc_p1_q4_p3 : ¬ PG24Collinear ptP1 ptQ4 ptP3 := by decide
private lemma nc_p1_A_p3  : ¬ PG24Collinear ptP1 ptA  ptP3 := by decide
private lemma nc_p1_B_p3  : ¬ PG24Collinear ptP1 ptB  ptP3 := by decide
private lemma nc_p1_P_p3  : ¬ PG24Collinear ptP1 ptP  ptP3 := by decide

private lemma nc_p1_p2_q1 : ¬ PG24Collinear ptP1 ptP2 ptQ1 := by decide
private lemma nc_p1_p2_q2 : ¬ PG24Collinear ptP1 ptP2 ptQ2 := by decide
private lemma nc_p1_p2_q4 : ¬ PG24Collinear ptP1 ptP2 ptQ4 := by decide
private lemma nc_p1_p2_B  : ¬ PG24Collinear ptP1 ptP2 ptB  := by decide
private lemma nc_p1_p2_P  : ¬ PG24Collinear ptP1 ptP2 ptP  := by decide

/-- Helper: given any `PG24CodeSpec C'` and noncollinear `{a, b, c}`, any assignment to the
`18` points outside `{a, b, c}` extends to a unique codeword in `C'`. -/
private lemma existsUnique_codeword_outside
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG24Pt → S)} (hC : PG24CodeSpec C')
    {a b c : PG24Pt} (hnc : ¬ PG24Collinear a b c)
    (g : {q : PG24Pt // q ∉ ({a, b, c} : Finset PG24Pt)} → S) :
    ∃! x : {y // y ∈ C'}, ∀ p : {q : PG24Pt // q ∉ ({a, b, c} : Finset PG24Pt)}, x.1 p.1 = g p := by
  have hbij := hC.noncollinear_bijective a b c hnc
  rcases hbij.2 g with ⟨x, hx⟩
  refine ⟨x, fun p => congrFun hx p, fun y hy => hbij.1 ?_⟩
  funext p
  exact (hy p).trans (congrFun hx p).symm

/-- Given `7` free values `(q1, q2, q3, q4, a, b, p)` and basepoint `o` outside `X₁₀`, construct
the assignment on the `18` coordinates outside `{ptP1, ptP2, ptP3}`. -/
private def assignX10 {S : Type*} (o q1 q2 q3 q4 a b p : S) :
    {q : PG24Pt // q ∉ ({ptP1, ptP2, ptP3} : Finset PG24Pt)} → S := fun ⟨q, _⟩ =>
  if q = ptQ1 then q1
  else if q = ptQ2 then q2
  else if q = ptQ3 then q3
  else if q = ptQ4 then q4
  else if q = ptA  then a
  else if q = ptB  then b
  else if q = ptP  then p
  else o

/-- The unique codeword in `C'` taking values `(q1, q2, q3, q4, a, b, p)` on the `7` free points
of `X₁₀` and `o` on all `11` points of `PG(2, 4) \ X₁₀`. -/
private noncomputable def cwX10
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG24Pt → S)} (hC : PG24CodeSpec C')
    (o q1 q2 q3 q4 a b p : S) : {y // y ∈ C'} :=
  (existsUnique_codeword_outside hC nc_p1_p2_p3 (assignX10 o q1 q2 q3 q4 a b p)).choose

private lemma cwX10_spec
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG24Pt → S)} (hC : PG24CodeSpec C')
    (o q1 q2 q3 q4 a b p : S) :
    ∀ r : {q : PG24Pt // q ∉ ({ptP1, ptP2, ptP3} : Finset PG24Pt)},
      (cwX10 hC o q1 q2 q3 q4 a b p).1 r.1 = assignX10 o q1 q2 q3 q4 a b p r :=
  (existsUnique_codeword_outside hC nc_p1_p2_p3 (assignX10 o q1 q2 q3 q4 a b p)).choose_spec.1

private lemma cwX10_eq_of_mem
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG24Pt → S)} (hC : PG24CodeSpec C')
    (o q1 q2 q3 q4 a b p : S)
    {y : PG24Pt → S} (hy : y ∈ C')
    (hmatch : ∀ r : {q : PG24Pt // q ∉ ({ptP1, ptP2, ptP3} : Finset PG24Pt)},
      y r.1 = assignX10 o q1 q2 q3 q4 a b p r) :
    y = (cwX10 hC o q1 q2 q3 q4 a b p).1 := by
  have huniq := (existsUnique_codeword_outside hC nc_p1_p2_p3
    (assignX10 o q1 q2 q3 q4 a b p)).choose_spec.2 ⟨y, hy⟩ hmatch
  exact congrArg Subtype.val huniq

private lemma cwX10_val
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG24Pt → S)} (hC : PG24CodeSpec C')
    (o q1 q2 q3 q4 a b p : S) (r : PG24Pt)
    (hr : r ∉ ({ptP1, ptP2, ptP3} : Finset PG24Pt)) :
    (cwX10 hC o q1 q2 q3 q4 a b p).1 r =
      if r = ptQ1 then q1
      else if r = ptQ2 then q2
      else if r = ptQ3 then q3
      else if r = ptQ4 then q4
      else if r = ptA  then a
      else if r = ptB  then b
      else if r = ptP  then p
      else o :=
  cwX10_spec hC o q1 q2 q3 q4 a b p ⟨r, hr⟩

/-! ### Generic Coordinate Bijectivity via Replacement of a Basis Point -/

/-- Replacing one of `{ptP1, ptP2, ptP3}` by a free point `u ∈ X₁₀` that remains noncollinear
with the other two proves that `u ↦ cwX10 ... v` is bijective when all other free coordinates
are fixed. -/
private lemma cwX10_bijective_slot
    {S : Type*} [Fintype S] [DecidableEq S]
    {C' : Finset (PG24Pt → S)} (hC : PG24CodeSpec C')
    (v u w₁ w₂ : PG24Pt)
    (hnc : ¬ PG24Collinear u w₁ w₂)
    (hset : ({v, w₁, w₂} : Finset PG24Pt) = {ptP1, ptP2, ptP3})
    (_hu_not : u ∉ ({ptP1, ptP2, ptP3} : Finset PG24Pt))
    (hv_not : v ∉ ({u, w₁, w₂} : Finset PG24Pt))
    (mk : S → {y // y ∈ C'})
    (hmk_u : ∀ x : S, (mk x).1 u = x)
    (hmk_other : ∀ (x₁ x₂ : S) (r : PG24Pt),
      r ∉ ({ptP1, ptP2, ptP3} : Finset PG24Pt) → r ≠ u → (mk x₁).1 r = (mk x₂).1 r)
    (hmk_of_mem : ∀ (y : PG24Pt → S), y ∈ C' →
      (∀ r : PG24Pt, r ∉ ({ptP1, ptP2, ptP3} : Finset PG24Pt) → r ≠ u → y r = (mk (y u)).1 r) →
      y = (mk (y u)).1) :
    Function.Bijective (fun x : S => (mk x).1 v) := by
  have hbij := hC.noncollinear_bijective u w₁ w₂ hnc
  constructor
  · -- Injectivity: if `(mk x₁).1 v = (mk x₂).1 v`, then `mk x₁` and `mk x₂` agree outside `{u, w₁, w₂}`
    intro x₁ x₂ hv_eq
    have hEq_out : (fun r : {q : PG24Pt // q ∉ ({u, w₁, w₂} : Finset PG24Pt)} => (mk x₁).1 r.1) =
        (fun r : {q : PG24Pt // q ∉ ({u, w₁, w₂} : Finset PG24Pt)} => (mk x₂).1 r.1) := by
      funext ⟨r, hr⟩
      by_cases hrv : r = v
      · subst hrv; exact hv_eq
      · have hr_not123 : r ∉ ({ptP1, ptP2, ptP3} : Finset PG24Pt) := by
          rw [← hset]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr ⊢
          exact ⟨hrv, hr.2.1, hr.2.2⟩
        have hr_neu : r ≠ u := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          exact hr.1
        exact hmk_other x₁ x₂ r hr_not123 hr_neu
    have hmk_eq : mk x₁ = mk x₂ := hbij.1 hEq_out
    have := congrArg (fun c : {y // y ∈ C'} => c.1 u) hmk_eq
    rwa [hmk_u x₁, hmk_u x₂] at this
  · -- Surjectivity: pick arbitrary `x₀ : S` (`mk x₀` fixes the background outside `{u, ptP1, ptP2, ptP3}`)
    intro target
    let g : {q : PG24Pt // q ∉ ({u, w₁, w₂} : Finset PG24Pt)} → S := fun ⟨r, _⟩ =>
      if r = v then target else (mk target).1 r
    rcases hbij.2 g with ⟨⟨y, hyC⟩, hy_eq⟩
    have hy_other : ∀ r : PG24Pt, r ∉ ({ptP1, ptP2, ptP3} : Finset PG24Pt) → r ≠ u →
        y r = (mk (y u)).1 r := by
      intro r hr123 hru
      have hr_not : r ∉ ({u, w₁, w₂} : Finset PG24Pt) := by
        rw [← hset] at hr123
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr123 ⊢
        exact ⟨hru, hr123.2.1, hr123.2.2⟩
      have hrv : r ≠ v := by
        rw [← hset] at hr123
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr123
        exact hr123.1
      have hval := congrFun hy_eq ⟨r, hr_not⟩
      simp only [g, hrv, ↓reduceIte] at hval
      exact hval.trans (hmk_other target (y u) r hr123 hru)
    have hy_mk : y = (mk (y u)).1 := hmk_of_mem y hyC hy_other
    refine ⟨y u, ?_⟩
    dsimp only
    rw [← hy_mk]
    have hval := congrFun hy_eq ⟨v, hv_not⟩
    simpa only [g, ↓reduceIte] using hval

/-! ### Main 10-Point Algebraic Rigidity Theorem -/

/-- **10-Point `PG(2, 4)*` Rigidity Theorem:**
Every `PG24CodeSpec C'` over a finite nonempty alphabet `S` canonically forces an abelian
group `(S, +, 0)` of exponent `2` (`∀ x, x + x = 0`), a `GF4`-vector space structure
`Module GF4 S`, and an additive automorphism `ω : S ≃+ S` satisfying
`∀ x, ω (ω x) + ω x + x = 0` and `∀ x, GF4.w • x = ω x`. -/
theorem pg24_code_forces_f4_structure
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {C' : Finset (PG24Pt → S)} (hC : PG24CodeSpec C') :
    ∃ (inst : AddCommGroup S) (mod : @Module GF4 S _ inst.toAddCommMonoid)
      (ω : @AddEquiv S S inst.toAdd inst.toAdd),
      (∀ x : S, inst.add x x = inst.zero) ∧
      (∀ x : S, inst.add (inst.add (ω (ω x)) (ω x)) x = inst.zero) ∧
      (∀ x : S, mod.smul GF4.w x = ω x) := by
  let o : S := Classical.arbitrary S
  let cw := cwX10 hC o

  -- Step 0: Coordinate independence via lines `n = (1,0,0), (0,1,0), (0,0,1)`
  have hcw_p1_indep : ∀ q1 q1' q2 q3 q4 a b b' p : S,
      (cw q1 q2 q3 q4 a b p).1 ptP1 = (cw q1' q2 q3 q4 a b' p).1 ptP1 := by
    intro q1 q1' q2 q3 q4 a b b' p
    have hinc : ∀ r : PG24Pt, r ∉ insert ptP1 (pg24Line ptP2 ptP3) →
        r ∉ ({ptP1, ptP2, ptP3} : Finset PG24Pt) ∧ r ≠ ptQ1 ∧ r ≠ ptB := by decide
    refine hC.line_recovery ptP2 ptP3 ptP1 (by decide) (by decide)
      _ (cw q1 q2 q3 q4 a b p).2 _ (cw q1' q2 q3 q4 a b' p).2 (fun r hr => ?_)
    obtain ⟨hr123, hr_nq1, hr_nB⟩ := hinc r hr
    rw [cwX10_val hC o q1 q2 q3 q4 a b p r hr123, cwX10_val hC o q1' q2 q3 q4 a b' p r hr123]
    simp only [hr_nq1, hr_nB, ↓reduceIte]

  have hcw_p2_indep : ∀ q1 q2 q2' q3 q4 a b p : S,
      (cw q1 q2 q3 q4 a b p).1 ptP2 = (cw q1 q2' q3 q4 a b p).1 ptP2 := by
    intro q1 q2 q2' q3 q4 a b p
    have hinc : ∀ r : PG24Pt, r ∉ insert ptP2 (pg24Line ptP1 ptP3) →
        r ∉ ({ptP1, ptP2, ptP3} : Finset PG24Pt) ∧ r ≠ ptQ2 := by decide
    refine hC.line_recovery ptP1 ptP3 ptP2 (by decide) (by decide)
      _ (cw q1 q2 q3 q4 a b p).2 _ (cw q1 q2' q3 q4 a b p).2 (fun r hr => ?_)
    obtain ⟨hr123, hr_nq2⟩ := hinc r hr
    rw [cwX10_val hC o q1 q2 q3 q4 a b p r hr123, cwX10_val hC o q1 q2' q3 q4 a b p r hr123]
    simp only [hr_nq2, ↓reduceIte]

  have hcw_p3_indep : ∀ q1 q2 q3 q3' q4 a a' b p : S,
      (cw q1 q2 q3 q4 a b p).1 ptP3 = (cw q1 q2 q3' q4 a' b p).1 ptP3 := by
    intro q1 q2 q3 q3' q4 a a' b p
    have hinc : ∀ r : PG24Pt, r ∉ insert ptP3 (pg24Line ptP1 ptP2) →
        r ∉ ({ptP1, ptP2, ptP3} : Finset PG24Pt) ∧ r ≠ ptQ3 ∧ r ≠ ptA := by decide
    refine hC.line_recovery ptP1 ptP2 ptP3 (by decide) (by decide)
      _ (cw q1 q2 q3 q4 a b p).2 _ (cw q1 q2 q3' q4 a' b p).2 (fun r hr => ?_)
    obtain ⟨hr123, hr_nq3, hr_nA⟩ := hinc r hr
    rw [cwX10_val hC o q1 q2 q3 q4 a b p r hr123, cwX10_val hC o q1 q2 q3' q4 a' b p r hr123]
    simp only [hr_nq3, hr_nA, ↓reduceIte]

  -- Define the three extracted functions `f1, f2, f3`:
  let f1 : S → S → S → S → S → S := fun q2 q3 q4 a p => (cw o q2 q3 q4 a o p).1 ptP1
  let f2 : S → S → S → S → S → S → S := fun q1 q3 q4 a b p => (cw q1 o q3 q4 a b p).1 ptP2
  let f3 : S → S → S → S → S → S := fun q1 q2 q4 b p => (cw q1 q2 o q4 o b p).1 ptP3

  have hcw1 : ∀ q1 q2 q3 q4 a b p : S, (cw q1 q2 q3 q4 a b p).1 ptP1 = f1 q2 q3 q4 a p :=
    fun q1 q2 q3 q4 a b p => hcw_p1_indep q1 o q2 q3 q4 a b o p
  have hcw2 : ∀ q1 q2 q3 q4 a b p : S, (cw q1 q2 q3 q4 a b p).1 ptP2 = f2 q1 q3 q4 a b p :=
    fun q1 q2 q3 q4 a b p => hcw_p2_indep q1 q2 o q3 q4 a b p
  have hcw3 : ∀ q1 q2 q3 q4 a b p : S, (cw q1 q2 q3 q4 a b p).1 ptP3 = f3 q1 q2 q4 b p :=
    fun q1 q2 q3 q4 a b p => hcw_p3_indep q1 q2 q3 o q4 a o b p

  -- Helper to prove bijectivity of any single coordinate of `f1, f2, f3` in 4 lines:
  have hbij_f1_q2 : ∀ q3 q4 a p, Function.Bijective (fun x => f1 x q3 q4 a p) := fun q3 q4 a p =>
    cwX10_bijective_slot hC ptP1 ptQ2 ptP2 ptP3 nc_q2_p2_p3 (by decide) (by decide) (by decide)
      (fun x => cw o x q3 q4 a o p)
      (fun x => by
        rw [cwX10_val hC o o x q3 q4 a o p ptQ2 (by decide)]
        simp only [show ptQ2 ≠ ptQ1 by decide, ↓reduceIte])
      (fun x₁ x₂ r hr123 hru => by
        rw [cwX10_val hC o o x₁ q3 q4 a o p r hr123, cwX10_val hC o o x₂ q3 q4 a o p r hr123]
        simp only [hru, ↓reduceIte])
      (fun y hy hother => cwX10_eq_of_mem hC o o (y ptQ2) q3 q4 a o p hy fun ⟨r, hr⟩ => by
        by_cases hru : r = ptQ2
        · subst hru; simp [assignX10, show ptQ2 ≠ ptQ1 by decide]
        · exact (hother r hr hru).trans (cwX10_spec hC o o (y ptQ2) q3 q4 a o p ⟨r, hr⟩))

  have hbij_f1_q3 : ∀ q2 q4 a p, Function.Bijective (fun x => f1 q2 x q4 a p) := fun q2 q4 a p =>
    cwX10_bijective_slot hC ptP1 ptQ3 ptP2 ptP3 nc_q3_p2_p3 (by decide) (by decide) (by decide)
      (fun x => cw o q2 x q4 a o p)
      (fun x => by
        rw [cwX10_val hC o o q2 x q4 a o p ptQ3 (by decide)]
        simp only [show ptQ3 ≠ ptQ1 by decide, show ptQ3 ≠ ptQ2 by decide, ↓reduceIte])
      (fun x₁ x₂ r hr123 hru => by
        rw [cwX10_val hC o o q2 x₁ q4 a o p r hr123, cwX10_val hC o o q2 x₂ q4 a o p r hr123]
        simp only [hru, ↓reduceIte])
      (fun y hy hother => cwX10_eq_of_mem hC o o q2 (y ptQ3) q4 a o p hy fun ⟨r, hr⟩ => by
        by_cases hru : r = ptQ3
        · subst hru; simp [assignX10, show ptQ3 ≠ ptQ1 by decide, show ptQ3 ≠ ptQ2 by decide]
        · exact (hother r hr hru).trans (cwX10_spec hC o o q2 (y ptQ3) q4 a o p ⟨r, hr⟩))

  have hbij_f1_q4 : ∀ q2 q3 a p, Function.Bijective (fun x => f1 q2 q3 x a p) := fun q2 q3 a p =>
    cwX10_bijective_slot hC ptP1 ptQ4 ptP2 ptP3 nc_q4_p2_p3 (by decide) (by decide) (by decide)
      (fun x => cw o q2 q3 x a o p)
      (fun x => by
        rw [cwX10_val hC o o q2 q3 x a o p ptQ4 (by decide)]
        simp only [show ptQ4 ≠ ptQ1 by decide, show ptQ4 ≠ ptQ2 by decide,
          show ptQ4 ≠ ptQ3 by decide, ↓reduceIte])
      (fun x₁ x₂ r hr123 hru => by
        rw [cwX10_val hC o o q2 q3 x₁ a o p r hr123, cwX10_val hC o o q2 q3 x₂ a o p r hr123]
        simp only [hru, ↓reduceIte])
      (fun y hy hother => cwX10_eq_of_mem hC o o q2 q3 (y ptQ4) a o p hy fun ⟨r, hr⟩ => by
        by_cases hru : r = ptQ4
        · subst hru
          simp [assignX10, show ptQ4 ≠ ptQ1 by decide, show ptQ4 ≠ ptQ2 by decide,
            show ptQ4 ≠ ptQ3 by decide]
        · exact (hother r hr hru).trans (cwX10_spec hC o o q2 q3 (y ptQ4) a o p ⟨r, hr⟩))

  have hbij_f1_a : ∀ q2 q3 q4 p, Function.Bijective (fun x => f1 q2 q3 q4 x p) := fun q2 q3 q4 p =>
    cwX10_bijective_slot hC ptP1 ptA ptP2 ptP3 nc_A_p2_p3 (by decide) (by decide) (by decide)
      (fun x => cw o q2 q3 q4 x o p)
      (fun x => by
        rw [cwX10_val hC o o q2 q3 q4 x o p ptA (by decide)]
        simp only [show ptA ≠ ptQ1 by decide, show ptA ≠ ptQ2 by decide,
          show ptA ≠ ptQ3 by decide, show ptA ≠ ptQ4 by decide, ↓reduceIte])
      (fun x₁ x₂ r hr123 hru => by
        rw [cwX10_val hC o o q2 q3 q4 x₁ o p r hr123, cwX10_val hC o o q2 q3 q4 x₂ o p r hr123]
        simp only [hru, ↓reduceIte])
      (fun y hy hother => cwX10_eq_of_mem hC o o q2 q3 q4 (y ptA) o p hy fun ⟨r, hr⟩ => by
        by_cases hru : r = ptA
        · subst hru
          simp [assignX10, show ptA ≠ ptQ1 by decide, show ptA ≠ ptQ2 by decide,
            show ptA ≠ ptQ3 by decide, show ptA ≠ ptQ4 by decide]
        · exact (hother r hr hru).trans (cwX10_spec hC o o q2 q3 q4 (y ptA) o p ⟨r, hr⟩))

  have hbij_f1_p : ∀ q2 q3 q4 a, Function.Bijective (fun x => f1 q2 q3 q4 a x) := fun q2 q3 q4 a =>
    cwX10_bijective_slot hC ptP1 ptP ptP2 ptP3 nc_P_p2_p3 (by decide) (by decide) (by decide)
      (fun x => cw o q2 q3 q4 a o x)
      (fun x => by
        rw [cwX10_val hC o o q2 q3 q4 a o x ptP (by decide)]
        simp only [show ptP ≠ ptQ1 by decide, show ptP ≠ ptQ2 by decide,
          show ptP ≠ ptQ3 by decide, show ptP ≠ ptQ4 by decide,
          show ptP ≠ ptA by decide, show ptP ≠ ptB by decide, ↓reduceIte])
      (fun x₁ x₂ r hr123 hru => by
        rw [cwX10_val hC o o q2 q3 q4 a o x₁ r hr123, cwX10_val hC o o q2 q3 q4 a o x₂ r hr123]
        simp only [hru, ↓reduceIte])
      (fun y hy hother => cwX10_eq_of_mem hC o o q2 q3 q4 a o (y ptP) hy fun ⟨r, hr⟩ => by
        by_cases hru : r = ptP
        · subst hru
          simp [assignX10, show ptP ≠ ptQ1 by decide, show ptP ≠ ptQ2 by decide,
            show ptP ≠ ptQ3 by decide, show ptP ≠ ptQ4 by decide, show ptP ≠ ptA by decide,
            show ptP ≠ ptB by decide]
        · exact (hother r hr hru).trans (cwX10_spec hC o o q2 q3 q4 a o (y ptP) ⟨r, hr⟩))

  have hbij_f2_q1 : ∀ q3 q4 a b p, Function.Bijective (fun x => f2 x q3 q4 a b p) :=
    fun q3 q4 a b p =>
    cwX10_bijective_slot hC ptP2 ptQ1 ptP1 ptP3
      (by intro h; apply nc_p1_q1_p3; revert h; simp only [PG24Collinear, det3, cross3, dot3]; intro h; ring_nf at h ⊢; exact h)
      (by decide) (by decide) (by decide)
      (fun x => cw x o q3 q4 a b p)
      (fun x => by rw [cwX10_val hC o x o q3 q4 a b p ptQ1 (by decide)]; simp)
      (fun x₁ x₂ r hr123 hru => by
        rw [cwX10_val hC o x₁ o q3 q4 a b p r hr123, cwX10_val hC o x₂ o q3 q4 a b p r hr123]
        simp only [hru, ↓reduceIte])
      (fun y hy hother => cwX10_eq_of_mem hC o (y ptQ1) o q3 q4 a b p hy fun ⟨r, hr⟩ => by
        by_cases hru : r = ptQ1
        · subst hru; simp [assignX10]
        · exact (hother r hr hru).trans (cwX10_spec hC o (y ptQ1) o q3 q4 a b p ⟨r, hr⟩))

  have hbij_f2_q4 : ∀ q1 q3 a b p, Function.Bijective (fun x => f2 q1 q3 x a b p) :=
    fun q1 q3 a b p =>
    cwX10_bijective_slot hC ptP2 ptQ4 ptP1 ptP3
      (by decide) (by decide) (by decide) (by decide)
      (fun x => cw q1 o q3 x a b p)
      (fun x => by
        rw [cwX10_val hC o q1 o q3 x a b p ptQ4 (by decide)]
        simp only [show ptQ4 ≠ ptQ1 by decide, show ptQ4 ≠ ptQ2 by decide,
          show ptQ4 ≠ ptQ3 by decide, ↓reduceIte])
      (fun x₁ x₂ r hr123 hru => by
        rw [cwX10_val hC o q1 o q3 x₁ a b p r hr123, cwX10_val hC o q1 o q3 x₂ a b p r hr123]
        simp only [hru, ↓reduceIte])
      (fun y hy hother => cwX10_eq_of_mem hC o q1 o q3 (y ptQ4) a b p hy fun ⟨r, hr⟩ => by
        by_cases hru : r = ptQ4
        · subst hru
          simp [assignX10, show ptQ4 ≠ ptQ1 by decide, show ptQ4 ≠ ptQ2 by decide,
            show ptQ4 ≠ ptQ3 by decide]
        · exact (hother r hr hru).trans (cwX10_spec hC o q1 o q3 (y ptQ4) a b p ⟨r, hr⟩))

  have hbij_f2_a : ∀ q1 q3 q4 b p, Function.Bijective (fun x => f2 q1 q3 q4 x b p) :=
    fun q1 q3 q4 b p =>
    cwX10_bijective_slot hC ptP2 ptA ptP1 ptP3
      (by decide) (by decide) (by decide) (by decide)
      (fun x => cw q1 o q3 q4 x b p)
      (fun x => by
        rw [cwX10_val hC o q1 o q3 q4 x b p ptA (by decide)]
        simp only [show ptA ≠ ptQ1 by decide, show ptA ≠ ptQ2 by decide,
          show ptA ≠ ptQ3 by decide, show ptA ≠ ptQ4 by decide, ↓reduceIte])
      (fun x₁ x₂ r hr123 hru => by
        rw [cwX10_val hC o q1 o q3 q4 x₁ b p r hr123, cwX10_val hC o q1 o q3 q4 x₂ b p r hr123]
        simp only [hru, ↓reduceIte])
      (fun y hy hother => cwX10_eq_of_mem hC o q1 o q3 q4 (y ptA) b p hy fun ⟨r, hr⟩ => by
        by_cases hru : r = ptA
        · subst hru
          simp [assignX10, show ptA ≠ ptQ1 by decide, show ptA ≠ ptQ2 by decide,
            show ptA ≠ ptQ3 by decide, show ptA ≠ ptQ4 by decide]
        · exact (hother r hr hru).trans (cwX10_spec hC o q1 o q3 q4 (y ptA) b p ⟨r, hr⟩))

  have hbij_f3_q4 : ∀ q1 q2 b p, Function.Bijective (fun x => f3 q1 q2 x b p) :=
    fun q1 q2 b p =>
    cwX10_bijective_slot hC ptP3 ptQ4 ptP1 ptP2
      (by decide) (by decide) (by decide) (by decide)
      (fun x => cw q1 q2 o x o b p)
      (fun x => by
        rw [cwX10_val hC o q1 q2 o x o b p ptQ4 (by decide)]
        simp only [show ptQ4 ≠ ptQ1 by decide, show ptQ4 ≠ ptQ2 by decide,
          show ptQ4 ≠ ptQ3 by decide, ↓reduceIte])
      (fun x₁ x₂ r hr123 hru => by
        rw [cwX10_val hC o q1 q2 o x₁ o b p r hr123, cwX10_val hC o q1 q2 o x₂ o b p r hr123]
        simp only [hru, ↓reduceIte])
      (fun y hy hother => cwX10_eq_of_mem hC o q1 q2 o (y ptQ4) o b p hy fun ⟨r, hr⟩ => by
        by_cases hru : r = ptQ4
        · subst hru
          simp [assignX10, show ptQ4 ≠ ptQ1 by decide, show ptQ4 ≠ ptQ2 by decide,
            show ptQ4 ≠ ptQ3 by decide]
        · exact (hother r hr hru).trans (cwX10_spec hC o q1 q2 o (y ptQ4) o b p ⟨r, hr⟩))

  have hbij_f3_b : ∀ q1 q2 q4 p, Function.Bijective (fun x => f3 q1 q2 q4 x p) :=
    fun q1 q2 q4 p =>
    cwX10_bijective_slot hC ptP3 ptB ptP1 ptP2
      (by decide) (by decide) (by decide) (by decide)
      (fun x => cw q1 q2 o q4 o x p)
      (fun x => by
        rw [cwX10_val hC o q1 q2 o q4 o x p ptB (by decide)]
        simp only [show ptB ≠ ptQ1 by decide, show ptB ≠ ptQ2 by decide,
          show ptB ≠ ptQ3 by decide, show ptB ≠ ptQ4 by decide,
          show ptB ≠ ptA by decide, ↓reduceIte])
      (fun x₁ x₂ r hr123 hru => by
        rw [cwX10_val hC o q1 q2 o q4 o x₁ p r hr123, cwX10_val hC o q1 q2 o q4 o x₂ p r hr123]
        simp only [hru, ↓reduceIte])
      (fun y hy hother => cwX10_eq_of_mem hC o q1 q2 o q4 o (y ptB) p hy fun ⟨r, hr⟩ => by
        by_cases hru : r = ptB
        · subst hru
          simp [assignX10, show ptB ≠ ptQ1 by decide, show ptB ≠ ptQ2 by decide,
            show ptB ≠ ptQ3 by decide, show ptB ≠ ptQ4 by decide, show ptB ≠ ptA by decide]
        · exact (hother r hr hru).trans (cwX10_spec hC o q1 q2 o q4 o (y ptB) p ⟨r, hr⟩))

  -- Step 1: Normalize `f1, f2, f3` via 9 unary bijections into `F1, F2, F3`
  let eP1 : S ≃ S := (Equiv.ofBijective (fun x => f1 o o x o o) (hbij_f1_q4 o o o o)).symm
  let eP2 : S ≃ S := (Equiv.ofBijective (fun x => f2 o o x o o o) (hbij_f2_q4 o o o o o)).symm
  let eP3 : S ≃ S := (Equiv.ofBijective (fun x => f3 o o x o o) (hbij_f3_q4 o o o o)).symm

  let g1 : S → S → S → S → S → S := fun q2 q3 q4 a p => eP1 (f1 q2 q3 q4 a p)
  let g2 : S → S → S → S → S → S → S := fun q1 q3 q4 a b p => eP2 (f2 q1 q3 q4 a b p)
  let g3 : S → S → S → S → S → S := fun q1 q2 q4 b p => eP3 (f3 q1 q2 q4 b p)

  have hg1_q4 : ∀ x, g1 o o x o o = x := fun x => eP1.apply_symm_apply x
  have hg2_q4 : ∀ x, g2 o o x o o o = x := fun x => eP2.apply_symm_apply x
  have hg3_q4 : ∀ x, g3 o o x o o = x := fun x => eP3.apply_symm_apply x

  let eQ2 : S ≃ S := (Equiv.ofBijective (fun x => g1 x o o o o) (eP1.bijective.comp (hbij_f1_q2 o o o o))).symm
  let eQ3 : S ≃ S := (Equiv.ofBijective (fun x => g1 o x o o o) (eP1.bijective.comp (hbij_f1_q3 o o o o))).symm
  let eA  : S ≃ S := (Equiv.ofBijective (fun x => g1 o o o x o) (eP1.bijective.comp (hbij_f1_a o o o o))).symm
  let eP  : S ≃ S := (Equiv.ofBijective (fun x => g1 o o o o x) (eP1.bijective.comp (hbij_f1_p o o o o))).symm
  let eQ1 : S ≃ S := (Equiv.ofBijective (fun x => g2 x o o o o o) (eP2.bijective.comp (hbij_f2_q1 o o o o o))).symm
  let eB  : S ≃ S := (Equiv.ofBijective (fun x => g3 o o o x o) (eP3.bijective.comp (hbij_f3_b o o o o))).symm

  have heQ2_o : eQ2 o = o := by
    apply eQ2.symm.injective; simpa [eQ2] using (hg1_q4 o).symm
  have heQ3_o : eQ3 o = o := by
    apply eQ3.symm.injective; simpa [eQ3] using (hg1_q4 o).symm
  have heA_o : eA o = o := by
    apply eA.symm.injective; simpa [eA] using (hg1_q4 o).symm
  have heP_o : eP o = o := by
    apply eP.symm.injective; simpa [eP] using (hg1_q4 o).symm
  have heQ1_o : eQ1 o = o := by
    apply eQ1.symm.injective; simpa [eQ1] using (hg2_q4 o).symm
  have heB_o : eB o = o := by
    apply eB.symm.injective; simpa [eB] using (hg3_q4 o).symm

  let F1 : S → S → S → S → S → S :=
    fun q2 q3 q4 a p => g1 (eQ2 q2) (eQ3 q3) q4 (eA a) (eP p)
  let F2 : S → S → S → S → S → S → S :=
    fun q1 q3 q4 a b p => g2 (eQ1 q1) (eQ3 q3) q4 (eA a) (eB b) (eP p)
  let F3 : S → S → S → S → S → S :=
    fun q1 q2 q4 b p => g3 (eQ1 q1) (eQ2 q2) q4 (eB b) (eP p)

  -- Normalization equations:
  have hF1_q2 : ∀ x, F1 x o o o o = x := fun x => by
    simp only [F1, heQ3_o, heA_o, heP_o]; exact eQ2.symm_apply_apply x
  have hF1_q3 : ∀ x, F1 o x o o o = x := fun x => by
    simp only [F1, heQ2_o, heA_o, heP_o]; exact eQ3.symm_apply_apply x
  have hF1_q4 : ∀ x, F1 o o x o o = x := fun x => by
    simp only [F1, heQ2_o, heQ3_o, heA_o, heP_o]; exact hg1_q4 x
  have hF1_a : ∀ x, F1 o o o x o = x := fun x => by
    simp only [F1, heQ2_o, heQ3_o, heP_o]; exact eA.symm_apply_apply x
  have hF1_p : ∀ x, F1 o o o o x = x := fun x => by
    simp only [F1, heQ2_o, heQ3_o, heA_o]; exact eP.symm_apply_apply x
  have hF2_q1 : ∀ x, F2 x o o o o o = x := fun x => by
    simp only [F2, heQ3_o, heA_o, heB_o, heP_o]; exact eQ1.symm_apply_apply x
  have hF2_q4 : ∀ x, F2 o o x o o o = x := fun x => by
    simp only [F2, heQ1_o, heQ3_o, heA_o, heB_o, heP_o]; exact hg2_q4 x
  have hF3_q4 : ∀ x, F3 o o x o o = x := fun x => by
    simp only [F3, heQ1_o, heQ2_o, heB_o, heP_o]; exact hg3_q4 x
  have hF3_b : ∀ x, F3 o o o x o = x := fun x => by
    simp only [F3, heQ1_o, heQ2_o, heP_o]; exact eB.symm_apply_apply x

  -- Needed coordinate bijectivities of `F1, F2`:
  have hbij_F1_q2 : ∀ q3 q4 a p, Function.Bijective (fun x => F1 x q3 q4 a p) := fun q3 q4 a p =>
    (eP1.bijective.comp (hbij_f1_q2 (eQ3 q3) q4 (eA a) (eP p))).comp eQ2.bijective
  have hbij_F1_q3 : ∀ q2 q4 a p, Function.Bijective (fun x => F1 q2 x q4 a p) := fun q2 q4 a p =>
    (eP1.bijective.comp (hbij_f1_q3 (eQ2 q2) q4 (eA a) (eP p))).comp eQ3.bijective
  have hbij_F1_q4 : ∀ q2 q3 a p, Function.Bijective (fun x => F1 q2 q3 x a p) := fun q2 q3 a p =>
    eP1.bijective.comp (hbij_f1_q4 (eQ2 q2) (eQ3 q3) (eA a) (eP p))
  have hbij_F1_a : ∀ q2 q3 q4 p, Function.Bijective (fun x => F1 q2 q3 q4 x p) := fun q2 q3 q4 p =>
    (eP1.bijective.comp (hbij_f1_a (eQ2 q2) (eQ3 q3) q4 (eP p))).comp eA.bijective
  have hbij_F2_q1 : ∀ q3 q4 a b p, Function.Bijective (fun x => F2 x q3 q4 a b p) :=
    fun q3 q4 a b p =>
    (eP2.bijective.comp (hbij_f2_q1 (eQ3 q3) q4 (eA a) (eB b) (eP p))).comp eQ1.bijective
  have hbij_F2_a : ∀ q1 q3 q4 b p, Function.Bijective (fun x => F2 q1 q3 q4 x b p) :=
    fun q1 q3 q4 b p =>
    (eP2.bijective.comp (hbij_f2_a (eQ1 q1) (eQ3 q3) q4 (eB b) (eP p))).comp eA.bijective

  -- Step 2: The 7 line-recovery laws `B.1 – B.7` for `F1, F2, F3`
  -- B.1: `pg24Line ptP1 ptQ1` hits `{ptP1, ptQ1, ptQ4}` ⇒ `F2` and `F3` share `(q1, q4)`-fibers
  have hB1 : ∀ q1 q1' q2 q3 q4 q4' a b p : S,
      F2 q1 q3 q4 a b p = F2 q1' q3 q4' a b p ↔ F3 q1 q2 q4 b p = F3 q1' q2 q4' b p := by
    intro q1 q1' q2 q3 q4 q4' a b p
    have hinc3 : ∀ r : PG24Pt, (r ∉ insert ptP3 (pg24Line ptP1 ptQ1) ∧ r ≠ ptP2) →
        r ∉ ({ptP1, ptP2, ptP3} : Finset PG24Pt) ∧ r ≠ ptQ1 ∧ r ≠ ptQ4 := by decide
    have hinc2 : ∀ r : PG24Pt, (r ∉ insert ptP2 (pg24Line ptP1 ptQ1) ∧ r ≠ ptP3) →
        r ∉ ({ptP1, ptP2, ptP3} : Finset PG24Pt) ∧ r ≠ ptQ1 ∧ r ≠ ptQ4 := by decide
    let c₁ := cw (eQ1 q1) (eQ2 q2) (eQ3 q3) q4 (eA a) (eB b) (eP p)
    let c₂ := cw (eQ1 q1') (eQ2 q2) (eQ3 q3) q4' (eA a) (eB b) (eP p)
    have hF2_eq : F2 q1 q3 q4 a b p = F2 q1' q3 q4' a b p ↔ c₁.1 ptP2 = c₂.1 ptP2 := by
      rw [hcw2, hcw2]; exact eP2.injective.eq_iff
    have hF3_eq : F3 q1 q2 q4 b p = F3 q1' q2 q4' b p ↔ c₁.1 ptP3 = c₂.1 ptP3 := by
      rw [hcw3, hcw3]; exact eP3.injective.eq_iff
    rw [hF2_eq, hF3_eq]
    constructor
    · intro h2
      refine hC.line_recovery ptP1 ptQ1 ptP3 (by decide) (by decide) _ c₁.2 _ c₂.2 (fun r hr => ?_)
      by_cases hrp2 : r = ptP2
      · subst hrp2; exact h2
      · obtain ⟨hr123, hr_nq1, hr_nq4⟩ := hinc3 r ⟨hr, hrp2⟩
        rw [cwX10_val hC o _ _ _ _ _ _ _ r hr123, cwX10_val hC o _ _ _ _ _ _ _ r hr123]
        simp only [hr_nq1, hr_nq4, ↓reduceIte]
    · intro h3
      refine hC.line_recovery ptP1 ptQ1 ptP2 (by decide) (by decide) _ c₁.2 _ c₂.2 (fun r hr => ?_)
      by_cases hrp3 : r = ptP3
      · subst hrp3; exact h3
      · obtain ⟨hr123, hr_nq1, hr_nq4⟩ := hinc2 r ⟨hr, hrp3⟩
        rw [cwX10_val hC o _ _ _ _ _ _ _ r hr123, cwX10_val hC o _ _ _ _ _ _ _ r hr123]
        simp only [hr_nq1, hr_nq4, ↓reduceIte]

  -- B.2: `pg24Line ptP2 ptQ2` hits `{ptP2, ptQ2, ptQ4}` ⇒ `F1` and `F3` share `(q2, q4)`-fibers
  have hB2 : ∀ q1 q2 q2' q3 q4 q4' a b p : S,
      F1 q2 q3 q4 a p = F1 q2' q3 q4' a p ↔ F3 q1 q2 q4 b p = F3 q1 q2' q4' b p := by
    intro q1 q2 q2' q3 q4 q4' a b p
    have hinc3 : ∀ r : PG24Pt, (r ∉ insert ptP3 (pg24Line ptP2 ptQ2) ∧ r ≠ ptP1) →
        r ∉ ({ptP1, ptP2, ptP3} : Finset PG24Pt) ∧ r ≠ ptQ2 ∧ r ≠ ptQ4 := by decide
    have hinc1 : ∀ r : PG24Pt, (r ∉ insert ptP1 (pg24Line ptP2 ptQ2) ∧ r ≠ ptP3) →
        r ∉ ({ptP1, ptP2, ptP3} : Finset PG24Pt) ∧ r ≠ ptQ2 ∧ r ≠ ptQ4 := by decide
    let c₁ := cw (eQ1 q1) (eQ2 q2) (eQ3 q3) q4 (eA a) (eB b) (eP p)
    let c₂ := cw (eQ1 q1) (eQ2 q2') (eQ3 q3) q4' (eA a) (eB b) (eP p)
    have hF1_eq : F1 q2 q3 q4 a p = F1 q2' q3 q4' a p ↔ c₁.1 ptP1 = c₂.1 ptP1 := by
      rw [hcw1, hcw1]; exact eP1.injective.eq_iff
    have hF3_eq : F3 q1 q2 q4 b p = F3 q1 q2' q4' b p ↔ c₁.1 ptP3 = c₂.1 ptP3 := by
      rw [hcw3, hcw3]; exact eP3.injective.eq_iff
    rw [hF1_eq, hF3_eq]
    constructor
    · intro h1
      refine hC.line_recovery ptP2 ptQ2 ptP3 (by decide) (by decide) _ c₁.2 _ c₂.2 (fun r hr => ?_)
      by_cases hrp1 : r = ptP1
      · subst hrp1; exact h1
      · obtain ⟨hr123, hr_nq2, hr_nq4⟩ := hinc3 r ⟨hr, hrp1⟩
        rw [cwX10_val hC o _ _ _ _ _ _ _ r hr123, cwX10_val hC o _ _ _ _ _ _ _ r hr123]
        simp only [hr_nq2, hr_nq4, ↓reduceIte]
    · intro h3
      refine hC.line_recovery ptP2 ptQ2 ptP1 (by decide) (by decide) _ c₁.2 _ c₂.2 (fun r hr => ?_)
      by_cases hrp3 : r = ptP3
      · subst hrp3; exact h3
      · obtain ⟨hr123, hr_nq2, hr_nq4⟩ := hinc1 r ⟨hr, hrp3⟩
        rw [cwX10_val hC o _ _ _ _ _ _ _ r hr123, cwX10_val hC o _ _ _ _ _ _ _ r hr123]
        simp only [hr_nq2, hr_nq4, ↓reduceIte]

  -- B.3: `pg24Line ptP3 ptQ3` hits `{ptP3, ptQ3, ptQ4}` ⇒ `F1` and `F2` share `(q3, q4)`-fibers
  have hB3 : ∀ q1 q2 q3 q3' q4 q4' a b p : S,
      F1 q2 q3 q4 a p = F1 q2 q3' q4' a p ↔ F2 q1 q3 q4 a b p = F2 q1 q3' q4' a b p := by
    intro q1 q2 q3 q3' q4 q4' a b p
    have hinc2 : ∀ r : PG24Pt, (r ∉ insert ptP2 (pg24Line ptP3 ptQ3) ∧ r ≠ ptP1) →
        r ∉ ({ptP1, ptP2, ptP3} : Finset PG24Pt) ∧ r ≠ ptQ3 ∧ r ≠ ptQ4 := by decide
    have hinc1 : ∀ r : PG24Pt, (r ∉ insert ptP1 (pg24Line ptP3 ptQ3) ∧ r ≠ ptP2) →
        r ∉ ({ptP1, ptP2, ptP3} : Finset PG24Pt) ∧ r ≠ ptQ3 ∧ r ≠ ptQ4 := by decide
    let c₁ := cw (eQ1 q1) (eQ2 q2) (eQ3 q3) q4 (eA a) (eB b) (eP p)
    let c₂ := cw (eQ1 q1) (eQ2 q2) (eQ3 q3') q4' (eA a) (eB b) (eP p)
    have hF1_eq : F1 q2 q3 q4 a p = F1 q2 q3' q4' a p ↔ c₁.1 ptP1 = c₂.1 ptP1 := by
      rw [hcw1, hcw1]; exact eP1.injective.eq_iff
    have hF2_eq : F2 q1 q3 q4 a b p = F2 q1 q3' q4' a b p ↔ c₁.1 ptP2 = c₂.1 ptP2 := by
      rw [hcw2, hcw2]; exact eP2.injective.eq_iff
    rw [hF1_eq, hF2_eq]
    constructor
    · intro h1
      refine hC.line_recovery ptP3 ptQ3 ptP2 (by decide) (by decide) _ c₁.2 _ c₂.2 (fun r hr => ?_)
      by_cases hrp1 : r = ptP1
      · subst hrp1; exact h1
      · obtain ⟨hr123, hr_nq3, hr_nq4⟩ := hinc2 r ⟨hr, hrp1⟩
        rw [cwX10_val hC o _ _ _ _ _ _ _ r hr123, cwX10_val hC o _ _ _ _ _ _ _ r hr123]
        simp only [hr_nq3, hr_nq4, ↓reduceIte]
    · intro h2
      refine hC.line_recovery ptP3 ptQ3 ptP1 (by decide) (by decide) _ c₁.2 _ c₂.2 (fun r hr => ?_)
      by_cases hrp2 : r = ptP2
      · subst hrp2; exact h2
      · obtain ⟨hr123, hr_nq3, hr_nq4⟩ := hinc1 r ⟨hr, hrp2⟩
        rw [cwX10_val hC o _ _ _ _ _ _ _ r hr123, cwX10_val hC o _ _ _ _ _ _ _ r hr123]
        simp only [hr_nq3, hr_nq4, ↓reduceIte]

  -- B.4: `pg24Line ptP3 ptA` hits `{ptP3, ptA, ptP}` ⇒ `F1` and `F2` share `(a, p)`-fibers
  have hB4 : ∀ q1 q2 q3 q4 a a' b p p' : S,
      F1 q2 q3 q4 a p = F1 q2 q3 q4 a' p' → F2 q1 q3 q4 a b p = F2 q1 q3 q4 a' b p' := by
    intro q1 q2 q3 q4 a a' b p p' h1
    have hinc : ∀ r : PG24Pt, (r ∉ insert ptP2 (pg24Line ptP3 ptA) ∧ r ≠ ptP1) →
        r ∉ ({ptP1, ptP2, ptP3} : Finset PG24Pt) ∧ r ≠ ptA ∧ r ≠ ptP := by decide
    let c₁ := cw (eQ1 q1) (eQ2 q2) (eQ3 q3) q4 (eA a) (eB b) (eP p)
    let c₂ := cw (eQ1 q1) (eQ2 q2) (eQ3 q3) q4 (eA a') (eB b) (eP p')
    have hc1 : c₁.1 ptP1 = c₂.1 ptP1 := by
      rw [hcw1, hcw1]; exact eP1.injective h1
    have hc2 : c₁.1 ptP2 = c₂.1 ptP2 := by
      refine hC.line_recovery ptP3 ptA ptP2 (by decide) (by decide) _ c₁.2 _ c₂.2 (fun r hr => ?_)
      by_cases hrp1 : r = ptP1
      · subst hrp1; exact hc1
      · obtain ⟨hr123, hr_nA, hr_nP⟩ := hinc r ⟨hr, hrp1⟩
        rw [cwX10_val hC o _ _ _ _ _ _ _ r hr123, cwX10_val hC o _ _ _ _ _ _ _ r hr123]
        simp only [hr_nA, hr_nP, ↓reduceIte]
    rw [hcw2, hcw2] at hc2
    exact congrArg eP2 hc2

  -- B.5: `pg24Line ptP1 ptB` hits `{ptP1, ptB, ptP}` ⇒ `F3` determines `F2` on `(b, p)`-fibers
  have hB5 : ∀ q1 q2 q3 q4 a b b' p p' : S,
      F3 q1 q2 q4 b p = F3 q1 q2 q4 b' p' → F2 q1 q3 q4 a b p = F2 q1 q3 q4 a b' p' := by
    intro q1 q2 q3 q4 a b b' p p' h3
    have hinc : ∀ r : PG24Pt, (r ∉ insert ptP2 (pg24Line ptP1 ptB) ∧ r ≠ ptP3) →
        r ∉ ({ptP1, ptP2, ptP3} : Finset PG24Pt) ∧ r ≠ ptB ∧ r ≠ ptP := by decide
    let c₁ := cw (eQ1 q1) (eQ2 q2) (eQ3 q3) q4 (eA a) (eB b) (eP p)
    let c₂ := cw (eQ1 q1) (eQ2 q2) (eQ3 q3) q4 (eA a) (eB b') (eP p')
    have hc3 : c₁.1 ptP3 = c₂.1 ptP3 := by
      rw [hcw3, hcw3]; exact eP3.injective h3
    have hc2 : c₁.1 ptP2 = c₂.1 ptP2 := by
      refine hC.line_recovery ptP1 ptB ptP2 (by decide) (by decide) _ c₁.2 _ c₂.2 (fun r hr => ?_)
      by_cases hrp3 : r = ptP3
      · subst hrp3; exact hc3
      · obtain ⟨hr123, hr_nB, hr_nP⟩ := hinc r ⟨hr, hrp3⟩
        rw [cwX10_val hC o _ _ _ _ _ _ _ r hr123, cwX10_val hC o _ _ _ _ _ _ _ r hr123]
        simp only [hr_nB, hr_nP, ↓reduceIte]
    rw [hcw2, hcw2] at hc2
    exact congrArg eP2 hc2

  -- B.6: `pg24Line ptQ1 ptQ2` hits `{ptQ1, ptQ2, ptQ3, ptP}` ⇒ `(F1, F2)` determines `F3`
  have hB6 : ∀ q1 q1' q2 q2' q3 q3' q4 a b p p' : S,
      F1 q2 q3 q4 a p = F1 q2' q3' q4 a p' →
      F2 q1 q3 q4 a b p = F2 q1' q3' q4 a b p' →
      F3 q1 q2 q4 b p = F3 q1' q2' q4 b p' := by
    intro q1 q1' q2 q2' q3 q3' q4 a b p p' h1 h2
    have hinc : ∀ r : PG24Pt,
        r ∉ insert ptP1 (insert ptP2 (insert ptP3 (pg24Line ptQ1 ptQ2))) →
        r ∉ ({ptP1, ptP2, ptP3} : Finset PG24Pt) ∧ r ≠ ptQ1 ∧ r ≠ ptQ2 ∧ r ≠ ptQ3 ∧ r ≠ ptP := by
      decide
    let c₁ := cw (eQ1 q1) (eQ2 q2) (eQ3 q3) q4 (eA a) (eB b) (eP p)
    let c₂ := cw (eQ1 q1') (eQ2 q2') (eQ3 q3') q4 (eA a) (eB b) (eP p')
    have hc1 : c₁.1 ptP1 = c₂.1 ptP1 := by rw [hcw1, hcw1]; exact eP1.injective h1
    have hc2 : c₁.1 ptP2 = c₂.1 ptP2 := by rw [hcw2, hcw2]; exact eP2.injective h2
    have hc3 : c₁.1 ptP3 = c₂.1 ptP3 := by
      refine hC.line_recovery ptQ1 ptQ2 ptP3 (by decide) (by decide) _ c₁.2 _ c₂.2 (fun r hr => ?_)
      by_cases hrp1 : r = ptP1
      · subst hrp1; exact hc1
      · by_cases hrp2 : r = ptP2
        · subst hrp2; exact hc2
        · have hr' : r ∉ insert ptP1 (insert ptP2 (insert ptP3 (pg24Line ptQ1 ptQ2))) := by
            simp only [Finset.mem_insert, not_or] at hr ⊢; exact ⟨hrp1, hrp2, hr⟩
          obtain ⟨hr123, hr_nq1, hr_nq2, hr_nq3, hr_nP⟩ := hinc r hr'
          rw [cwX10_val hC o _ _ _ _ _ _ _ r hr123, cwX10_val hC o _ _ _ _ _ _ _ r hr123]
          simp only [hr_nq1, hr_nq2, hr_nq3, hr_nP, ↓reduceIte]
    rw [hcw3, hcw3] at hc3
    exact congrArg eP3 hc3

  -- B.7: `pg24Line ptQ4 ptA` hits `{ptQ4, ptA, ptB}` ⇒ `(F1, F3)` determines `F2`
  have hB7 : ∀ q1 q2 q3 q4 q4' a a' b b' p : S,
      F1 q2 q3 q4 a p = F1 q2 q3 q4' a' p →
      F3 q1 q2 q4 b p = F3 q1 q2 q4' b' p →
      F2 q1 q3 q4 a b p = F2 q1 q3 q4' a' b' p := by
    intro q1 q2 q3 q4 q4' a a' b b' p h1 h3
    have hinc : ∀ r : PG24Pt,
        r ∉ insert ptP1 (insert ptP3 (insert ptP2 (pg24Line ptQ4 ptA))) →
        r ∉ ({ptP1, ptP2, ptP3} : Finset PG24Pt) ∧ r ≠ ptQ4 ∧ r ≠ ptA ∧ r ≠ ptB := by decide
    let c₁ := cw (eQ1 q1) (eQ2 q2) (eQ3 q3) q4 (eA a) (eB b) (eP p)
    let c₂ := cw (eQ1 q1) (eQ2 q2) (eQ3 q3) q4' (eA a') (eB b') (eP p)
    have hc1 : c₁.1 ptP1 = c₂.1 ptP1 := by rw [hcw1, hcw1]; exact eP1.injective h1
    have hc3 : c₁.1 ptP3 = c₂.1 ptP3 := by rw [hcw3, hcw3]; exact eP3.injective h3
    have hc2 : c₁.1 ptP2 = c₂.1 ptP2 := by
      refine hC.line_recovery ptQ4 ptA ptP2 (by decide) (by decide) _ c₁.2 _ c₂.2 (fun r hr => ?_)
      by_cases hrp1 : r = ptP1
      · subst hrp1; exact hc1
      · by_cases hrp3 : r = ptP3
        · subst hrp3; exact hc3
        · have hr' : r ∉ insert ptP1 (insert ptP3 (insert ptP2 (pg24Line ptQ4 ptA))) := by
            simp only [Finset.mem_insert, not_or] at hr ⊢; exact ⟨hrp1, hrp3, hr⟩
          obtain ⟨hr123, hr_nq4, hr_nA, hr_nB⟩ := hinc r hr'
          rw [cwX10_val hC o _ _ _ _ _ _ _ r hr123, cwX10_val hC o _ _ _ _ _ _ _ r hr123]
          simp only [hr_nq4, hr_nA, hr_nB, ↓reduceIte]
    rw [hcw2, hcw2] at hc2
    exact congrArg eP2 hc2

  -- Step 3: The Fano `F₇` core (`a = b = p = o`) directly produces an exponent-2 `AddCommGroup S`
  let addS : S → S → S := fun x z => F1 x o z o o
  let addS' : S → S → S := fun y z => F1 o y z o o

  have haddS_zero_right : ∀ x, addS x o = x := hF1_q2
  have haddS_zero_left : ∀ z, addS o z = z := hF1_q4
  have haddS'_zero_right : ∀ y, addS' y o = y := hF1_q3
  have haddS'_zero_left : ∀ z, addS' o z = z := hF1_q4

  have hF1_eq_L : ∀ x y z, F1 x y z o o = addS' y (addS x z) := by
    intro x y z
    have h1 : F1 x o z o o = F1 o o (addS x z) o o := (hF1_q4 (addS x z)).symm
    have h3 : F3 o x z o o = F3 o o (addS x z) o o := (hB2 o x o o z (addS x z) o o o).mp h1
    exact (hB2 o x o y z (addS x z) o o o).mpr h3

  have hF1_eq_R : ∀ x y z, F1 x y z o o = addS x (addS' y z) := by
    intro x y z
    have h1 : F1 o y z o o = F1 o o (addS' y z) o o := (hF1_q4 (addS' y z)).symm
    have h2 : F2 o y z o o o = F2 o o (addS' y z) o o o := (hB3 o o y o z (addS' y z) o o o).mp h1
    exact (hB3 o x y o z (addS' y z) o o o).mpr h2

  have haddS'_eq : ∀ y x, addS' y x = addS x y := by
    intro y x
    have h := (hF1_eq_L x y o).symm.trans (hF1_eq_R x y o)
    simpa only [haddS_zero_right, haddS'_zero_right] using h

  have haddS_assoc : ∀ x z y, addS (addS x z) y = addS x (addS z y) := by
    intro x z y
    have h := (hF1_eq_L x y z).symm.trans (hF1_eq_R x y z)
    rwa [haddS'_eq y (addS x z), haddS'_eq y z] at h

  have hF2_step : ∀ q1 q3 q4, F2 q1 q3 q4 o o o = F2 q1 o (addS q4 q3) o o o := by
    intro q1 q3 q4
    have h1 : F1 o q3 q4 o o = F1 o o (addS q4 q3) o o := by
      rw [hF1_q4]; exact haddS'_eq q3 q4
    exact (hB3 q1 o q3 o q4 (addS q4 q3) o o o).mp h1

  have hF2_0 : ∀ q3 q4, F2 o q3 q4 o o o = addS q4 q3 := by
    intro q3 q4; rw [hF2_step o q3 q4, hF2_q4]

  have hF3_step : ∀ q1 q2 q4, F3 q1 q2 q4 o o = F3 q1 o (addS q2 q4) o o := by
    intro q1 q2 q4
    have h1 : F1 q2 o q4 o o = F1 o o (addS q2 q4) o o := (hF1_q4 (addS q2 q4)).symm
    exact (hB2 q1 q2 o o q4 (addS q2 q4) o o o).mp h1

  have hF3_0 : ∀ q2 q4, F3 o q2 q4 o o = addS q2 q4 := by
    intro q2 q4; rw [hF3_step o q2 q4, hF3_q4]

  let mul1 : S → S → S := fun q1 q4 => F2 q1 o q4 o o o
  have hF3_q1 : ∀ q1 q4, F3 q1 o q4 o o = mul1 q1 q4 := by
    intro q1 q4
    have h2 : F2 q1 o q4 o o o = F2 o o (mul1 q1 q4) o o o := (hF2_q4 (mul1 q1 q4)).symm
    have h3 := (hB1 q1 o o o q4 (mul1 q1 q4) o o o).mp h2
    rwa [hF3_q4] at h3

  have hF3_q1q2 : ∀ q1 q2 q4, F3 q1 q2 q4 o o = addS q2 (mul1 q1 q4) := by
    intro q1 q2 q4
    have h2 : F2 q1 o q4 o o o = F2 o o (mul1 q1 q4) o o o := (hF2_q4 (mul1 q1 q4)).symm
    have h3 := (hB1 q1 o q2 o q4 (mul1 q1 q4) o o o).mp h2
    rwa [hF3_0] at h3

  have hmul1_eq : ∀ q1 q2, mul1 q1 q2 = addS q2 q1 := by
    intro q1 q2
    have h := (hF3_step q1 q2 o).symm.trans (hF3_q1q2 q1 q2 o)
    rw [hF3_q1, haddS_zero_right] at h
    have hmul1_o : mul1 q1 o = q1 := hF2_q1 q1
    rwa [hmul1_o] at h

  have hF2_q1q3 : ∀ q1 q3 q4, F2 q1 q3 q4 o o o = addS (addS q4 q1) q3 := by
    intro q1 q3 q4
    have h3 : F3 q1 o q4 o o = F3 o o (mul1 q1 q4) o o := by rw [hF3_q1, hF3_q4]
    have h2 := (hB1 q1 o o q3 q4 (mul1 q1 q4) o o o).mpr h3
    rw [hF2_0, hmul1_eq] at h2
    exact h2

  have haddS_comm : ∀ x y, addS x y = addS y x := by
    intro x y
    have h := (hF2_step y x o).symm.trans (hF2_q1q3 y x o)
    change mul1 y (addS o x) = addS (addS o y) x at h
    rw [hmul1_eq, haddS_zero_left, haddS_zero_left] at h
    exact h

  -- Build `AddCommGroup S` (using `addS` and right-inverse from bijectivity of `F1 x o · o o`)
  have haddS_inv_exists : ∀ x : S, ∃ y : S, addS y x = o := fun x => by
    rcases (hbij_F1_q2 o x o o).2 o with ⟨y, hy⟩
    exact ⟨y, hy⟩
  let negS : S → S := fun x => (haddS_inv_exists x).choose
  have hnegS_add : ∀ x, addS (negS x) x = o := fun x => (haddS_inv_exists x).choose_spec

  let instGrp : AddCommGroup S :=
    { add := addS
      add_assoc := haddS_assoc
      zero := o
      zero_add := haddS_zero_left
      add_zero := haddS_zero_right
      nsmul := @nsmulRec S ⟨o⟩ ⟨addS⟩
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      neg := negS
      zsmul := @zsmulRec S ⟨o⟩ ⟨addS⟩ ⟨negS⟩ (@nsmulRec S ⟨o⟩ ⟨addS⟩)
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      neg_add_cancel := hnegS_add
      add_comm := haddS_comm }

  -- Re-express `o`-normalized identities using `0 : S` (definitionally equal to `o`):
  have hF1_a0  : ∀ x : S, F1 0 0 0 x 0 = x := hF1_a
  have hF1_p0  : ∀ x : S, F1 0 0 0 0 x = x := hF1_p
  have hF2_q40 : ∀ x : S, F2 0 0 x 0 0 0 = x := hF2_q4
  have hF3_q40 : ∀ x : S, F3 0 0 x 0 0 = x := hF3_q4
  have hF3_b0  : ∀ x : S, F3 0 0 0 x 0 = x := hF3_b

  -- Exact `F₇` formulas in `(S, +, 0)`:
  have hF1_core : ∀ q2 q3 q4 : S, F1 q2 q3 q4 0 0 = q2 + q3 + q4 := by
    intro q2 q3 q4
    change F1 q2 q3 q4 o o = q2 + q3 + q4
    rw [hF1_eq_L q2 q3 q4, haddS'_eq]
    change q2 + q4 + q3 = q2 + q3 + q4
    abel
  have hF2_core : ∀ q1 q3 q4 : S, F2 q1 q3 q4 0 0 0 = q1 + q3 + q4 := by
    intro q1 q3 q4
    change F2 q1 q3 q4 o o o = q1 + q3 + q4
    rw [hF2_q1q3 q1 q3 q4]
    change q4 + q1 + q3 = q1 + q3 + q4
    abel
  have hF3_core : ∀ q1 q2 q4 : S, F3 q1 q2 q4 0 0 = q1 + q2 + q4 := by
    intro q1 q2 q4
    change F3 q1 q2 q4 o o = q1 + q2 + q4
    rw [hF3_q1q2 q1 q2 q4, hmul1_eq]
    change q2 + (q4 + q1) = q1 + q2 + q4
    abel

  -- Characteristic 2 (`∀ x : S, x + x = 0`) in 4 lines from B.6:
  have hchar2 : ∀ x : S, x + x = 0 := by
    intro x
    have h1 : F1 x (-x) 0 0 0 = F1 0 0 0 0 0 := by
      rw [hF1_core, hF1_core]; abel
    have h2 : F2 x (-x) 0 0 0 0 = F2 0 0 0 0 0 0 := by
      rw [hF2_core, hF2_core]; abel
    have h3 := hB6 x 0 x 0 (-x) 0 0 0 0 0 0 h1 h2
    rw [hF3_core, hF3_core] at h3
    simpa using h3

  have hadd_cancel : ∀ x y : S, x + (x + y) = y := fun x y => by
    rw [← add_assoc, hchar2, zero_add]
  have hadd_eq_zero : ∀ x y : S, x + y = 0 ↔ x = y := fun x y => by
    constructor
    · intro h; have := congrArg (· + y) h; rwa [add_assoc, hchar2, add_zero, zero_add] at this
    · rintro rfl; exact hchar2 x

  -- Step 4: `a = b = 0`, arbitrary `p` (via B.6 + B.1, B.2, B.3)
  have hB6_ab0 : ∀ q1 q2 q3 q4 p : S,
      F1 q2 q3 q4 0 p + F2 q1 q3 q4 0 0 p + F3 q1 q2 q4 0 p = q4 := by
    intro q1 q2 q3 q4 p
    let s1 := F1 q2 q3 q4 0 p
    let s2 := F2 q1 q3 q4 0 0 p
    have h1 : F1 q2 q3 q4 0 p = F1 (s1 + q4) 0 q4 0 0 := by
      rw [hF1_core, add_zero, add_assoc, hchar2, add_zero]
    have h2 : F2 q1 q3 q4 0 0 p = F2 (s2 + q4) 0 q4 0 0 0 := by
      rw [hF2_core, add_zero, add_assoc, hchar2, add_zero]
    have h3 := hB6 q1 (s2 + q4) q2 (s1 + q4) q3 0 q4 0 0 p 0 h1 h2
    rw [hF3_core] at h3
    change s1 + s2 + F3 q1 q2 q4 0 p = q4
    rw [h3]
    calc s1 + s2 + (s2 + q4 + (s1 + q4) + q4)
        = (s1 + s1) + (s2 + s2) + (q4 + q4) + q4 := by abel
      _ = q4 := by simp [hchar2]

  let α : S → S := fun p => F2 0 0 0 0 0 p
  let γ : S → S := fun p => F3 0 0 0 0 p

  have hγ_def : ∀ p : S, γ p = p + α p := by
    intro p
    have h := hB6_ab0 0 0 0 0 p
    rw [hF1_p0] at h
    exact (hadd_eq_zero _ _).mp (by rw [← h]; abel)

  have h_sum13 : ∀ q2 q4 p : S,
      F1 q2 0 q4 0 p + F3 0 q2 q4 0 p = F1 0 0 q4 0 p + F3 0 0 q4 0 p := by
    intro q2 q4 p
    have hA := hB6_ab0 0 q2 0 q4 p
    have hB := hB6_ab0 0 0 0 q4 p
    have hEq : F1 q2 0 q4 0 p + F2 0 0 q4 0 0 p + F3 0 q2 q4 0 p =
        F1 0 0 q4 0 p + F2 0 0 q4 0 0 p + F3 0 0 q4 0 p := hA.trans hB.symm
    have h1 : F1 q2 0 q4 0 p + F3 0 q2 q4 0 p =
        F1 q2 0 q4 0 p + F2 0 0 q4 0 0 p + F3 0 q2 q4 0 p + F2 0 0 q4 0 0 p := by
      calc F1 q2 0 q4 0 p + F3 0 q2 q4 0 p
          = F1 q2 0 q4 0 p + F3 0 q2 q4 0 p + (F2 0 0 q4 0 0 p + F2 0 0 q4 0 0 p) := by
              rw [hchar2, add_zero]
        _ = F1 q2 0 q4 0 p + F2 0 0 q4 0 0 p + F3 0 q2 q4 0 p + F2 0 0 q4 0 0 p := by abel
    have h2 : F1 0 0 q4 0 p + F2 0 0 q4 0 0 p + F3 0 0 q4 0 p + F2 0 0 q4 0 0 p =
        F1 0 0 q4 0 p + F3 0 0 q4 0 p := by
      calc F1 0 0 q4 0 p + F2 0 0 q4 0 0 p + F3 0 0 q4 0 p + F2 0 0 q4 0 0 p
          = F1 0 0 q4 0 p + F3 0 0 q4 0 p + (F2 0 0 q4 0 0 p + F2 0 0 q4 0 0 p) := by abel
        _ = F1 0 0 q4 0 p + F3 0 0 q4 0 p := by rw [hchar2, add_zero]
    rw [h1, hEq, h2]

  have h_sum12 : ∀ q3 q4 p : S,
      F1 0 q3 q4 0 p + F2 0 q3 q4 0 0 p = F1 0 0 q4 0 p + F2 0 0 q4 0 0 p := by
    intro q3 q4 p
    have hA := hB6_ab0 0 0 q3 q4 p
    have hB := hB6_ab0 0 0 0 q4 p
    have hEq := hA.trans hB.symm
    have := congrArg (· + F3 0 0 q4 0 p) hEq
    simpa only [add_assoc, hchar2, add_zero] using this

  have h_sum23 : ∀ q1 q4 p : S,
      F2 q1 0 q4 0 0 p + F3 q1 0 q4 0 p = F2 0 0 q4 0 0 p + F3 0 0 q4 0 p := by
    intro q1 q4 p
    have hA := hB6_ab0 q1 0 0 q4 p
    have hB := hB6_ab0 0 0 0 q4 p
    have hEq := hA.trans hB.symm
    have := congrArg (F1 0 0 q4 0 p + ·) hEq
    simpa only [← add_assoc, hchar2, zero_add] using this

  have huv_indep : ∀ q4 p : S,
      F1 0 0 q4 0 p + F2 0 0 q4 0 0 p = p + α p := by
    intro q4 p
    rcases (hbij_F1_q3 0 0 0 p).2 (F1 0 0 q4 0 p) with ⟨q3', h1⟩
    dsimp only at h1
    have h2 := (hB3 0 0 q3' 0 0 q4 0 0 p).mp h1
    calc F1 0 0 q4 0 p + F2 0 0 q4 0 0 p
        = F1 0 q3' 0 0 p + F2 0 q3' 0 0 0 p := by rw [h1, h2]
      _ = F1 0 0 0 0 p + F2 0 0 0 0 0 p := h_sum12 q3' 0 p
      _ = p + α p := by rw [hF1_p0]

  have huw_indep : ∀ q4 p : S,
      F1 0 0 q4 0 p + F3 0 0 q4 0 p = p + γ p := by
    intro q4 p
    rcases (hbij_F1_q2 0 0 0 p).2 (F1 0 0 q4 0 p) with ⟨q2', h1⟩
    dsimp only at h1
    have h3 := (hB2 0 q2' 0 0 0 q4 0 0 p).mp h1
    calc F1 0 0 q4 0 p + F3 0 0 q4 0 p
        = F1 q2' 0 0 0 p + F3 0 q2' 0 0 p := by rw [h1, h3]
      _ = F1 0 0 0 0 p + F3 0 0 0 0 p := h_sum13 q2' 0 p
      _ = p + γ p := by rw [hF1_p0]

  have hvw_indep : ∀ q4 p : S,
      F2 0 0 q4 0 0 p + F3 0 0 q4 0 p = α p + γ p := by
    intro q4 p
    rcases (hbij_F2_q1 0 0 0 0 p).2 (F2 0 0 q4 0 0 p) with ⟨q1', h2⟩
    dsimp only at h2
    have h3 := (hB1 q1' 0 0 0 0 q4 0 0 p).mp h2
    calc F2 0 0 q4 0 0 p + F3 0 0 q4 0 p
        = F2 q1' 0 0 0 0 p + F3 q1' 0 0 0 p := by rw [h2, h3]
      _ = F2 0 0 0 0 0 p + F3 0 0 0 0 p := h_sum23 q1' 0 p
      _ = α p + γ p := rfl

  have hF1_q4p : ∀ q4 p : S, F1 0 0 q4 0 p = q4 + p := by
    intro q4 p
    have hsum := hB6_ab0 0 0 0 q4 p
    have hvw := hvw_indep q4 p
    rw [hγ_def] at hvw
    have hvw' : F2 0 0 q4 0 0 p + F3 0 0 q4 0 p = p := by
      rw [hvw]; calc α p + (p + α p) = p + (α p + α p) := by abel
        _ = p := by rw [hchar2, add_zero]
    rw [add_assoc, hvw'] at hsum
    have := congrArg (· + p) hsum
    simpa only [add_assoc, hchar2, add_zero] using this

  have hF2_q4p : ∀ q4 p : S, F2 0 0 q4 0 0 p = q4 + α p := by
    intro q4 p
    have huv := huv_indep q4 p
    rw [hF1_q4p] at huv
    have := congrArg (q4 + p + ·) huv
    calc F2 0 0 q4 0 0 p
        = q4 + p + (q4 + p + F2 0 0 q4 0 0 p) := (hadd_cancel _ _).symm
      _ = q4 + p + (p + α p) := this
      _ = q4 + α p := by
          calc q4 + p + (p + α p) = q4 + (p + p) + α p := by abel
            _ = q4 + α p := by rw [hchar2, add_zero]

  have hF3_q4p : ∀ q4 p : S, F3 0 0 q4 0 p = q4 + γ p := by
    intro q4 p
    have huw := huw_indep q4 p
    rw [hF1_q4p] at huw
    have := congrArg (q4 + p + ·) huw
    calc F3 0 0 q4 0 p
        = q4 + p + (q4 + p + F3 0 0 q4 0 p) := (hadd_cancel _ _).symm
      _ = q4 + p + (p + γ p) := this
      _ = q4 + γ p := by
          calc q4 + p + (p + γ p) = q4 + (p + p) + γ p := by abel
            _ = q4 + γ p := by rw [hchar2, add_zero]

  -- Step 5: `G(u, v) = v + α(u + v)` and `α(α(x)) + α(x) + x = 0`
  let G : S → S → S := fun u v => F2 0 0 0 u v 0

  have hF2_q4a : ∀ q4 a : S, F2 0 0 q4 a 0 0 = G (F1 0 0 q4 a 0) q4 := by
    intro q4 a
    have h1 : F1 0 0 q4 a 0 = F1 0 0 0 (F1 0 0 q4 a 0) 0 := (hF1_a0 _).symm
    have h3 : F3 0 0 q4 0 0 = F3 0 0 0 q4 0 := by rw [hF3_q40, hF3_b0]
    exact hB7 0 0 0 q4 0 a (F1 0 0 q4 a 0) 0 q4 0 h1 h3

  have hG_formula : ∀ u v : S, G u v = v + α (u + v) := by
    intro u v
    let p := u + v
    rcases (hbij_F1_a 0 0 v 0).2 u with ⟨a', ha'⟩
    dsimp only at ha'
    have h1 : F1 0 0 v 0 p = F1 0 0 v a' 0 := by
      rw [hF1_q4p, ha']; dsimp only [p]
      calc v + (u + v) = u + (v + v) := by abel
        _ = u := by rw [hchar2, add_zero]
    have h2 := hB4 0 0 0 v 0 a' 0 p 0 h1
    rw [hF2_q4p, hF2_q4a, ha'] at h2
    exact h2.symm

  have hα_zero : α 0 = 0 := by
    have h := hG_formula 0 0
    have hG00 : G 0 0 = 0 := hF2_q40 0
    simpa [hG00] using h.symm

  have hα_bij : Function.Bijective α := by
    have hEq : α = fun u => G u 0 := by
      funext u; rw [hG_formula, zero_add, add_zero]
    rw [hEq]
    exact hbij_F2_a 0 0 0 0 0

  have hαγ : ∀ p : S, α (γ p) = p := by
    intro p
    have h3 : F3 0 0 0 0 p = F3 0 0 0 (γ p) 0 := (hF3_b0 (γ p)).symm
    have h2 := hB5 0 0 0 0 0 0 (γ p) p 0 h3
    change α p = G 0 (γ p) at h2
    rw [hG_formula, zero_add, hγ_def p] at h2
    have h2' : α p = p + α p + α (γ p) := by simpa [hγ_def p] using h2
    have := congrArg (p + α p + ·) h2'
    calc α (γ p)
        = p + α p + (p + α p + α (γ p)) := (hadd_cancel _ _).symm
      _ = p + α p + α p := this.symm
      _ = p := by rw [add_assoc, hchar2, add_zero]

  have hγα : ∀ x : S, γ (α x) = x := fun x =>
    hα_bij.1 (hαγ (α x))

  have hγγ : ∀ x : S, γ (γ x) = α x := fun x => by
    rw [hγ_def (γ x), hαγ x, hγ_def x]
    calc x + α x + x = α x + (x + x) := by abel
      _ = α x := by rw [hchar2, add_zero]

  have hα_quad : ∀ x : S, α (α x) + α x + x = 0 := by
    intro x
    have h := hγα x
    rw [hγ_def] at h
    calc α (α x) + α x + x
        = (α x + α (α x)) + x := by abel
      _ = x + x := by rw [h]
      _ = 0 := hchar2 x

  -- Step 6: Additivity `α (u + b) = α u + α b` in 12 lines via B.4, B.5, B.7
  have hF3_bp : ∀ b p : S, F3 0 0 0 b p = α (b + α (p + b)) := by
    intro b p
    have h1 : F1 0 0 0 0 p = F1 0 0 0 p 0 := by rw [hF1_p0, hF1_a0]
    have h2_1 := hB4 0 0 0 0 0 p b p 0 h1
    change F2 0 0 0 0 b p = G p b at h2_1
    rw [hG_formula] at h2_1
    let k := F3 0 0 0 b p
    have h3 : F3 0 0 0 b p = F3 0 0 0 k 0 := (hF3_b0 k).symm
    have h2_2 := hB5 0 0 0 0 0 b k p 0 h3
    change F2 0 0 0 0 b p = G 0 k at h2_2
    rw [hG_formula, zero_add] at h2_2
    have hEq : γ k = b + α (p + b) := by
      rw [hγ_def]; exact h2_2.symm.trans h2_1
    have := congrArg α hEq
    rwa [hαγ] at this

  -- Fundamental 2-variable equation (Equation 2):
  have hEq2 : ∀ p b : S,
      let k := α (b + α (p + b))
      let q4 := γ p + k
      q4 + α p = b + α (q4 + p + b) := by
    intro p b k q4
    rcases (hbij_F1_a 0 0 0 p).2 (q4 + p) with ⟨a, ha⟩
    dsimp only at ha
    have h1_a : F1 0 0 0 a p = F1 0 0 0 (q4 + p) 0 := by rw [ha, hF1_a0]
    have h2_a := hB4 0 0 0 0 a (q4 + p) b p 0 h1_a
    change F2 0 0 0 a b p = G (q4 + p) b at h2_a
    rw [hG_formula] at h2_a
    have h1_cmp : F1 0 0 q4 0 p = F1 0 0 0 a p := by rw [hF1_q4p, ha.symm]
    have h3_cmp : F3 0 0 q4 0 p = F3 0 0 0 b p := by
      rw [hF3_q4p, hF3_bp]
      dsimp only [q4, k]
      calc γ p + α (b + α (p + b)) + γ p
          = α (b + α (p + b)) + (γ p + γ p) := by abel
        _ = α (b + α (p + b)) := by rw [hchar2, add_zero]
    have h2_cmp := hB7 0 0 0 q4 0 0 a 0 b p h1_cmp h3_cmp
    rw [hF2_q4p, h2_a] at h2_cmp
    exact h2_cmp

  have hα_add : ∀ u b : S, α (u + b) = α u + α b := by
    intro u b
    let x := α u
    have hγx : γ x = u := hγα u
    have h := hEq2 b (x + b)
    dsimp only at h
    have hpb : b + (x + b) = x := by
      calc b + (x + b) = x + (b + b) := by abel
        _ = x := by rw [hchar2, add_zero]
    have hk_eq : α (x + b + α (b + (x + b))) = α (u + b) := by
      rw [hpb, ← hγx, hγ_def x]
      congr 1; abel
    let k := α (u + b)
    rw [hk_eq] at h
    change γ b + k + α b = x + b + α (γ b + k + b + (x + b)) at h
    have hL : γ b + k + α b = b + k := by
      rw [hγ_def b]
      calc b + α b + k + α b = b + k + (α b + α b) := by abel
        _ = b + k := by rw [hchar2, add_zero]
    have hR_in : γ b + k + b + (x + b) = γ b + (x + k) := by
      calc γ b + k + b + (x + b) = γ b + (x + k) + (b + b) := by abel
        _ = γ b + (x + k) := by rw [hchar2, add_zero]
    rw [hL, hR_in] at h
    have hstep1 : x + k = α (γ b + (x + k)) := by
      have h1 := congrArg (x + b + ·) h
      have hxb : x + b + (b + k) = x + k := by
        calc x + b + (b + k) = x + (b + b) + k := by abel
          _ = x + k := by rw [hchar2, add_zero]
      calc x + k
          = x + b + (b + k) := hxb.symm
        _ = x + b + (x + b + α (γ b + (x + k))) := h1
        _ = α (γ b + (x + k)) := hadd_cancel _ _
    have hstep2 : α (x + k) = γ b := by
      have h2 := congrArg γ hstep1
      rw [hγα, hγ_def (x + k)] at h2
      have h3 := congrArg (x + k + ·) h2
      calc α (x + k)
          = x + k + (x + k + α (x + k)) := (hadd_cancel _ _).symm
        _ = x + k + (γ b + (x + k)) := h3
        _ = γ b := by
            calc x + k + (γ b + (x + k)) = γ b + ((x + k) + (x + k)) := by abel
              _ = γ b := by rw [hchar2, add_zero]
    have hstep3 : x + k = α b := by
      have h3 := congrArg γ hstep2
      rwa [hγα, hγγ] at h3
    have h4 := congrArg (x + ·) hstep3
    calc α (u + b)
        = x + (x + k) := (hadd_cancel x k).symm
      _ = x + α b := h4
      _ = α u + α b := rfl

  -- Step 7: Package `ω : S ≃+ S` and `Module GF4 S`
  let ω : S ≃+ S :=
    { toEquiv := Equiv.ofBijective α hα_bij
      map_add' := hα_add }

  have hω_sq : ∀ x : S, ω (ω x) + ω x + x = 0 := hα_quad
  have hω_cube : ∀ x : S, ω (ω (ω x)) = x := fun x => by
    have h1 := congrArg ω (hω_sq x)
    have h2 := hω_sq (ω x)
    have hω0 : ω 0 = 0 := map_zero ω
    rw [map_add, map_add, hω0] at h1
    have hsum : ω (ω (ω x)) + x = 0 := by
      have htmp : (ω (ω (ω x)) + ω (ω x) + ω x) + (ω (ω x) + ω x + x) = ω (ω (ω x)) + x := by
        calc (ω (ω (ω x)) + ω (ω x) + ω x) + (ω (ω x) + ω x + x)
            = ω (ω (ω x)) + (ω (ω x) + ω (ω x)) + (ω x + ω x) + x := by abel
          _ = ω (ω (ω x)) + x := by rw [hchar2, hchar2, add_zero, add_zero]
      calc ω (ω (ω x)) + x
          = (ω (ω (ω x)) + ω (ω x) + ω x) + (ω (ω x) + ω x + x) := htmp.symm
        _ = 0 + 0 := by rw [h1, hω_sq x]
        _ = 0 := zero_add 0
    exact (hadd_eq_zero _ _).mp hsum

  let smulGF4 : GF4 → S → S
    | GF4.z0, _ => 0
    | GF4.z1, x => x
    | GF4.w,  x => ω x
    | GF4.w2, x => ω (ω x)

  let modGF4 : Module GF4 S :=
    { smul := smulGF4
      one_smul := fun _ => rfl
      mul_smul := fun c₁ c₂ x => by
        cases c₁ <;> cases c₂
        all_goals dsimp only [HSMul.hSMul, SMul.smul]
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact (map_zero ω).symm
        · rfl
        · rfl
        · exact (hω_cube x).symm
        · exact (by rw [map_zero, map_zero] : (0 : S) = ω (ω 0))
        · rfl
        · exact (hω_cube x).symm
        · exact (by change ω x = ω (ω (ω (ω x))); rw [hω_cube (ω x)])
      smul_zero := fun c => by
        cases c
        · rfl
        · rfl
        · exact map_zero ω
        · exact (by change ω (ω 0) = 0; rw [map_zero, map_zero])
      smul_add := fun c x y => by
        cases c
        · exact (add_zero 0).symm
        · rfl
        · exact map_add ω x y
        · exact (by change ω (ω (x + y)) = ω (ω x) + ω (ω y); rw [map_add, map_add])
      add_smul := fun c₁ c₂ x => by
        cases c₁ <;> cases c₂
        · exact (add_zero 0).symm
        · exact (zero_add x).symm
        · exact (zero_add (ω x)).symm
        · exact (zero_add (ω (ω x))).symm
        · exact (add_zero x).symm
        · exact (hchar2 x).symm
        · change ω (ω x) = x + ω x
          exact (hadd_eq_zero _ _).mp (by rw [← hω_sq x]; abel)
        · change ω x = x + ω (ω x)
          exact (hadd_eq_zero _ _).mp (by rw [← hω_sq x]; abel)
        · exact (add_zero (ω x)).symm
        · change ω (ω x) = ω x + x
          exact (hadd_eq_zero _ _).mp (by rw [← hω_sq x]; abel)
        · exact (hchar2 (ω x)).symm
        · change x = ω x + ω (ω x)
          exact (hadd_eq_zero _ _).mp (by rw [← hω_sq x]; abel)
        · exact (add_zero (ω (ω x))).symm
        · change ω x = ω (ω x) + x
          exact (hadd_eq_zero _ _).mp (by rw [← hω_sq x]; abel)
        · change x = ω (ω x) + ω x
          exact (hadd_eq_zero _ _).mp (by rw [← hω_sq x]; abel)
        · exact (hchar2 (ω (ω x))).symm
      zero_smul := fun _ => rfl }

  exact ⟨instGrp, modGF4, ω, hchar2, hω_sq, fun _ => rfl⟩

end X10Extraction

/-! ## Section 2: Headline Pure-Graph `𝔽₄` Rigidity Theorems on `ag34Graph` -/

/-- **Graph Parameters of `ag34Graph`:** `64` vertices, `47`-regular simple undirected graph. -/
theorem ag34_graph_card_eq_64 : Fintype.card AG34Pt = 64 := card_AG34Pt

theorem ag34_graph_regular_47 (v : AG34Pt) :
    (Finset.univ.filter (ag34Graph.Adj v)).card = 47 := by
  -- Every vertex `v` has `dot v v = 1`, and `{u : dot u v = 0}` is a non-degenerate affine plane
  -- of size `16` in `GF4³` disjoint from `{v}`, so `|{u ≠ v : dot u v ≠ 0}| = 64 - 1 - 16 = 47`.
  let Z := Finset.univ.filter (fun u : AG34Pt => dot v u = 0)
  have hv_notZ : v ∉ Z := by
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [dot_self]; decide
  have hZ_card : Z.card = 16 := by
    let s : GF4 := 1 + v.1 + v.2.1 + v.2.2
    let a0 : GF4 := v.1 + s
    let a1 : GF4 := v.2.1 + s
    let a2 : GF4 := v.2.2 + s
    have hdot_lin : ∀ u : AG34Pt, dot v u = a0 * u.1 + a1 * u.2.1 + a2 * u.2.2 + s := by
      intro ⟨u0, u1, u2⟩
      simp only [dot, a0, a1, a2, s]
      ring
    have ha_sum : a0 + a1 + a2 = 1 := by
      simp only [a0, a1, a2, s]
      have h2 := GF4.two_eq_zero
      calc (v.1 + (1 + v.1 + v.2.1 + v.2.2)) + (v.2.1 + (1 + v.1 + v.2.1 + v.2.2)) +
            (v.2.2 + (1 + v.1 + v.2.1 + v.2.2))
          = 1 + (2 : GF4) * (1 + v.1 + v.2.1 + v.2.2) + (2 : GF4) * (v.1 + v.2.1 + v.2.2) := by
              ring
        _ = 1 := by rw [h2]; simp
    have hnz : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0 := by
      by_contra hall
      push Not at hall
      rcases hall with ⟨h0, h1, h2⟩
      rw [h0, h1, h2] at ha_sum
      exact absurd ha_sum (by decide)
    -- Any nonzero linear form `a0*x + a1*y + a2*z + s = 0` over `GF4` has exactly `16` solutions
    rcases hnz with h0 | h1 | h2
    · let e : GF4 × GF4 → AG34Pt := fun p => ((a1 * p.1 + a2 * p.2 + s) * a0⁻¹, p.1, p.2)
      have him : (Finset.univ : Finset (GF4 × GF4)).image e = Z := by
        ext ⟨u0, u1, u2⟩
        rw [Finset.mem_image]
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, hdot_lin]
        constructor
        · rintro ⟨⟨p1, p2⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, htail⟩
          rcases Prod.mk.inj htail with ⟨rfl, rfl⟩
          have hmul : a0 * ((a1 * p1 + a2 * p2 + s) * a0⁻¹) = a1 * p1 + a2 * p2 + s := by
            rw [mul_comm a0, mul_assoc, inv_mul_cancel₀ h0, mul_one]
          rw [hmul]
          calc (a1 * p1 + a2 * p2 + s) + a1 * p1 + a2 * p2 + s
              = (a1 * p1 + a1 * p1) + (a2 * p2 + a2 * p2) + (s + s) := by ring
            _ = 0 := by simp [GF4.add_self]
        · intro hzero
          refine ⟨(u1, u2), ?_⟩
          have hu0 : (a1 * u1 + a2 * u2 + s) * a0⁻¹ = u0 := by
            have h1 : a0 * u0 = a1 * u1 + a2 * u2 + s := by
              have hadd := congrArg (a0 * u0 + ·) hzero
              calc a0 * u0
                  = a0 * u0 + 0 := (add_zero _).symm
                _ = a0 * u0 + (a0 * u0 + a1 * u1 + a2 * u2 + s) := hadd.symm
                _ = (a0 * u0 + a0 * u0) + (a1 * u1 + a2 * u2 + s) := by ring
                _ = a1 * u1 + a2 * u2 + s := by rw [GF4.add_self, zero_add]
            rw [← h1, mul_comm a0 u0, mul_assoc, mul_inv_cancel₀ h0, mul_one]
          simp only [e, hu0]
      rw [← him, Finset.card_image_of_injective]
      · simp [card_GF4]
      · intro ⟨x1, x2⟩ ⟨y1, y2⟩ heq
        rcases Prod.mk.inj heq with ⟨_, htail⟩
        exact htail
    · let e : GF4 × GF4 → AG34Pt := fun p => (p.1, (a0 * p.1 + a2 * p.2 + s) * a1⁻¹, p.2)
      have him : (Finset.univ : Finset (GF4 × GF4)).image e = Z := by
        ext ⟨u0, u1, u2⟩
        rw [Finset.mem_image]
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, hdot_lin]
        constructor
        · rintro ⟨⟨p0, p2⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, htail⟩
          rcases Prod.mk.inj htail with ⟨rfl, rfl⟩
          have hmul : a1 * ((a0 * p0 + a2 * p2 + s) * a1⁻¹) = a0 * p0 + a2 * p2 + s := by
            rw [mul_comm a1, mul_assoc, inv_mul_cancel₀ h1, mul_one]
          rw [hmul]
          calc a0 * p0 + (a0 * p0 + a2 * p2 + s) + a2 * p2 + s
              = (a0 * p0 + a0 * p0) + (a2 * p2 + a2 * p2) + (s + s) := by ring
            _ = 0 := by simp [GF4.add_self]
        · intro hzero
          refine ⟨(u0, u2), ?_⟩
          have hu1 : (a0 * u0 + a2 * u2 + s) * a1⁻¹ = u1 := by
            have h1' : a1 * u1 = a0 * u0 + a2 * u2 + s := by
              have hadd := congrArg (a1 * u1 + ·) hzero
              calc a1 * u1
                  = a1 * u1 + 0 := (add_zero _).symm
                _ = a1 * u1 + (a0 * u0 + a1 * u1 + a2 * u2 + s) := hadd.symm
                _ = (a1 * u1 + a1 * u1) + (a0 * u0 + a2 * u2 + s) := by ring
                _ = a0 * u0 + a2 * u2 + s := by rw [GF4.add_self, zero_add]
            rw [← h1', mul_comm a1 u1, mul_assoc, mul_inv_cancel₀ h1, mul_one]
          simp only [e, hu1]
      rw [← him, Finset.card_image_of_injective]
      · simp [card_GF4]
      · intro ⟨x1, x2⟩ ⟨y1, y2⟩ heq
        exact Prod.ext (congrArg (fun p : AG34Pt => p.1) heq)
          (congrArg (fun p : AG34Pt => p.2.2) heq)
    · let e : GF4 × GF4 → AG34Pt := fun p => (p.1, p.2, (a0 * p.1 + a1 * p.2 + s) * a2⁻¹)
      have him : (Finset.univ : Finset (GF4 × GF4)).image e = Z := by
        ext ⟨u0, u1, u2⟩
        rw [Finset.mem_image]
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, hdot_lin]
        constructor
        · rintro ⟨⟨p0, p1⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, htail⟩
          rcases Prod.mk.inj htail with ⟨rfl, rfl⟩
          have hmul : a2 * ((a0 * p0 + a1 * p1 + s) * a2⁻¹) = a0 * p0 + a1 * p1 + s := by
            rw [mul_comm a2, mul_assoc, inv_mul_cancel₀ h2, mul_one]
          rw [hmul]
          calc a0 * p0 + a1 * p1 + (a0 * p0 + a1 * p1 + s) + s
              = (a0 * p0 + a0 * p0) + (a1 * p1 + a1 * p1) + (s + s) := by ring
            _ = 0 := by simp [GF4.add_self]
        · intro hzero
          refine ⟨(u0, u1), ?_⟩
          have hu2 : (a0 * u0 + a1 * u1 + s) * a2⁻¹ = u2 := by
            have h2' : a2 * u2 = a0 * u0 + a1 * u1 + s := by
              have hadd := congrArg (a2 * u2 + ·) hzero
              calc a2 * u2
                  = a2 * u2 + 0 := (add_zero _).symm
                _ = a2 * u2 + (a0 * u0 + a1 * u1 + a2 * u2 + s) := hadd.symm
                _ = (a2 * u2 + a2 * u2) + (a0 * u0 + a1 * u1 + s) := by ring
                _ = a0 * u0 + a1 * u1 + s := by rw [GF4.add_self, zero_add]
            rw [← h2', mul_comm a2 u2, mul_assoc, mul_inv_cancel₀ h2, mul_one]
          simp only [e, hu2]
      rw [← him, Finset.card_image_of_injective]
      · simp [card_GF4]
      · intro ⟨x1, x2⟩ ⟨y1, y2⟩ heq
        exact Prod.ext (congrArg (fun p : AG34Pt => p.1) heq)
          (congrArg (fun p : AG34Pt => p.2.1) heq)
  have hAdj_eq : Finset.univ.filter (ag34Graph.Adj v) = Finset.univ \ insert v Z := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      true_and, Z, not_or]
    change (v ≠ u ∧ dot v u ≠ 0) ↔ (u ≠ v ∧ dot v u ≠ 0)
    exact ⟨fun ⟨hne, hdot⟩ => ⟨hne.symm, hdot⟩, fun ⟨hne, hdot⟩ => ⟨hne.symm, hdot⟩⟩
  rw [hAdj_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    card_AG34Pt, Finset.card_insert_of_notMem hv_notZ, hZ_card]

/-- **Main Structural Theorem (Pure-Graph Information-Forced `𝔽₄`-Algebra):**
Every optimal (possibly nonlinear) recoverable code `C ⊆ (AG34Pt → S)` on the pure simple
undirected `64`-vertex, `47`-regular graph `ag34Graph` achieving `C.card = (Fintype.card S)^60`
over any finite nonempty alphabet `S` forces an `𝔽₄`-vector space structure on `S`: an abelian
group `(S, +, 0)` of exponent `2`, a `Module GF4 S`, and an additive automorphism `ω : S ≃+ S`
satisfying `ω(ω(x)) + ω(x) + x = 0`. -/
theorem ag34_optimal_code_forces_f4_structure
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (C : Finset (AG34Pt → S))
    (hrec : IsRecoverableCode ag34Graph C)
    (hcard : C.card = (Fintype.card S) ^ 60) :
    ∃ (inst : AddCommGroup S) (mod : @Module GF4 S _ inst.toAddCommMonoid)
      (ω : @AddEquiv S S inst.toAdd inst.toAdd),
      (∀ x : S, inst.add x x = inst.zero) ∧
      (∀ x : S, inst.add (inst.add (ω (ω x)) (ω x)) x = inst.zero) ∧
      (∀ x : S, mod.smul GF4.w x = ω x) := by
  by_cases hS : 2 ≤ Fintype.card S
  · obtain ⟨C', hC'⟩ := ag34_optimal_code_extracts_pg24 hS C hrec hcard
    exact pg24_code_forces_f4_structure hC'
  · -- Trivial `|S| = 1` case (`0`-dimensional `𝔽₄`-vector space)
    have hcard1 : Fintype.card S = 1 := by
      have hpos : 0 < Fintype.card S := Fintype.card_pos
      omega
    have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let o : S := Classical.arbitrary S
    let instGrp : AddCommGroup S :=
      { add := fun _ _ => o
        add_assoc := fun _ _ _ => Subsingleton.elim _ _
        zero := o
        zero_add := fun _ => Subsingleton.elim _ _
        add_zero := fun _ => Subsingleton.elim _ _
        nsmul := @nsmulRec S ⟨o⟩ ⟨fun _ _ => o⟩
        nsmul_zero := fun _ => Subsingleton.elim _ _
        nsmul_succ := fun _ _ => Subsingleton.elim _ _
        neg := fun _ => o
        zsmul := @zsmulRec S ⟨o⟩ ⟨fun _ _ => o⟩ ⟨fun _ => o⟩ (@nsmulRec S ⟨o⟩ ⟨fun _ _ => o⟩)
        zsmul_zero' := fun _ => Subsingleton.elim _ _
        zsmul_succ' := fun _ _ => Subsingleton.elim _ _
        zsmul_neg' := fun _ _ => Subsingleton.elim _ _
        neg_add_cancel := fun _ => Subsingleton.elim _ _
        add_comm := fun _ _ => Subsingleton.elim _ _ }
    let modGF4 : Module GF4 S :=
      { smul := fun _ _ => o
        one_smul := fun _ => Subsingleton.elim _ _
        mul_smul := fun _ _ _ => Subsingleton.elim _ _
        smul_zero := fun _ => Subsingleton.elim _ _
        smul_add := fun _ _ _ => Subsingleton.elim _ _
        add_smul := fun _ _ _ => Subsingleton.elim _ _
        zero_smul := fun _ => Subsingleton.elim _ _ }
    let ω : S ≃+ S := AddEquiv.refl S
    exact ⟨instGrp, modGF4, ω, fun _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

/-- **Exact Cardinality Consequence:**
Any finite nonempty alphabet `S` supporting an optimal recoverable code of size `|S|^60` on
`ag34Graph` has cardinality a power of `4` (`∃ d : ℕ, Fintype.card S = 4 ^ d`). -/
theorem ag34_optimal_code_card_eq_pow_four
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (C : Finset (AG34Pt → S))
    (hrec : IsRecoverableCode ag34Graph C)
    (hcard : C.card = (Fintype.card S) ^ 60) :
    ∃ d : ℕ, Fintype.card S = 4 ^ d := by
  obtain ⟨inst, mod, _, _, _, _⟩ := ag34_optimal_code_forces_f4_structure C hrec hcard
  let _ : AddCommGroup S := inst
  let _ : Module GF4 S := mod
  refine ⟨Module.finrank GF4 S, ?_⟩
  have h := Module.card_eq_pow_finrank (K := GF4) (V := S)
  rw [GF4.card_eq] at h
  exact h

/-- **Exact Necessary and Sufficient Characterization (`|S| = 4^d`):**
For every finite nonempty alphabet `S`, an optimal recoverable code of size `|S|^60` on
`ag34Graph` exists if and only if `Fintype.card S = 4 ^ d` for some `d : ℕ`. -/
theorem ag34_optimal_code_exists_iff_pow_four
    (S : Type*) [Fintype S] [DecidableEq S] [Nonempty S] :
    (∃ C : Finset (AG34Pt → S),
        IsRecoverableCode ag34Graph C ∧ C.card = (Fintype.card S) ^ 60) ↔
      ∃ d : ℕ, Fintype.card S = 4 ^ d := by
  constructor
  · rintro ⟨C, hrec, hcard⟩
    exact ag34_optimal_code_card_eq_pow_four C hrec hcard
  · rintro ⟨d, hd⟩
    obtain ⟨C0, hrec0, hcard0⟩ := ag34_pow4_attainment d
    have hcard_eq : Fintype.card (Fin d → GF4) = Fintype.card S := by
      rw [Fintype.card_fun, GF4.card_eq, Fintype.card_fin, hd]
    let e : (Fin d → GF4) ≃ S := Fintype.equivOfCardEq hcard_eq
    let push : (AG34Pt → (Fin d → GF4)) → (AG34Pt → S) := fun c v => e (c v)
    have hpush_inj : Function.Injective push := by
      intro c₁ c₂ heq
      funext v
      exact e.injective (congrFun heq v)
    refine ⟨C0.image push, ?_, ?_⟩
    · intro v c₁ hc₁ c₂ hc₂ hnbr
      rcases Finset.mem_image.mp hc₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨x₂, hx₂, rfl⟩
      have hnbr' : ∀ u : AG34Pt, ag34Graph.Adj u v → x₁ u = x₂ u := fun u hadj =>
        e.injective (hnbr u hadj)
      exact congrArg e (hrec0 v x₁ hx₁ x₂ hx₂ hnbr')
    · rw [Finset.card_image_of_injective _ hpush_inj, hcard0, hcard_eq]

/-- **Unconditional Nonlinear Same-Prime-Power Oscillation:**
For every `k : ℕ`, the `64`-vertex, `47`-regular graph `ag34Graph` admits an optimal
(possibly nonlinear) recoverable code of size `(2^k)^60` over `Fin (2 ^ k)` if and only if
`k` is even (`q = 1, 4, 16, 64, …` succeed; `q = 2, 8, 32, 128, …` unconditionally fail). -/
theorem ag34_same_prime_power_oscillation (k : ℕ) :
    (∃ C : Finset (AG34Pt → Fin (2 ^ k)),
        IsRecoverableCode ag34Graph C ∧ C.card = (2 ^ k) ^ 60) ↔ Even k := by
  have : Nonempty (Fin (2 ^ k)) := ⟨⟨0, pow_pos (by decide) k⟩⟩
  have hiff := ag34_optimal_code_exists_iff_pow_four (Fin (2 ^ k))
  simp only [Fintype.card_fin] at hiff
  rw [hiff]
  constructor
  · rintro ⟨d, hd⟩
    have h4 : (4 : ℕ) ^ d = 2 ^ (2 * d) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    rw [h4] at hd
    have hk : k = 2 * d := Nat.pow_right_injective (by decide : 1 < 2) hd
    exact ⟨d, by omega⟩
  · rintro ⟨d, rfl⟩
    refine ⟨d, ?_⟩
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, two_mul]

/-- Helper ruling out non-power-of-4 alphabet sizes for concrete small alphabets. -/
private lemma no_optimal_code_of_not_pow_four (n : ℕ) (hn : 0 < n)
    (hnot : ∀ d : ℕ, n ≠ 4 ^ d) :
    ¬ ∃ C : Finset (AG34Pt → Fin n),
        IsRecoverableCode ag34Graph C ∧ C.card = n ^ 60 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro h
  have hiff := (ag34_optimal_code_exists_iff_pow_four (Fin n)).mp (by simpa using h)
  rcases hiff with ⟨d, hd⟩
  simp only [Fintype.card_fin] at hd
  exact hnot d hd

/-- **Strict Small-Alphabet Separations on `ag34Graph`:**
Explicit unconditional non-existence of optimal recoverable codes over alphabets of sizes
`2, 3, 5, 6, 7, 8, 9`, alongside exact attainment at sizes `4` and `16`. -/
theorem ag34_strict_alphabet_separations :
    (¬ ∃ C : Finset (AG34Pt → Fin 2), IsRecoverableCode ag34Graph C ∧ C.card = 2 ^ 60) ∧
    (¬ ∃ C : Finset (AG34Pt → Fin 3), IsRecoverableCode ag34Graph C ∧ C.card = 3 ^ 60) ∧
    (  ∃ C : Finset (AG34Pt → Fin 4), IsRecoverableCode ag34Graph C ∧ C.card = 4 ^ 60) ∧
    (¬ ∃ C : Finset (AG34Pt → Fin 5), IsRecoverableCode ag34Graph C ∧ C.card = 5 ^ 60) ∧
    (¬ ∃ C : Finset (AG34Pt → Fin 6), IsRecoverableCode ag34Graph C ∧ C.card = 6 ^ 60) ∧
    (¬ ∃ C : Finset (AG34Pt → Fin 7), IsRecoverableCode ag34Graph C ∧ C.card = 7 ^ 60) ∧
    (¬ ∃ C : Finset (AG34Pt → Fin 8), IsRecoverableCode ag34Graph C ∧ C.card = 8 ^ 60) ∧
    (¬ ∃ C : Finset (AG34Pt → Fin 9), IsRecoverableCode ag34Graph C ∧ C.card = 9 ^ 60) ∧
    (  ∃ C : Finset (AG34Pt → Fin 16), IsRecoverableCode ag34Graph C ∧ C.card = 16 ^ 60) := by
  have hpow_ge : ∀ d : ℕ, 2 ≤ d → 16 ≤ 4 ^ d := fun d hd =>
    le_trans (by decide : 16 ≤ 4 ^ 2) (Nat.pow_le_pow_right (by decide) hd)
  have hnot : ∀ n : ℕ, n ∈ ({2, 3, 5, 6, 7, 8, 9} : Finset ℕ) → ∀ d : ℕ, n ≠ 4 ^ d := by
    intro n hn d
    by_cases hd : d < 2
    · interval_cases d <;> (simp only [Finset.mem_insert, Finset.mem_singleton] at hn; omega)
    · have h16 := hpow_ge d (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      omega
  refine ⟨
    no_optimal_code_of_not_pow_four 2 (by decide) (hnot 2 (by decide)),
    no_optimal_code_of_not_pow_four 3 (by decide) (hnot 3 (by decide)),
    (ag34_same_prime_power_oscillation 2).mpr ⟨1, rfl⟩,
    no_optimal_code_of_not_pow_four 5 (by decide) (hnot 5 (by decide)),
    no_optimal_code_of_not_pow_four 6 (by decide) (hnot 6 (by decide)),
    no_optimal_code_of_not_pow_four 7 (by decide) (hnot 7 (by decide)),
    no_optimal_code_of_not_pow_four 8 (by decide) (hnot 8 (by decide)),
    no_optimal_code_of_not_pow_four 9 (by decide) (hnot 9 (by decide)),
    (ag34_same_prime_power_oscillation 4).mpr ⟨2, rfl⟩⟩

end PureGraphF4Rigidity
end InformationForcedAlgebra
