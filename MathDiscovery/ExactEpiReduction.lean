import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Exact Multiplicative `#Epi` Reductions from `#3-SAT`

This standalone module proves exact multiplicative reductions from `#3-SAT` to counting
epimorphisms onto fixed finite groups:
  `Nat.card {f : PresentedGroup R →* G // Function.Surjective f}`
    `= Nat.card (G ≃* G) * Nat.card {a : V → Bool // Φ.SatisfiedBy a}`

We formalize two main theorems:
1. **Odd Dihedral Groups `D_{2n}` (`Odd n`, `3 ≤ n`):**
   Uses a reference copy and two copies per Boolean variable, each presented on two reflection
   generators `s, t` (`s² = t² = (st)ⁿ = 1`), with pairwise commutation of same-reflection images
   across all copies, cross-commutation and pointwise product equal to the reference for each
   variable's two copies, and nested clause commutators `[[φ_{c₁}(s), φ_{c₂}(t)], φ_{c₃}(t)] = 1`.
2. **All Finite Quasisimple Groups `G` (including all finite non-abelian simple groups):**
   Uses a **linear-size** presentation (no pairwise commutation between distinct variables),
   proving that every nontrivial endomorphism of a finite quasisimple group is an automorphism,
   that `γ₃(G) ≠ 1`, and that the exact bijection `Epi(Γ_Φ, G) ≃ Aut(G) × SAT(Φ)` holds.
-/

namespace ExactEpiReduction

open scoped commutatorElement

/-! ## 1. 3-CNF Formulas -/

/-- A literal over variable type `V`: `(v, true)` is `v`, `(v, false)` is `¬v`. -/
abbrev Literal (V : Type*) := V × Bool

/-- A 3-CNF clause is a triple of literals (allowing repeated or complementary literals). -/
abbrev Clause3 (V : Type*) := Literal V × Literal V × Literal V

/-- A 3-CNF formula is a finite list of 3-clauses. -/
structure CNF3 (V : Type*) where
  clauses : List (Clause3 V)

/-- Whether an assignment `a : V → Bool` satisfies a literal. -/
def Literal.eval {V : Type*} (a : V → Bool) (l : Literal V) : Bool :=
  a l.1 == l.2

/-- Whether an assignment `a : V → Bool` satisfies a 3-clause. -/
def Clause3.eval {V : Type*} (a : V → Bool) (c : Clause3 V) : Bool :=
  c.1.eval a || c.2.1.eval a || c.2.2.eval a

/-- Whether an assignment `a : V → Bool` satisfies all clauses of `Φ`. -/
def CNF3.SatisfiedBy {V : Type*} (Φ : CNF3 V) (a : V → Bool) : Prop :=
  ∀ c ∈ Φ.clauses, c.eval a = true

/-- Copy index: `none` is the reference copy; `some (v, b)` is the copy representing
    variable `v` taking value `b : Bool`. -/
abbrev CopyIdx (V : Type*) := Option (V × Bool)

/-- The falsifying copy index for a literal:
    - `(v, true)` (positive literal `x_v`) is falsified when `x_v = false`, i.e., `some (v, false)`.
    - `(v, false)` (negative literal `¬x_v`) is falsified when `x_v = true`, i.e., `some (v, true)`. -/
def falsifyingCopy {V : Type*} (l : Literal V) : CopyIdx V :=
  some (l.1, !l.2)

/-- Group commutator word `[x, y] = x * y * x⁻¹ * y⁻¹` in a free group. -/
def fgComm {α : Type*} (x y : FreeGroup α) : FreeGroup α :=
  x * y * x⁻¹ * y⁻¹

lemma fgComm_map {α G : Type*} [Group G] (f : FreeGroup α →* G) (x y : FreeGroup α) :
    f (fgComm x y) = ⁅f x, f y⁆ := by
  simp [fgComm, commutatorElement_def]

lemma presentedGroup_mk_rel_eq_one {α : Type*} {R : Set (FreeGroup α)} {r : FreeGroup α}
    (hr : r ∈ R) : (PresentedGroup.mk R r : PresentedGroup R) = 1 :=
  (QuotientGroup.eq_one_iff r).mpr (Subgroup.subset_normalClosure hr)

lemma presentedGroup_hom_ext {α G : Type*} [Group G] {R : Set (FreeGroup α)}
    {f₁ f₂ : PresentedGroup R →* G}
    (h : ∀ x : α, f₁ (PresentedGroup.of x) = f₂ (PresentedGroup.of x)) :
    f₁ = f₂ := by
  apply MonoidHom.ext
  intro g
  refine QuotientGroup.induction_on g (fun w => ?_)
  change f₁ (PresentedGroup.mk R w) = f₂ (PresentedGroup.mk R w)
  induction w using FreeGroup.induction_on with
  | one => simp
  | of x => exact h x
  | inv_of x =>
    rw [map_inv, map_inv, map_inv]
    exact congrArg Inv.inv (h x)
  | mul w₁ w₂ ih₁ ih₂ =>
    rw [map_mul, map_mul, map_mul, ih₁, ih₂]

lemma fgLift_of {α G : Type*} [Group G] (f : α → G) (x : α) :
    FreeGroup.lift f (FreeGroup.of x) = f x := by
  simp

lemma presentedGroup_hom_mem_subgroup {α G : Type*} [Group G] {R : Set (FreeGroup α)}
    (f : PresentedGroup R →* G) (H : Subgroup G)
    (h : ∀ x : α, f (PresentedGroup.of x) ∈ H) (g : PresentedGroup R) :
    f g ∈ H := by
  refine QuotientGroup.induction_on g (fun w => ?_)
  change f (PresentedGroup.mk R w) ∈ H
  induction w using FreeGroup.induction_on with
  | one => simp
  | of x => exact h x
  | inv_of x =>
    rw [map_inv, map_inv]
    exact H.inv_mem (h x)
  | mul w₁ w₂ ih₁ ih₂ =>
    rw [map_mul, map_mul]
    exact H.mul_mem ih₁ ih₂

/-! ## 2. Odd Dihedral Groups `D_{2n}` (`Odd n`, `3 ≤ n`) -/

section OddDihedral

/-- Generator index for the odd dihedral presentation: a copy index paired with
    `false` (first reflection `s`) or `true` (second reflection `t`). -/
abbrev DihGen (V : Type*) := CopyIdx V × Bool

/-- Helper to build `FreeGroup.of (c, b)`. -/
def dGen {V : Type*} (c : CopyIdx V) (b : Bool) : FreeGroup (DihGen V) :=
  FreeGroup.of (c, b)

/-- The defining relator set for `Γ_Φ(D_{2n})`. -/
inductive OddDihedralRel (n : ℕ) {V : Type*} (Φ : CNF3 V) : FreeGroup (DihGen V) → Prop
  /-- Each copy's first reflection has order dividing 2: `s_c² = 1`. -/
  | sq_s (c : CopyIdx V) : OddDihedralRel n Φ (dGen c false ^ 2)
  /-- Each copy's second reflection has order dividing 2: `t_c² = 1`. -/
  | sq_t (c : CopyIdx V) : OddDihedralRel n Φ (dGen c true ^ 2)
  /-- Each copy satisfies `(s_c * t_c)ⁿ = 1`. -/
  | prod_pow (c : CopyIdx V) : OddDihedralRel n Φ ((dGen c false * dGen c true) ^ n)
  /-- Images of the same reflection generator in different copies commute. -/
  | same_comm (c₁ c₂ : CopyIdx V) (b : Bool) :
      OddDihedralRel n Φ (fgComm (dGen c₁ b) (dGen c₂ b))
  /-- The two choice copies of each variable have commuting images. -/
  | var_comm (v : V) (b₁ b₂ : Bool) :
      OddDihedralRel n Φ (fgComm (dGen (some (v, false)) b₁) (dGen (some (v, true)) b₂))
  /-- Pointwise product of the two choice copies equals the reference copy on both generators. -/
  | var_prod (v : V) (b : Bool) :
      OddDihedralRel n Φ (dGen (some (v, false)) b * dGen (some (v, true)) b * (dGen none b)⁻¹)
  /-- Clause relator: `[[φ_{c₁}(s), φ_{c₂}(t)], φ_{c₃}(t)] = 1`. -/
  | clause (cl : Clause3 V) (hcl : cl ∈ Φ.clauses) :
      OddDihedralRel n Φ
        (fgComm (fgComm (dGen (falsifyingCopy cl.1) false) (dGen (falsifyingCopy cl.2.1) true))
                (dGen (falsifyingCopy cl.2.2) true))

/-- The set of relators for `D_{2n}` is finite whenever `V` is finite. -/
lemma oddDihedralRel_finite (n : ℕ) {V : Type*} [Finite V] (Φ : CNF3 V) :
    {w | OddDihedralRel n Φ w}.Finite := by
  have h1 : (Set.range (fun c : CopyIdx V => dGen c false ^ 2)).Finite := Set.finite_range _
  have h2 : (Set.range (fun c : CopyIdx V => dGen c true ^ 2)).Finite := Set.finite_range _
  have h3 : (Set.range (fun c : CopyIdx V => (dGen c false * dGen c true) ^ n)).Finite :=
    Set.finite_range _
  have h4 : (Set.range (fun p : CopyIdx V × CopyIdx V × Bool =>
      fgComm (dGen p.1 p.2.2) (dGen p.2.1 p.2.2))).Finite := Set.finite_range _
  have h5 : (Set.range (fun p : V × Bool × Bool =>
      fgComm (dGen (some (p.1, false)) p.2.1) (dGen (some (p.1, true)) p.2.2))).Finite :=
    Set.finite_range _
  have h6 : (Set.range (fun p : V × Bool =>
      dGen (some (p.1, false)) p.2 * dGen (some (p.1, true)) p.2 * (dGen none p.2)⁻¹)).Finite :=
    Set.finite_range _
  have h7 : ((fun cl : Clause3 V =>
      fgComm (fgComm (dGen (falsifyingCopy cl.1) false) (dGen (falsifyingCopy cl.2.1) true))
             (dGen (falsifyingCopy cl.2.2) true)) '' {cl | cl ∈ Φ.clauses}).Finite :=
    (List.finite_toSet Φ.clauses).image _
  refine ((((((h1.union h2).union h3).union h4).union h5).union h6).union h7).subset ?_
  intro w hw
  cases hw with
  | sq_s c => left; left; left; left; left; left; exact ⟨c, rfl⟩
  | sq_t c => left; left; left; left; left; right; exact ⟨c, rfl⟩
  | prod_pow c => left; left; left; left; right; exact ⟨c, rfl⟩
  | same_comm c₁ c₂ b => left; left; left; right; exact ⟨(c₁, c₂, b), rfl⟩
  | var_comm v b₁ b₂ => left; left; right; exact ⟨(v, b₁, b₂), rfl⟩
  | var_prod v b => left; right; exact ⟨(v, b), rfl⟩
  | clause cl hcl => right; exact ⟨cl, hcl, rfl⟩

/-! ### Algebraic Lemmas for Odd `DihedralGroup n` -/

private lemma zmod_two_mul_eq_zero_iff {n : ℕ} (hn : Odd n) (x : ZMod n) :
    2 * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hn
    have hu : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr hcop
    exact hu.mul_left_cancel (by simpa using h)
  · intro h; simp [h]

private lemma zmod_four_mul_eq_zero_iff {n : ℕ} (hn : Odd n) (x : ZMod n) :
    4 * x = 0 ↔ x = 0 := by
  have h4 : (4 : ZMod n) * x = 2 * (2 * x) := by ring
  rw [h4, zmod_two_mul_eq_zero_iff hn, zmod_two_mul_eq_zero_iff hn]

private lemma dih_inv_r {n : ℕ} (k : ZMod n) :
    (DihedralGroup.r k)⁻¹ = DihedralGroup.r (-k) := rfl

private lemma dih_inv_sr {n : ℕ} (k : ZMod n) :
    (DihedralGroup.sr k)⁻¹ = DihedralGroup.sr k := rfl

private lemma dih_sr_ne_one {n : ℕ} (k : ZMod n) :
    DihedralGroup.sr k ≠ (1 : DihedralGroup n) := by
  intro h
  rw [DihedralGroup.one_def] at h
  cases h

/-- In odd `DihedralGroup n`, any element with `x^2 = 1` is either `1` or a reflection `sr k`. -/
private lemma dih_sq_eq_one {n : ℕ} (hn : Odd n) (x : DihedralGroup n) (hx : x ^ 2 = 1) :
    x = 1 ∨ ∃ k : ZMod n, x = DihedralGroup.sr k := by
  cases x with
  | r i =>
    left
    have h1 : DihedralGroup.r (i + i) = DihedralGroup.r (0 : ZMod n) := by
      rw [sq, DihedralGroup.r_mul_r, DihedralGroup.one_def] at hx
      exact hx
    have hi : i + i = 0 := DihedralGroup.r.inj h1
    have h2 : (2 : ZMod n) * i = 0 := by rw [two_mul]; exact hi
    have hi0 : i = 0 := (zmod_two_mul_eq_zero_iff hn i).mp h2
    rw [hi0, DihedralGroup.one_def]
  | sr k =>
    right; exact ⟨k, rfl⟩

/-- In odd `DihedralGroup n`, two commuting reflections are equal. -/
private lemma dih_sr_comm_eq {n : ℕ} (hn : Odd n) (i j : ZMod n)
    (h : DihedralGroup.sr i * DihedralGroup.sr j = DihedralGroup.sr j * DihedralGroup.sr i) :
    i = j := by
  simp only [DihedralGroup.sr_mul_sr] at h
  have hij : j - i = i - j := DihedralGroup.r.inj h
  have h2 : (2 : ZMod n) * (i - j) = 0 := by
    have : (i - j) + (i - j) = 0 := by
      calc (i - j) + (i - j) = (i - j) + (j - i) := by rw [← hij]
        _ = 0 := by ring
    rw [two_mul]; exact this
  have hsub : i - j = 0 := (zmod_two_mul_eq_zero_iff hn _).mp h2
  exact sub_eq_zero.mp hsub

/-- In odd `DihedralGroup n`, a reflection `sr k` has `(sr k)^n = sr k ≠ 1`. -/
private lemma dih_sr_pow_odd {n : ℕ} (hn : Odd n) (k : ZMod n) :
    (DihedralGroup.sr k) ^ n = DihedralGroup.sr k := by
  obtain ⟨m, rfl⟩ := hn
  rw [pow_succ, pow_mul, sq, DihedralGroup.sr_mul_sr, sub_self, ← DihedralGroup.one_def]
  simp

/-- In `DihedralGroup n`, `(r d)^n = 1` for all `d : ZMod n`. -/
private lemma dih_r_pow_n {n : ℕ} (d : ZMod n) :
    (DihedralGroup.r d) ^ n = (1 : DihedralGroup n) := by
  rw [DihedralGroup.r_pow, DihedralGroup.one_def]
  congr 1
  simp

/-- In `DihedralGroup n` (`NeZero n`), `sr i` and `sr j` generate `DihedralGroup n` iff `j - i`
    is a unit in `ZMod n`. -/
private lemma dih_closure_sr_eq_top_iff {n : ℕ} [NeZero n] (i j : ZMod n) :
    Subgroup.closure ({DihedralGroup.sr i, DihedralGroup.sr j} : Set (DihedralGroup n)) = ⊤ ↔
      IsUnit (j - i) := by
  constructor
  · intro htop
    let S : Subgroup (DihedralGroup n) :=
      { carrier := {x | (∃ k : ZMod n, x = DihedralGroup.r (k * (j - i))) ∨
                        (∃ k : ZMod n, x = DihedralGroup.sr (i + k * (j - i)))}
        one_mem' := Or.inl ⟨0, by rw [zero_mul, DihedralGroup.one_def]⟩
        mul_mem' := by
          rintro x y (⟨a, rfl⟩ | ⟨a, rfl⟩) (⟨b, rfl⟩ | ⟨b, rfl⟩)
          · left; exact ⟨a + b, by simp [DihedralGroup.r_mul_r]; ring_nf⟩
          · right; exact ⟨b - a, by simp [DihedralGroup.r_mul_sr]; ring_nf⟩
          · right; exact ⟨a + b, by simp [DihedralGroup.sr_mul_r]; ring_nf⟩
          · left; exact ⟨b - a, by simp [DihedralGroup.sr_mul_sr]; ring_nf⟩
        inv_mem' := by
          rintro x (⟨a, rfl⟩ | ⟨a, rfl⟩)
          · left; exact ⟨-a, by rw [dih_inv_r]; congr 1; ring⟩
          · right; exact ⟨a, by rw [dih_inv_sr]⟩ }
    have hle : Subgroup.closure ({DihedralGroup.sr i, DihedralGroup.sr j} : Set (DihedralGroup n)) ≤ S := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · right; exact ⟨0, by simp⟩
      · right; exact ⟨1, by simp⟩
    rw [htop] at hle
    have hr1 : DihedralGroup.r (1 : ZMod n) ∈ S := hle (Subgroup.mem_top _)
    rcases hr1 with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h1 : (1 : ZMod n) = k * (j - i) := DihedralGroup.r.inj hk
      exact isUnit_iff_exists_inv'.mpr ⟨k, h1.symm⟩
    · exact absurd hk (by simp)
  · intro hu
    rw [eq_top_iff]
    intro x _
    have hsi : DihedralGroup.sr i ∈ Subgroup.closure ({DihedralGroup.sr i, DihedralGroup.sr j} : Set (DihedralGroup n)) :=
      Subgroup.subset_closure (by simp)
    have hsj : DihedralGroup.sr j ∈ Subgroup.closure ({DihedralGroup.sr i, DihedralGroup.sr j} : Set (DihedralGroup n)) :=
      Subgroup.subset_closure (by simp)
    have hrd : DihedralGroup.r (j - i) ∈ Subgroup.closure ({DihedralGroup.sr i, DihedralGroup.sr j} : Set (DihedralGroup n)) := by
      have := Subgroup.mul_mem _ hsi hsj
      simpa [DihedralGroup.sr_mul_sr] using this
    obtain ⟨u, hu'⟩ := hu
    have hinv : ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * (j - i) = 1 := by
      rw [← hu']; exact Units.inv_mul u
    have hrmem : ∀ d : ZMod n, DihedralGroup.r d ∈
        Subgroup.closure ({DihedralGroup.sr i, DihedralGroup.sr j} : Set (DihedralGroup n)) := by
      intro d
      let w : ZMod n := d * ((u⁻¹ : (ZMod n)ˣ) : ZMod n)
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ZMod n) = w := ⟨w.val, ZMod.natCast_zmod_val w⟩
      have hpow : (DihedralGroup.r (j - i)) ^ m = DihedralGroup.r d := by
        rw [DihedralGroup.r_pow, hm]
        congr 1
        calc (j - i) * (d * ((u⁻¹ : (ZMod n)ˣ) : ZMod n))
            = d * (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * (j - i)) := by ring
          _ = d * 1 := by rw [hinv]
          _ = d := mul_one d
      rw [← hpow]
      exact Subgroup.pow_mem _ hrd m
    cases x with
    | r d => exact hrmem d
    | sr k =>
      have : DihedralGroup.sr i * DihedralGroup.r (k - i) = DihedralGroup.sr k := by
        simp [DihedralGroup.sr_mul_r]
      rw [← this]
      exact Subgroup.mul_mem _ hsi (hrmem (k - i))

/-- Explicit nested commutator `[[sr i, sr j], sr j] = r (4 * (j - i))` in `DihedralGroup n`. -/
private lemma dih_nested_comm {n : ℕ} (i j : ZMod n) :
    ⁅⁅DihedralGroup.sr i, DihedralGroup.sr j⁆, DihedralGroup.sr j⁆ =
      DihedralGroup.r (4 * (j - i)) := by
  have h1 : ⁅DihedralGroup.sr i, DihedralGroup.sr j⁆ = DihedralGroup.r (2 * (j - i)) := by
    simp only [commutatorElement_def, dih_inv_sr, DihedralGroup.sr_mul_sr,
      DihedralGroup.r_mul_sr]
    congr 1; ring
  rw [h1]
  simp only [commutatorElement_def, dih_inv_r, dih_inv_sr,
    DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
  congr 1; ring

/-- When `n ≥ 3` is odd and `j - i` is a unit in `ZMod n`, `[[sr i, sr j], sr j] ≠ 1`. -/
private lemma dih_nested_comm_ne_one {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) (i j : ZMod n)
    (hu : IsUnit (j - i)) :
    ⁅⁅DihedralGroup.sr i, DihedralGroup.sr j⁆, DihedralGroup.sr j⁆ ≠ 1 := by
  rw [dih_nested_comm, DihedralGroup.one_def]
  intro h
  have h4 : (4 : ZMod n) * (j - i) = 0 := DihedralGroup.r.inj h
  have hji : j - i = 0 := (zmod_four_mul_eq_zero_iff hn _).mp h4
  rw [hji] at hu
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  exact not_isUnit_zero hu

/-- Every pair `(sr i, sr j)` with `IsUnit (j - i)` defines a unique automorphism of
    `DihedralGroup n` sending `sr 0 ↦ sr i` and `sr 1 ↦ sr j`. -/
private lemma dih_aut_of_sr {n : ℕ} (h3 : 3 ≤ n) (i j : ZMod n)
    (hu : IsUnit (j - i)) :
    ∃! α : DihedralGroup n ≃* DihedralGroup n,
      α (DihedralGroup.sr 0) = DihedralGroup.sr i ∧
      α (DihedralGroup.sr 1) = DihedralGroup.sr j := by
  have : NeZero n := ⟨by omega⟩
  let d : ZMod n := j - i
  let f : DihedralGroup n →* DihedralGroup n :=
    { toFun := fun x => match x with
        | DihedralGroup.r k => DihedralGroup.r (k * d)
        | DihedralGroup.sr k => DihedralGroup.sr (i + k * d)
      map_one' := by change DihedralGroup.r (0 * d) = DihedralGroup.r 0; rw [zero_mul]
      map_mul' := by
        intro x y
        cases x <;> cases y <;>
          simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
                DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr] <;>
          ring_nf }
  have hbij : Function.Bijective f := by
    have hsurj : Function.Surjective f := by
      intro y
      obtain ⟨u, hu'⟩ := hu
      have hinv : ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * d = 1 := by
        dsimp [d]; rw [← hu']; exact Units.inv_mul u
      cases y with
      | r k =>
        refine ⟨DihedralGroup.r (k * ((u⁻¹ : (ZMod n)ˣ) : ZMod n)), ?_⟩
        dsimp [f]; congr 1; rw [mul_assoc, hinv, mul_one]
      | sr k =>
        refine ⟨DihedralGroup.sr ((k - i) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n)), ?_⟩
        dsimp [f]; congr 1; rw [mul_assoc, hinv, mul_one]; ring
    exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  let α : DihedralGroup n ≃* DihedralGroup n := MulEquiv.ofBijective f hbij
  refine ⟨α, ⟨by simp [α, f], by simp [α, f, d]⟩, ?_⟩
  intro β ⟨h0, h1⟩
  ext x
  have hgen : Subgroup.closure ({DihedralGroup.sr (0 : ZMod n), DihedralGroup.sr 1} :
      Set (DihedralGroup n)) = ⊤ := by
    rw [dih_closure_sr_eq_top_iff]
    simp
  have heq : β.toMonoidHom = α.toMonoidHom := by
    apply MonoidHom.eq_of_eqOn_dense (s := {DihedralGroup.sr 0, DihedralGroup.sr 1}) hgen
    rintro y (rfl | rfl)
    · simp [h0, α, f]
    · simp [h1, α, f, d]
  exact congrFun (congrArg DFunLike.coe heq) x

/-- Every automorphism of odd `DihedralGroup n` (`n ≥ 3`) sends `sr 0` and `sr 1` to reflections
    `sr i, sr j` with `IsUnit (j - i)`. -/
private lemma dih_aut_sr_images {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n)
    (α : DihedralGroup n ≃* DihedralGroup n) :
    ∃ i j : ZMod n,
      α (DihedralGroup.sr 0) = DihedralGroup.sr i ∧
      α (DihedralGroup.sr 1) = DihedralGroup.sr j ∧
      IsUnit (j - i) := by
  have : NeZero n := ⟨by omega⟩
  have h0sq : (α (DihedralGroup.sr 0)) ^ 2 = 1 := by
    rw [← map_pow, sq, DihedralGroup.sr_mul_sr, sub_self, ← DihedralGroup.one_def, map_one]
  have h1sq : (α (DihedralGroup.sr 1)) ^ 2 = 1 := by
    rw [← map_pow, sq, DihedralGroup.sr_mul_sr, sub_self, ← DihedralGroup.one_def, map_one]
  have h0ne : α (DihedralGroup.sr 0) ≠ 1 := by
    intro h
    exact dih_sr_ne_one 0 (α.injective (by simpa using h))
  have h1ne : α (DihedralGroup.sr 1) ≠ 1 := by
    intro h
    exact dih_sr_ne_one 1 (α.injective (by simpa using h))
  obtain ⟨i, hi⟩ := (dih_sq_eq_one hn _ h0sq).resolve_left h0ne
  obtain ⟨j, hj⟩ := (dih_sq_eq_one hn _ h1sq).resolve_left h1ne
  refine ⟨i, j, hi, hj, ?_⟩
  rw [← dih_closure_sr_eq_top_iff]
  have htop0 : Subgroup.closure ({DihedralGroup.sr (0 : ZMod n), DihedralGroup.sr 1} :
      Set (DihedralGroup n)) = ⊤ := by
    rw [dih_closure_sr_eq_top_iff]; simp
  have himg : Subgroup.map α.toMonoidHom
      (Subgroup.closure ({DihedralGroup.sr (0 : ZMod n), DihedralGroup.sr 1} :
        Set (DihedralGroup n))) = ⊤ := by
    rw [htop0, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr α.surjective
  rw [MonoidHom.map_closure] at himg
  simpa [Set.image_pair, hi, hj] using himg

/-- Forward map: given `(α, a)` with `α ∈ Aut(D_{2n})` and `a` satisfying `Φ`,
    construct a surjective homomorphism `PresentedGroup (OddDihedralRel n Φ) →* D_{2n}`. -/
noncomputable def oddDihedralToEpi {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) {V : Type*} (Φ : CNF3 V)
    (α : DihedralGroup n ≃* DihedralGroup n) (a : V → Bool) (ha : Φ.SatisfiedBy a) :
    {f : PresentedGroup {w | OddDihedralRel n Φ w} →* DihedralGroup n // Function.Surjective f} := by
  haveI : NeZero n := ⟨by omega⟩
  let gFun : DihGen V → DihedralGroup n := fun ⟨c, b⟩ =>
    let base := if b then α (DihedralGroup.sr 1) else α (DihedralGroup.sr 0)
    match c with
    | none => base
    | some (v, val) => if a v = val then base else 1
  have hrel : ∀ r ∈ {w | OddDihedralRel n Φ w}, FreeGroup.lift gFun r = 1 := by
    intro r hr
    have hs0 : (α (DihedralGroup.sr 0)) ^ 2 = 1 := by
      rw [← map_pow, sq, DihedralGroup.sr_mul_sr, sub_self, ← DihedralGroup.one_def, map_one]
    have hs1 : (α (DihedralGroup.sr 1)) ^ 2 = 1 := by
      rw [← map_pow, sq, DihedralGroup.sr_mul_sr, sub_self, ← DihedralGroup.one_def, map_one]
    have hprod : (α (DihedralGroup.sr 0) * α (DihedralGroup.sr 1)) ^ n = 1 := by
      rw [← map_mul, ← map_pow, DihedralGroup.sr_mul_sr, sub_zero, dih_r_pow_n, map_one]
    cases hr with
    | sq_s c =>
      simp only [dGen, map_pow, fgLift_of, gFun]
      cases c with
      | none => simpa using hs0
      | some p => by_cases h : a p.1 = p.2 <;> simp [h, hs0]
    | sq_t c =>
      simp only [dGen, map_pow, fgLift_of, gFun]
      cases c with
      | none => simpa using hs1
      | some p => by_cases h : a p.1 = p.2 <;> simp [h, hs1]
    | prod_pow c =>
      simp only [dGen, map_pow, map_mul, fgLift_of, gFun]
      cases c with
      | none => simpa using hprod
      | some p => by_cases h : a p.1 = p.2 <;> simp [h, hprod]
    | same_comm c₁ c₂ b =>
      rw [fgComm_map, commutatorElement_eq_one_iff_commute]
      simp only [dGen, fgLift_of, gFun]
      cases c₁ with
      | none =>
        cases c₂ with
        | none => exact Commute.refl _
        | some q => by_cases h : a q.1 = q.2 <;> simp [h, Commute.refl]
      | some p =>
        cases c₂ with
        | none => by_cases h : a p.1 = p.2 <;> simp [h, Commute.refl]
        | some q =>
          by_cases h1 : a p.1 = p.2 <;> by_cases h2 : a q.1 = q.2 <;> simp [h1, h2, Commute.refl]
    | var_comm v b₁ b₂ =>
      rw [fgComm_map, commutatorElement_eq_one_iff_commute]
      simp only [dGen, fgLift_of, gFun]
      cases h : a v <;> simp
    | var_prod v b =>
      simp only [dGen, map_mul, map_inv, fgLift_of, gFun]
      cases h : a v <;> simp
    | clause cl hcl =>
      rw [fgComm_map, fgComm_map]
      simp only [dGen, fgLift_of, gFun, falsifyingCopy]
      have hsat := ha cl hcl
      simp only [Clause3.eval, Literal.eval, Bool.or_eq_true, beq_iff_eq] at hsat
      rcases hsat with (h1 | h2) | h3
      · have : a cl.1.1 ≠ !cl.1.2 := by rw [h1]; cases cl.1.2 <;> decide
        simp [this]
      · have : a cl.2.1.1 ≠ !cl.2.1.2 := by rw [h2]; cases cl.2.1.2 <;> decide
        simp [this]
      · have : a cl.2.2.1 ≠ !cl.2.2.2 := by rw [h3]; cases cl.2.2.2 <;> decide
        simp [this]
  let f : PresentedGroup {w | OddDihedralRel n Φ w} →* DihedralGroup n :=
    PresentedGroup.toGroup hrel
  refine ⟨f, ?_⟩
  rw [← MonoidHom.range_eq_top]
  obtain ⟨i, j, hi, hj, hu⟩ := dih_aut_sr_images hn h3 α
  rw [eq_top_iff, ← (dih_closure_sr_eq_top_iff i j).mpr hu, Subgroup.closure_le]
  rintro x (rfl | rfl)
  · refine ⟨PresentedGroup.of (none, false), ?_⟩
    simp [f, PresentedGroup.toGroup.of, gFun, hi]
  · refine ⟨PresentedGroup.of (none, true), ?_⟩
    simp [f, PresentedGroup.toGroup.of, gFun, hj]

/-- Core structural classification: every surjective homomorphism
    `f : PresentedGroup (OddDihedralRel n Φ) →* D_{2n}` (`n ≥ 3` odd) uniquely determines
    an automorphism `α ∈ Aut(D_{2n})` (its restriction to the reference copy) and a satisfying
    assignment `a : V → Bool` of `Φ`. -/
private lemma oddDihedral_epi_structure {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) {V : Type*}
    (Φ : CNF3 V) (f : PresentedGroup {w | OddDihedralRel n Φ w} →* DihedralGroup n)
    (hsurj : Function.Surjective f) :
    ∃ (i j : ZMod n), IsUnit (j - i) ∧
      f (PresentedGroup.of (none, false)) = DihedralGroup.sr i ∧
      f (PresentedGroup.of (none, true)) = DihedralGroup.sr j ∧
      (∀ v : V,
        (f (PresentedGroup.of (some (v, false), false)) = DihedralGroup.sr i ∧
         f (PresentedGroup.of (some (v, false), true)) = DihedralGroup.sr j ∧
         f (PresentedGroup.of (some (v, true), false)) = 1 ∧
         f (PresentedGroup.of (some (v, true), true)) = 1) ∨
        (f (PresentedGroup.of (some (v, false), false)) = 1 ∧
         f (PresentedGroup.of (some (v, false), true)) = 1 ∧
         f (PresentedGroup.of (some (v, true), false)) = DihedralGroup.sr i ∧
         f (PresentedGroup.of (some (v, true), true)) = DihedralGroup.sr j)) := by
  have : NeZero n := ⟨by omega⟩
  let R : Set (FreeGroup (DihGen V)) := {w | OddDihedralRel n Φ w}
  have hrel : ∀ r, OddDihedralRel n Φ r → f (PresentedGroup.mk R r) = 1 := by
    intro r hr
    rw [presentedGroup_mk_rel_eq_one (R := R) hr, map_one]
  let val (c : CopyIdx V) (b : Bool) : DihedralGroup n := f (PresentedGroup.of (c, b))
  have hof : ∀ x : DihGen V, f (PresentedGroup.mk R (FreeGroup.of x)) = val x.1 x.2 :=
    fun _ => rfl
  have hsq : ∀ c b, (val c b) ^ 2 = 1 := by
    intro c b
    cases b
    · have := hrel _ (OddDihedralRel.sq_s c)
      simpa [val, dGen, hof, map_pow] using this
    · have := hrel _ (OddDihedralRel.sq_t c)
      simpa [val, dGen, hof, map_pow] using this
  have hprod_pow : ∀ c, (val c false * val c true) ^ n = 1 := by
    intro c
    have := hrel _ (OddDihedralRel.prod_pow c)
    simpa [val, dGen, hof, map_pow, map_mul] using this
  have hsame_comm : ∀ c₁ c₂ b, val c₁ b * val c₂ b = val c₂ b * val c₁ b := by
    intro c₁ c₂ b
    have := hrel _ (OddDihedralRel.same_comm c₁ c₂ b)
    have hc : ⁅val c₁ b, val c₂ b⁆ = 1 := by
      have hmap := fgComm_map (f.comp (PresentedGroup.mk R)) (dGen c₁ b) (dGen c₂ b)
      simpa [val, dGen, hof, MonoidHom.comp_apply] using hmap.symm.trans this
    exact commutatorElement_eq_one_iff_commute.mp hc
  have hvar_comm : ∀ v b₁ b₂,
      val (some (v, false)) b₁ * val (some (v, true)) b₂ =
      val (some (v, true)) b₂ * val (some (v, false)) b₁ := by
    intro v b₁ b₂
    have := hrel _ (OddDihedralRel.var_comm v b₁ b₂)
    have hc : ⁅val (some (v, false)) b₁, val (some (v, true)) b₂⁆ = 1 := by
      have hmap := fgComm_map (f.comp (PresentedGroup.mk R))
        (dGen (some (v, false)) b₁) (dGen (some (v, true)) b₂)
      simpa [val, dGen, hof, MonoidHom.comp_apply] using hmap.symm.trans this
    exact commutatorElement_eq_one_iff_commute.mp hc
  have hvar_prod : ∀ v b, val (some (v, false)) b * val (some (v, true)) b = val none b := by
    intro v b
    have := hrel _ (OddDihedralRel.var_prod v b)
    have hmul : val (some (v, false)) b * val (some (v, true)) b * (val none b)⁻¹ = 1 := by
      simpa [val, dGen, hof, map_mul, map_inv] using this
    exact mul_inv_eq_one.mp hmul
  -- Step 1: All `false`-images lie in `{1, sr i}` and all `true`-images lie in `{1, sr j}`.
  have hex_i : ∃ i : ZMod n, ∀ c : CopyIdx V, val c false = 1 ∨ val c false = DihedralGroup.sr i := by
    by_cases h : ∃ c, val c false ≠ 1
    · obtain ⟨c₀, hc₀⟩ := h
      obtain ⟨i, hi⟩ := (dih_sq_eq_one hn _ (hsq c₀ false)).resolve_left hc₀
      refine ⟨i, fun c => ?_⟩
      rcases dih_sq_eq_one hn _ (hsq c false) with h1 | ⟨i', hi'⟩
      · exact Or.inl h1
      · right
        have hcomm := hsame_comm c c₀ false
        rw [hi', hi] at hcomm
        rw [hi', dih_sr_comm_eq hn i' i hcomm]
    · push Not at h
      exact ⟨0, fun c => Or.inl (h c)⟩
  have hex_j : ∃ j : ZMod n, ∀ c : CopyIdx V, val c true = 1 ∨ val c true = DihedralGroup.sr j := by
    by_cases h : ∃ c, val c true ≠ 1
    · obtain ⟨c₀, hc₀⟩ := h
      obtain ⟨j, hj⟩ := (dih_sq_eq_one hn _ (hsq c₀ true)).resolve_left hc₀
      refine ⟨j, fun c => ?_⟩
      rcases dih_sq_eq_one hn _ (hsq c true) with h1 | ⟨j', hj'⟩
      · exact Or.inl h1
      · right
        have hcomm := hsame_comm c c₀ true
        rw [hj', hj] at hcomm
        rw [hj', dih_sr_comm_eq hn j' j hcomm]
    · push Not at h
      exact ⟨0, fun c => Or.inl (h c)⟩
  obtain ⟨i, hi_all⟩ := hex_i
  obtain ⟨j, hj_all⟩ := hex_j
  -- Step 2: Surjectivity forces `{sr i, sr j}` to generate `DihedralGroup n`.
  have hu : IsUnit (j - i) := by
    rw [← dih_closure_sr_eq_top_iff, eq_top_iff]
    intro x _
    obtain ⟨g, rfl⟩ := hsurj x
    refine presentedGroup_hom_mem_subgroup f _ ?_ g
    rintro ⟨c, b⟩
    change val c b ∈ _
    cases b
    · rcases hi_all c with h1 | h1
      · rw [h1]; exact Subgroup.one_mem _
      · rw [h1]; exact Subgroup.subset_closure (by simp)
    · rcases hj_all c with h2 | h2
      · rw [h2]; exact Subgroup.one_mem _
      · rw [h2]; exact Subgroup.subset_closure (by simp)
  -- Step 3: For every copy c, `(val c false, val c true)` is either `(1, 1)` or `(sr i, sr j)`.
  have hcopy : ∀ c : CopyIdx V,
      (val c false = 1 ∧ val c true = 1) ∨
      (val c false = DihedralGroup.sr i ∧ val c true = DihedralGroup.sr j) := by
    intro c
    rcases hi_all c with h1 | h1 <;> rcases hj_all c with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exfalso
      have hp := hprod_pow c
      rw [h1, h2, one_mul, dih_sr_pow_odd hn] at hp
      exact dih_sr_ne_one j hp
    · exfalso
      have hp := hprod_pow c
      rw [h1, h2, mul_one, dih_sr_pow_odd hn] at hp
      exact dih_sr_ne_one i hp
    · exact Or.inr ⟨h1, h2⟩
  -- Step 4: `sr i` and `sr j` do not commute.
  have hij_ne : i ≠ j := by
    intro heq
    rw [heq, sub_self] at hu
    have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
    exact not_isUnit_zero hu
  have hsr_ncomm : DihedralGroup.sr i * DihedralGroup.sr j ≠
      DihedralGroup.sr j * DihedralGroup.sr i :=
    fun h => hij_ne (dih_sr_comm_eq hn i j h)
  -- Step 5: `val none` cannot be `(1, 1)`.
  have href : val none false = DihedralGroup.sr i ∧ val none true = DihedralGroup.sr j := by
    rcases hcopy none with ⟨hn0, hn1⟩ | href
    · exfalso
      have hall1 : ∀ c : CopyIdx V, ∀ b : Bool, val c b = 1 := by
        intro c b
        cases c with
        | none => cases b <;> assumption
        | some p =>
          obtain ⟨v, side⟩ := p
          have hvp0 := hvar_prod v false
          have hvp1 := hvar_prod v true
          rw [hn0] at hvp0; rw [hn1] at hvp1
          rcases hcopy (some (v, false)) with ⟨hf0, hf1⟩ | ⟨hf0, hf1⟩
          · rw [hf0, one_mul] at hvp0; rw [hf1, one_mul] at hvp1
            cases side <;> cases b <;> assumption
          · exfalso
            rcases hcopy (some (v, true)) with ⟨ht0, ht1⟩ | ⟨ht0, ht1⟩
            · rw [hf0, ht0, mul_one] at hvp0
              exact dih_sr_ne_one i hvp0
            · have hvc := hvar_comm v false true
              rw [hf0, ht1] at hvc
              exact hsr_ncomm hvc
      have hf1 : f = 1 := presentedGroup_hom_ext (fun y => hall1 y.1 y.2)
      obtain ⟨g, hg⟩ := hsurj (DihedralGroup.sr 0)
      rw [hf1, MonoidHom.one_apply] at hg
      exact dih_sr_ne_one 0 hg.symm
    · exact href
  -- Step 6: For every variable v, exactly one of `(v, false)` and `(v, true)` is `(sr i, sr j)`.
  refine ⟨i, j, hu, href.1, href.2, ?_⟩
  intro v
  have hvp0 := hvar_prod v false
  rw [href.1] at hvp0
  rcases hcopy (some (v, false)) with ⟨hf0, hf1⟩ | ⟨hf0, hf1⟩
  · rcases hcopy (some (v, true)) with ⟨ht0, ht1⟩ | ⟨ht0, ht1⟩
    · rw [hf0, ht0, mul_one] at hvp0
      exact absurd hvp0.symm (dih_sr_ne_one i)
    · exact Or.inr ⟨hf0, hf1, ht0, ht1⟩
  · rcases hcopy (some (v, true)) with ⟨ht0, ht1⟩ | ⟨ht0, ht1⟩
    · exact Or.inl ⟨hf0, hf1, ht0, ht1⟩
    · exfalso
      have hvc := hvar_comm v false true
      rw [hf0, ht1] at hvc
      exact hsr_ncomm hvc

/-- **Main Theorem 1 (Bijection):** For every odd `n ≥ 3` and every 3-CNF formula `Φ`,
    the epimorphisms `PresentedGroup (OddDihedralRel n Φ) →* D_{2n}` are in explicit
    bijection with `Aut(D_{2n}) × SAT(Φ)`. -/
noncomputable def oddDihedralEpiEquiv (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) {V : Type*} (Φ : CNF3 V) :
    {f : PresentedGroup {w | OddDihedralRel n Φ w} →* DihedralGroup n // Function.Surjective f} ≃
      (DihedralGroup n ≃* DihedralGroup n) × {a : V → Bool // Φ.SatisfiedBy a} := by
  classical
  let R : Set (FreeGroup (DihGen V)) := {w | OddDihedralRel n Φ w}
  let invFun :
      (DihedralGroup n ≃* DihedralGroup n) × {a : V → Bool // Φ.SatisfiedBy a} →
      {f : PresentedGroup R →* DihedralGroup n // Function.Surjective f} :=
    fun ⟨α, ⟨a, ha⟩⟩ => oddDihedralToEpi hn h3 Φ α a ha
  let toFun :
      {f : PresentedGroup R →* DihedralGroup n // Function.Surjective f} →
      (DihedralGroup n ≃* DihedralGroup n) × {a : V → Bool // Φ.SatisfiedBy a} := fun ⟨f, hsurj⟩ =>
    let hstr := oddDihedral_epi_structure hn h3 Φ f hsurj
    let i := hstr.choose
    let j := hstr.choose_spec.choose
    let hspec := hstr.choose_spec.choose_spec
    let hu := hspec.1
    let α := (dih_aut_of_sr h3 i j hu).choose
    let a : V → Bool := fun v => decide (f (PresentedGroup.of (some (v, true), false)) ≠ 1)
    have ha : Φ.SatisfiedBy a := by
      intro cl hcl
      by_contra hfalse
      have hne : cl.eval a = false := Bool.eq_false_iff.mpr hfalse
      simp only [Clause3.eval, Literal.eval, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hne
      rcases hne with ⟨⟨hl1, hl2⟩, hl3⟩
      have hactive : ∀ (l : Literal V), a l.1 ≠ l.2 →
          f (PresentedGroup.of (falsifyingCopy l, false)) = DihedralGroup.sr i ∧
          f (PresentedGroup.of (falsifyingCopy l, true)) = DihedralGroup.sr j := by
        intro l hl
        rcases hspec.2.2.2 l.1 with ⟨hf0, hf1, ht0, ht1⟩ | ⟨hf0, hf1, ht0, ht1⟩
        · have hav : a l.1 = false := by simp only [a, ht0, ne_eq, not_true_eq_false, decide_false]
          have hlt : l.2 = true := by
            rw [hav] at hl
            cases h : l.2
            · exact absurd h.symm hl
            · rfl
          simp [falsifyingCopy, hlt, hf0, hf1, i, j]
        · have hav : a l.1 = true := by
            simp only [a, ht0, ne_eq, decide_eq_true_eq]
            exact dih_sr_ne_one i
          have hlf : l.2 = false := by
            rw [hav] at hl
            cases h : l.2
            · rfl
            · exact absurd h.symm hl
          simp [falsifyingCopy, hlf, ht0, ht1, i, j]
      have hc1 := (hactive cl.1 hl1).1
      have hc2 := (hactive cl.2.1 hl2).2
      have hc3 := (hactive cl.2.2 hl3).2
      have hcl_rel : f (PresentedGroup.mk R (fgComm
          (fgComm (dGen (falsifyingCopy cl.1) false) (dGen (falsifyingCopy cl.2.1) true))
          (dGen (falsifyingCopy cl.2.2) true))) = 1 := by
        rw [presentedGroup_mk_rel_eq_one (R := R) (OddDihedralRel.clause cl hcl), map_one]
      have hcomm1 : ⁅⁅DihedralGroup.sr i, DihedralGroup.sr j⁆, DihedralGroup.sr j⁆ = 1 := by
        have hm1 := fgComm_map (f.comp (PresentedGroup.mk R))
          (fgComm (dGen (falsifyingCopy cl.1) false) (dGen (falsifyingCopy cl.2.1) true))
          (dGen (falsifyingCopy cl.2.2) true)
        have hm2 := fgComm_map (f.comp (PresentedGroup.mk R))
          (dGen (falsifyingCopy cl.1) false) (dGen (falsifyingCopy cl.2.1) true)
        rw [hm2] at hm1
        have hval : ⁅⁅f (PresentedGroup.of (falsifyingCopy cl.1, false)),
                      f (PresentedGroup.of (falsifyingCopy cl.2.1, true))⁆,
                    f (PresentedGroup.of (falsifyingCopy cl.2.2, true))⁆ = 1 := by
          simpa [dGen, PresentedGroup.of, MonoidHom.comp_apply] using hm1.symm.trans hcl_rel
        rw [hc1, hc2, hc3] at hval
        exact hval
      exact dih_nested_comm_ne_one hn h3 i j hu hcomm1
    (α, ⟨a, ha⟩)
  refine ⟨toFun, invFun, ?_, ?_⟩
  · -- left_inv
    rintro ⟨f, hsurj⟩
    apply Subtype.ext
    let hstr := oddDihedral_epi_structure hn h3 Φ f hsurj
    let i := hstr.choose
    let j := hstr.choose_spec.choose
    let hspec := hstr.choose_spec.choose_spec
    let hu := hspec.1
    let α := (dih_aut_of_sr h3 i j hu).choose
    have hα := (dih_aut_of_sr h3 i j hu).choose_spec.1
    have hα0 : α (DihedralGroup.sr 0) = DihedralGroup.sr i := hα.1
    have hα1 : α (DihedralGroup.sr 1) = DihedralGroup.sr j := hα.2
    have hgen_eq : ∀ x : DihGen V,
        (oddDihedralToEpi hn h3 Φ α (toFun ⟨f, hsurj⟩).2.1 (toFun ⟨f, hsurj⟩).2.2).1
          (PresentedGroup.of x) = f (PresentedGroup.of x) := by
      rintro ⟨c, b⟩
      simp only [oddDihedralToEpi, PresentedGroup.toGroup.of]
      cases c with
      | none =>
        cases b
        · simp only [Bool.false_eq_true, ite_false]; exact hα0.trans hspec.2.1.symm
        · simp only [ite_true]; exact hα1.trans hspec.2.2.1.symm
      | some p =>
        obtain ⟨v, val⟩ := p
        rcases hspec.2.2.2 v with ⟨hf0, hf1, ht0, ht1⟩ | ⟨hf0, hf1, ht0, ht1⟩
        · have hav : (toFun ⟨f, hsurj⟩).2.1 v = false := by
            simp only [toFun, ht0, ne_eq, not_true_eq_false, decide_false]
          cases val <;> cases b <;> simp [hav, hα0, hα1, hf0, hf1, ht0, ht1, i, j]
        · have hav : (toFun ⟨f, hsurj⟩).2.1 v = true := by
            simp only [toFun, ht0, ne_eq, decide_eq_true_eq]
            exact dih_sr_ne_one i
          cases val <;> cases b <;> simp [hav, hα0, hα1, hf0, hf1, ht0, ht1, i, j]
    exact presentedGroup_hom_ext hgen_eq
  · -- right_inv
    rintro ⟨α, ⟨a, ha⟩⟩
    obtain ⟨i₀, j₀, hi₀, hj₀, hu₀⟩ := dih_aut_sr_images hn h3 α
    apply Prod.ext
    · dsimp only [toFun, invFun]
      let f := (oddDihedralToEpi hn h3 Φ α a ha).1
      let hsurj := (oddDihedralToEpi hn h3 Φ α a ha).2
      let hstr := oddDihedral_epi_structure hn h3 Φ f hsurj
      let i := hstr.choose
      let j := hstr.choose_spec.choose
      let hspec := hstr.choose_spec.choose_spec
      have hi : i = i₀ := by
        have h1 : f (PresentedGroup.of (none, false)) = DihedralGroup.sr i := hspec.2.1
        have h2 : f (PresentedGroup.of (none, false)) = DihedralGroup.sr i₀ := by
          simp [f, oddDihedralToEpi, PresentedGroup.toGroup.of, hi₀]
        exact DihedralGroup.sr.inj (h1.symm.trans h2)
      have hj : j = j₀ := by
        have h1 : f (PresentedGroup.of (none, true)) = DihedralGroup.sr j := hspec.2.2.1
        have h2 : f (PresentedGroup.of (none, true)) = DihedralGroup.sr j₀ := by
          simp [f, oddDihedralToEpi, PresentedGroup.toGroup.of, hj₀]
        exact DihedralGroup.sr.inj (h1.symm.trans h2)
      have huniq := (dih_aut_of_sr h3 i j hspec.1).choose_spec.2 α
        ⟨by rw [hi]; exact hi₀, by rw [hj]; exact hj₀⟩
      exact huniq.symm
    · apply Subtype.ext
      funext v
      dsimp only [toFun, invFun]
      simp only [oddDihedralToEpi, PresentedGroup.toGroup.of]
      cases h : a v
      · simp
      · simp only [ite_true, ne_eq, decide_eq_true_eq, hi₀]
        exact dih_sr_ne_one i₀

/-- **Main Theorem 1 (Exact Cardinality Formula):**
    For every odd `n ≥ 3` and 3-CNF formula `Φ`,
    `#Epi(Γ_Φ, D_{2n}) = |Aut(D_{2n})| * #SAT(Φ)`. -/
theorem oddDihedralEpiCard (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) {V : Type*} (Φ : CNF3 V) :
    Nat.card {f : PresentedGroup {w | OddDihedralRel n Φ w} →* DihedralGroup n //
      Function.Surjective f} =
    Nat.card (DihedralGroup n ≃* DihedralGroup n) *
    Nat.card {a : V → Bool // Φ.SatisfiedBy a} := by
  rw [Nat.card_congr (oddDihedralEpiEquiv n hn h3 Φ), Nat.card_prod]

end OddDihedral

/-! ## 3. All Finite Quasisimple Groups (Linear-Size Presentation, Zero Pairwise Commutation) -/

section Quasisimple

/-- A group `G` is **quasisimple** if it is nontrivial, perfect (`[G, G] = G`),
    and every proper normal subgroup is contained in `Z(G)`. -/
structure IsQuasisimple (G : Type*) [Group G] : Prop where
  nontrivial : Nontrivial G
  perfect : commutator G = ⊤
  proper_normal_le_center : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → N ≤ Subgroup.center G

/-- Every finite non-abelian simple group is quasisimple. -/
lemma isQuasisimple_of_simple_nonabelian {G : Type*} [Group G] [IsSimpleGroup G]
    (hnab : ¬ ∀ a b : G, a * b = b * a) : IsQuasisimple G where
  nontrivial := IsSimpleGroup.toNontrivial
  perfect := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator G) with hbot | htop
    · exfalso
      apply hnab
      intro a b
      have hc : ⁅a, b⁆ ∈ commutator G :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      rw [hbot, Subgroup.mem_bot] at hc
      exact commutatorElement_eq_one_iff_commute.mp hc
    · exact htop
  proper_normal_le_center := fun N hN hne => by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with rfl | htop
    · exact bot_le
    · exact absurd htop hne

/-- In a quasisimple group `G`, `γ₃(G) = [[G, G], G] = G ≠ 1`, so `∃ a b c, [[a, b], c] ≠ 1`. -/
lemma quasisimple_exists_gamma3_witness {G : Type*} [Group G] (hQ : IsQuasisimple G) :
    ∃ a b c : G, ⁅⁅a, b⁆, c⁆ ≠ 1 := by
  by_contra hall
  push Not at hall
  have hcomm_le : commutator G ≤ Subgroup.center G := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro x ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_center_iff]
    intro c
    exact (commutatorElement_eq_one_iff_commute.mp (hall a b c)).symm
  rw [hQ.perfect] at hcomm_le
  have hbot : commutator G = ⊥ := by
    rw [commutator_eq_closure, eq_bot_iff, Subgroup.closure_le]
    rintro x ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
    have ha := hcomm_le (Subgroup.mem_top a)
    rw [Subgroup.mem_center_iff] at ha
    exact (ha b).symm
  rw [hQ.perfect] at hbot
  obtain ⟨g, h, hne⟩ := hQ.nontrivial.exists_pair_ne
  have hg1 : g = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top g)
  have hh1 : h = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top h)
  exact hne (hg1.trans hh1.symm)

/-- **Key Lemma:** Every nontrivial endomorphism of a finite quasisimple group is surjective. -/
lemma quasisimple_endo_eq_one_or_surjective {G : Type*} [Group G] [Finite G]
    (hQ : IsQuasisimple G) (φ : G →* G) :
    φ = 1 ∨ Function.Surjective φ := by
  by_cases hker : φ.ker = ⊤
  · left
    ext g
    exact φ.mem_ker.mp (hker ▸ Subgroup.mem_top g)
  · right
    let Z := Subgroup.center G
    let ψ : G →* G ⧸ Z := (QuotientGroup.mk' Z).comp φ
    have hψker_ne_top : ψ.ker ≠ ⊤ := by
      intro htop
      have hrange_le : φ.range ≤ Z := by
        rintro _ ⟨g, rfl⟩
        have hg : ψ g = 1 := ψ.mem_ker.mp (htop ▸ Subgroup.mem_top g)
        exact (QuotientGroup.eq_one_iff (φ g)).mp hg
      apply hker
      rw [eq_top_iff, ← hQ.perfect, commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement,
        commutatorElement_eq_one_iff_commute]
      have ha : φ a ∈ Z := hrange_le ⟨a, rfl⟩
      rw [Subgroup.mem_center_iff] at ha
      exact (ha (φ b)).symm
    have hψker_le : ψ.ker ≤ Z := hQ.proper_normal_le_center ψ.ker inferInstance hψker_ne_top
    have hψ_surj : Function.Surjective ψ := by
      have hcard_le : Nat.card (G ⧸ Z) ≤ Nat.card (G ⧸ ψ.ker) := by
        have hsurj_q : Function.Surjective (QuotientGroup.map ψ.ker Z (MonoidHom.id G) hψker_le) := by
          intro y
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
          exact ⟨QuotientGroup.mk g, rfl⟩
        exact Nat.card_le_card_of_surjective _ hsurj_q
      have hcard_range : Nat.card ψ.range = Nat.card (G ⧸ ψ.ker) :=
        (Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ)).symm
      have hcard_top : Nat.card (G ⧸ Z) ≤ Nat.card ψ.range := hcard_range ▸ hcard_le
      have hrange_top : ψ.range = ⊤ := by
        apply Subgroup.eq_top_of_card_eq
        exact le_antisymm (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective) hcard_top
      exact MonoidHom.range_eq_top.mp hrange_top
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hQ.perfect, commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨g₁, g₂, rfl⟩
    obtain ⟨x₁, hx₁⟩ := hψ_surj (QuotientGroup.mk g₁)
    obtain ⟨x₂, hx₂⟩ := hψ_surj (QuotientGroup.mk g₂)
    have hz₁ : (φ x₁)⁻¹ * g₁ ∈ Z := (QuotientGroup.eq).mp hx₁
    have hz₂ : (φ x₂)⁻¹ * g₂ ∈ Z := (QuotientGroup.eq).mp hx₂
    set z₁ := (φ x₁)⁻¹ * g₁
    set z₂ := (φ x₂)⁻¹ * g₂
    have hg₁ : g₁ = φ x₁ * z₁ := by simp [z₁]
    have hg₂ : g₂ = φ x₂ * z₂ := by simp [z₂]
    have hcomm : ⁅g₁, g₂⁆ = ⁅φ x₁, φ x₂⁆ := by
      rw [hg₁, hg₂, commutatorElement_def, commutatorElement_def]
      have c1 : ∀ u, u * z₁ = z₁ * u := fun u => Subgroup.mem_center_iff.mp hz₁ u
      have c2 : ∀ u, u * z₂ = z₂ * u := fun u => Subgroup.mem_center_iff.mp hz₂ u
      simp only [mul_inv_rev]
      calc φ x₁ * z₁ * (φ x₂ * z₂) * (z₁⁻¹ * (φ x₁)⁻¹) * (z₂⁻¹ * (φ x₂)⁻¹)
          = φ x₁ * (z₁ * φ x₂) * z₂ * z₁⁻¹ * (φ x₁)⁻¹ * z₂⁻¹ * (φ x₂)⁻¹ := by group
        _ = φ x₁ * (φ x₂ * z₁) * z₂ * z₁⁻¹ * (φ x₁)⁻¹ * z₂⁻¹ * (φ x₂)⁻¹ := by rw [← c1]
        _ = φ x₁ * φ x₂ * (z₁ * z₂) * z₁⁻¹ * (φ x₁)⁻¹ * z₂⁻¹ * (φ x₂)⁻¹ := by group
        _ = φ x₁ * φ x₂ * (z₂ * z₁) * z₁⁻¹ * (φ x₁)⁻¹ * z₂⁻¹ * (φ x₂)⁻¹ := by rw [← c2]
        _ = φ x₁ * φ x₂ * (z₂ * (φ x₁)⁻¹) * z₂⁻¹ * (φ x₂)⁻¹ := by group
        _ = φ x₁ * φ x₂ * ((φ x₁)⁻¹ * z₂) * z₂⁻¹ * (φ x₂)⁻¹ := by rw [← c2]
        _ = φ x₁ * φ x₂ * (φ x₁)⁻¹ * (φ x₂)⁻¹ := by group
    refine ⟨⁅x₁, x₂⁆, ?_⟩
    rw [map_commutatorElement, ← hcomm]

/-- Generator index for the linear-size quasisimple presentation. -/
abbrev QSGen (G V : Type*) := CopyIdx V × G

def qGen {G V : Type*} (c : CopyIdx V) (g : G) : FreeGroup (QSGen G V) :=
  FreeGroup.of (c, g)

/-- **Linear-size** relator set for `Γ_Φ^lin(G)` (NO pairwise commutation across distinct
    variables!). -/
inductive QuasisimpleRel (G : Type*) [Group G] (a b c : G) {V : Type*} (Φ : CNF3 V) :
    FreeGroup (QSGen G V) → Prop
  /-- Multiplication table of `G` in each copy. -/
  | mul_table (idx : CopyIdx V) (g h : G) :
      QuasisimpleRel G a b c Φ (qGen idx g * qGen idx h * (qGen idx (g * h))⁻¹)
  /-- Cross-commutation between the two choice copies of each variable. -/
  | var_comm (v : V) (g h : G) :
      QuasisimpleRel G a b c Φ (fgComm (qGen (some (v, false)) g) (qGen (some (v, true)) h))
  /-- Pointwise product of the two choice copies equals the reference copy. -/
  | var_prod (v : V) (g : G) :
      QuasisimpleRel G a b c Φ
        (qGen (some (v, false)) g * qGen (some (v, true)) g * (qGen none g)⁻¹)
  /-- Clause relator `[[φ_{c₁}(a), φ_{c₂}(b)], φ_{c₃}(c)] = 1`. -/
  | clause (cl : Clause3 V) (hcl : cl ∈ Φ.clauses) :
      QuasisimpleRel G a b c Φ
        (fgComm (fgComm (qGen (falsifyingCopy cl.1) a) (qGen (falsifyingCopy cl.2.1) b))
                (qGen (falsifyingCopy cl.2.2) c))

/-- The linear-size relator set for quasisimple `G` is finite whenever `G` and `V` are finite. -/
lemma quasisimpleRel_finite {G : Type*} [Group G] [Finite G] (a b c : G) {V : Type*} [Finite V]
    (Φ : CNF3 V) : {w | QuasisimpleRel G a b c Φ w}.Finite := by
  have h1 : (Set.range (fun p : CopyIdx V × G × G =>
      qGen p.1 p.2.1 * qGen p.1 p.2.2 * (qGen p.1 (p.2.1 * p.2.2))⁻¹)).Finite := Set.finite_range _
  have h2 : (Set.range (fun p : V × G × G =>
      fgComm (qGen (some (p.1, false)) p.2.1) (qGen (some (p.1, true)) p.2.2))).Finite :=
    Set.finite_range _
  have h3 : (Set.range (fun p : V × G =>
      qGen (some (p.1, false)) p.2 * qGen (some (p.1, true)) p.2 * (qGen none p.2)⁻¹)).Finite :=
    Set.finite_range _
  have h4 : ((fun cl : Clause3 V =>
      fgComm (fgComm (qGen (falsifyingCopy cl.1) a) (qGen (falsifyingCopy cl.2.1) b))
             (qGen (falsifyingCopy cl.2.2) c)) '' {cl | cl ∈ Φ.clauses}).Finite :=
    (List.finite_toSet Φ.clauses).image _
  refine (((h1.union h2).union h3).union h4).subset ?_
  intro w hw
  cases hw with
  | mul_table idx g h => left; left; left; exact ⟨(idx, g, h), rfl⟩
  | var_comm v g h => left; left; right; exact ⟨(v, g, h), rfl⟩
  | var_prod v g => left; right; exact ⟨(v, g), rfl⟩
  | clause cl hcl => right; exact ⟨cl, hcl, rfl⟩

/-- Forward map for quasisimple `G`. -/
noncomputable def quasisimpleToEpi {G : Type*} [Group G] (a b c : G) {V : Type*} (Φ : CNF3 V)
    (α : G ≃* G) (assign : V → Bool) (ha : Φ.SatisfiedBy assign) :
    {f : PresentedGroup {w | QuasisimpleRel G a b c Φ w} →* G // Function.Surjective f} := by
  let gFun : QSGen G V → G := fun ⟨idx, g⟩ =>
    match idx with
    | none => α g
    | some (v, val) => if assign v = val then α g else 1
  have hrel : ∀ r ∈ {w | QuasisimpleRel G a b c Φ w}, FreeGroup.lift gFun r = 1 := by
    intro r hr
    cases hr with
    | mul_table idx g h =>
      simp only [qGen, map_mul, map_inv, fgLift_of, gFun]
      cases idx with
      | none => simp
      | some p => by_cases hp : assign p.1 = p.2 <;> simp [hp]
    | var_comm v g h =>
      rw [fgComm_map, commutatorElement_eq_one_iff_commute]
      simp only [qGen, fgLift_of, gFun]
      cases hv : assign v <;> simp
    | var_prod v g =>
      simp only [qGen, map_mul, map_inv, fgLift_of, gFun]
      cases hv : assign v <;> simp
    | clause cl hcl =>
      rw [fgComm_map, fgComm_map]
      simp only [qGen, fgLift_of, gFun, falsifyingCopy]
      have hsat := ha cl hcl
      simp only [Clause3.eval, Literal.eval, Bool.or_eq_true, beq_iff_eq] at hsat
      rcases hsat with (h1 | h2) | h3
      · have : assign cl.1.1 ≠ !cl.1.2 := by rw [h1]; cases cl.1.2 <;> decide
        simp [this]
      · have : assign cl.2.1.1 ≠ !cl.2.1.2 := by rw [h2]; cases cl.2.1.2 <;> decide
        simp [this]
      · have : assign cl.2.2.1 ≠ !cl.2.2.2 := by rw [h3]; cases cl.2.2.2 <;> decide
        simp [this]
  let f : PresentedGroup {w | QuasisimpleRel G a b c Φ w} →* G :=
    PresentedGroup.toGroup hrel
  refine ⟨f, fun y => ⟨PresentedGroup.of (none, α.symm y), ?_⟩⟩
  simp [f, PresentedGroup.toGroup.of, gFun]

/-- **Main Theorem 2 (Bijection for ALL Finite Quasisimple Groups — Linear Size!):**
    For every finite quasisimple group `G`, any witness `[[a, b], c] ≠ 1`, and any 3-CNF
    formula `Φ`, the epimorphisms `PresentedGroup (QuasisimpleRel G a b c Φ) →* G` are in
    explicit bijection with `Aut(G) × SAT(Φ)`. -/
noncomputable def quasisimpleEpiEquiv {G : Type*} [Group G] [Finite G] (hQ : IsQuasisimple G)
    (a b c : G) (habc : ⁅⁅a, b⁆, c⁆ ≠ 1) {V : Type*} (Φ : CNF3 V) :
    {f : PresentedGroup {w | QuasisimpleRel G a b c Φ w} →* G // Function.Surjective f} ≃
      (G ≃* G) × {assign : V → Bool // Φ.SatisfiedBy assign} := by
  classical
  let R : Set (FreeGroup (QSGen G V)) := {w | QuasisimpleRel G a b c Φ w}
  let copyHom (f : PresentedGroup R →* G) (idx : CopyIdx V) : G →* G :=
    { toFun := fun g => f (PresentedGroup.of (idx, g))
      map_one' := by
        have h1 : f (PresentedGroup.mk R (qGen idx 1 * qGen idx 1 * (qGen idx (1 * 1))⁻¹)) = 1 := by
          rw [presentedGroup_mk_rel_eq_one (R := R)
            (QuasisimpleRel.mul_table (a := a) (b := b) (c := c) (Φ := Φ) idx 1 1), map_one]
        simpa [qGen, PresentedGroup.of, map_mul, map_inv] using h1
      map_mul' := fun g h => by
        have h1 : f (PresentedGroup.mk R (qGen idx g * qGen idx h * (qGen idx (g * h))⁻¹)) = 1 := by
          rw [presentedGroup_mk_rel_eq_one (R := R)
            (QuasisimpleRel.mul_table (a := a) (b := b) (c := c) (Φ := Φ) idx g h), map_one]
        have hmul : f (PresentedGroup.of (idx, g)) * f (PresentedGroup.of (idx, h)) *
            (f (PresentedGroup.of (idx, g * h)))⁻¹ = 1 := by
          simpa [qGen, PresentedGroup.of, map_mul, map_inv] using h1
        exact (mul_inv_eq_one.mp hmul).symm }
  have hstruct : ∀ (f : PresentedGroup R →* G), Function.Surjective f →
      Function.Surjective (copyHom f none) ∧
      ∀ v : V, (copyHom f (some (v, false)) = copyHom f none ∧ copyHom f (some (v, true)) = 1) ∨
               (copyHom f (some (v, false)) = 1 ∧ copyHom f (some (v, true)) = copyHom f none) := by
    intro f hsurj
    have hvar_prod : ∀ v g,
        copyHom f (some (v, false)) g * copyHom f (some (v, true)) g = copyHom f none g := by
      intro v g
      have h1 : f (PresentedGroup.mk R (qGen (some (v, false)) g * qGen (some (v, true)) g *
          (qGen none g)⁻¹)) = 1 := by
        rw [presentedGroup_mk_rel_eq_one (R := R)
          (QuasisimpleRel.var_prod (a := a) (b := b) (c := c) (Φ := Φ) v g), map_one]
      have hmul : copyHom f (some (v, false)) g * copyHom f (some (v, true)) g *
          (copyHom f none g)⁻¹ = 1 := by
        simpa [copyHom, qGen, PresentedGroup.of, map_mul, map_inv] using h1
      exact mul_inv_eq_one.mp hmul
    have hvar_comm : ∀ v g h,
        copyHom f (some (v, false)) g * copyHom f (some (v, true)) h =
        copyHom f (some (v, true)) h * copyHom f (some (v, false)) g := by
      intro v g h
      have h1 : f (PresentedGroup.mk R (fgComm (qGen (some (v, false)) g)
          (qGen (some (v, true)) h))) = 1 := by
        rw [presentedGroup_mk_rel_eq_one (R := R)
          (QuasisimpleRel.var_comm (a := a) (b := b) (c := c) (Φ := Φ) v g h), map_one]
      have hm := fgComm_map (f.comp (PresentedGroup.mk R))
        (qGen (some (v, false)) g) (qGen (some (v, true)) h)
      have hc : ⁅copyHom f (some (v, false)) g, copyHom f (some (v, true)) h⁆ = 1 := by
        simpa [copyHom, qGen, PresentedGroup.of, MonoidHom.comp_apply] using hm.symm.trans h1
      exact commutatorElement_eq_one_iff_commute.mp hc
    have hnot_both : ∀ v, ¬ (Function.Surjective (copyHom f (some (v, false))) ∧
        Function.Surjective (copyHom f (some (v, true)))) := by
      rintro v ⟨h0, h1⟩
      obtain ⟨x, y, z, hxyz⟩ := quasisimple_exists_gamma3_witness hQ
      obtain ⟨gx, hgx⟩ := h0 x
      obtain ⟨gy, hgy⟩ := h1 y
      have hc := hvar_comm v gx gy
      rw [hgx, hgy] at hc
      have hxy : ⁅x, y⁆ = 1 := commutatorElement_eq_one_iff_commute.mpr hc
      simp [hxy] at hxyz
    have hone_triv : ∀ v, copyHom f (some (v, false)) = 1 ∨ copyHom f (some (v, true)) = 1 := by
      intro v
      rcases quasisimple_endo_eq_one_or_surjective hQ (copyHom f (some (v, false))) with h0 | h0
      · exact Or.inl h0
      · rcases quasisimple_endo_eq_one_or_surjective hQ (copyHom f (some (v, true))) with h1 | h1
        · exact Or.inr h1
        · exact absurd ⟨h0, h1⟩ (hnot_both v)
    have href_surj : Function.Surjective (copyHom f none) := by
      rcases quasisimple_endo_eq_one_or_surjective hQ (copyHom f none) with htriv | hsurj_ref
      · exfalso
        have hall1 : ∀ idx g, f (PresentedGroup.of (idx, g)) = 1 := by
          intro idx g
          cases idx with
          | none => exact congrFun (congrArg DFunLike.coe htriv) g
          | some p =>
            obtain ⟨v, side⟩ := p
            have hp := hvar_prod v g
            rw [congrFun (congrArg DFunLike.coe htriv) g] at hp
            rcases hone_triv v with h0 | h1
            · have h0g : copyHom f (some (v, false)) g = 1 := congrFun (congrArg DFunLike.coe h0) g
              rw [h0g, one_mul] at hp
              cases side
              · exact h0g
              · exact hp
            · have h1g : copyHom f (some (v, true)) g = 1 := congrFun (congrArg DFunLike.coe h1) g
              rw [h1g, mul_one] at hp
              cases side
              · exact hp
              · exact h1g
        have hf1 : f = 1 := presentedGroup_hom_ext (fun p => hall1 p.1 p.2)
        obtain ⟨x, y, hne⟩ := hQ.nontrivial.exists_pair_ne
        obtain ⟨gx, hgx⟩ := hsurj x
        obtain ⟨gy, hgy⟩ := hsurj y
        rw [hf1, MonoidHom.one_apply] at hgx hgy
        exact hne (hgx.symm.trans hgy)
      · exact hsurj_ref
    refine ⟨href_surj, fun v => ?_⟩
    rcases hone_triv v with h0 | h1
    · right
      refine ⟨h0, ?_⟩
      ext g
      have hp := hvar_prod v g
      rw [h0, MonoidHom.one_apply, one_mul] at hp
      exact hp
    · left
      refine ⟨?_, h1⟩
      ext g
      have hp := hvar_prod v g
      rw [h1, MonoidHom.one_apply, mul_one] at hp
      exact hp
  let invFun :
      (G ≃* G) × {assign : V → Bool // Φ.SatisfiedBy assign} →
      {f : PresentedGroup R →* G // Function.Surjective f} :=
    fun ⟨α, ⟨assign, ha⟩⟩ => quasisimpleToEpi a b c Φ α assign ha
  let toFun :
      {f : PresentedGroup R →* G // Function.Surjective f} →
      (G ≃* G) × {assign : V → Bool // Φ.SatisfiedBy assign} := fun ⟨f, hsurj⟩ =>
    let hs := hstruct f hsurj
    let α : G ≃* G := MulEquiv.ofBijective (copyHom f none)
      ⟨Finite.injective_iff_surjective.mpr hs.1, hs.1⟩
    let assign : V → Bool := fun v => decide (copyHom f (some (v, true)) ≠ 1)
    have ha : Φ.SatisfiedBy assign := by
      intro cl hcl
      by_contra hfalse
      have hne : cl.eval assign = false := Bool.eq_false_iff.mpr hfalse
      simp only [Clause3.eval, Literal.eval, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hne
      rcases hne with ⟨⟨hl1, hl2⟩, hl3⟩
      have href_ne : copyHom f none ≠ 1 := by
        intro h1
        obtain ⟨x, y, hne'⟩ := hQ.nontrivial.exists_pair_ne
        obtain ⟨gx, hgx⟩ := hs.1 x
        obtain ⟨gy, hgy⟩ := hs.1 y
        rw [congrFun (congrArg DFunLike.coe h1) gx] at hgx
        rw [congrFun (congrArg DFunLike.coe h1) gy] at hgy
        exact hne' (hgx.symm.trans hgy)
      have hactive : ∀ (l : Literal V), assign l.1 ≠ l.2 →
          copyHom f (falsifyingCopy l) = copyHom f none := by
        intro l hl
        rcases hs.2 l.1 with ⟨hf, ht⟩ | ⟨hf, ht⟩
        · have hav : assign l.1 = false := by simp [assign, ht]
          have hlt : l.2 = true := by rw [hav] at hl; cases h : l.2 <;> simp_all
          simp [falsifyingCopy, hlt, hf]
        · have hav : assign l.1 = true := by simp [assign, ht, href_ne]
          have hlf : l.2 = false := by rw [hav] at hl; cases h : l.2 <;> simp_all
          simp [falsifyingCopy, hlf, ht]
      have hcl_rel : f (PresentedGroup.mk R (fgComm
          (fgComm (qGen (falsifyingCopy cl.1) a) (qGen (falsifyingCopy cl.2.1) b))
          (qGen (falsifyingCopy cl.2.2) c))) = 1 := by
        rw [presentedGroup_mk_rel_eq_one (R := R) (QuasisimpleRel.clause cl hcl), map_one]
      have hm1 := fgComm_map (f.comp (PresentedGroup.mk R))
        (fgComm (qGen (falsifyingCopy cl.1) a) (qGen (falsifyingCopy cl.2.1) b))
        (qGen (falsifyingCopy cl.2.2) c)
      have hm2 := fgComm_map (f.comp (PresentedGroup.mk R))
        (qGen (falsifyingCopy cl.1) a) (qGen (falsifyingCopy cl.2.1) b)
      rw [hm2] at hm1
      have hval : ⁅⁅copyHom f (falsifyingCopy cl.1) a, copyHom f (falsifyingCopy cl.2.1) b⁆,
                   copyHom f (falsifyingCopy cl.2.2) c⁆ = 1 := by
        simpa [copyHom, qGen, PresentedGroup.of, MonoidHom.comp_apply] using hm1.symm.trans hcl_rel
      rw [hactive cl.1 hl1, hactive cl.2.1 hl2, hactive cl.2.2 hl3] at hval
      have hα : α ⁅⁅a, b⁆, c⁆ = 1 := by
        rw [map_commutatorElement, map_commutatorElement]
        exact hval
      exact habc (α.injective (by simpa using hα))
    (α, ⟨assign, ha⟩)
  refine ⟨toFun, invFun, ?_, ?_⟩
  · -- left_inv
    rintro ⟨f, hsurj⟩
    apply Subtype.ext
    have hs := hstruct f hsurj
    have href_ne : copyHom f none ≠ 1 := by
      intro h1
      obtain ⟨x, y, hne'⟩ := hQ.nontrivial.exists_pair_ne
      obtain ⟨gx, hgx⟩ := hs.1 x
      obtain ⟨gy, hgy⟩ := hs.1 y
      rw [congrFun (congrArg DFunLike.coe h1) gx] at hgx
      rw [congrFun (congrArg DFunLike.coe h1) gy] at hgy
      exact hne' (hgx.symm.trans hgy)
    have hgen_eq : ∀ p : QSGen G V,
        (invFun (toFun ⟨f, hsurj⟩)).1 (PresentedGroup.of p) = f (PresentedGroup.of p) := by
      rintro ⟨idx, g⟩
      simp only [invFun, toFun, quasisimpleToEpi, PresentedGroup.toGroup.of]
      cases idx with
      | none => rfl
      | some q =>
        obtain ⟨v, val⟩ := q
        rcases hs.2 v with ⟨hf, ht⟩ | ⟨hf, ht⟩
        · have hav : decide (copyHom f (some (v, true)) ≠ 1) = false := by simp [ht]
          cases val
          · simp only [hav, ite_true]
            exact (congrFun (congrArg DFunLike.coe hf) g).symm
          · simp only [hav, Bool.false_eq_true, ite_false]
            exact (congrFun (congrArg DFunLike.coe ht) g).symm
        · have hav : decide (copyHom f (some (v, true)) ≠ 1) = true := by simp [ht, href_ne]
          cases val
          · simp only [hav, Bool.true_eq_false, ite_false]
            exact (congrFun (congrArg DFunLike.coe hf) g).symm
          · simp only [hav, ite_true]
            exact (congrFun (congrArg DFunLike.coe ht) g).symm
    exact presentedGroup_hom_ext hgen_eq
  · -- right_inv
    rintro ⟨α, ⟨assign, ha⟩⟩
    apply Prod.ext
    · ext g
      simp [toFun, invFun, copyHom, quasisimpleToEpi, PresentedGroup.toGroup.of]
    · apply Subtype.ext
      funext v
      dsimp only [toFun, invFun]
      cases hv : assign v
      · simp [copyHom, quasisimpleToEpi, PresentedGroup.toGroup.of, hv, DFunLike.ext_iff]
      · simp only [decide_eq_true_eq]
        intro h1
        obtain ⟨x, y, hne⟩ := hQ.nontrivial.exists_pair_ne
        have hx := congrFun (congrArg DFunLike.coe h1) x
        have hy := congrFun (congrArg DFunLike.coe h1) y
        simp only [copyHom, quasisimpleToEpi, PresentedGroup.toGroup.of, hv,
          MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply, ite_true] at hx hy
        exact hne (α.injective (hx.trans hy.symm))

/-- **Main Theorem 2 (Exact Cardinality Formula for All Finite Quasisimple Groups):**
    For every finite quasisimple group `G`, there exists a witness `[[a, b], c] ≠ 1` such that
    for every 3-CNF formula `Φ`,
    `#Epi(Γ_Φ^lin, G) = |Aut(G)| * #SAT(Φ)`. -/
theorem quasisimpleEpiCard {G : Type*} [Group G] [Finite G] (hQ : IsQuasisimple G) :
    ∃ a b c : G, ⁅⁅a, b⁆, c⁆ ≠ 1 ∧
      ∀ {V : Type*} (Φ : CNF3 V),
        Nat.card {f : PresentedGroup {w | QuasisimpleRel G a b c Φ w} →* G //
          Function.Surjective f} =
        Nat.card (G ≃* G) * Nat.card {assign : V → Bool // Φ.SatisfiedBy assign} := by
  obtain ⟨a, b, c, habc⟩ := quasisimple_exists_gamma3_witness hQ
  refine ⟨a, b, c, habc, fun Φ => ?_⟩
  rw [Nat.card_congr (quasisimpleEpiEquiv hQ a b c habc Φ), Nat.card_prod]

/-- **Corollary:** Exact linear-size `#Epi` reduction for every finite non-abelian simple group. -/
theorem simpleEpiCard {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hnab : ¬ ∀ a b : G, a * b = b * a) :
    ∃ a b c : G, ⁅⁅a, b⁆, c⁆ ≠ 1 ∧
      ∀ {V : Type*} (Φ : CNF3 V),
        Nat.card {f : PresentedGroup {w | QuasisimpleRel G a b c Φ w} →* G //
          Function.Surjective f} =
        Nat.card (G ≃* G) * Nat.card {assign : V → Bool // Φ.SatisfiedBy assign} :=
  quasisimpleEpiCard (isQuasisimple_of_simple_nonabelian hnab)

end Quasisimple

end ExactEpiReduction
