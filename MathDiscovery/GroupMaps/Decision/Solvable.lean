module
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.QuotientGroup.Simple
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.FreeGroup.Reduce

/-! Nontrivial maps into a finite solvable group are detected by a
nonzero vector annihilated by an exponent-sum matrix over a prime field.
We allow an arbitrary set of relators in the equivalence. -/

@[expose] public section
noncomputable section
namespace GroupMaps.Decision

variable {G Γ : Type} [Group G] [Finite G] [Group Γ]

/-- A maximal subgroup above the derived subgroup gives a simple
commutative quotient.  It has prime order by cyclicity. -/
theorem prime_quotient [Group.IsSolvable G] [Nontrivial G] :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧
      ∃ f : G →* Multiplicative (ZMod p), Function.Surjective f := by
  obtain ⟨M, hm, hd⟩ := (eq_top_or_exists_le_coatom (commutator G)).resolve_left
    (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
  let _ : M.Normal := Subgroup.commutator_top_left_le_iff.mp
    ((Subgroup.commutator_mono le_rfl le_top).trans hd)
  let _ : IsSimpleGroup (G ⧸ M) := Group.isSimpleGroup_of_isCoatom hm
  let _ : IsMulCommutative (G ⧸ M) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hd
  have hp : (Nat.card (G ⧸ M)).Prime := Group.is_simple_iff_prime_card.mp inferInstance
  let _ : Fact (Nat.card (G ⧸ M)).Prime := ⟨hp⟩
  let e := (zmodCyclicMulEquiv (G := G ⧸ M) (isCyclic_of_prime_card (p := Nat.card (G ⧸ M)) rfl)).symm
  exact ⟨_, hp, M.card_quotient_dvd_card, e.toMonoidHom.comp (QuotientGroup.mk' M),
    e.surjective.comp (QuotientGroup.mk'_surjective M)⟩

/-- Every prime divisor of the target order provides an embedded test group. -/
theorem prime_embedding {p : ℕ} (hp : p.Prime) (h : p ∣ Nat.card G) :
    ∃ f : Multiplicative (ZMod p) →* G, Function.Injective f := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, rfl⟩ := exists_prime_orderOf_dvd_card' p h
  rw [← Nat.card_zpowers]
  let H := Subgroup.zpowers x
  let e := zmodCyclicMulEquiv (G := H) inferInstance
  exact ⟨H.subtype.comp e.toMonoidHom, H.subtype_injective.comp e.injective⟩

theorem solvable_prime_test [Group.IsSolvable G] :
    (∃ f : Γ →* G, f ≠ 1) ↔ ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧
      ∃ f : Γ →* Multiplicative (ZMod p), f ≠ 1 := by
  constructor
  · rintro ⟨f,hf⟩
    let _ : Nontrivial f.range := (f.range.nontrivial_iff_ne_bot).mpr (by
      intro h
      apply hf
      apply MonoidHom.ext
      intro x
      have hx : f x ∈ f.range := ⟨x,rfl⟩
      rw [h] at hx
      exact Subgroup.mem_bot.mp hx)
    obtain ⟨p,hp,dvd,g,hg⟩ := prime_quotient (G := f.range)
    let _ : Fact p.Prime := ⟨hp⟩
    refine ⟨p,hp,dvd.trans f.range.card_subgroup_dvd_card,g.comp f.rangeRestrict,?_⟩
    obtain ⟨y,hy⟩ := exists_ne (1 : Multiplicative (ZMod p))
    obtain ⟨x,rfl⟩ := (hg.comp f.rangeRestrict_surjective) y
    exact fun h => hy (DFunLike.congr_fun h x)
  · rintro ⟨p,hp,dvd,f,hf⟩
    obtain ⟨g,hg⟩ := prime_embedding hp dvd
    refine ⟨g.comp f,fun h => hf ?_⟩
    apply MonoidHom.ext
    intro x
    apply hg
    change g (f x) = g 1
    rw [map_one]
    exact DFunLike.congr_fun h x

variable {I : Type} [DecidableEq I]

/-- Signed exponent of one generator of a free group, adding one
on that generator and zero on all others. -/
def exponent (w : FreeGroup I) (i : I) : ℤ :=
  (FreeGroup.lift (fun j => Multiplicative.ofAdd (if j = i then (1:ℤ) else 0)) w).toAdd

variable [Fintype I] {p : ℕ}

/-- The relator-by-generator exponent matrix, evaluated modulo p. -/
def exponentMatrix (R : Set (FreeGroup I)) (p : ℕ) : Matrix ↥R I (ZMod p) :=
  Matrix.of (fun r i => (exponent r.val i : ZMod p))

theorem eval_eq_sum (w : FreeGroup I) (v : I → ZMod p) :
    (FreeGroup.lift (fun i => Multiplicative.ofAdd (v i)) w).toAdd =
      ∑ i, (exponent w i : ZMod p) * v i := by
  induction w using FreeGroup.induction_on with
  | one => simp [exponent]
  | of j => simp [exponent, ite_mul]
  | inv_of j _ => simp [exponent, ite_mul]
  | mul x y hx hy => simp [exponent, add_mul, Finset.sum_add_distrib, hx, hy]

theorem prime_map_iff_kernel (R : Set (FreeGroup I)) :
    (∃ f : PresentedGroup R →* Multiplicative (ZMod p), f ≠ 1) ↔
      ∃ v : I → ZMod p, v ≠ 0 ∧ (exponentMatrix R p).mulVec v = 0 := by
  constructor
  · rintro ⟨f,hf⟩
    let v (i : I) := (f (PresentedGroup.of i)).toAdd
    refine ⟨v, fun h => hf (PresentedGroup.ext (fun i => ?_)), ?_⟩
    · exact congrArg Multiplicative.ofAdd (congrFun h i)
    have hl : FreeGroup.lift (fun i => Multiplicative.ofAdd (v i)) =
        f.comp (PresentedGroup.mk R) := by
      apply FreeGroup.ext_hom
      intro i
      rw [FreeGroup.lift_apply_of]
      rfl
    funext r
    change (∑ i, (exponent r.val i : ZMod p) * v i) = 0
    rw [← eval_eq_sum, hl, MonoidHom.comp_apply, PresentedGroup.one_of_mem r.property,
      map_one]
    rfl
  · rintro ⟨v,hv,h⟩
    have ok : ∀ w ∈ R, FreeGroup.lift (fun i => Multiplicative.ofAdd (v i)) w = 1 := by
      intro w hw
      apply Multiplicative.toAdd.injective
      rw [eval_eq_sum]
      exact congrFun h ⟨w,hw⟩
    refine ⟨PresentedGroup.toGroup ok,fun e => hv ?_⟩
    funext i
    have h' := DFunLike.congr_fun e (PresentedGroup.of i)
    rw [PresentedGroup.toGroup.of ok] at h'
    exact congrArg Multiplicative.toAdd h'

/-- The exact nonzero-kernel criterion, including trivial targets and
presentations with no generators. -/
theorem solvable_presentation [Group.IsSolvable G] (R : Set (FreeGroup I)) :
    (∃ f : PresentedGroup R →* G, f ≠ 1) ↔
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧
      ∃ v : I → ZMod p, v ≠ 0 ∧ (exponentMatrix R p).mulVec v = 0 := by
  simp only [solvable_prime_test (G := G), prime_map_iff_kernel]

end GroupMaps.Decision
end
