import MathDiscovery.GroupMaps.SparseCompile
import MathDiscovery.GroupMaps.AbelianImages

/-! All six answers from the same executable syntax pass. Fixed data consist
    solely of finite group tables and a signed finite family of such tables. -/

namespace GroupMaps.Sparse
namespace Compiler

structure Target where
  T : Type
  grp : Group T
  eqDec : DecidableEq T
  enum : Fintype T
  rank : T ≃ Fin (@Fintype.card T enum)

def Target.value (t : Target) (n : ℕ) (p : Plan) : ℕ :=
  let _ := t.grp
  let _ := t.enum
  let _ := t.eqDec
  tableRun t.rank n p.ops 1

structure Data where
  target : Target
  I : Type
  index : Fintype I
  negative : I → Bool
  groupAt : I → Target

structure Answers where
  hom : ℕ
  epi : ℕ
  nontrivial : Bool
  onto : Bool
  homMod : ℕ
  epiMod : ℕ
  deriving Repr

def Data.read (d : Data) (n k : ℕ) (p : Plan) : Answers :=
  let _ := d.index
  let h := d.target.value n p
  let s : ℤ := ∑ i, (if d.negative i then -1 else 1) * ((d.groupAt i).value n p : ℤ)
  let e := s.toNat
  ⟨h,e,decide (1 < h),decide (0 < e),h % k,e % k⟩

def Data.solve? (d : Data) {X : Type} [Fintype X] [DecidableEq X]
    (P : Pres X) (k : ℕ) : Option Answers :=
  (compile? P).map (d.read (Fintype.card X) k)

theorem sign_parity (n : ℕ) : (if decide (Odd n) then (-1 : ℤ) else 1) = (-1 : ℤ)^n := by
  simp only [decide_eq_true_eq]
  split
  · next h => exact h.neg_one_pow.symm
  · next h => exact (Nat.not_odd_iff_even.mp h).neg_one_pow.symm

private theorem nonidentity (B G : Type) [Group B] [Group.FG B] [Group G] [Finite G] :
    1 < Nat.card (B →* G) ↔ ∃ f : B →* G, f ≠ 1 := by
  let _ : Finite (B →* G) := homFinite
  let _ : Fintype (B →* G) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.one_lt_card_iff_nontrivial]
  exact ⟨fun _ => exists_ne _,fun ⟨f,h⟩ => ⟨f,1,h⟩⟩

private theorem onto_maps (B G : Type) [Group B] [Group.FG B] [Group G] [Finite G] :
    0 < Nat.card (Maps B G true) ↔ ∃ f : B →* G, Function.Surjective f := by
  let _ : Finite (B →* G) := homFinite
  rw [Nat.card_pos_iff]
  exact ⟨fun ⟨⟨f,h⟩,_⟩ => ⟨f,h rfl⟩,
    fun ⟨f,h⟩ => ⟨⟨⟨f,fun _ => h⟩⟩,inferInstance⟩⟩

def Specification (B G : Type) [Group B] [Group G] (k : ℕ) (a : Answers) : Prop :=
  a.hom = Nat.card (B →* G) ∧
  a.epi = Nat.card (Maps B G true) ∧
  (a.nontrivial = true ↔ ∃ f : B →* G, f ≠ 1) ∧
  (a.onto = true ↔ ∃ f : B →* G, Function.Surjective f) ∧
  a.homMod = Nat.card (B →* G) % k ∧
  a.epiMod = Nat.card (Maps B G true) % k

/-- The finite tables may depend on G alone. The program compiler and interpreter
    take ordinary input data and are independent of the proof of this theorem. -/
theorem six (G : Type) [Group G] [Finite G] :
    ∃ d : Data, ∀ (X : Type) [Fintype X] [DecidableEq X] (P : Pres X) (k : ℕ),
      (Short2 P ∨ Quadratic P) →
        ∃ a, d.solve? P k = some a ∧ Specification (PresentedGroup (rels P)) G k a := by
  classical
  let table (T : Type) [Group T] [Finite T] : Target := by
    let _ := Fintype.ofFinite T
    exact ⟨T,inferInstance,inferInstance,inferInstance,Fintype.equivFin T⟩
  let L := (Abelian.proper G).powerset
  let d : Data := ⟨table G, ↥L, inferInstance, fun i => decide (Odd i.val.card),
    fun i => table ↥(i.val.inf id)⟩
  refine ⟨d,?_⟩
  intro X fx dx P k h
  obtain ⟨p,hp,_,_,hc⟩ := count P h
  let B := PresentedGroup (rels P)
  let _ : Group.FG B := Group.fg_iff.mpr
    ⟨_,PresentedGroup.closure_range_of (rels P),Set.finite_range _⟩
  have hv (T : Type) [Group T] [Finite T] :
      (table T).value (Fintype.card X) p = Nat.card (B →* T) := by
    let _ := Fintype.ofFinite T
    exact (hc T (Fintype.equivFin T)).1.symm
  have he :
      (∑ i : ↥L, (if decide (Odd i.val.card) then (-1 : ℤ) else 1) *
        ((table ↥(i.val.inf id)).value (Fintype.card X) p : ℤ)) =
        Nat.card (Maps B G true) := by
    rw [Abelian.epi_intersections B G, ← Finset.sum_coe_sort L]
    apply Finset.sum_congr rfl
    intro i _
    rw [sign_parity,hv,allMaps]
  refine ⟨d.read (Fintype.card X) k p,by simp [Data.solve?,hp],?_⟩
  simp only [Specification,d,Data.read,he,Int.toNat_natCast]
  simp only [hv,decide_eq_true_eq]
  exact ⟨rfl,rfl,nonidentity B G,onto_maps B G,rfl,rfl⟩

end Compiler

end GroupMaps.Sparse
