import MathDiscovery.GroupMaps.RowKernel
import MathDiscovery.GroupMaps.Filter
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Nat.Size

/-! Direct counting on signed lists over a fixed finite abelian target. -/
namespace GroupMaps.Row
open Sparse

variable {X G : Type} [CommGroup G]

def row (w : Word X) : (X → G) →* G where
  toFun f := eval f w
  map_one' := by
    induction w with
    | nil => rfl
    | cons a w ih => simp [ih,sign]
  map_mul' := by
    intro f g
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [eval_cons,ih,eval_cons,eval_cons,mul_mul_mul_comm]
      cases a with
      | mk x b => cases b <;> simp [sign,mul_comm]

variable [DecidableEq G] [DecidableEq X]

/-- The caller supplies both finite enumerations, including unused generators.
One update per relator, from right to left. -/
def run (T : Table G) (xs : List X) (gs : List G) : Pres X → List (X → G) × ℕ
  | [] => ((xs ×ˢ gs).map (fun (x,g) => Pi.mulSingle (M := fun _ => G) x g),
           gs.length ^ xs.length)
  | w :: P =>
    let (L,n) := run T xs gs P
    let f : (X → G) →* G := row w
    (tighten f T L, n / (vals f T L).length)

structure Enum {A : Type} (xs : List A) : Prop where
  mem : ∀ x, x ∈ xs
  len : xs.length = Nat.card A

theorem enumeration (A : Type) [Finite A] : ∃ xs : List A, Enum xs := by
  let _ := Fintype.ofFinite A
  exact ⟨Finset.univ.toList,by constructor <;> simp [Nat.card_eq_fintype_card]⟩

variable [Finite X] [Finite G] (T : Table G) {xs : List X} {gs : List G}
    (hx : Enum xs) (hg : Enum gs)

include hx hg

theorem invariant (P : Pres X) :
    let s := run T xs gs P
    (∀ x, x ∈ span s.1 ↔ Sat P x) ∧ s.2 = Nat.card (span s.1) ∧
      s.1.length ≤ Nat.card X * Nat.card G + P.length * Nat.card G ^ 2 := by
  induction P with
  | nil =>
    let L := (run T xs gs []).1
    have hh : span L = ⊤ := by
      apply top_unique
      intro z _
      apply Pi.mulSingle_induction (fun x => x ∈ span L) z (span L).one_mem
        (fun _ _ => (span L).mul_mem)
      intro x g
      exact Subgroup.subset_closure (List.mem_map.mpr
        ⟨(x,g),List.mem_product.mpr ⟨hx.mem x,hg.mem g⟩,rfl⟩)
    change (∀ x, x ∈ span L ↔ _) ∧ _ = Nat.card (span L) ∧ _
    rw [hh,Subgroup.card_top,Nat.card_fun]
    simp [Sat,run,List.length_product,hx.len,hg.len]
  | cons w P ih =>
    obtain ⟨hm,hc,hl⟩ := ih
    let L := (run T xs gs P).1
    let f : (X → G) →* G := row w
    change (∀ x, x ∈ span (tighten f T L) ↔ _) ∧
      (run T xs gs P).2 / (vals f T L).length = Nat.card (span (tighten f T L)) ∧
      (tighten f T L).length ≤ _
    refine ⟨?_,?_,?_⟩
    · intro x
      rw [span_tighten,Subgroup.mem_inf,hm,MonoidHom.mem_ker]
      simp [Sat,f,row,and_comm]
    · have pos : 0 < (vals f T L).length := by rw [length_vals]; exact Nat.card_pos
      rw [hc,← count_step f T L,Nat.mul_div_cancel _ pos]
    · rw [List.length_cons,Nat.add_mul,one_mul,← Nat.add_assoc]
      exact (width f T L).trans (Nat.add_le_add_right hl _)

theorem solve (P : Pres X) :
    (run T xs gs P).2 = Nat.card (Maps (PresentedGroup (rels P)) G false) ∧
    (run T xs gs P).1.length ≤ Nat.card X * Nat.card G + P.length * Nat.card G ^ 2 ∧
    (run T xs gs P).2.size ≤ (Nat.card G).size * Nat.card X + 1 := by
  obtain ⟨hm,hc,hl⟩ := invariant T hx hg P
  refine ⟨?_,hl,?_⟩
  · rw [hc,allMaps,Nat.card_congr (asSolution P G)]
    exact Nat.card_congr (Equiv.subtypeEquivRight hm)
  · rw [hc]
    have h := (span (run T xs gs P).1).card_le_card_group
    rw [Nat.card_fun] at h
    apply (Nat.size_le_size (h.trans (Nat.pow_le_pow_left (Nat.lt_size_self _).le _))).trans
    rw [← pow_mul,Nat.size_pow]

end GroupMaps.Row
