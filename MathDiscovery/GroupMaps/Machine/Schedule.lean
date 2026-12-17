import MathDiscovery.GroupMaps.Machine.Blocks

/-! Correctness of the triangular schedule. At depth d the last represented
distance is m-d, exactly enough to supply the next step's right neighbor. -/
namespace GroupMaps.Machine.Blocks
open Paths
variable {A : Type} [DecidableEq A] {m : ℕ} {L : Local A} {B : Blocks A}
abbrev Store (m : ℕ) (A : Type) := Stack m (Addr A)
variable (w : Bit m)

theorem batch (k : ℕ) (f : ℕ × A → List (Cmd m (Addr A)))
    (P : Store m A → Prop) (v : ℕ × A → Bool)
    (l : List (ℕ × A))
    (step : ∀ s, P s → ∀ p ∈ l,
      P (s.assemble (f p)) ∧ ∀ r, (s.assemble (f p)).bank w (k,r) =
        if p = r then v p else s.bank w (k,r))
    (s : Store m A) (hs : P s) :
    ∀ p ∈ l, (s.assemble (l.flatMap f)).bank w (k,p) = v p := by
  suffices ∀ t, P t → ∀ r, (t.assemble (l.flatMap f)).bank w (k,r) =
      if r ∈ l then v r else t.bank w (k,r) by
    intro p hp
    rw [this s hs,ite_eq_left hp]
  induction l with
  | nil => intro t _ r; simp [Stack.assemble]
  | cons p l ih =>
    intro t ht r
    have a := step t ht p (by simp)
    rw [List.flatMap_cons,Stack.append,ih (fun u hu a ha => step u hu a (List.mem_cons_of_mem _ ha)) _ a.1,a.2 r]
    by_cases hr : r ∈ l
    · simp [hr]
    · by_cases h : p = r
      · subst r; simp
      · simp [h,Ne.symm h,hr]

def agrees (w : Bit m) (L : Local A) (x : List Bool) (k : ℕ) (s : Store m A) : Prop :=
  ∀ j, j ≤ m-k → ∀ a, s.bank w (k,j,a) =
    oneHot (L.row x ((List.ofFn w).drop (m-k)) j) a

variable (hB : B.Implements L) (x : List Bool)
include hB

theorem origin :
    agrees w L x 0 ((Stack.empty m (Addr A)).assemble (B.body m x 0 (by omega))) := by
  rw [body]
  let f (p : ℕ × A) := oneHot (L.start x p.1) p.2
  have h := batch w 0 (B.start m x) (fun _ => True) f (B.indices (m+1)) (by
    intro s _ p _
    refine ⟨trivial,fun r => ?_⟩
    simp [start,Stack.shadow,Stack.push_top,Stack.result,f,hB.boot])
    (Stack.empty m (Addr A)) trivial
  intro j hj a
  rw [Nat.sub_zero,List.drop_eq_nil_of_le (by simp),Local.row]
  exact h (j,a) (List.mem_product.mpr ⟨List.mem_range.mpr (by omega),hB.full a⟩)

theorem layer (k : ℕ) (hk : k+1 ≤ m) (s : Store m A) (hs : agrees w L x k s) :
    agrees w L x (k+1)
      (s.assemble ((B.indices (m-k)).flatMap (B.update k ⟨m-(k+1),by omega⟩))) := by
  let b : Fin m := ⟨m-(k+1),by omega⟩
  let old := L.row x ((List.ofFn w).drop (m-k))
  let f (p : ℕ × A) := oneHot (L.row x ((List.ofFn w).drop (m-(k+1))) p.1) p.2
  have he : (List.ofFn w).drop (m-(k+1)) = w b :: (List.ofFn w).drop (m-k) := by
    rw [List.drop_eq_getElem_cons (by simp; omega),List.getElem_ofFn,
      show m-(k+1)+1=m-k by omega]
  have one (u : Store m A) (hu : agrees w L x k u) (p : ℕ × A) (hp : p ∈ B.indices (m-k)) :
      agrees w L x k (u.assemble (B.update k b p)) ∧
      ∀ r, (u.assemble (B.update k b p)).bank w (k+1,r) =
        if p = r then f p else u.bank w (k+1,r) := by
    have hj := List.mem_range.mp (List.mem_product.mp hp).1
    constructor
    · intro j hj a
      simp [update,Tree.consistent,hu j hj a]
    · intro r
      rw [update, Tree.consistent, Tree.correct]
      simp only [Option.some.injEq,Prod.mk.injEq, true_and]
      by_cases h : p = r
      · subst r
        rw [ite_eq_left rfl,ite_eq_left rfl]
        have hc : Tree.env (connect k p.1 b) w u = portValues (w b) (fun i => old (atPort p.1 i)) := by
          funext i
          cases i with
          | none => rfl
          | some y =>
            obtain ⟨i,a⟩ := y
            exact hu _ (by have := atPort_le p.1 i; omega) _
        rw [hc,hB.action]
        unfold f
        rw [he,Local.row]
        rfl
      · simp [h]
  intro j hj a
  exact batch w (k+1) (B.update k b) (agrees w L x k) f (B.indices (m-k)) one s hs (j,a)
    (List.mem_product.mpr ⟨List.mem_range.mpr (by omega),hB.full a⟩)

end GroupMaps.Machine.Blocks

namespace GroupMaps.Machine.Blocks
open Paths
variable {A : Type} [DecidableEq A] {m : ℕ} {L : Local A}

def result (B : Blocks A) (x : List Bool) (m : ℕ) :=
  (Stack.empty m (Addr A)).assemble (B.program m x)

theorem gate_count (B : Blocks A) (x : List Bool) (m : ℕ) :
    (B.result x m).n = (B.program m x).length := by
  rw [result,(Stack.more _ _).1]
  simp [Stack.empty]

theorem positive (B : Blocks A) (x : List Bool) (m : ℕ) :
    0 < (B.result x m).n := by
  rw [gate_count,program,List.length_append,Tree.length]
  have h : 0 < B.finish.size := by cases B.finish <;> simp [Tree.size]
  omega

def circuit (B : Blocks A) (x : List Bool) (m : ℕ) :
    Circuit m (2*(B.result x m).n) :=
  ⟨(B.result x m).tr,⟨0,by have := B.positive x m; omega⟩⟩

variable {B : Blocks A} (h : B.Implements L)
include h

theorem rows (x : List Bool) (w : Bit m) (d : ℕ) (hd : d ≤ m) :
    agrees w L x d ((Stack.empty m (Addr A)).assemble (B.body m x d hd)) := by
  induction d with
  | zero => exact origin w h x
  | succ d ih =>
    rw [body,Stack.append]
    exact layer w h x d hd _ (ih (by omega))

theorem simulate (x : List Bool) (w : Bit m) :
    (B.circuit x m).accepts w = L.test x (List.ofFn w) := by
  let s := (Stack.empty m (Addr A)).assemble (B.body m x m le_rfl)
  have hv : Tree.env (fun a => Sum.inr (m,0,a)) w s = oneHot (L.row x (List.ofFn w) 0) := by
    funext a
    change s.bank w (m,0,a) = _
    simpa using rows h x w m le_rfl 0 (by omega) a
  have hh : (B.circuit x m).accepts w = (B.result x m).slot w 0 := by
    rw [Stack.slot,dite_eq_left (B.positive x m)]
    rfl
  rw [hh,result,program,Stack.append,Tree.correct,hv,h.output]
  rfl

end GroupMaps.Machine.Blocks
