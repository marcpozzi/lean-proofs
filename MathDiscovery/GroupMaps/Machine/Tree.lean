import MathDiscovery.GroupMaps.Machine.Stack

/-! A bank read never refers to an uncomputed gate. Anonymous
subexpressions leave the bank intact. -/
namespace GroupMaps.Machine
open Paths
variable {I R : Type} {m : ℕ}

inductive Tree (I : Type)
  | lit (b : Bool)
  | var (i : I)
  | nand (p q : Tree I)

namespace Tree

def eval (u : I → Bool) : Tree I → Bool
  | .lit b => b
  | .var i => u i
  | .nand p q => !(p.eval u && q.eval u)

def size : Tree I → ℕ
  | .lit _ | .var _ => 1
  | .nand p q => p.size + q.size + 1

def iteBit (i : I) (p q : Tree I) :=
  nand (nand (.var i) p) (nand (nand (.var i) (.var i)) q)

theorem ite_eval (u : I → Bool) (i : I) (p q : Tree I) :
    (iteBit i p q).eval u = if u i then p.eval u else q.eval u := by
  cases h : u i <;> simp [iteBit,eval,h]

/-- Precompute the finite truth table, independently of the clock. -/
theorem represent [Finite I] (f : (I → Bool) → Bool) :
    ∃ e : Tree I, ∀ u, e.eval u = f u := by
  classical
  let _ := Fintype.ofFinite I
  suffices ∀ (l : List I) (v : I → Bool), ∃ e : Tree I, ∀ u,
      (∀ i, i ∉ l → u i = v i) → e.eval u = f u by
    obtain ⟨e,h⟩ := this Finset.univ.toList (fun _ => false)
    exact ⟨e,fun u => h u (by simp)⟩
  intro l
  induction l with
  | nil =>
    intro v
    exact ⟨lit (f v),fun u h => congrArg f (funext (fun i => (h i (by simp)).symm))⟩
  | cons i l ih =>
    intro v
    obtain ⟨p,hp⟩ := ih (Function.update v i true)
    obtain ⟨q,hq⟩ := ih (Function.update v i false)
    refine ⟨iteBit i p q,?_⟩
    intro u hu
    rw [ite_eval]
    cases hi : u i
    · refine hq _ (fun j hj => ?_)
      by_cases h : j = i
      · subst j; simp [hi]
      · rw [Function.update_of_ne h]; exact hu j (by simp [h,hj])
    · refine hp _ (fun j hj => ?_)
      by_cases h : j = i
      · subst j; simp [hi]
      · rw [Function.update_of_ne h]; exact hu j (by simp [h,hj])

variable (σ : I → Fin m ⊕ R)

def emit (σ : I → Fin m ⊕ R) (k : Option R) : Tree I → List (Cmd m R)
  | .lit b => [(k,.val b)]
  | .var i => [(k,Sum.elim Op.witness Op.read (σ i))]
  | .nand p q => p.emit σ none ++ q.emit σ none ++ [(k,.combine q.size)]

@[simp] theorem length (k : Option R) (e : Tree I) : (e.emit σ k).length = e.size := by
  induction e generalizing k <;> simp [emit,size, Nat.add_assoc, *]

end Tree

variable [DecidableEq R]

namespace Stack

def assemble (s : Stack m R) (l : List (Cmd m R)) :=
  l.foldl (fun a b => a.push b.1 b.2) s

@[simp] theorem append (s : Stack m R) (l r : List (Cmd m R)) :
    s.assemble (l++r) = (s.assemble l).assemble r := by simp [assemble]

@[simp] theorem single (s : Stack m R) (k : Option R) (u : Op m R) :
    s.assemble [(k,u)] = s.push k u := rfl

theorem more (s : Stack m R) (l : List (Cmd m R)) :
    (s.assemble l).n = s.n + l.length ∧
    ∀ (w : Bit m) (i : ℕ), (s.assemble l).slot w (i + l.length) = s.slot w i := by
  induction l generalizing s with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | cons u l ih =>
    change ((s.push u.1 u.2).assemble l).n = _ ∧
      ∀ w i, ((s.push u.1 u.2).assemble l).slot w _ = _
    constructor
    · rw [(ih _).1,(s.effects (fun _ => false) _ _).1,List.length_cons]; omega
    · intro w i
      rw [List.length_cons,show i + (l.length+1) = i+1+l.length by omega,
        (ih _).2, (s.effects w _ _).2.2]

theorem shadow (s : Stack m R) (w : Bit m) (k : Option R) (a : Op m R) (r : R) :
    (s.push k a).bank w r = if k = some r then (s.push k a).slot w 0 else s.bank w r := by
  split
  · subst k; rw [assigned,push_top]
  · exact untouched _ _ _ _ _ (by assumption)

end Stack
namespace Tree

variable (σ : I → Fin m ⊕ R) (w : Bit m)
def env (σ : I → Fin m ⊕ R) (w : Bit m) (s : Stack m R) (i : I) := Sum.elim w (s.bank w) (σ i)

theorem consistent (e : Tree I) (k : Option R) (s : Stack m R) (r : R) :
    (s.assemble (e.emit σ k)).bank w r =
      if k = some r then (s.assemble (e.emit σ k)).slot w 0 else s.bank w r := by
  induction e generalizing k s with
  | lit | var => simp only [emit,Stack.single,Stack.shadow]
  | nand p q hp hq =>
    simp only [emit,Stack.append,Stack.single,Stack.shadow,hq,hp,reduceCtorEq,ite_false]

theorem unchanged (e : Tree I) (s : Stack m R) :
    env σ w (s.assemble (e.emit σ none)) = env σ w s := by
  have h : (s.assemble (e.emit σ none)).bank w = s.bank w := by
    funext r; simp [consistent]
  funext i; rw [env,env,h]

theorem correct (e : Tree I) (k : Option R) (s : Stack m R) :
    (s.assemble (e.emit σ k)).slot w 0 = e.eval (env σ w s) := by
  induction e generalizing k s with
  | lit => simp [emit,Stack.result,Stack.push_top,eval]
  | var i =>
    cases hi : σ i <;> simp [emit,Stack.push_top,Stack.result,eval,env,hi]
  | nand p q hp hq =>
    let a := s.assemble (p.emit σ none)
    have h : (a.assemble (q.emit σ none)).slot w q.size = a.slot w 0 := by
      simpa using (a.more (q.emit σ none)).2 w 0
    simp only [emit,Stack.append,Stack.single,Stack.push_top,Stack.result,eval]
    rw [h,hq,unchanged]
    unfold a
    rw [hp,Bool.and_comm]

end Tree
end GroupMaps.Machine
