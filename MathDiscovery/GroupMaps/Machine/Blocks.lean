import MathDiscovery.GroupMaps.Machine.Tree
import MathDiscovery.GroupMaps.Machine.Local

/-! One-hot encoding. Only the finite transition table is compiled offline.
Cells are addressed by time, distance from the head and alphabet symbol. -/
namespace GroupMaps.Machine
open Paths

abbrev Port (A : Type) := Option (Fin 4 × A)
abbrev Addr (A : Type) := ℕ × ℕ × A

variable {A : Type} [DecidableEq A]

def oneHot (x : A) : A → Bool := fun a => decide (x = a)

theorem oneHot_inj : Function.Injective (@oneHot A _) := by
  intro a b e
  simpa [oneHot] using congrFun e b

def portValues (choice : Bool) (v : Fin 4 → A) : Port A → Bool
  | none => choice
  | some (i,a) => oneHot (v i) a

structure Blocks (A : Type) where
  alphabet : List A
  init : Bool → Option Bool → A
  step : Bool → A → Tree (Port A)
  finish : Tree A

namespace Blocks

structure Implements (B : Blocks A) (L : Local A) : Prop where
  full : ∀ a, a ∈ B.alphabet
  boot : ∀ x j, L.start x j = B.init (decide (j = 0)) x[j]?
  action : ∀ z a b (v : Fin 4 → A), (B.step z a).eval (portValues b v) =
    oneHot (L.advance z b (v 0) (v 1) (v 2) (v 3)) a
  output : ∀ a, B.finish.eval (oneHot a) = L.accept a

theorem build [Finite A] [Nonempty A] (L : Local A)
    (hs : ∃ g : Bool → Option Bool → A, ∀ (x : List Bool) (j : ℕ),
      L.start x j = g (decide (j=0)) x[j]?) :
    ∃ B, Implements B L := by
  classical
  obtain ⟨g,hg⟩ := hs
  let _ := Fintype.ofFinite A
  let read : (A → Bool) → A := Function.invFun oneHot
  have rd (a : A) : read (oneHot a) = a := Function.leftInverse_invFun oneHot_inj a
  let bit (u : Port A → Bool) (j : Fin 4) := read (fun a => u (some (j,a)))
  have pick (b : Bool) (v : Fin 4 → A) (j : Fin 4) : bit (portValues b v) j = v j := rd _
  have step (z : Bool) (a : A) := Tree.represent (I := Port A) (fun u =>
    oneHot (L.advance z (u none) (bit u 0) (bit u 1) (bit u 2) (bit u 3)) a)
  choose F hF using step
  obtain ⟨out,ho⟩ := Tree.represent (fun u => L.accept (read u))
  refine ⟨⟨Finset.univ.toList,g,F,out⟩,by simp,hg,?_,?_⟩
  · intro z a b v
    change (F z a).eval _ = _
    rw [hF,pick,pick,pick,pick]
    rfl
  · intro a
    exact (ho _).trans (congrArg L.accept (rd a))

variable {m : ℕ} (B : Blocks A)

/-- Four addresses inspected by a transition. -/
def atPort (j : ℕ) : Fin 4 → ℕ := ![0,j-1,j,j+1]

theorem atPort_le (j : ℕ) (i : Fin 4) : atPort j i ≤ j+1 := by
  fin_cases i <;> simp [atPort]; omega

def connect (k j : ℕ) (b : Fin m) : Port A → Fin m ⊕ Addr A
  | none => .inl b
  | some (i,a) => .inr (k,atPort j i,a)

def start (m : ℕ) (x : List Bool) (p : ℕ × A) : List (Cmd m (Addr A)) :=
  [(some (0,p), .val (oneHot (B.init (decide (p.1 = 0)) x[p.1]?) p.2))]

def update (k : ℕ) (b : Fin m) (p : ℕ × A) : List (Cmd m (Addr A)) :=
  (B.step (decide (p.1 = 0)) p.2).emit (connect k p.1 b) (some (k+1,p))

def indices (n : ℕ) : List (ℕ × A) := List.range n ×ˢ B.alphabet

def body (m : ℕ) (x : List Bool) : (d : ℕ) → d ≤ m → List (Cmd m (Addr A))
  | 0, _ => (B.indices (m+1)).flatMap (B.start m x)
  | k+1, hk =>
    body m x k (by omega) ++
      (B.indices (m-k)).flatMap (B.update k ⟨m-(k+1),by omega⟩)

def program (m : ℕ) (x : List Bool) : List (Cmd m (Addr A)) :=
  B.body m x m le_rfl ++ B.finish.emit (fun a => Sum.inr (m,0,a)) none

end Blocks
end GroupMaps.Machine
