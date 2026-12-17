import MathDiscovery.GroupMaps.Machine.Direct
import MathDiscovery.GroupMaps.Machine.Encode

/-! A single input-independent machine clock and block table yield two
uniform front ends. The instruction count, number of witness bits and work
are bounded simultaneously for every input. -/
namespace GroupMaps.Machine
open Tape Thin Paths Code

/-- A machine definition of a counting problem. Both acceptance and
rejection paths must meet the same deadline. -/
def PathFunction (f : Bits → ℕ) : Prop :=
  ∃ (Q Γ : Type) (u : Fintype Q) (v : Fintype Γ) (M : @TM Q Γ u v) (C d : ℕ),
    M.timeBound C d ∧ ∀ x, f x = M.paths x (clock C d x)

def Language (L : Bits → Prop) : Prop :=
  ∃ f, PathFunction f ∧ ∀ x, L x ↔ 0 < f x

def Modular (p : ℕ) (f : Bits → ZMod p) : Prop :=
  ∃ g, PathFunction g ∧ ∀ x, f x = g x

/-- One pair of constants works uniformly on all strings. -/
def Fast (work : Bits → ℕ) := ∃ a b : ℕ, ∀ x, work x ≤ a*(x.length+1)^b

namespace Fast
variable {f g : Bits → ℕ}
theorem lift {p} (h : Poly p) (hf : ∀ x, f x ≤ p x.length) : Fast f := by
  obtain ⟨a,b,hb⟩ := h.bound
  exact ⟨a,b,fun x => (hf x).trans (hb x.length)⟩

theorem down (h : Fast f) (le : ∀ x, g x ≤ f x) : Fast g := by
  obtain ⟨a,b,hb⟩ := h
  exact ⟨a,b,fun x => (le x).trans (hb x)⟩

theorem add (hf : Fast f) (hg : Fast g) : Fast fun x => f x + g x := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,k⟩ := hg
  exact lift (((Poly.c a).mul ((Poly.n.add (.c 1)).pow b)).add
    ((Poly.c c).mul ((Poly.n.add (.c 1)).pow d))) (fun x => Nat.add_le_add (h x) (k x))

theorem apply (hf : Fast f) {p} (h : Poly p) : Fast fun x => p (f x) := by
  induction h with
  | c k => exact lift (.c k) (fun _ => le_rfl)
  | n => exact hf
  | add _ _ i j => exact i.add j
  | mul _ _ i j =>
    obtain ⟨a,b,h⟩ := i
    obtain ⟨c,d,k⟩ := j
    exact lift (((Poly.c a).mul ((Poly.n.add (.c 1)).pow b)).mul
      ((Poly.c c).mul ((Poly.n.add (.c 1)).pow d))) (fun x => Nat.mul_le_mul (h x) (k x))
end Fast

structure Output where
  m : ℕ
  n : ℕ
  circuit : Circuit m n

def Output.size (o : Output) := o.m + o.n

namespace Blocks
variable {A : Type} [DecidableEq A]

def unpack (p : Σ m, Stack m (Addr A)) (h : 0 < p.2.n) : Output :=
  ⟨p.1,2*p.2.n,⟨p.2.tr,⟨0,by omega⟩⟩⟩

def run (B : Blocks A) (C d : ℕ) (x : Bits) : Meter Output :=
  let z := B.compile C d x
  ⟨unpack z.val (by
    dsimp only [z]
    rw [(B.uniform C d x).1]
    exact B.positive _ _),z.steps⟩

theorem run_eq (B : Blocks A) (C d : ℕ) (x : Bits) :
    (B.run C d x).val = ⟨clock C d x,2*(B.result x (clock C d x)).n,
      B.circuit x (clock C d x)⟩ := by
  have aux (p : Σ m, Stack m (Addr A)) (hp : 0 < p.2.n)
      (e : p = ⟨clock C d x,B.result x (clock C d x)⟩) :
      unpack p hp = ⟨clock C d x,2*(B.result x (clock C d x)).n,
        B.circuit x (clock C d x)⟩ := by subst p; rfl
  exact aux _ (by rw [(B.uniform C d x).1]; exact B.positive _ _) (B.uniform C d x).1

end Blocks

/-- A reduction may choose only fixed data, never an arbitrary function
paired with a purported clock. -/
structure Builder where
  A : Type
  eq : DecidableEq A
  table : Blocks A
  C : ℕ
  d : ℕ

namespace Builder
variable (b : Builder)
def make (x : Bits) : Meter Output :=
  let _ := b.eq
  b.table.run b.C b.d x

def out (x : Bits) := (b.make x).val

theorem fast : Fast (fun x => (b.make x).steps) ∧ Fast (fun x => (b.out x).size) := by
  let _ := b.eq
  obtain ⟨ht,hw⟩ := b.table.polynomial b.C b.d
  refine ⟨Fast.lift ht (fun x => (b.table.uniform b.C b.d x).2.1),?_⟩
  refine Fast.lift (((Poly.c b.C).mul ((Poly.n.add (.c 1)).pow b.d)).add hw) (fun x => ?_)
  unfold out make
  rw [Blocks.run_eq]
  exact Nat.add_le_add le_rfl (b.table.uniform b.C b.d x).2.2

def net (x : Bits) := Direct.layout (b.out x).circuit
def formula (x : Bits) := Encode.compile (b.out x).circuit

theorem costs :
    Fast (fun x => (b.make x).steps + (b.net x).steps) ∧
    Fast (fun x => (b.net x).val.mass) ∧
    Fast (fun x => (b.make x).steps + Encode.time (b.out x).size) ∧
    Fast (fun x => (b.formula x).length) := by
  obtain ⟨ht,hw⟩ := b.fast
  refine ⟨ht.add ((hw.apply (Direct.polynomial .n)).down
    (fun x => (Direct.output _).2)),?_,ht.add (hw.apply (Encode.polynomial .n)),?_⟩
  · refine ((hw.add hw).add (Fast.lift (.c 1) (fun _ => le_rfl))).down (fun x => ?_)
    rw [net,(Direct.output _).1,Output.size]
    omega
  · refine (hw.apply (show Poly (fun u => 3*u+1) from .add (.mul (.c 3) .n) (.c 1))).down
      (fun x => ?_)
    rw [formula,Encode.compile_eq,(Circuit.shape _).1,Output.size]
    omega

end Builder

theorem fronts {f : Bits → ℕ} (h : PathFunction f) :
    ∃ b : Builder, ∀ x,
      (b.out x).circuit.paths = f x ∧
      (b.net x).val.network.count = f x ∧
      sharpSAT (b.formula x) = f x ∧
      (Decision.SAT.Holds (b.formula x) ↔ 0 < f x) := by
  classical
  obtain ⟨Q,Γ,u,v,M,C,d,ht,hf⟩ := h
  obtain ⟨B,_,_,hB,_⟩ := M.machine_to_circuit ht
  let b : Builder := ⟨Cell Q Γ,inferInstance,B,C,d⟩
  refine ⟨b,fun x => ?_⟩
  have a : (b.out x).circuit.paths = f x ∧
      ((∃ w, (b.out x).circuit.accepts w = true) ↔ 0 < f x) := by
    unfold Builder.out Builder.make
    dsimp only [b]
    rw [Blocks.run_eq,hf]
    exact M.faithful hB _ _
  rw [Builder.net,Builder.formula,Direct.exact,Encode.compile_eq,Circuit.count,Circuit.sat]
  exact ⟨a.1,a.1,a.1,a.2⟩

end GroupMaps.Machine
