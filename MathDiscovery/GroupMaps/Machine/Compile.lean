import MathDiscovery.GroupMaps.Machine.Generate
import MathDiscovery.GroupMaps.Machine.Clock

/-! The uniform part of the construction. The result records the witness
count and the assembled NAND trace. The output wire is always zero.
All charges refer to the unary immutable-list cost model. -/
namespace GroupMaps.Machine
open Tape

namespace Blocks
variable {A : Type} (B : Blocks A)
def charge (C d u : ℕ) :=
  let m := C*(u+1)^d
  Clock.time C d u + B.sourceTime u m +
    (B.limit m * Asm.tick m (B.limit m) (m+B.nodes) + 1) + 1

def cap (C d u : ℕ) := 2 * B.limit (C*(u+1)^d)

theorem polynomial (C d : ℕ) : Poly (B.charge C d) ∧ Poly (B.cap C d) := by
  have h := (Poly.c C).mul ((Poly.n.add (.c 1)).pow d)
  have a := Poly.c B.alphabet.length
  have k := Poly.c B.nodes
  have w := (Poly.c 32).mul (((Poly.n.add h).add k).add (.c 1))
  have q := k.mul ((w.add ((Poly.c 2).mul k)).add (.c 2))
  have l := h.add (.c 1)
  have s := l.mul a
  have lim := (l.mul (s.mul k)).add k
  have r := ((Poly.c 8).mul (l.add (.c 1))).mul ((l.add a).add (.c 1))
  have rt := ((s.mul ((q.add k).add (.c 1))).add (.c 1)).add r
  have st := (((l.mul ((rt.add lim).add (.c 1))).add q).add lim).add (.c 1)
  have rr := (Poly.c 16).mul ((h.add ((Poly.c 2).mul lim)).add (.c 3))
  have tick := ((lim.mul (((h.add k).add (h.add k)).add (.c 5))).add (.c 1)).add rr
  exact ⟨(((Clock.polynomial C d).add st).add ((lim.mul tick).add (.c 1))).add (.c 1),
    (Poly.c 2).mul lim⟩

variable [DecidableEq A]

def compile (C d : ℕ) (x : List Bool) : Meter (Σ m, Stack m (Addr A)) :=
  let t := Clock.read C d x
  let p := B.source x t.val
  let y := Asm.run (Stack.empty t.val (Addr A)) p.val
  ⟨⟨t.val,y.val⟩,t.steps+p.steps+y.steps+1⟩

theorem uniform (C d : ℕ) (x : List Bool) :
    (B.compile C d x).val = ⟨clock C d x,B.result x (clock C d x)⟩ ∧
    (B.compile C d x).steps ≤ B.charge C d x.length ∧
    2*(B.result x (clock C d x)).n ≤ B.cap C d x.length := by
  let m := clock C d x
  obtain ⟨ht,tc⟩ := Clock.read_spec C d x
  obtain ⟨hs,ts⟩ := B.source_spec x m
  obtain ⟨hl,hf⟩ := B.program_bound x m
  have h := Asm.time (Stack.empty m (Addr A)) _ hf (n := B.limit m) (by simpa [Stack.empty])
  have hh := h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 1)
  simp only [compile,tc]
  rw [ht]
  change (⟨m,(Asm.run (Stack.empty m (Addr A)) (B.source x m).val).val⟩ :
    Σ n, Stack n (Addr A)) = _ ∧ _ ∧ _
  rw [hs,Asm.correct,gate_count]
  refine ⟨rfl,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left ts _) ?_) 1,
    Nat.mul_le_mul_left _ hl⟩
  exact hh

end Blocks

namespace Tape.TM
variable {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q] [DecidableEq Γ]
    (M : TM Q Γ) {B : Blocks (Cell Q Γ)}

theorem faithful (e : B.Implements M.rule) (x : List Bool) (m : ℕ) :
    (B.circuit x m).paths = M.paths x m ∧
    ((∃ w, (B.circuit x m).accepts w = true) ↔ 0 < M.paths x m) := by
  constructor
  · simp only [Paths.Circuit.paths,M.paths_eq,Blocks.simulate e]
  · simp only [M.paths_positive,Blocks.simulate e]

theorem compiler : ∃ B : Blocks (Cell Q Γ), B.Implements M.rule := by
  let _ : Nonempty Γ := ⟨M.symbol none⟩
  exact Blocks.build M.rule M.start_read

theorem machine_to_circuit {C d : ℕ} (time : M.timeBound C d) :
    ∃ (B : Blocks (Cell Q Γ)) (a b : ℕ), B.Implements M.rule ∧
    ∀ x : List Bool, let t := clock C d x;
      (B.compile C d x).val = ⟨t,B.result x t⟩ ∧
      (B.compile C d x).steps + t + 2*(B.result x t).n ≤ a*(x.length+1)^b ∧
      ((∃ w, (B.circuit x t).accepts w = true) ↔ 0 < M.paths x t) ∧
      ∀ k, (B.circuit x t).paths = M.paths x (t+k) := by
  obtain ⟨T,hT⟩ := M.compiler
  obtain ⟨hp,hc⟩ := T.polynomial C d
  have ht := (Poly.c C).mul ((Poly.n.add (.c 1)).pow d)
  obtain ⟨a,b,hb⟩ := ((hp.add ht).add hc).bound
  refine ⟨T,a,b,hT,fun x => ?_⟩
  obtain ⟨e,hw,hn⟩ := T.uniform C d x
  have eq := M.faithful hT x (clock C d x)
  refine ⟨e,(Nat.add_le_add (Nat.add_le_add_right hw _) hn).trans
    (hb x.length),eq.2,fun k => ?_⟩
  exact eq.1.trans ((M.paths_eq _ _).trans (M.clocked time x k).symm)

end Tape.TM
end GroupMaps.Machine
