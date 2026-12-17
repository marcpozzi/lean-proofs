import MathDiscovery.GroupMaps.Machine.Laws
import MathDiscovery.GroupMaps.Machine.Pipeline

/-! Both decision reductions start at a clocked branching machine.
The alphabet, the exponent and the table are fixed before reading x. -/
namespace GroupMaps.Machine
open Thin Code Decision.SAT

theorem Fast.pair {f g} (hf : Fast f) (hg : Fast g) (p : ℕ → ℕ → ℕ)
    (h : ∀ {u v}, Poly u → Poly v → Poly (fun s => p (u s) (v s))) :
    Fast (fun x => p (f x) (g x)) := by
  obtain ⟨a,b,hb⟩ := hf
  obtain ⟨c,d,hd⟩ := hg
  refine Fast.lift (h ((Poly.c a).mul ((Poly.n.add (.c 1)).pow b))
    ((Poly.c c).mul ((Poly.n.add (.c 1)).pow d))) (fun x => ?_)
  exact ((h .n (.c (g x))).mono (hb x)).trans
    ((h (.c (a*(x.length+1)^b)) .n).mono (hd x))

namespace Builder
variable {A : Type} [Group A] [DecidableEq A] {k : ℕ}
    (b : Builder) (e : Alphabet A k) (d : ℕ)

def ballot (x : Bits) := Laws.compile e d (b.formula x)

def decisionTime (x : Bits) :=
  (b.make x).steps + Encode.time (b.out x).size + (b.ballot e d x).steps

omit [Group A] [DecidableEq A] in
theorem width (x : Bits) : ∀ c ∈ b.formula x, c.length ≤ 3 := by
  rw [formula,Encode.compile_eq]
  exact fun c hc => ((b.out x).circuit.shape.2.1 c hc).le

def Affordable : Prop :=
  Fast (b.decisionTime e d) ∧ Fast (fun x => (b.ballot e d x).val.length) ∧
    ∀ x, Endpoints.proper (b.ballot e d x).val (9*Laws.budget (b.out x).size k d)

theorem affordable [Finite A] : b.Affordable e d := by
  have h (x : Bits) := Laws.compile_ok e d (b.formula x) (b.width x)
  have pair := b.fast.2.pair b.costs.2.2.2 (fun i j => Laws.cost i k d j)
    (fun u v => Laws.poly_cost u v k d)
  have p := Laws.poly_output .n k d
  refine ⟨b.costs.2.2.1.add (pair.down (fun x => (h x).1)),
    (b.fast.2.apply ((p.add (.c 1)).mul (p.add (.c 3)))).down
      (fun x => (h x).2.1.2),fun x => (h x).2.1⟩
end Builder

namespace Hard
variable (G : Type) [Group G] [Fintype G] [DecidableEq G]
    {L : Bits → Prop}

theorem epi (hn : ∃ a b : G, a*b ≠ b*a) (h : Language L) :
    ∃ b : Builder, ∀ k (e : Alphabet G k), b.Affordable e (compact G) ∧
      ∀ x, L x ↔ Endpoints.yes G .onto (b.ballot e (compact G) x).val := by
  obtain ⟨f,hf,hl⟩ := h
  obtain ⟨b,hb⟩ := fronts hf
  refine ⟨b,fun _ e => ⟨b.affordable e _,fun x => ?_⟩⟩
  exact ((hl x).trans (hb x).2.2.2.symm).trans
    (Laws.epi G hn le_rfl (b.formula x) (b.width x) e).2

theorem nontrivial (hn : ¬Group.IsSolvable G) (h : Language L) :
    ∃ (K : Subgroup G) (b : Builder), K ≠ ⊥ ∧ Group.IsPerfect ↥K ∧
      ∀ k (e : Alphabet K k), b.Affordable e (compact G) ∧ ∀ x,
        (L x ↔ Endpoints.yes G .nontrivial (b.ballot e (compact G) x).val) ∧
        ∃ D, parse (b.ballot e (compact G) x).val = some D ∧
          Group.IsPerfect (PresentedGroup (Sparse.rels D.2)) := by
  obtain ⟨f,hf,hl⟩ := h
  obtain ⟨b,hb⟩ := fronts hf
  obtain ⟨K,hk,hp,hc⟩ := Laws.nontrivial G hn
  refine ⟨K,b,hk,hp,fun k e => ⟨b.affordable e _,fun x => ?_⟩⟩
  obtain ⟨_,h1,h2⟩ := hc _ le_rfl _ k (b.formula x) (b.width x) e
  exact ⟨((hl x).trans (hb x).2.2.2.symm).trans h1,h2⟩

end Hard
end GroupMaps.Machine
