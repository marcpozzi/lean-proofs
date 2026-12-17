import MathDiscovery.GroupMaps.Machine.Columns
import MathDiscovery.GroupMaps.Machine.DecodeBuilder

/-! Membership and hardness for the same finite-column model. Its
accepting-path counts include the original clocked one-tape class by
tape_inclusion. The targets and their enumeration are fixed first. -/
namespace GroupMaps.Machine.LocalComplete
open Code Thin Decision.SAT

def DecisionClass (L : Bits → Prop) :=
  ∃ f, LocalCount f ∧ ∀ x, L x ↔ 0 < f x

def ModClass (p : ℕ) (f : Bits → ZMod p) :=
  ∃ g, LocalCount g ∧ ∀ x, f x = g x

variable (G : Type) [Group G] [Fintype G] [DecidableEq G]

theorem epi (hn : ∃ a b : G, a*b ≠ b*a) :
    DecisionClass (Endpoints.yes G .onto) ∧
    ∃ A : Alphabet G (Fintype.card G), ∀ L, DecisionClass L →
      ∃ b : Builder, b.Affordable A (compact G) ∧
        ∀ x, L x ↔ Endpoints.yes G .onto (b.ballot A (compact G) x).val := by
  let A := Alphabet.ofEquiv (Fintype.equivFin G)
  refine ⟨(Screen.membership G).2 _,A,?_⟩
  rintro L ⟨f,h,hl⟩
  obtain ⟨b,hb⟩ := local_front h
  refine ⟨b,b.affordable A _,fun x => ?_⟩
  exact ((hl x).trans (hb x).2.symm).trans
    (Laws.epi G hn le_rfl (b.formula x) (b.width x) A).2

theorem nontrivial (hn : ¬Group.IsSolvable G) :
    DecisionClass (Endpoints.yes G .nontrivial) ∧
    ∃ (K : Subgroup G) (k : ℕ) (A : Alphabet K k), K ≠ ⊥ ∧ Group.IsPerfect ↥K ∧
      ∀ L, DecisionClass L →
        ∃ b : Builder, b.Affordable A (compact G) ∧ ∀ x,
          (L x ↔ Endpoints.yes G .nontrivial (b.ballot A (compact G) x).val) ∧
          ∃ D, parse (b.ballot A (compact G) x).val = some D ∧
            Group.IsPerfect (PresentedGroup (Sparse.rels D.2)) := by
  classical
  obtain ⟨K,hk,hp,hc⟩ := Laws.nontrivial G hn
  let A := Alphabet.ofEquiv (Fintype.equivFin K)
  refine ⟨(Screen.membership G).2 _,K,_,A,hk,hp,?_⟩
  rintro L ⟨f,h,hl⟩
  obtain ⟨b,hb⟩ := local_front h
  refine ⟨b,b.affordable A _,fun x => ?_⟩
  obtain ⟨_,h1,h2⟩ := hc _ le_rfl _ _ (b.formula x) (b.width x) A
  exact ⟨((hl x).trans (hb x).2.symm).trans h1,h2⟩

theorem exact (hn : ∃ a b : G, ¬Commute a b) :
    (∀ flag, LocalCount (Endpoints.oracle G flag)) ∧
    ∃ (D : Plan G) (A : Alphabet G (Fintype.card G)),
      ∀ f, LocalCount f → ∃ b : Builder, b.Exact D A f := by
  obtain ⟨D⟩ := plan_exact hn
  let A := Alphabet.ofEquiv (Fintype.equivFin G)
  refine ⟨(Screen.membership G).1,D,A,fun f h => ?_⟩
  obtain ⟨b,hb⟩ := local_front h
  refine ⟨b,b.prepared D A,(b.prepared D A).2.1.add ?_,fun x flag => ?_⟩
  · exact (b.costs.2.1.apply (Decode.layout_poly D (Fintype.card G) .n)).down
      (fun x => Decode.layout_bound D (Fintype.card G) (b.net x).val)
  · obtain ⟨out,e,v⟩ := Decode.layout_exact D A (b.net x).val flag
    exact ⟨out,e,v.trans (hb x).1⟩

variable {p : ℕ} [Fact p.Prime]

theorem mod_epi (hr : ¬p ∣ Nat.card (MulAut G)) (hn : ∃ a b : G, ¬Commute a b) :
    ModClass p (fun x => (Endpoints.oracle G true x : ZMod p)) ∧
    ∃ (D : Plan G) (A : Alphabet G (Fintype.card G)),
      ∀ f, ModClass p f → ∃ b : Builder, b.Residue D A G true f := by
  obtain ⟨D,hu⟩ := plan_mod Fact.out hr hn
  let A := Alphabet.ofEquiv (Fintype.equivFin G)
  refine ⟨⟨_,(Screen.membership G).1 true,fun x => rfl⟩,D,A,?_⟩
  rintro f ⟨g,h,hf⟩
  obtain ⟨b,hb⟩ := local_front h
  refine ⟨b,b.prepared D A,b.decode_fast D A p,fun x => ⟨D.scale_unit hr hu _,?_⟩⟩
  rw [hf,← (hb x).1]
  exact Decode.layout_mod D A (b.net x).val hr hu true

attribute [local instance] Target.grp Target.fin

theorem mod_hom {X Y : Target} [Fintype X.X] [DecidableEq Y.X] {l : ℕ}
    (q : Target.Path p X Y l) (hr : Target.rigid p Y) (hn : ∃ a b : Y.X, ¬Commute a b) :
    ModClass p (fun x => (Endpoints.oracle X.X false x : ZMod p)) ∧
    ∃ (D : Plan Y.X) (k : ℕ) (A : Alphabet Y.X k),
      ∀ f, ModClass p f → ∃ b : Builder, b.Residue D A X.X false f := by
  obtain ⟨D,hu⟩ := plan_mod Fact.out hr hn
  let _ := Fintype.ofFinite Y.X
  let A := Alphabet.ofEquiv (Fintype.equivFin Y.X)
  refine ⟨⟨_,(Screen.membership X.X).1 false,fun x => rfl⟩,D,_,A,?_⟩
  rintro f ⟨g,h,hf⟩
  obtain ⟨b,hb⟩ := local_front h
  refine ⟨b,b.prepared D A,b.decode_fast D A p,fun x => ⟨D.scale_unit hr hu _,?_⟩⟩
  rw [hf,← (hb x).1]
  exact Decode.layout_original D A (b.net x).val X.X hr hu q.residue

end GroupMaps.Machine.LocalComplete
