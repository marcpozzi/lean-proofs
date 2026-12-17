import MathDiscovery.GroupMaps.Machine.DecisionTime
import MathDiscovery.GroupMaps.Machine.DecodeLayout

/-! End-to-end oracle reductions. A fixed plan chooses a constant family.
Every query is generated before its reply is read. Replies are synchronous
padded binary tracks. Oracle evaluation itself is excluded from reduction time. -/
namespace GroupMaps.Machine
open Code Thin

namespace Builder
variable {T : Type} [Group T] [DecidableEq T] [Finite T] {t : ℕ}
    (b : Builder) (D : Plan T) (A : Alphabet T t)

def ask (x : Bits) (S : Finset T) := (b.net x).val.request A D S

def work (x : Bits) :=
  (b.make x).steps + (b.net x).steps +
    ∑ S ∈ D.R.powerset, (b.ask D A x S).steps

def Prepared : Prop :=
  D.R.powerset.card ≤ 2 ^ Nat.card (MinNormal T) ∧
  Fast (b.work D A) ∧
  (∀ S, Fast fun x => (b.ask D A x S).val.length) ∧
  ∀ x S, Endpoints.proper (b.ask D A x S).val (9*Network.bound t D.m (b.net x).val.mass)

theorem prepared : b.Prepared D A := by
  obtain ⟨ht,hw,_⟩ := b.costs
  have h := hw.apply ((Poly.c (2 ^ Nat.card (MinNormal T))).mul (Layout.polynomial t D.m .n))
  have z := (Poly.c 9).mul (Layout.poly_network t D.m .n)
  refine ⟨D.queries,ht.add (h.down (fun x => (b.net x).val.requests A D)),
    fun S => ?_,fun x S => Layout.proper A _ D S⟩
  exact (hw.apply ((z.add (.c 1)).mul (z.add (.c 3)))).down
    (fun x => (Layout.proper A (b.net x).val D S).2)

noncomputable def exactTime (x : Bits) :=
  Decode.exactCost D (b.out x).size (Decode.width D t (b.net x).val.mass)

def residueTime (p : ℕ) (x : Bits) := Decode.modCost (b.out x).size p.size

def Exact [Fintype T] (f : Bits → ℕ) : Prop :=
  b.Prepared D A ∧ Fast (fun x => b.work D A x + b.exactTime D (t := t) x) ∧
  ∀ x flag, ∃ out,
    (Decode.step D)^[b.exactTime D (t := t) x]
      (.sum true (b.out x).size (Decode.zero D)
        (Decode.encode D (Decode.width D t (b.net x).val.mass)
          (fun S => Endpoints.oracle T flag (b.ask D A x S).val)) []) = .done out ∧
      Decode.val out = f x

def Residue (G : Type) [Group G] [Fintype G] (flag : Bool)
    {p : ℕ} [Fact p.Prime] (f : Bits → ZMod p) : Prop :=
  b.Prepared D A ∧ Fast (fun x => b.work D A x + b.residueTime p x) ∧
  ∀ x, (D.scale (b.out x).size : ZMod p) ≠ 0 ∧
    (Decode.modStep D)^[b.residueTime p x]
      (.read (b.out x).size (Decode.residues D
        (fun S => (Endpoints.oracle G flag (b.ask D A x S).val : ZMod p))) 0 1) = .done (f x)

theorem decode_fast (p : ℕ) : Fast fun x => b.work D A x + b.residueTime p x :=
  (b.prepared D A).2.1.add (b.fast.2.apply (Decode.mod_poly Poly.n (.c p.size)))

end Builder

namespace Hard
variable (T : Type) [Group T] [Fintype T] [DecidableEq T]

theorem exact (hn : ∃ a b : T, ¬Commute a b) {f : Bits → ℕ} (h : PathFunction f) :
    ∃ (D : Plan T) (b : Builder), ∀ t (A : Alphabet T t), b.Exact D A f := by
  obtain ⟨D⟩ := plan_exact hn
  obtain ⟨b,hb⟩ := fronts h
  refine ⟨D,b,fun t A => ⟨b.prepared D A,(b.prepared D A).2.1.add ?_,fun x flag => ?_⟩⟩
  · exact (b.costs.2.1.apply (Decode.layout_poly D t .n)).down
      (fun x => Decode.layout_bound D t (b.net x).val)
  · obtain ⟨out,e,v⟩ := Decode.layout_exact D A (b.net x).val flag
    exact ⟨out,e,v.trans (hb x).2.1⟩

variable {p : ℕ} [Fact p.Prime] {f : Bits → ZMod p}

theorem mod_epi (hr : ¬p ∣ Nat.card (MulAut T)) (hn : ∃ a b : T, ¬Commute a b)
    (h : Modular p f) :
    ∃ (D : Plan T) (b : Builder), ∀ t (A : Alphabet T t), b.Residue D A T true f := by
  obtain ⟨D,hu⟩ := plan_mod Fact.out hr hn
  obtain ⟨g,hg,hf⟩ := h
  obtain ⟨b,hb⟩ := fronts hg
  refine ⟨D,b,fun _ A => ⟨b.prepared D A,b.decode_fast D A p,fun x =>
    ⟨D.scale_unit hr hu _,?_⟩⟩⟩
  rw [hf,← (hb x).2.1]
  exact Decode.layout_mod D A (b.net x).val hr hu true

attribute [local instance] Target.grp Target.fin

theorem mod_hom {X Y : Target} [Fintype X.X] [DecidableEq Y.X] {l : ℕ}
    (q : Target.Path p X Y l) (hr : Target.rigid p Y)
    (hn : ∃ a b : Y.X, ¬Commute a b) (h : Modular p f) :
    ∃ (D : Plan Y.X) (b : Builder), ∀ t (A : Alphabet Y.X t), b.Residue D A X.X false f := by
  obtain ⟨D,hu⟩ := plan_mod Fact.out hr hn
  obtain ⟨g,hg,hf⟩ := h
  obtain ⟨b,hb⟩ := fronts hg
  refine ⟨D,b,fun _ A => ⟨b.prepared D A,b.decode_fast D A p,fun x =>
    ⟨D.scale_unit hr hu _,?_⟩⟩⟩
  rw [hf,← (hb x).2.1]
  exact Decode.layout_original D A (b.net x).val X.X hr hu q.residue

end Hard
end GroupMaps.Machine
