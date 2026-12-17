import MathDiscovery.GroupMaps.Machine.CountingTime
import MathDiscovery.GroupMaps.Machine.DecodeOutput

/-! A canonical-answer interface for the costed reductions. These theorems
consume the very same query packets as Builder.Exact and Builder.Residue.
No common reply width is required at run time. -/
namespace GroupMaps.Machine.Decode
open Thin Code
noncomputable section
variable {T : Type} [Group T] [DecidableEq T] [Finite T] {t : ℕ}
    {b : Builder} {D : Plan T} {A : Alphabet T t}

theorem builder_exact [Fintype T] {f : Bits → ℕ} (h : b.Exact D A f) :
    Fast (fun x => b.work D A x + clock D (b.out x).size (width D t (b.net x).val.mass)) ∧
    ∀ x flag, ∃ (xs : Tracks T) (out : Bits),
      2*xs.length+2 + exactCost D (b.out x).size xs.length + (2*out.length+2) ≤
        clock D (b.out x).size (width D t (b.net x).val.mass) ∧
      (feed D)^[2*xs.length+2] (.gather (fun S =>
        canonical (Endpoints.oracle T flag (b.ask D A x S).val)) []) = .done xs ∧
      (step D)^[exactCost D (b.out x).size xs.length] (.sum true (b.out x).size
        (zero D) xs []) = .done out ∧
      finish^[2*out.length+2] (.scan out []) = .done (canonical (f x)) := by
  refine ⟨h.1.2.1.add (b.fast.2.pair (b.costs.2.1.apply (width_poly D t .n))
    (clock D) (fun a c => clock_poly D a c)),fun x flag => ?_⟩
  let a := fun S => Endpoints.oracle T flag (b.ask D A x S).val
  have ha : ∀ S ∈ D.R.powerset, a S < 2^width D t (b.net x).val.mass :=
    fun S _ => answer_lt (h.1.2.2.2 x S) T flag
  have e : D.exactDecoder (b.out x).size a = f x := by
    obtain ⟨out,ho,hv⟩ := h.2.2 x flag
    obtain ⟨out',ho',hv'⟩ := decode_exact D (b.out x).size _ a ha
    have ee : State.done (D := D) out' = State.done (D := D) out := ho'.symm.trans ho
    cases ee
    exact hv'.symm.trans hv
  rw [← e]
  exact exact_binary D _ _ a ha

theorem builder_mod {p : ℕ} [Fact p.Prime] {f : Bits → ZMod p}
    {G : Type} [Group G] [Fintype G] {flag : Bool} (h : b.Residue D A G flag f) :
    Fast (fun x => b.work D A x + (2*p.size+2 + modCost (b.out x).size p.size)) ∧
    ∀ x, ∃ xs : Tracks T, 2*xs.length+2 + modCost (b.out x).size xs.length ≤
        2*p.size+2 + modCost (b.out x).size p.size ∧
      (feed D)^[2*xs.length+2] (.gather (fun S => canonical
        (Endpoints.oracle G flag (b.ask D A x S).val : ZMod p).val) []) = .done xs ∧
      (modStep D)^[modCost (b.out x).size xs.length]
        (.read (b.out x).size xs (0 : ZMod p) 1) = .done (f x) := by
  refine ⟨h.1.2.1.add (b.fast.2.apply ((Poly.c _).add (mod_poly .n (.c p.size)))),fun x => ?_⟩
  let a := fun S => (Endpoints.oracle G flag (b.ask D A x S).val : ZMod p)
  have e : D.decoder p (b.out x).size a = f x := by
    have ee : ModState.done (T := T) (D.decoder p (b.out x).size a) = ModState.done (f x) :=
      (decode_mod D (b.out x).size a).symm.trans (h.2.2 x).2
    exact ModState.done.inj ee
  rw [← e]
  exact canonical_mod D _ a

end
end GroupMaps.Machine.Decode
