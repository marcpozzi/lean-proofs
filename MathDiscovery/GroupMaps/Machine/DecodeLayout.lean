import MathDiscovery.GroupMaps.Machine.DecodeExact
import MathDiscovery.GroupMaps.Machine.DecodeMod
import MathDiscovery.GroupMaps.Machine.ThinBound

/-! Composition with the concrete layout query generator. The oracle writes
one binary track for each queried subset, absent digits represent zero.
Exact output is binary. Modular output is a fixed alphabet symbol. -/
namespace GroupMaps.Machine.Decode
open Thin Code
noncomputable section

theorem answer_lt {s : Bits} {B : ℕ} (h : Endpoints.proper s B)
    (G : Type) [Group G] [Fintype G] (flag : Bool) :
    Endpoints.oracle G flag s < 2^((Nat.card G).size * B + 1) := by
  obtain ⟨⟨a,ha,_,_,hb⟩,_⟩ := h
  let P : Input := ⟨Fin a.1,inferInstance,inferInstance,a.2⟩
  have hx : Endpoints.oracle G flag s = P.value G flag := by
    unfold Endpoints.oracle
    rw [ha]
    exact (Verifier.verifier_spec G a.2).2.2.2.2.1 flag
  rw [hx]
  have h' := (P.answer G flag).trans (Nat.pow_le_pow_right Nat.card_pos (show P.size ≤ B from hb))
  refine lt_of_le_of_lt (h'.trans (Nat.pow_le_pow_left (Nat.lt_size_self _).le B)) ?_
  rw [← pow_mul]
  exact pow_lt_pow_right₀ (by decide) (by omega)

variable {T : Type} [Group T] (D : Plan T) {n t : ℕ}

def width (t s : ℕ) := (Nat.card T).size * (9 * Network.bound t D.m s) + 1

theorem width_poly (t : ℕ) {f} (hf : Poly f) : Poly (fun i => width D t (f i)) :=
  ((Poly.c _).mul ((Poly.c 9).mul (Layout.poly_network t D.m hf))).add (.c 1)

theorem exact_mono {i j u v : ℕ} (hn : i ≤ j) (hm : u ≤ v) :
    exactCost D i u ≤ exactCost D j v := by
  unfold exactCost divCost
  exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega)

theorem layout_poly (t : ℕ) {f} (hf : Poly f) :
    Poly (fun i => exactCost D (f i) (width D t (f i))) :=
  exact_poly D hf (width_poly D t hf)

theorem layout_bound (t : ℕ) (L : Layout n) :
    exactCost D n (width D t L.mass) ≤ exactCost D L.mass (width D t L.mass) :=
  exact_mono D (by unfold Layout.mass; omega) le_rfl

variable [DecidableEq T] [Finite T] (A : Alphabet T t) (L : Layout n)

theorem layout_exact [Fintype T] (flag : Bool) :
    ∃ out, (step D)^[exactCost D n (width D t L.mass)]
      (.sum true n (zero D) (encode D (width D t L.mass)
        (fun S => Endpoints.oracle T flag (L.request A D S).val)) []) = .done out ∧
      val out = L.network.count := by
  have h := decode_exact D n (width D t L.mass)
    (fun S => Endpoints.oracle T flag (L.request A D S).val)
    (fun S _ => answer_lt (L.proper A D S) T flag)
  rw [L.exact A D flag] at h
  exact h

variable {p : ℕ} [Fact p.Prime]

theorem layout_mod [Fintype T] (hr : ¬p ∣ Nat.card (MulAut T)) (hu : ¬p ∣ D.c)
    (flag : Bool) :
    (modStep D)^[modCost n p.size]
      (.read n (residues D (fun S => (Endpoints.oracle T flag (L.request A D S).val : ZMod p)))
        0 1) = .done (L.network.count : ZMod p) := by
  rw [decode_mod,(L.modular A D hr hu flag).2]

theorem layout_original (G : Type) [Group G] [Fintype G]
    (hr : ¬p ∣ Nat.card (MulAut T)) (hu : ¬p ∣ D.c)
    (he : ∀ (B : Type) [Group B] [Group.FG B],
      (Nat.card (B →* G) : ZMod p) = Nat.card (B →* T)) :
    (modStep D)^[modCost n p.size]
      (.read n (residues D (fun S => (Endpoints.oracle G false (L.request A D S).val : ZMod p)))
        0 1) = .done (L.network.count : ZMod p) := by
  rw [decode_mod,(L.original A D G hr hu he).2]

end
end GroupMaps.Machine.Decode
