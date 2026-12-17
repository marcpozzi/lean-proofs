import MathDiscovery.GroupMaps.Code
import MathDiscovery.GroupMaps.Paths
import MathDiscovery.GroupMaps.Verifier

/-! Circuit witnesses to encoded finite presentations and back to accepting
binary witnesses. The sizes below measure actual bit lengths. -/
noncomputable section
namespace GroupMaps.Endpoints
open Sparse Code Paths Decision.SparseDecision
variable {X : Type} [Fintype X]

def numbered (P : Pres X) : Packet :=
  ⟨_,P.map (rename (Fintype.equivFin X))⟩

def send (P : Pres X) := pack (numbered P)

def proper (s : Bits) (B : ℕ) : Prop :=
  (∃ D, parse s = some D ∧ Tight D.2 B) ∧ s.length ≤ (B+1)*(B+3)

theorem wire_size [BEq X] [LawfulBEq X] {P : Pres X} {B : ℕ} (h : Tight P B) :
    proper (send P) B := by
  obtain ⟨hs,ho,hb⟩ := h
  obtain ⟨hs',ho'⟩ := reindex_three (Fintype.equivFin X) P hs ho
  have sz : size (numbered P).2 ≤ B := (reindex_size _ _).trans_le hb
  exact ⟨⟨numbered P,roundtrip _,hs',ho',sz⟩,
    (bounds _).2.trans (Nat.mul_le_mul (Nat.add_le_add_right sz _) (Nat.add_le_add_right sz _))⟩

theorem preserved (P : Pres X) : Transfer (rels P) (numbered P).2 :=
  ⟨(reindex _ _).2,fun _ _ b => (reindex _ _).maps b⟩

variable (G : Type) [Group G] [Fintype G]

/-- Count accepting bit strings. An invalid packet has no accepting strings. -/
def oracle (flag : Bool) (s : Bits) : ℕ :=
  match parse s with
  | none => 0
  | some D => (Verifier.compile (Verifier.codebook G) D.2 (Verifier.mode flag)).count

def yes (m : Verifier.Mode) (s : Bits) : Prop :=
  match parse s with
  | none => False
  | some D => ∃ w, (Verifier.compile (Verifier.codebook G) D.2 m).evaluate w = true

theorem answer (P : Pres X) (flag : Bool) :
    oracle G flag (send P) = Nat.card (Maps (PresentedGroup (rels P)) G flag) := by
  unfold oracle send
  rw [roundtrip]
  exact ((Verifier.verifier_spec G (numbered P).2).2.2.2.2.1 flag).trans
    ((preserved P).counts G flag).symm

theorem onto (P : Pres X) :
    yes G .onto (send P) ↔ ∃ f : PresentedGroup (rels P) →* G, Function.Surjective f := by
  unfold yes send
  rw [roundtrip]
  exact (Verifier.verifier_spec G (numbered P).2).2.2.2.2.2.2.2.trans ((preserved P).epi G).symm

theorem nontrivial (P : Pres X) :
    yes G .nontrivial (send P) ↔ ∃ f : PresentedGroup (rels P) →* G, f ≠ 1 := by
  unfold yes send
  rw [roundtrip]
  exact (Verifier.verifier_spec G (numbered P).2).2.2.2.2.2.2.1.trans
    ((preserved P).nontrivial G).symm

variable {m n : ℕ}

open Decision.SAT

section DecisionCases
variable [DecidableEq G]

theorem onto_reduction (hn : ∃ a b : G, a*b ≠ b*a) (C : Circuit m n) :
    ∃ s, proper s (cost (m+n) (Nat.card G) (compact G)) ∧
      ((∃ w, C.accepts w = true) ↔ yes G .onto s) := by
  obtain ⟨X,fx,bx,lx,P,h,_,he⟩ := onto_paths G hn C
  exact ⟨send P,wire_size h,he.trans (onto G P).symm⟩

theorem nontrivial_reduction (hn : ¬Group.IsSolvable G) :
    ∃ K : Subgroup G, K ≠ ⊥ ∧ Group.IsPerfect ↥K ∧
      ∀ (m n : ℕ) (C : Circuit m n),
        ∃ s, proper s (cost (m+n) (Nat.card K) (compact G)) ∧
          ((∃ w, C.accepts w = true) ↔ yes G .nontrivial s) := by
  obtain ⟨K,hn,hk,h⟩ := nontrivial_paths G hn
  refine ⟨K,hn,hk,?_⟩
  intro m n C
  obtain ⟨X,fx,bx,lx,P,h,_,_,he⟩ := h m n C
  exact ⟨send P,wire_size h,he.trans (nontrivial G P).symm⟩
end DecisionCases

def packet (P : Input) : Bits := @send P.X P.fin P.words

theorem value (P : Input) (b : Bool) :
    oracle G b (packet P) = P.value G b :=
  @answer P.X P.fin G _ _ P.words b

variable {T : Type} [Group T] [Finite T]

def small (D : Plan T) (C : Circuit m n) : Prop :=
  ∀ S, proper (packet (D.query C.encode S))
    (25 * Network.bound (Nat.card T) D.m (m+n + 36*(m+3*n+1) + 3))

theorem packet_bound (D : Plan T) (C : Circuit m n) : small D C := by
  intro S
  let P := D.query C.encode S
  let _ := P.fin
  let _ := P.eq
  have h := queries D C S
  exact wire_size (P := P.words) ⟨h.1.1,h.1.2,h.2⟩

theorem exact (hn : ∃ a b : G, ¬ Commute a b) :
    ∃ D : Plan G, D.R.powerset.card ≤ 2 ^ Nat.card (MinNormal G) ∧
      ∀ (m n : ℕ) (C : Circuit m n), small D C ∧
        ∀ flag, D.exactDecoder (wireCount C.encode)
          (fun S => oracle G flag (packet (D.query C.encode S))) = C.paths := by
  obtain ⟨D,hd,h⟩ := exact_paths hn
  refine ⟨D,hd,fun m n C => ⟨packet_bound D C,?_⟩⟩
  simp only [value]
  exact (h m n C).2

variable {p : ℕ} [Fact p.Prime]

theorem mod_epi (hr : ¬p ∣ Nat.card (MulAut G)) (hn : ∃ a b : G, ¬Commute a b) :
    ∃ D : Plan G, D.R.powerset.card ≤ 2 ^ Nat.card (MinNormal G) ∧
      ∀ (m n : ℕ) (C : Circuit m n), small D C ∧
        (D.scale (wireCount C.encode) : ZMod p) ≠ 0 ∧
        D.decoder p (wireCount C.encode)
          (fun S => (oracle G true (packet (D.query C.encode S)) : ZMod p)) = C.paths := by
  obtain ⟨D,hd,h⟩ := modular_onto_paths hr hn
  refine ⟨D,hd,fun m n C => ⟨packet_bound D C,?_⟩⟩
  simp only [value]
  exact (h m n C).2

attribute [local instance] Target.grp Target.fin

theorem mod_hom {A B : Target} [Fintype A.X] {d : ℕ} (q : Target.Path p A B d)
    (hr : Target.rigid p B) (hn : ∃ a b : B.X, ¬Commute a b) :
    ∃ D : Plan B.X, D.R.powerset.card ≤ 2 ^ Nat.card (MinNormal B.X) ∧
      ∀ (m n : ℕ) (C : Circuit m n), small D C ∧
        (D.scale (wireCount C.encode) : ZMod p) ≠ 0 ∧
        D.decoder p (wireCount C.encode)
          (fun S => (oracle A.X false (packet (D.query C.encode S)) : ZMod p)) = C.paths := by
  obtain ⟨D,hd,h⟩ := modular_all_paths q hr hn
  refine ⟨D,hd,fun m n C => ⟨packet_bound D C,?_⟩⟩
  simp only [value]
  exact (h m n C).2

end GroupMaps.Endpoints
end
