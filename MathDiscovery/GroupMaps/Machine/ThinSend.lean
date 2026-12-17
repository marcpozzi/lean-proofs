import MathDiscovery.GroupMaps.Machine.Thin
import MathDiscovery.GroupMaps.Endpoints

/-! Emit a delimited binary packet by a single right fold. Numeric indices
are serialized in unary directly into the result without repeated append.
The checker and oracle use precisely these emitted bits. -/
namespace GroupMaps.Machine.Thin
open Sparse Code Decision.SparseDecision

variable {n : ℕ} {X : Type}

def putNat : ℕ → Bits → Work Bits
  | 0,t => ⟨false::t,1⟩
  | i+1,t =>
    let r := putNat i t
    ⟨true::r.val,r.steps+1⟩

theorem putNat_ok (i : ℕ) (t : Bits) :
    (putNat i t).val = unary i ++ t ∧ (putNat i t).steps = i+1 := by
  induction i <;> simp [putNat,unary, *]

def putWord : Sparse.Word (Fin n) → Bits → Work Bits
  | [],t => ⟨false::t,1⟩
  | (i,b)::w,t =>
    let r := putWord w t
    let a := putNat i.val r.val
    ⟨true::b::a.val,r.steps+a.steps+2⟩

theorem putWord_ok (w : Sparse.Word (Fin n)) (t : Bits) :
    (putWord w t).val = word w ++ t ∧ (putWord w t).steps = (word w).length := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons a w ih =>
    rcases a with ⟨i,b⟩
    simp [putWord,word,ih,(putNat_ok i.val _).1,(putNat_ok i.val _).2]
    omega

def putWords : Pres (Fin n) → Work Bits
  | [] => ⟨[],1⟩
  | w::P =>
    let t := putWords P
    let r := putWord w t.val
    ⟨r.val,t.steps+r.steps+1⟩

theorem putWords_ok (P : Pres (Fin n)) :
    (putWords P).val = payload P ∧
      (putWords P).steps = (payload P).length + P.length + 1 := by
  induction P with
  | nil => exact ⟨rfl,rfl⟩
  | cons w P ih =>
    simp only [putWords,(putWord_ok w _).1,(putWord_ok w _).2,ih.1,ih.2,
      show payload (w::P) = word w ++ payload P by simp [payload],
      List.length_append,List.length_cons]
    exact ⟨trivial,by omega⟩

def emit (D : Packet) : Work Bits :=
  let r := putWords D.2
  let a := putNat D.1 r.val
  ⟨a.val,r.steps+a.steps+1⟩

theorem emit_ok (D : Packet) :
    (emit D).val = pack D ∧ (emit D).steps = (pack D).length + D.2.length + 2 := by
  simp [emit,pack,(putWords_ok _).1,(putWords_ok _).2,(putNat_ok _ _).1,(putNat_ok _ _).2]
  omega

def send (D : Packet) : Work Bits :=
  let t := run D
  let s := emit t.val
  ⟨s.val,t.steps+s.steps+1⟩

def cost (s : ℕ) := budget s + (9*s + 1)*(9*s + 3) + 9*s + 3

theorem cost_mono : Monotone cost := by
  intro a b h
  unfold cost budget allowance
  gcongr

theorem send_spec (D : Packet) :
    (send D).steps ≤ cost (size D.2) ∧
    parse (send D).val = some (run D).val ∧
    Endpoints.proper (send D).val (9*size D.2) ∧
    Transfer (rels D.2) (run D).val.2 := by
  obtain ⟨hh,⟨hr,hf⟩,hs,hb⟩ := spec D
  obtain ⟨he,hw⟩ := emit_ok (run D).val
  have ha : parse (send D).val = some (run D).val := by
    rw [send]
    change parse (emit (run D).val).val = _
    rw [he,roundtrip]
  have hl : (pack (run D).val).length ≤ (9*size D.2 + 1)*(9*size D.2 + 3) :=
    (bounds (run D).val.2).2.trans
      (Nat.mul_le_mul (Nat.add_le_add_right hs _) (Nat.add_le_add_right hs _))
  refine ⟨?_,ha,⟨⟨_,ha,hr,hf,hs⟩,?_⟩,⟨hh.2,fun _ _ b => hh.maps b⟩⟩
  · have hn : (run D).val.2.length ≤ size (run D).val.2 := by unfold size; omega
    simp only [send,cost,hw]
    omega
  · change (emit (run D).val).val.length ≤ _
    rwa [he]

def Agreement (R : Set (FreeGroup X)) (s : Bits) : Prop :=
  ∀ (G : Type) [Group G] [Fintype G],
    (∀ flag, Endpoints.oracle G flag s = Nat.card (Maps (PresentedGroup R) G flag)) ∧
    (Endpoints.yes G .onto s ↔ ∃ f : PresentedGroup R →* G, Function.Surjective f) ∧
    (Endpoints.yes G .nontrivial s ↔ ∃ f : PresentedGroup R →* G, f ≠ 1)

theorem agreement {R : Set (FreeGroup X)} (D : Packet) (h : Transfer R D.2) :
    Agreement R (send D).val := by
  obtain ⟨_,hp,_,ht⟩ := send_spec D
  intro G g f
  obtain ⟨_,_,_,_,hc,_,hn,hs⟩ := Verifier.verifier_spec G (run D).val.2
  simp only [Endpoints.oracle,Endpoints.yes,hp,hc,hn,hs]
  exact ⟨fun b => ((h.counts G b).trans (ht.counts G b)).symm,
    ((h.epi G).trans (ht.epi G)).symm,((h.nontrivial G).trans (ht.nontrivial G)).symm⟩

theorem agree (D : Packet) : Agreement (rels D.2) (send D).val :=
  agreement D ⟨(Same.refl _).2,fun _ _ _ => rfl⟩

/-- The bundled interface uses exactly the same result as the binary path. -/
def bundle (D : Packet) : Input := ⟨Fin D.1,inferInstance,inferInstance,D.2⟩

theorem convert (D : Packet) :
    (bundle (run D).val).three ∧
    (bundle (run D).val).size ≤ 9 * (bundle D).size ∧
    ∀ (G : Type) [Group G] (b : Bool),
      (bundle (run D).val).value G b = (bundle D).value G b := by
  obtain ⟨hh,hr,hs,_⟩ := spec D
  exact ⟨hr,hs,fun G _ b => (hh.maps (G := G) b).symm⟩

end GroupMaps.Machine.Thin
