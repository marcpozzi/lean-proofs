import MathDiscovery.GroupMaps.Machine.ThinTemplates
import MathDiscovery.GroupMaps.Machine.ThinPoly

/-! Work for forming the alphabet and raw list, followed by numbered sparse
conversion. The fixed finite group supplies a multiplication and equality
table. Finite-set parameters are from the fixed family of deletion queries. -/
namespace GroupMaps.Machine.Thin
namespace Layout
open Network Sparse Code
variable {T : Type} {n t : ℕ}

/-- Product by outer traversal and map followed by append for each row. -/
def grid (u v : ℕ) := u * (2*v+3) + 1

/-- A second enumeration of the wire numbers is included because names
and relators are generated independently. Name work includes both maps,
the append and measuring the resulting list. -/
def symbolWork (n t w : ℕ) :=
  w + grid n 2 + (t+1) + (n*2+1) + (t+1) + (t+n*2+1) + 1

/-- Table, centralizer and four local wire laws. Attach and tag every
supplied gate and pin, then concatenate the tagged lists. Charge four
copies per slot to allow either association of the concatenations. -/
def slotWork (n t g p w : ℕ) :=
  w + grid t t + grid t 2 + grid n (t*2) + grid 2 2 + grid n 4 +
    (lengthBound t n g p + 5) + 2*(g+1) + 2*(p+1) + 4*(lengthBound t n g p + 1)

/-- Each template costs one case analysis, a bounded number of local
operations and at most max(12,m) letter emissions. The filter inspects
at most t fixed labels per candidate. Include output append and the
single-letter constraints even when the deletion set is empty. -/
def rawWork (n t g p w m : ℕ) :=
  slotWork n t g p w + (lengthBound t n g p + 1)*(max 12 m + 8) +
    t*(t+2) + 1 + (2*t+1) + (lengthBound t n g p + 1)

/-- All source-name equality tests in fromList are charged for two
tags and up to n+1 unary positions. Later comparisons on the modified
alphabet are already digit by digit. -/
def total (n t g p w m elapsed : ℕ) :=
  symbolWork n t w + rawWork n t g p w m + (n+3)*elapsed + 1

def limit (t m s : ℕ) :=
  total s t s s ((s+1)*(s+1)) m (listCost (Network.bound t m s))

theorem total_le {n t g p w m e s : ℕ}
    (h : n ≤ s) (hg : g ≤ s) (hp : p ≤ s) (hw : w ≤ (s+1)*(s+1))
    (hc : e ≤ listCost (Network.bound t m s)) : total n t g p w m e ≤ limit t m s := by
  unfold limit total symbolWork rawWork slotWork lengthBound grid
  gcongr

variable [Group T] [DecidableEq T] [Finite T] (A : Alphabet T t) (L : Layout n)

/-- Templates, indexing, sparsification and serialization are all computed
from the numbered layout and fixed target data. -/
def assemble (a b : T) (m : ℕ) (S : Finset T) : Work Bits :=
  let P := L.raw A a b m S
  let r := fromList (allOrder A n) P
  ⟨r.val,total n t L.gates.length L.pins.length (wires n).steps m r.steps⟩

set_option maxHeartbeats 1200000 in
theorem assembled (a b : T) (m : ℕ) (S : Finset T) :
    (L.assemble A a b m S).steps ≤ limit t m L.mass ∧
    Endpoints.proper (L.assemble A a b m S).val (9*Network.bound t m L.mass) ∧
    Agreement (L.network.queryRels a b m S) (L.assemble A a b m S).val := by
  let _ := Fintype.ofFinite T
  obtain ⟨hc,hp,ha,_⟩ := rows (allOrder A n) _ (L.raw_ok A a b m S) (L.raw_size A a b m S)
  refine ⟨?_,hp,ha⟩
  have h : n ≤ L.mass := by unfold mass; omega
  have hg : L.gates.length ≤ L.mass := by unfold mass; omega
  have hp' : L.pins.length ≤ L.mass := by unfold mass; omega
  have hw := (wires_ok n).2.trans (Nat.mul_le_mul (Nat.succ_le_succ h) (Nat.succ_le_succ h))
  exact total_le h hg hp' hw hc

def request (D : Plan T) (S : Finset T) : Work Bits :=
  L.assemble A D.a D.b D.m S

theorem answer (D : Plan T) (S : Finset T) (G : Type) [Group G] [Fintype G] (flag : Bool) :
    Endpoints.oracle G flag (L.request A D S).val =
      Nat.card (Maps (D.Source L.network S) G flag) :=
  ((L.assembled A D.a D.b D.m S).2.2 G).1 flag

theorem requests (D : Plan T) :
    (∑ S ∈ D.R.powerset, (L.request A D S).steps) ≤
      2 ^ Nat.card (MinNormal T) * limit t D.m L.mass := by
  refine le_trans ?_ (Nat.mul_le_mul_right (limit t D.m L.mass) D.queries)
  rw [← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ (fun S _ => (L.assembled A D.a D.b D.m S).1)

theorem exact [Fintype T] (D : Plan T) (flag : Bool) :
    D.exactDecoder n (fun S => Endpoints.oracle T flag (L.request A D S).val) =
      L.network.count := by
  simpa only [answer,Nat.card_fin] using D.recover_exact L.network flag

variable {p : ℕ} [Fact p.Prime]

theorem modular [Fintype T] (D : Plan T) (hr : ¬p ∣ Nat.card (MulAut T)) (hu : ¬p ∣ D.c)
    (flag : Bool) :
    (D.scale n : ZMod p) ≠ 0 ∧
    D.decoder p n (fun S => (Endpoints.oracle T flag (L.request A D S).val : ZMod p)) =
      L.network.count := by
  refine ⟨D.scale_unit hr hu _,?_⟩
  simpa only [answer,Nat.card_fin] using D.recover_mod L.network hr hu flag

theorem original (D : Plan T) (G : Type) [Group G] [Fintype G]
    (hr : ¬p ∣ Nat.card (MulAut T)) (hu : ¬p ∣ D.c)
    (he : ∀ (B : Type) [Group B] [Group.FG B],
      (Nat.card (B →* G) : ZMod p) = Nat.card (B →* T)) :
    (D.scale n : ZMod p) ≠ 0 ∧
    D.decoder p n (fun S => (Endpoints.oracle G false (L.request A D S).val : ZMod p)) =
      L.network.count := by
  refine ⟨D.scale_unit hr hu _,?_⟩
  simpa only [answer,Nat.card_fin,allMaps] using D.recover_original L.network hr hu he

end Layout

end GroupMaps.Machine.Thin
