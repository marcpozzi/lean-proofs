import MathDiscovery.GroupMaps.Machine.ThinSend

/-! Explicit symbol lists. This adapter charges one comparison of *source*
symbols per inspected cell in addition to local operations. For primitive
numbered names one can go straight to Thin.send, which compares unary digits. -/
namespace GroupMaps.Machine.Thin
open Code Sparse Decision.SparseDecision
variable {X : Type} {n : ℕ}

structure Alphabet (X : Type) (n : ℕ) where
  symbols : List X
  order : ∃ e : X ≃ Fin n, symbols = (List.finRange n).map e.symm

def Alphabet.ofEquiv (e : X ≃ Fin n) : Alphabet X n :=
  ⟨_,e,rfl⟩

theorem Alphabet.len (A : Alphabet X n) : A.symbols.length = n := by
  obtain ⟨e,he⟩ := A.order
  simp [he]

variable [DecidableEq X]

def position (x : X) : List X → Work ℕ
  | [] => ⟨0,1⟩
  | y::l => if y = x then ⟨0,2⟩ else
    let t := position x l
    ⟨t.val+1,t.steps+2⟩

theorem position_ok (x : X) (e : X ≃ Fin n) (l : List (Fin n)) :
    (position x (l.map e.symm)).val = l.idxOf (e x) ∧
    (position x (l.map e.symm)).steps ≤ 2*l.length + 1 := by
  induction l with
  | nil => simp [position]
  | cons i l ih =>
    rw [List.map_cons,position,List.length_cons]
    by_cases h : i = e x
    · subst i
      simp
      omega
    · have he : e.symm i ≠ x := fun hh => h (e.symm_apply_eq.mp hh)
      rw [ite_eq_right he,List.idxOf_cons_ne _ h]
      exact ⟨congrArg Nat.succ ih.1,by dsimp only; omega⟩

def lookup (A : Alphabet X n) (x : X) : Work (Fin n) :=
  let t := position x A.symbols
  have h : t.val < n := by
    obtain ⟨e,he⟩ := A.order
    change (position x A.symbols).val < _
    rw [he,(position_ok x e _).1,List.idxOf_finRange]
    exact (e x).isLt
  ⟨⟨t.val,h⟩,t.steps⟩

theorem lookup_ok (A : Alphabet X n) (e : X ≃ Fin n)
    (he : A.symbols = (List.finRange n).map e.symm) (x : X) :
    (lookup A x).val = e x ∧ (lookup A x).steps ≤ 2*n+1 := by
  obtain ⟨ha,hb⟩ := position_ok x e (List.finRange n)
  rw [List.idxOf_finRange,← he] at ha
  rw [List.length_finRange,← he] at hb
  exact ⟨Fin.ext ha,hb⟩

def nameWord (A : Alphabet X n) : Sparse.Word X → Work (Sparse.Word (Fin n))
  | [] => ⟨[],1⟩
  | (x,b)::w =>
    let t := lookup A x
    let r := nameWord A w
    ⟨(t.val,b)::r.val,t.steps+r.steps+1⟩

theorem nameWord_ok (A : Alphabet X n) (e : X ≃ Fin n)
    (he : A.symbols = (List.finRange n).map e.symm) (w : Sparse.Word X) :
    (nameWord A w).val = rename e w ∧
    (nameWord A w).steps ≤ w.length * (2*n+2) + 1 := by
  induction w with
  | nil => simp [nameWord,rename]
  | cons a w ih =>
    rcases a with ⟨x,b⟩
    obtain ⟨hx,ht⟩ := lookup_ok A e he x
    simp only [nameWord,hx,ih.1,List.length_cons,Nat.succ_mul w.length]
    exact ⟨rfl,by omega⟩

def label (A : Alphabet X n) : Pres X → Work (Pres (Fin n))
  | [] => ⟨[],1⟩
  | w::P =>
    let t := nameWord A w
    let r := label A P
    ⟨t.val::r.val,t.steps+r.steps+1⟩

theorem label_ok (A : Alphabet X n) (e : X ≃ Fin n)
    (he : A.symbols = (List.finRange n).map e.symm) (P : Pres X) :
    (label A P).val = P.map (rename e) ∧
    (label A P).steps ≤ letters P * (2*n+2) + 2*P.length + 1 := by
  induction P with
  | nil => simp [label,letters]
  | cons w P ih =>
    obtain ⟨hw,ht⟩ := nameWord_ok A e he w
    simp only [label,hw,ih.1,List.map_cons,letters,List.flatten_cons,List.length_append,
      List.length_cons,Nat.add_mul] at ih ⊢
    exact ⟨trivial,by omega⟩

def fromList (A : Alphabet X n) (P : Pres X) : Work Bits :=
  let t := label A P
  let r := send ⟨n,t.val⟩
  ⟨r.val,t.steps+r.steps+1⟩

def listCost (s : ℕ) := s * (2*s+2) + 2*s + 2 + cost s

theorem listCost_mono : Monotone listCost := by
  intro a b h
  unfold listCost
  exact Nat.add_le_add (by gcongr) (cost_mono h)

theorem fromList_ok [Fintype X] (A : Alphabet X n) (P : Pres X) :
    (fromList A P).steps ≤ listCost (size P) ∧
    Endpoints.proper (fromList A P).val (9*size P) ∧
    Agreement (rels P) (fromList A P).val ∧
    ∃ D, parse (fromList A P).val = some D ∧ Same P D.2 := by
  obtain ⟨e,he⟩ := A.order
  obtain ⟨ha,hb⟩ := label_ok A e he P
  let D : Packet := ⟨n,(label A P).val⟩
  have hh : Same P D.2 := by
    change Same P (label A P).val
    rw [ha]
    exact reindex e P
  have hs : size D.2 = size P := by
    change size (label A P).val = _
    rw [ha,reindex_size]
  obtain ⟨hc,hp,hf,_⟩ := send_spec D
  rw [hs] at hc hf
  refine ⟨?_,hf,agreement D ⟨hh.2,fun _ _ b => hh.maps b⟩,
    ⟨_,hp,hh.trans (spec D).1⟩⟩
  have hcard : Fintype.card X = n := (Fintype.card_congr e).trans (Fintype.card_fin _)
  have hn : n + P.length + letters P = size P := by simp [size,hcard]
  have ht : (label A P).steps ≤ size P * (2*size P+2) + 2*size P + 1 := by
    apply hb.trans
    gcongr <;> omega
  change (label A P).steps + (send D).steps + 1 ≤ _
  unfold listCost
  omega

/-- Usable with any concrete list realizing the desired relators. The same
output also preserves source-side promises via Transfer.perfect and
Transfer.restricted. -/
theorem rows [Fintype X] (A : Alphabet X n) (P : Pres X)
    {R : Set (FreeGroup X)} (h : rels P = R) {b : ℕ} (hb : size P ≤ b) :
    (fromList A P).steps ≤ listCost b ∧ Endpoints.proper (fromList A P).val (9*b) ∧
    Agreement R (fromList A P).val ∧
    ∃ D, parse (fromList A P).val = some D ∧ Transfer R D.2 := by
  subst R
  obtain ⟨ht,⟨⟨E,hp,hs,ho,hz⟩,hl⟩,ha,D,hd,he⟩ := fromList_ok A P
  refine ⟨ht.trans (listCost_mono hb),⟨⟨E,hp,hs,ho,hz.trans ?_⟩,hl.trans ?_⟩,ha,
    D,hd,he.2,fun _ _ f => he.maps f⟩ <;> gcongr

/-- Compatibility with the earlier semantic list chosen for a finite set.
The clock starts after that list and the alphabet have been supplied. -/
theorem relations [Fintype X] (A : Alphabet X n) (R : Set (FreeGroup X)) (h : R.Finite)
    (m : ℕ) (hm : ∀ r ∈ R, r.norm ≤ m) :
    let t := fromList A (literal R h)
    let b := Nat.card X + R.ncard + R.ncard*m
    t.steps ≤ listCost b ∧ Endpoints.proper t.val (9*b) ∧ Agreement R t.val ∧
      ∃ D, parse t.val = some D ∧ Transfer R D.2 :=
  rows A _ (rels_literal R h) (literal_size R h m hm)

end GroupMaps.Machine.Thin
