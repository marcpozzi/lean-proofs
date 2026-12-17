import MathDiscovery.GroupMaps.Machine.ThinMoves

/-! Costed immutable-list scans for a single thinning step. A local tick
processes a fixed number of constructors, projections and stack actions.
Counts are annotations, erased when executing the value component.
Names and counters are unary. Equality scans one pair of digits per tick.
List append charges one tick per copied cell and one for the empty list. -/
namespace GroupMaps.Machine.Thin
open Sparse Code

structure Work (A : Type) where
  val : A
  steps : ℕ

variable {n : ℕ} {X Y : Type}

/-- Consuming one digit of each input is a local operation. -/
def cmp : ℕ → ℕ → Work Bool
  | 0,0 => ⟨true,1⟩
  | _+1,0 | 0,_+1 => ⟨false,1⟩
  | i+1,j+1 =>
    let r := cmp i j
    ⟨r.val,r.steps+1⟩

theorem cmp_ok (i j : ℕ) : (cmp i j).val = decide (i = j) ∧ (cmp i j).steps ≤ i+1 := by
  induction i generalizing j with
  | zero => cases j <;> simp [cmp]
  | succ i ih =>
    cases j with
    | zero => simp [cmp]
    | succ j => simpa [cmp] using ih j

def frequency (x : Fin n) : List (Fin n) → Work ℕ
  | [] => ⟨0,1⟩
  | y :: L =>
    let d := cmp y.val x.val
    let a := frequency x L
    ⟨if d.val then a.val + 1 else a.val,d.steps + a.steps + 1⟩

theorem freq_ok (x : Fin n) (L : List (Fin n)) :
    (frequency x L).val = L.count x ∧ (frequency x L).steps ≤ L.length * (n+1) + 1 := by
  induction L with
  | nil => simp [frequency]
  | cons y L ih =>
    obtain ⟨he,ht⟩ := cmp_ok y.val x.val
    simp only [frequency,he,decide_eq_true_eq,← Fin.ext_iff,ih.1,List.count_cons,beq_iff_eq,
      List.length_cons,Nat.succ_mul]
    split <;> constructor <;> omega

def hunt (L : List (Fin n)) : List (Fin n) → Work (Option (Fin n))
  | [] => ⟨none,1⟩
  | x :: l =>
    let a := frequency x L
    if 3 < a.val then ⟨some x,a.steps+1⟩ else
    let r := hunt L l
    ⟨r.val,a.steps+r.steps+1⟩

theorem hunt_ok (L l : List (Fin n)) :
    (hunt L l).val = l.find? (fun x => decide (3 < L.count x)) ∧
    (hunt L l).steps ≤ l.length * (L.length * (n+1) + 2) + 1 := by
  induction l with
  | nil => simp [hunt]
  | cons x l ih =>
    obtain ⟨he,ht⟩ := freq_ok x L
    by_cases h : 3 < L.count x <;> simp [hunt,he,h,ih.1,Nat.succ_mul] <;> omega

/-- Flattening charges one visit to the word and one copied cell per letter.
Projecting the names costs another linear scan. -/
def collect : Pres X → Work (List X)
  | [] => ⟨[],1⟩
  | w :: P =>
    let t := collect P
    ⟨names w ++ t.val,2*w.length + 3 + t.steps⟩

theorem collect_ok (P : Pres X) :
    (collect P).val = names P.flatten ∧ (collect P).steps = 2*letters P + 3*P.length + 1 := by
  induction P with
  | nil => simp [collect,names,letters]
  | cons w P ih =>
    simp [collect,names,letters] at ih ⊢
    exact ⟨ih.1,by omega⟩

def search (P : Pres (Fin n)) : Work (Option (Fin n)) :=
  let t := collect P
  let u := hunt t.val t.val
  ⟨u.val,t.steps+u.steps+1⟩

theorem search_ok (P : Pres (Fin n)) :
    (match (search P).val with
    | none => ∀ x, occ P x ≤ 3
    | some x => 3 < occ P x) ∧
    (search P).steps ≤ 2 * letters P + 3 * P.length + 3 +
      letters P * (letters P * (n+1) + 2) := by
  obtain ⟨he,ht⟩ := collect_ok P
  obtain ⟨hf,hb⟩ := hunt_ok (names P.flatten) (names P.flatten)
  simp only [search,he,ht,hf]
  constructor
  · cases e : (names P.flatten).find? (fun x => decide (3 < (names P.flatten).count x)) with
    | none =>
      intro x
      by_contra! h
      exact List.find?_eq_none.mp e x (List.count_pos_iff.mp (lt_trans (by decide) h))
        (decide_eq_true h)
    | some x =>
      have hh := List.find?_some e
      exact of_decide_eq_true hh
  · simp only [names,List.length_map,letters] at hb ⊢
    omega

/-- At each word inspect at most four list constructors, retaining the
uninspected suffix. Rebuild the prefix on the way back. -/
def scan : Pres X → Work (Option (Cut X))
  | [] => ⟨none,1⟩
  | (a :: b :: c :: d :: w) :: P => ⟨some ⟨a,b,c::d::w,P⟩,1⟩
  | w :: P =>
    let t := scan P
    ⟨t.val.map (fun z => {z with rest := w :: z.rest}),t.steps+1⟩

theorem scan_ok (P : Pres X) :
    (scan P).val = seek P ∧ (scan P).steps ≤ P.length+1 := by
  induction P with
  | nil => simp [scan,seek]
  | cons w P ih =>
    match w with
    | [] | [_] | [_,_] | [_,_,_] => simp [scan,seek,ih]
    | _::_::_::_::_ => simp [scan,seek]

/-- Each renaming used here is a fixed local constructor rule, namely
some, or the numbering rule none ↦ 0 and some i ↦ i+1. -/
def rebuild (e : X → Y) : Pres X → Work (Pres Y)
  | [] => ⟨[],1⟩
  | w :: P =>
    let r := rebuild e P
    ⟨rename e w :: r.val,w.length + 2 + r.steps⟩

theorem rebuild_ok (e : X → Y) (P : Pres X) :
    (rebuild e P).val = P.map (rename e) ∧
    (rebuild e P).steps = letters P + 2 * P.length + 1 := by
  induction P with
  | nil => simp [rebuild,letters]
  | cons w P ih =>
    simp [rebuild,letters] at ih ⊢
    exact ⟨ih.1,by omega⟩

def number (P : Pres (Option (Fin n))) : Work Packet :=
  let r := rebuild (finSuccEquiv n).symm P
  ⟨⟨n+1,r.val⟩,r.steps+1⟩

theorem number_ok (P : Pres (Option (Fin n))) :
    (number P).val = index P ∧ (number P).steps ≤ 2 * size P + 2 := by
  obtain ⟨he,ht⟩ := rebuild_ok (finSuccEquiv n).symm P
  simp [number,index,he,ht,size]
  omega

def reduce (z : Cut X) : Work (Pres (Option X)) :=
  let r := rebuild some z.rest
  ⟨((none,false) :: rename some [z.a,z.b]) ::
    ((none,true) :: rename some z.tail) :: r.val,z.tail.length + 5 + r.steps⟩

theorem reduce_ok {P : Pres X} {z : Cut X} (h : Found P (some z)) :
    (reduce z).val = z.out ∧ (reduce z).steps ≤ letters P + 2*P.length + 2 := by
  obtain ⟨he,ht⟩ := rebuild_ok some z.rest
  refine ⟨by simp [reduce,Cut.out,he],?_⟩
  obtain ⟨U,V,rfl,hr,_⟩ := h
  simp only [reduce,ht]
  simp [letters,hr]
  omega

def colorWord (x : Fin n) : ℕ → Sparse.Word (Fin n) → Work (Sparse.Word (Option (Fin n)))
  | _, [] => ⟨[],1⟩
  | k, (y,b)::w =>
    let d := cmp y.val x.val
    if d.val ∧ 0 < k then
      let r := colorWord x (k-1) w
      ⟨(none,b)::r.val,d.steps+r.steps+1⟩
    else
      let r := colorWord x k w
      ⟨(some y,b)::r.val,d.steps+r.steps+1⟩

theorem colorWord_ok (x : Fin n) (k : ℕ) (w : Sparse.Word (Fin n)) :
    (colorWord x k w).val = paintWord x k w ∧
    (colorWord x k w).steps ≤ w.length * (n+1) + 1 := by
  induction w generalizing k with
  | nil => simp [colorWord,paintWord]
  | cons a w ih =>
    rcases a with ⟨y,b⟩
    obtain ⟨he,ht⟩ := cmp_ok y.val x.val
    simp only [colorWord,paintWord,he,decide_eq_true_eq,← Fin.ext_iff,List.length_cons,
      Nat.succ_mul]
    split
    · obtain ⟨h,e⟩ := ih (k-1)
      exact ⟨congrArg _ h,by dsimp only; omega⟩
    · obtain ⟨h,e⟩ := ih k
      exact ⟨congrArg _ h,by dsimp only; omega⟩

/-- Count and paint separately. The first extra scan projects names. The
second pays for unary subtraction, at most one decrement per letter. -/
def color (x : Fin n) : ℕ → Pres (Fin n) → Work (Pres (Option (Fin n)))
  | _, [] => ⟨[],1⟩
  | k, w::P =>
    let d := frequency x (names w)
    let u := colorWord x k w
    let r := color x (k-d.val) P
    ⟨u.val::r.val,d.steps+u.steps+2*w.length+3+r.steps⟩

theorem color_ok (x : Fin n) (k : ℕ) (P : Pres (Fin n)) :
    (color x k P).val = paint x k P ∧
    (color x k P).steps ≤ 2 * (letters P * (n+1)) + 2*letters P + 5*P.length + 1 := by
  induction P generalizing k with
  | nil => simp [color,paint,letters]
  | cons w P ih =>
    obtain ⟨hf,hb⟩ := freq_ok x (names w)
    rw [show (names w).length = w.length by simp [names]] at hb
    obtain ⟨hu,hw⟩ := colorWord_ok x k w
    obtain ⟨ht,he⟩ := ih (k-(names w).count x)
    simp only [color,paint,hf,hu,ht,letters,List.length_cons,List.flatten_cons,
      List.length_append,Nat.add_mul] at he ⊢
    exact ⟨trivial,by omega⟩

def copy (x : Fin n) (P : Pres (Fin n)) : Work (Pres (Option (Fin n))) :=
  let r := color x 2 P
  ⟨[(none,false),(some x,true)]::r.val,r.steps+1⟩

theorem copy_ok (x : Fin n) (P : Pres (Fin n)) :
    (copy x P).val = duplicate x P ∧
    (copy x P).steps ≤ 2 * (letters P * (n+1)) + 2*letters P + 5*P.length + 2 := by
  obtain ⟨he,hb⟩ := color_ok x 2 P
  exact ⟨by simp [copy,he,duplicate],Nat.succ_le_succ hb⟩

/-- Constructing fuel and reading each input letter via a nested list walk. -/
def measure : Pres X → Work ℕ
  | [] => ⟨0,1⟩
  | w::P =>
    let r := measure P
    ⟨w.length+r.val,2*w.length+2+r.steps⟩

theorem measure_ok (P : Pres X) :
    (measure P).val = letters P ∧
    (measure P).steps = 2*letters P + 2*P.length + 1 := by
  induction P with
  | nil => simp [measure,letters]
  | cons w P ih => simp [measure,letters] at ih ⊢; exact ⟨ih.1,by omega⟩

end GroupMaps.Machine.Thin
