import MathDiscovery.GroupMaps.SparseCost

/-! A deterministic word compiler. Every search is over literal positions, using
    the complete list of intervals before selecting a shortest repeated name. -/

namespace GroupMaps.Sparse

namespace Compiler

variable {α X : Type}

abbrev Focus (α : Type) := List α × α × List α

def places : List α → List (Focus α)
  | [] => []
  | x :: l => ([],x,l) :: (places l).map (fun p => (x :: p.1, p.2))

@[simp] theorem places_length (l : List α) : (places l).length = l.length := by
  induction l <;> simp_all [places]

@[simp] theorem mem_places (l U V : List α) (a : α) :
    (U,a,V) ∈ places l ↔ l = U ++ a :: V := by
  induction l generalizing U with
  | nil => simp [places]
  | cons x l ih =>
    cases U with
    | nil => simp [places,eq_comm]
    | cons y U => simp [places,ih,eq_comm,and_comm]

abbrev Interval (X : Type) := Word X × (X × Bool) × Word X × (X × Bool) × Word X

def intervals (w : Word X) : List (Interval X) :=
  (places w).flatMap fun p =>
    (places p.2.2).map fun q => (p.1,p.2.1,q)

@[simp] theorem mem_intervals (w U A V : Word X) (x y : X × Bool) :
    (U,x,A,y,V) ∈ intervals w ↔ w = U ++ x :: (A ++ y :: V) := by
  rw [intervals,List.mem_flatMap]
  constructor
  · rintro ⟨⟨L,a,R⟩,hm,hv⟩
    obtain ⟨⟨B,b,C⟩,hh,he⟩ := List.mem_map.mp hv
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl,rfl,rfl⟩
    rw [mem_places] at hm hh
    dsimp only at hh
    rw [hm,hh]
  · intro h
    refine ⟨(U,x,A ++ y :: V),(mem_places _ _ _ _).mpr h,?_⟩
    exact List.mem_map.mpr ⟨(A,y,V),(mem_places _ _ _ _).mpr rfl,rfl⟩

theorem intervals_bound (w : Word X) : (intervals w).length ≤ w.length * w.length := by
  unfold intervals
  rw [List.length_flatMap]
  have h (L : List ℕ) (hh : ∀ x ∈ L, x ≤ w.length) :
      L.sum ≤ L.length * w.length := by simpa using L.sum_le_length_nsmul w.length hh
  refine le_trans (h _ ?_) (by simp)
  intro n hn
  obtain ⟨⟨U,x,V⟩,hm,rfl⟩ := List.mem_map.mp hn
  rw [mem_places] at hm
  subst w
  simp; omega

variable [DecidableEq X]

def chords (w : Word X) : List (Interval X) :=
  (intervals w).filter (fun c => c.2.1.1 == c.2.2.2.1.1)

@[simp] theorem mem_chords (w U A V : Word X) (x y : X) (s t : Bool) :
    (U,(x,s),A,(y,t),V) ∈ chords w ↔
      w = U ++ (x,s) :: (A ++ (y,t) :: V) ∧ x = y := by simp [chords]

def gap (c : Interval X) : ℕ := c.2.2.1.length

def locate (w : Word X) (y : X) (h : 0 < cnt y w) :
    {p : Focus (X × Bool) // w = p.1 ++ p.2.1 :: p.2.2 ∧ p.2.1.1 = y} := by
  let L := (places w).filter (fun p => p.2.1.1 == y)
  have hn : L ≠ [] := by
    obtain ⟨A,B,s,he⟩ := split_letter h
    have hm : (A,(y,s),B) ∈ L := by simp [L,he]
    exact List.ne_nil_of_mem hm
  refine ⟨L.head hn, ?_⟩
  have hh := List.head_mem hn
  exact ⟨(mem_places _ _ _ _).mp (List.mem_filter.mp hh).1,
    beq_iff_eq.mp (List.mem_filter.mp hh).2⟩

/-- Total search charge per step for inputs or residuals of size at most n.
    Count every interval tested, plus room for a scan for the crossing mate. -/
def budget (n : ℕ) := n * n + n + 1

structure Plan where
  ops : List Op
  probes : ℕ

variable [Fintype X] {P : Pres X}

def GoodCut (P : Pres X) (w v : Word X) (ops : List Op) : Prop :=
  v.length < w.length ∧ ops.length ≤ 1 ∧ Paired P v ∧
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      (hist P w : G → ℕ) = run ops (hist P v)

abbrev Step (P : Pres X) (w : Word X) :=
  {q : Word X × List Op // GoodCut P w q.1 q.2}

def rotateStep (A B : Word X) (h : Step P (B ++ A)) : Step P (A ++ B) := by
  obtain ⟨⟨v,ops⟩,hv,ho,he,hh⟩ := h
  refine ⟨(v,ops),by simpa [Nat.add_comm] using hv, ho, he, ?_⟩
  intro G g f d
  rw [hist_rotate]
  exact hh G

def squareStep (x : X) (s : Bool) (A B : Word X)
    (h : Paired P ((x,s) :: (A ++ (x,s) :: B))) :
    Step P ((x,s) :: (A ++ (x,s) :: B)) := by
  have hx := h x
  simp only [cnt_cons,cnt_append,ite_true] at hx
  refine ⟨(invWord A ++ B, [.square]), by simp, le_rfl, ?_, ?_⟩
  · intro y
    have hy := h y
    simp only [cnt_cons, cnt_append, cnt_inv] at hy ⊢
    split at hy
    · subst y; omega
    · omega
  · intro G g f d
    exact square_update P x s A B (by omega) (by omega) (by omega)

def crossStep (x y : X) (s t : Bool) (A B C : Word X)
    (h : Paired P ((x,s) :: (y,t) :: (A ++ (x,!s) :: (B ++ (y,!t) :: C)))) :
    Step P ((x,s) :: (y,t) :: (A ++ (x,!s) :: (B ++ (y,!t) :: C))) := by
  have hx := h x
  have hy := h y
  have ne : x ≠ y := by
    intro he; subst y; simp only [cnt_cons,cnt_append,ite_true] at hx; omega
  simp only [cnt_cons, cnt_append, ite_true, ne, Ne.symm ne, ite_false] at hx hy
  refine ⟨(C ++ (B ++ A ++ []), [.crossing]), by simp; omega, le_rfl, ?_, ?_⟩
  · intro z
    have hz := h z
    simp only [cnt_cons,cnt_append,cnt_nil] at hz ⊢
    by_cases he : x = z
    · subst z; omega
    by_cases he' : y = z
    · subst z; omega
    simp only [he,he',ite_false] at hz
    omega
  · intro G g f d
    exact crossing_update P x y s t [] A B C ne (by omega) (by omega)
      (by simp; omega) (by simp; omega)


omit [Fintype X] in
private theorem nonempty_chords (w : Word X) (h : Paired P w) (hn : w ≠ []) :
    chords w ≠ [] := by
  match w with
  | [] => contradiction
  | (x,s) :: l =>
    have hx := h x
    simp only [cnt_cons,ite_true] at hx
    obtain ⟨A,V,t,he⟩ := split_letter (x:=x) (w:=l) (by omega)
    exact List.ne_nil_of_mem (a:=([],(x,s),A,(x,t),V)) (by simp [he])

def stepWord (w : Word X) (h : Paired P w) (hn : w ≠ []) : Step P w := by
  have hp := nonempty_chords w h hn
  let best : {q : Interval X // q ∈ chords w ∧ ∀ z ∈ chords w, gap q ≤ gap z} :=
    ⟨List.minOn gap (chords w) hp, List.minOn_mem, fun _ hz => List.apply_minOn_le_of_mem hz⟩
  obtain ⟨⟨U,⟨x,s⟩,A,⟨y,t⟩,V⟩,hm,hmin⟩ := best
  rw [mem_chords] at hm
  obtain ⟨he,rfl⟩ := hm
  have h' := h
  rw [he] at h' ⊢
  apply rotateStep
  have hrot := paired_rotate h'
  simp only [List.cons_append,List.append_assoc] at hrot ⊢
  by_cases hst : t = s
  · subst t; exact squareStep x s A (V ++ U) hrot
  have ht : t = !s := by cases s <;> cases t <;> simp_all
  subst t
  cases A with
  | nil =>
    refine ⟨(V ++ U, []), by simp, by simp, ?_, ?_⟩
    · intro z
      have hz := hrot z
      simp only [List.nil_append,cnt_cons] at hz
      dsimp only
      split at hz <;> omega
    · intro G g f d
      exact cancel_update P x s (V ++ U)
  | cons a A =>
    rcases a with ⟨y,b⟩
    have ha : cnt y A = 0 := by
      by_contra! hn'
      obtain ⟨L,R,r,he'⟩ := split_letter (w:=A) (x:=y) (by omega)
      have hh : (U ++ [(x,s)],(y,b),L,(y,r),R ++ (x,!s) :: V) ∈ chords w := by
        rw [mem_chords, he, he']
        simp
      have hshort := hmin _ hh
      simp [gap,he'] at hshort
    have hxy : x ≠ y := by
      intro he'
      subst y
      have hh := hrot x
      simp only [List.cons_append,cnt_cons,cnt_append,ite_true] at hh
      omega
    have hy := hrot y
    simp only [List.cons_append,cnt_cons,cnt_append,ite_true,hxy,ite_false] at hy
    obtain ⟨⟨B,⟨z,r⟩,C⟩,hr,hz⟩ := locate (V ++ U) y (by rw [cnt_append]; omega)
    dsimp only at hr hz
    subst z
    simp only [List.cons_append,hr] at hrot ⊢
    by_cases hrb : r = b
    · subst r
      apply rotateStep [(x,s)]
      have hh := paired_rotate (a:=[(x,s)]) (b:=(y,b) :: (A ++ (x,!s) :: (B ++ (y,b) :: C))) hrot
      simp only [List.cons_append, List.append_assoc] at hh ⊢
      simpa only [List.cons_append,List.append_assoc] using
        (squareStep (P:=P) y b (A ++ (x,!s) :: B) (C ++ [(x,s)]) (by
          simpa only [List.cons_append,List.append_assoc] using hh))
    · have hrv : r = !b := by cases r <;> cases b <;> simp_all
      subst r
      exact crossStep x y s b A B C hrot

def Certificate (P : Pres X) (w : Word X) (n : ℕ) (p : Plan) : Prop :=
  p.ops.length ≤ w.length ∧ p.probes ≤ w.length * budget n ∧
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      (hist P w : G → ℕ) = run p.ops (hist P [])

def word (n : ℕ) (w : Word X) (h : Paired P w) (hn : w.length ≤ n) :
    {p : Plan // Certificate P w n p} := by
  by_cases hw : w = []
  · subst w
    exact ⟨⟨[],0⟩, le_rfl, by simp,fun _ _ _ _ => rfl⟩
  obtain ⟨⟨v,ops⟩,hv,ho,he,hh⟩ := stepWord w h hw
  change v.length < w.length at hv
  obtain ⟨q,hq,hb,hs⟩ := word n v he (by omega)
  refine ⟨⟨ops ++ q.ops, (intervals w).length + w.length + q.probes⟩, ?_, ?_, ?_⟩
  · change ops.length ≤ 1 at ho
    simp only [List.length_append]; omega
  · have ha := Nat.mul_le_mul_right (budget n) hv
    rw [Nat.succ_mul] at ha
    have hw' := (intervals_bound w).trans (Nat.mul_le_mul hn hn)
    dsimp only
    unfold budget at *
    omega
  · intro G g f d
    dsimp only
    rw [run_append, ← hs G]
    exact hh G
termination_by w.length

end Compiler

end GroupMaps.Sparse
