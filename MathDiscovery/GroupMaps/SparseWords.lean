import MathDiscovery.GroupMaps.SparseQuadratic

/-! A shortest chord either cancels or crosses another chord once like-signed
    occurrences have been handled. The program depends only on syntax. -/

namespace GroupMaps.Sparse
variable {X : Type} [DecidableEq X] {G : Type} [Group G] [Fintype G] [DecidableEq G]

def run (ops : List Op) (v : G → ℕ) : G → ℕ := ops.foldr Op.run v

theorem run_append (a b : List Op) (v : G → ℕ) :
    run (a ++ b) v = run a (run b v) := by simp [run]

theorem split_letter {x : X} {w : Word X} (h : 0 < cnt x w) :
    ∃ (A B : Word X) (s : Bool), w = A ++ (x,s) :: B := by
  obtain ⟨⟨y,s⟩, hm, he⟩ := List.mem_map.mp (List.count_pos_iff.mp h)
  obtain ⟨A,B,rfl⟩ := List.append_of_mem hm
  exact ⟨A,B,s, by rw [← he]⟩

def Paired (P : Pres X) (w : Word X) :=
  ∀ x, cnt x w ≠ 1 ∧ cnt x w + occ P x ≤ 2

theorem paired_rotate {P : Pres X} {a b : Word X} (h : Paired P (a ++ b)) :
    Paired P (b ++ a) := by
  intro x
  simpa only [cnt_append, Nat.add_comm (cnt x a) (cnt x b)] using h x

variable [Fintype X] {P : Pres X}

private def Cut (P : Pres X) (w : Word X) : Prop :=
  ∃ (v : Word X) (ops : List Op), v.length < w.length ∧ ops.length ≤ 1 ∧ Paired P v ∧
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      (hist P w : G → ℕ) = run ops (hist P v)

private theorem cut_rotate (A B : Word X) (h : Cut P (B ++ A)) : Cut P (A ++ B) := by
  obtain ⟨v,ops,hv,ho,he,hh⟩ := h
  refine ⟨v,ops,by simp [Nat.add_comm] at hv ⊢; exact hv, ho, he, ?_⟩
  intro G g f d
  rw [hist_rotate, hh G]

private theorem square_cut (x : X) (s : Bool) (A B : Word X)
    (h : Paired P ((x,s) :: (A ++ (x,s) :: B))) :
    Cut P ((x,s) :: (A ++ (x,s) :: B)) := by
  have hx := h x
  simp only [cnt_cons,cnt_append,ite_true] at hx
  refine ⟨invWord A ++ B, [.square], by simp, le_rfl, ?_, ?_⟩
  · intro y
    have hy := h y
    simp only [cnt_cons, cnt_append, cnt_inv] at hy ⊢
    split at hy
    · subst y; omega
    · omega
  · intro G g f d
    exact square_update P x s A B (by omega) (by omega) (by omega)

private theorem opp_cut (x y : X) (s t : Bool) (A B C : Word X)
    (h : Paired P ((x,s) :: (y,t) :: (A ++ (x,!s) :: (B ++ (y,!t) :: C)))) :
    Cut P ((x,s) :: (y,t) :: (A ++ (x,!s) :: (B ++ (y,!t) :: C))) := by
  have hx := h x
  have hy := h y
  have ne : x ≠ y := by
    intro he; subst y; simp only [cnt_cons,cnt_append,ite_true] at hx; omega
  simp only [cnt_cons, cnt_append, ite_true, ne, Ne.symm ne, ite_false] at hx hy
  refine ⟨C ++ (B ++ A ++ []), [.crossing], by simp; omega, le_rfl, ?_, ?_⟩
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

private def HasPair (w : Word X) (n : ℕ) :=
  ∃ (x : X) (s t : Bool) (U A V : Word X),
    w = U ++ (x,s) :: (A ++ (x,t) :: V) ∧ A.length = n

private theorem paired_cut (w : Word X) (h : Paired P w) (hn : w ≠ []) : Cut P w := by
  classical
  have hp : ∃ n, HasPair w n := by
    match w with
    | [] => contradiction
    | (x,s) :: l =>
      have hx := h x
      simp only [cnt_cons,ite_true] at hx
      obtain ⟨A,V,t,he⟩ := split_letter (x:=x) (w:=l) (by omega)
      exact ⟨_,x,s,t,[],A,V,by rw [he]; rfl,rfl⟩
  obtain ⟨x,s,t,U,A,V,he,hl⟩ := Nat.find_spec hp
  have h' := h
  rw [he] at h' ⊢
  apply cut_rotate
  have hrot := paired_rotate h'
  simp only [List.cons_append,List.append_assoc] at hrot ⊢
  by_cases hst : t = s
  · subst t; exact square_cut x s A (V ++ U) hrot
  have ht : t = !s := by cases s <;> cases t <;> simp_all
  subst t
  cases A with
  | nil =>
    refine ⟨V ++ U, [], by simp, by simp, ?_, ?_⟩
    · intro z
      have hz := hrot z
      simp only [List.nil_append,cnt_cons] at hz
      split at hz <;> omega
    · intro G g f d
      exact cancel_update P x s (V ++ U)
  | cons a A =>
    rcases a with ⟨y,b⟩
    have ha : cnt y A = 0 := by
      by_contra! hn'
      obtain ⟨L,R,r,he'⟩ := split_letter (w:=A) (x:=y) (by omega)
      have hh : HasPair w L.length := by
        refine ⟨y,b,r,U ++ [(x,s)],L,R ++ (x,!s) :: V,?_,rfl⟩
        rw [he, he']
        simp
      have hmin := Nat.find_min' hp hh
      rw [he'] at hl
      simp at hl
      omega
    have hxy : x ≠ y := by
      intro he'
      subst y
      have hh := hrot x
      simp only [List.cons_append,cnt_cons,cnt_append,ite_true] at hh
      omega
    have hy := hrot y
    simp only [List.cons_append,cnt_cons,cnt_append,ite_true,hxy,ite_false] at hy
    obtain ⟨B,C,r,hr⟩ := split_letter (w:=V ++ U) (x:=y) (by rw [cnt_append]; omega)
    simp only [List.cons_append,hr] at hrot ⊢
    by_cases hrb : r = b
    · subst r
      apply cut_rotate [(x,s)]
      have hh := paired_rotate (a:=[(x,s)]) (b:=(y,b) :: (A ++ (x,!s) :: (B ++ (y,b) :: C))) hrot
      simp only [List.cons_append, List.append_assoc] at hh ⊢
      simpa only [List.cons_append,List.append_assoc] using
        (square_cut (P:=P) y b (A ++ (x,!s) :: B) (C ++ [(x,s)]) (by
          simpa only [List.cons_append,List.append_assoc] using hh))
    · have hrv : r = !b := by cases r <;> cases b <;> simp_all
      subst r
      exact opp_cut x y s b A B C hrot

/-- Every paired word has a target-independent program of at most its length.
    All histograms include assignments to any unused names of the given alphabet. -/
theorem paired_program (w : Word X) (h : Paired P w) :
    ∃ ops : List Op, ops.length ≤ w.length ∧
      ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
        (hist P w : G → ℕ) = run ops (hist P []) := by
  by_cases hn : w = []
  · subst w; exact ⟨[], le_rfl, fun _ _ _ _ => rfl⟩
  obtain ⟨v,ops,hv,ho,he,hh⟩ := paired_cut w h hn
  obtain ⟨rest,hl,hr⟩ := paired_program v he
  refine ⟨ops ++ rest, by rw [List.length_append]; omega, ?_⟩
  intro G g f d
  rw [run_append, hh G, hr G]
termination_by w.length

end GroupMaps.Sparse
