import MathDiscovery.GroupMaps.SparseCompileWord

/-! Equations are processed in two phases. Eliminate singletons anywhere in the
    system. Once they are gone each residual relator can be compiled separately. -/

namespace GroupMaps.Sparse
namespace Compiler

variable {X : Type}

abbrev Pin (X : Type) := Pres X × Pres X × Word X × (X × Bool) × Word X

def pins (P : Pres X) : List (Pin X) :=
  (places P).flatMap fun p => (places p.2.1).map fun q => (p.1,p.2.2,q)

@[simp] theorem mem_pins (P U V : Pres X) (A B : Word X) (x : X × Bool) :
    (U,V,A,x,B) ∈ pins P ↔ P = U ++ (A ++ x :: B) :: V := by
  rw [pins,List.mem_flatMap]
  constructor
  · rintro ⟨⟨L,w,R⟩,hm,hv⟩
    obtain ⟨⟨C,y,D⟩,hh,he⟩ := List.mem_map.mp hv
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl,rfl,rfl⟩
    rw [mem_places] at hm hh
    dsimp only at hh
    rw [hm,hh]
  · intro h
    refine ⟨(U,A ++ x :: B,V),(mem_places _ _ _ _).mpr h,?_⟩
    exact List.mem_map.mpr ⟨(A,x,B),(mem_places _ _ _ _).mpr rfl,rfl⟩

@[simp] theorem pins_length (P : Pres X) : (pins P).length = letters P := by
  have he : (places P).map (fun p => p.2.1) = P := by
    induction P with
    | nil => rfl
    | cons w P ih => simp [places, Function.comp_def, ih]
  simp only [pins, List.length_flatMap, List.length_map, places_length]
  have hh := congrArg (List.map List.length) he
  simp only [List.map_map,Function.comp_def] at hh
  rw [hh]
  simp [letters]

variable [DecidableEq X]

def singles (P : Pres X) : List (Pin X) :=
  (pins P).filter (fun q => cnt q.2.2.2.1.1 (q.2.2.1 ++ q.2.2.2.2) == 0)

@[simp] theorem mem_singles (P U V : Pres X) (A B : Word X) (x : X) (s : Bool) :
    (U,V,A,(x,s),B) ∈ singles P ↔
      P = U ++ (A ++ (x,s) :: B) :: V ∧ cnt x A = 0 ∧ cnt x B = 0 := by
  simp [singles]

def Whole (P : Pres X) := ∀ w ∈ P, ∀ x, cnt x w ≠ 1

theorem whole_of_empty (P : Pres X) (he : singles P = []) : Whole P := by
  intro w hw x hx
  obtain ⟨U,V,rfl⟩ := List.append_of_mem hw
  obtain ⟨A,B,s,rfl⟩ := split_letter (by omega : 0 < cnt x w)
  simp only [cnt_append,cnt_cons,ite_true] at hx
  exact List.ne_nil_of_mem ((mem_singles _ U V A B x s).mpr ⟨rfl,by omega,by omega⟩) he

def Short2 (P : Pres X) := ∀ w ∈ P, w.length ≤ 2

def Easy (P : Pres X) := Short2 P ∨ Quadratic P

instance (P : Pres X) : Decidable (Short2 P) := by unfold Short2; infer_instance

private def sq (x : X) : Word X := [(x,true),(x,true)]

def roots (P : Pres X) : List X :=
  (names P.flatten).dedup.filter (fun x => decide (∃ s : Bool, [(x,s),(x,s)] ∈ P))

def normalize (P : Pres X) : Pres X := (roots P).map sq

private theorem roots_mem (P : Pres X) (x : X) :
    x ∈ roots P ↔ ∃ s : Bool, [(x,s),(x,s)] ∈ P := by
  simp only [roots,List.mem_filter, List.mem_dedup, decide_eq_true_eq]
  constructor
  · exact And.right
  · rintro ⟨s,hw⟩
    exact ⟨List.mem_map.mpr ⟨(x,s),List.mem_flatten.mpr ⟨_,hw,by simp⟩,rfl⟩,s,hw⟩

theorem sat_normalize (P : Pres X) (hs : Short2 P) (h : Whole P)
    {T : Type} [Group T] (f : X → T) : Sat P f ↔ Sat (normalize P) f := by
  have e (x : X) (s : Bool) :
      eval f [(x,s),(x,s)] = 1 ↔ eval f (sq x) = 1 := by
    cases s <;> simp [sq,sign,mul_eq_one_iff_eq_inv,eq_comm]
  constructor
  · intro hp w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    obtain ⟨s,hm⟩ := (roots_mem P x).mp hx
    exact (e _ s).mp (hp _ hm)
  · intro hq w hw
    have hh := hs w hw
    match w with
    | [] => rfl
    | [(x,s)] => exact False.elim (h _ hw x (by simp))
    | (x,s) :: (y,t) :: l =>
      have hl' : l = [] := by simp at hh; exact hh
      subst l
      have he : y = x := by
        by_contra hn
        exact h _ hw x (by simp [hn])
      subst y
      by_cases he : s = t
      · subst t
        exact (e _ s).mpr (hq _ (List.mem_map_of_mem ((roots_mem P x).mpr ⟨s,hw⟩)))
      · cases s <;> cases t <;> simp_all [sign]

variable [Fintype X]

theorem normalized (P : Pres X) : Quadratic (normalize P) ∧ Whole (normalize P) ∧
    letters (normalize P) + (normalize P).length ≤ 3 * Fintype.card X := by
  have hn : (roots P).Nodup := (List.nodup_dedup _).filter _
  have hc (l : List X) (x : X) : occ (l.map sq) x = 2 * l.count x := by
    induction l with
    | nil => simp [occ,names]
    | cons a l ih =>
      simp only [List.map_cons,occ_cons,ih,List.count_cons,beq_iff_eq]
      by_cases he : a = x <;> simp [sq,he]; omega
  have hl (l : List X) : letters (l.map sq) = 2 * l.length := by
    induction l with
    | nil => simp [letters]
    | cons a l ih =>
      simp [letters,sq] at ih ⊢
      omega
  unfold normalize
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [hc]
    have := List.nodup_iff_count_le_one.mp hn x
    omega
  · intro w hw x
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hw
    by_cases he : y = x <;> simp [sq,he]
  · rw [hl, List.length_map]
    have := hn.length_le_card
    omega

def Correct (P : Pres X) (n k : ℕ) (p : Plan) : Prop :=
  p.ops.length ≤ k ∧ p.probes ≤ k * budget n ∧
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      (hist P [] : G → ℕ) = run p.ops (seed G (Fintype.card X))

def paired (n : ℕ) (P : Pres X) (h : Quadratic P) (hw : Whole P)
    (hn : letters P + P.length ≤ n) :
    {p : Plan // Correct P n (letters P + P.length) p} := by
  induction P with
  | nil => exact ⟨⟨[],0⟩, by simp,by simp,fun _ _ _ _ => seed_empty⟩
  | cons w P ih =>
    have hp : Paired P w := fun x => ⟨hw w (by simp) x, by simpa only [occ_cons] using h x⟩
    have hq : Quadratic P := fun x => by have := hp x; omega
    have hl : letters (w :: P) = w.length + letters P := by simp [letters]
    rw [hl,List.length_cons] at hn
    obtain ⟨p,ho,hb,he⟩ := word n w hp (by omega)
    obtain ⟨q,ho',hb',he'⟩ := ih hq (fun v hv => hw v (by simp [hv])) (by omega)
    refine ⟨⟨.test :: (p.ops ++ q.ops), p.probes + q.probes⟩,?_,?_,?_⟩
    · simp only [List.length_cons,List.length_append,hl]; omega
    · have h1 := Nat.mul_le_mul_right (budget n) (by rw [List.length_cons]; omega :
          w.length + (letters P + P.length) ≤ letters (w :: P) + (w :: P).length)
      rw [Nat.add_mul] at h1
      dsimp only
      omega
    · intro T g f d
      dsimp only
      rw [test_head,he T,he' T, ← run_append]
      rfl

private theorem letters_sum (P : Pres X) : ∑ x, occ P x = letters P := by
  have hc (s : List X) : ∑ x : X, s.count x = s.length := by
    induction s with
    | nil => simp
    | cons y s ih =>
      simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, ih]
      simp
  simpa only [occ,names,letters,List.length_map] using hc (names P.flatten)

private theorem sub_quad {P : Pres X} {x : X} {s : Bool} {A B : Word X}
    (h : Quadratic ((A ++ (x,s) :: B) :: P)) :
    Quadratic (P.map (replace x (solve s A B))) ∧
    letters (P.map (replace x (solve s A B))) ≤ letters ((A ++ (x,s) :: B) :: P) := by
  have ho (y : X) :
      occ (P.map (replace x (solve s A B))) y ≤ occ ((A ++ (x,s) :: B) :: P) y := by
    have hx := h x
    have hh := occ_replace x y (solve s A B) P
    have he : cnt y (solve s A B) = cnt y B + cnt y A := by cases s <;> simp [solve]
    simp only [occ_cons,cnt_append,cnt_cons,ite_true] at hx ⊢
    rw [he] at hh
    have hq : occ P x ≤ 1 := by omega
    have hm := Nat.mul_le_mul_right (cnt y B + cnt y A) hq
    rw [one_mul] at hm
    omega
  refine ⟨fun x => (ho x).trans (h x),?_⟩
  rw [← letters_sum, ← letters_sum]
  exact Finset.sum_le_sum fun y _ => ho y

private theorem sub_easy (U V : Pres X) (x : X) (s : Bool) (A B : Word X)
    (h : Easy (U ++ (A ++ (x,s) :: B) :: V)) :
    Easy ((U ++ V).map (replace x (solve s A B))) ∧
      letters ((U ++ V).map (replace x (solve s A B))) ≤
      letters (U ++ (A ++ (x,s) :: B) :: V) := by
  have hl : letters (U ++ (A ++ (x,s) :: B) :: V) =
      letters ((A ++ (x,s) :: B) :: (U ++ V)) := by simp [letters]; omega
  rw [hl]
  rcases h with hs|hq
  · have hw := hs (A ++ (x,s) :: B) (by simp)
    have hr : (solve s A B).length ≤ 1 := by
      simp only [List.length_append,List.length_cons] at hw
      cases s <;> simp [solve] <;> omega
    refine ⟨Or.inl ?_,?_⟩
    · intro v hv
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      exact (short_replace _ _ _ hr).trans (hs _ (by simp at hu ⊢; tauto))
    · have hh : letters ((U ++ V).map (replace x (solve s A B))) ≤ letters (U ++ V) := by
        simp only [letters,List.length_flatten,List.map_map]
        exact List.sum_le_sum (fun u _ => short_replace _ _ _ hr)
      exact hh.trans (by simp [letters]; omega)
  · have hh : Quadratic ((A ++ (x,s) :: B) :: (U ++ V)) := by
      intro y
      have hy := hq y
      simp only [occ,names,List.flatten_cons,List.flatten_append,List.map_append,
        List.count_append] at hy ⊢
      omega
    obtain ⟨ha,hb⟩ := sub_quad hh
    exact ⟨Or.inr ha,hb⟩

private theorem hist_equiv {P Q : Pres X} {T : Type} [Group T] [Fintype T]
    (he : ∀ f : X → T, Sat P f ↔ Sat Q f) :
    (hist P [] : T → ℕ) = hist Q [] := by
  classical
  funext t
  apply Fintype.sum_congr
  intro f
  simp only [hit,he]

def allowance (P : Pres X) := P.length + letters P + 3 * Fintype.card X + 1

private theorem add_search (n k a r : ℕ) (hk : k + 1 ≤ a) (hr : r ≤ n)
    (p : Plan) (hp : p.probes ≤ k * budget n) :
    r + p.probes ≤ a * budget n := by
  have hl := Nat.mul_le_mul_right (budget n) hk
  rw [Nat.succ_mul] at hl
  have hb : n ≤ budget n := by unfold budget; omega
  omega

def build (n : ℕ) (P : Pres X) (h : Easy P) (hn : allowance P ≤ n) :
    {p : Plan // Correct P n (allowance P) p} := by
  by_cases h0 : singles P = []
  · have hw := whole_of_empty P h0
    by_cases hs : Short2 P
    · obtain ⟨hq,hw',hl⟩ := normalized P
      obtain ⟨p,ho,hb,he⟩ := paired n (normalize P) hq hw' (by unfold allowance at hn; omega)
      refine ⟨⟨p.ops, (pins P).length + p.probes⟩, ?_, ?_, ?_⟩
      · exact ho.trans (by unfold allowance; omega)
      · exact add_search _ _ _ _ (by unfold allowance; omega)
          (by rw [pins_length]; unfold allowance at hn; omega) p hb
      · intro T g f d
        rw [hist_equiv (sat_normalize P hs hw)]
        exact he T
    · have hq : Quadratic P := h.resolve_left hs
      obtain ⟨p,ho,hb,he⟩ := paired n P hq hw (by unfold allowance at hn; omega)
      refine ⟨⟨p.ops, (pins P).length + p.probes⟩, ?_, ?_, he⟩
      · exact ho.trans (by unfold allowance; omega)
      · exact add_search _ _ _ _ (by unfold allowance; omega)
          (by rw [pins_length]; unfold allowance at hn; omega) p hb
  · let z : {q : Pin X // q ∈ singles P} := ⟨(singles P).head h0,List.head_mem _⟩
    obtain ⟨⟨U,V,A,⟨x,s⟩,B⟩,hm⟩ := z
    rw [mem_singles] at hm
    obtain ⟨rfl,ha,hb⟩ := hm
    obtain ⟨hq,hl⟩ := sub_easy U V x s A B h
    have hdec : allowance ((U ++ V).map (replace x (solve s A B))) + 1 ≤
        allowance (U ++ (A ++ (x,s) :: B) :: V) := by
      simp only [allowance,List.length_map,List.length_append,List.length_cons]
      omega
    obtain ⟨p,ho,hb',he⟩ := build n _ hq (by omega)
    refine ⟨⟨.drop :: p.ops, (pins (U ++ (A ++ (x,s) :: B) :: V)).length + p.probes⟩,
      ?_, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · exact add_search _ _ _ _ hdec (by rw [pins_length]; unfold allowance at hn; omega) p hb'
    · intro T g f d
      have hr (a : X → T) : Sat (U ++ (A ++ (x,s) :: B) :: V) a ↔
          Sat ((A ++ (x,s) :: B) :: (U ++ V)) a := by
        simp only [sat_append,sat_cons]
        tauto
      rw [hist_equiv hr, remove_single _ x s A B ha hb, he T]
      rfl
termination_by P.length
decreasing_by subst P; simp

instance (P : Pres X) : Decidable (Quadratic P) := by unfold Quadratic; infer_instance

instance (P : Pres X) : Decidable (Easy P) := by unfold Easy; infer_instance

/-- No target group, homomorphism, or tested assignment enters this computation. -/
def compile? (P : Pres X) : Option Plan :=
  if h : Easy P then some (build (3 * size P + 1) P h (by unfold allowance size; omega)).val
  else none

@[simp] theorem rejected (P : Pres X) : compile? P = none ↔ ¬ Easy P := by
  unfold compile?
  split <;> simp_all

theorem compiled (P : Pres X) (h : Easy P) :
    ∃ p, compile? P = some p ∧ Correct P (3 * size P + 1) (allowance P) p := by
  have hn : allowance P ≤ 3 * size P + 1 := by unfold allowance size; omega
  exact ⟨_,by simp [compile?,h],(build (3 * size P + 1) P h hn).property⟩

theorem count (P : Pres X) (h : Short2 P ∨ Quadratic P) :
    ∃ p, compile? P = some p ∧ p.ops.length ≤ 3 * size P + 1 ∧
      p.probes ≤ (3 * size P + 1) * budget (3 * size P + 1) ∧
      ∀ (T : Type) [Group T] [Fintype T] [DecidableEq T] (e : T ≃ Fin (Fintype.card T)),
        Nat.card (PresentedGroup (rels P) →* T) =
          tableRun e (Fintype.card X) p.ops 1 ∧
        ∀ i (t : T), tableRun e (Fintype.card X) (p.ops.drop i) t ≤
          Fintype.card T ^ Fintype.card X := by
  obtain ⟨p,hp,ho,hb,he⟩ := compiled P h
  have hn : allowance P ≤ 3 * size P + 1 := by unfold allowance size; omega
  refine ⟨p,hp,ho.trans hn,hb.trans (Nat.mul_le_mul_right _ hn),?_⟩
  intro T g f d e
  constructor
  · rw [tableRun_eq, ← he T, Nat.card_congr (asSolution P T)]
    classical
    simp [Solutions,Nat.card_eq_fintype_card,Fintype.card_subtype,hist,hit]
  · intro i t
    rw [tableRun_eq]
    exact bin_bound _ _ _
end Compiler

end GroupMaps.Sparse
