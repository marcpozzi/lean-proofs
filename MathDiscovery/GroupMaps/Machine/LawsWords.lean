import MathDiscovery.GroupMaps.Machine.LawsRows

namespace GroupMaps.Machine.Laws
open Sparse Code Decision Decision.SAT
open scoped commutatorElement
variable {n d k : ℕ} {A : Type}

def clash (s : Row (Fin n)) : Bool :=
  (List.finRange n).any fun i => decide ((i,false) ∈ s ∧ (i,true) ∈ s)

theorem clash_iff (s : Row (Fin n)) : clash s ↔ ¬ok s := by
  simp [clash,List.any_eq_true,List.mem_finRange,consistent_iff]

def banned (s : Row (Fin n)) (Φ : Paths.CNF n) : Bool :=
  Φ.any fun c => c.all fun u => decide ((u.1,!u.2) ∈ s)

theorem banned_iff (s : Row (Fin n)) (Φ : Paths.CNF n) :
    banned s Φ ↔ ∃ c ∈ clauses Φ, c ⊆ s := by
  simp only [banned,List.any_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨forbidden c,⟨c,hc,rfl⟩,?_⟩
    intro y hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact h _ hu
  · rintro ⟨_,⟨c,hc,rfl⟩,h⟩
    exact ⟨c,hc,fun u hu => h (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩))⟩

def com (x y : A) : Sparse.Word A := [(x,true),(y,true),(x,false),(y,false)]

theorem com_eval (x y : A) : eval FreeGroup.of (com x y) =
    ⁅FreeGroup.of x,FreeGroup.of y⁆ := by
  simp [com,sign,commutatorElement_def,mul_assoc]

def mulWord [Group A] (s : R n d) (a b : A) : Sparse.Word (X n A d) :=
  [((s,a*b),true),((s,b),false),((s,a),false)]

def sameWord (s t u v : R n d) (a b : A) : Sparse.Word (X n A d) :=
  com (s,a) (t,b) ++ com (v,b) (u,a)

def lower (s : R n d) (h : s.val.card < d) (i : Fin n) (b : Bool) : R n d :=
  ⟨_,extend_bound h i b⟩

def splitWord (s : R n d) (h : s.val.card < d) (i : Fin n) (a b : A) :
    Sparse.Word (X n A d) :=
  com (s,a) (s,b) ++ com (lower s h i true,b) (lower s h i true,a) ++
    com (lower s h i false,b) (lower s h i false,a)

def splitAt (s : R n d) (a b : A) : Option (Fin n) → Pres (X n A d)
  | none => []
  | some i =>
    if h : s.val.card < d ∧ ((i,false) ∉ s.val ∧ (i,true) ∉ s.val)
    then [splitWord s h.1 i a b] else []

def emit [Group A] (Φ : Paths.CNF n) (p : Probe n A d) : Pres (X n A d) :=
  let (s,t,u,v,a,b,i) := p
  [mulWord s a b] ++
    (if clash (s.val ∪ t.val) then [com (s,a) (t,b)] else []) ++
    (if s.val ∪ t.val = u.val ∪ v.val then [sameWord s t u v a b] else []) ++
    (if banned s.val Φ then [com (s,a) (s,b)] else []) ++
    splitAt s a b i

theorem emit_iff [Group A] (Φ : Paths.CNF n) (s t u v : R n d) (a b : A)
    (i : Option (Fin n)) (w : Sparse.Word (X n A d)) :
    w ∈ emit Φ (s,t,u,v,a,b,i) ↔
    w = mulWord s a b ∨
    (¬ok (s.val ∪ t.val) ∧ w = com (s,a) (t,b)) ∨
    (s.val ∪ t.val = u.val ∪ v.val ∧ w = sameWord s t u v a b) ∨
    ((∃ c ∈ clauses Φ, c ⊆ s.val) ∧ w = com (s,a) (s,b)) ∨
    w ∈ splitAt s a b i := by
  have h (P : Prop) [Decidable P] (x : Sparse.Word (X n A d)) :
      w ∈ (if P then [x] else []) ↔ P ∧ w = x := by split <;> simp_all
  simp only [emit,List.mem_append,List.mem_singleton,h,clash_iff,banned_iff,or_assoc]

theorem split_eval (s : R n d) (h : s.val.card < d) (i : Fin n) (a b : A) :
    eval FreeGroup.of (splitWord s h i a b) =
    ⁅symbol s.val s.property a,symbol s.val s.property b⁆ /
      (⁅symbol _ (extend_bound h i false) a,symbol _ (extend_bound h i false) b⁆ *
       ⁅symbol _ (extend_bound h i true) a,symbol _ (extend_bound h i true) b⁆) := by
  simp [splitWord,com_eval,lower,symbol,div_eq_mul_inv]

theorem same_eval (s t u v : R n d) (a b : A) :
    eval FreeGroup.of (sameWord s t u v a b) =
      ⁅symbol s.val s.property a,symbol t.val t.property b⁆ /
      ⁅symbol u.val u.property a,symbol v.val v.property b⁆ := by
  simp [sameWord,com_eval,symbol,div_eq_mul_inv]

theorem mul_eval [Group A] (s : R n d) (a b : A) :
    eval FreeGroup.of (mulWord s a b) = symbol s.val s.property (a*b) /
      (symbol s.val s.property a * symbol s.val s.property b) := by
  simp [mulWord,symbol,sign,div_eq_mul_inv]

variable [Group A]

theorem emit_length (Φ : Paths.CNF n) (p : Probe n A d) : (emit Φ p).length ≤ 5 := by
  rcases p with ⟨s,t,u,v,a,b,i⟩
  have hi : (splitAt s a b i).length ≤ 1 := by
    cases i with
    | none => simp [splitAt]
    | some i => rw [splitAt]; split <;> simp
  simp only [emit,List.length_append,List.length_singleton]
  split_ifs <;> simp only [List.length_singleton,List.length_nil] <;> omega

theorem emit_short (Φ : Paths.CNF n) (p : Probe n A d) (w : Sparse.Word (X n A d))
    (hw : w ∈ emit Φ p) : w.length ≤ 12 := by
  rcases p with ⟨s,t,u,v,a,b,i⟩
  rcases (emit_iff ..).mp hw with rfl|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|hw
  · exact Nat.le_of_ble_eq_true rfl
  · exact Nat.le_of_ble_eq_true rfl
  · exact Nat.le_of_ble_eq_true rfl
  · exact Nat.le_of_ble_eq_true rfl
  cases i with
  | none => simp [splitAt] at hw
  | some i =>
    rw [splitAt] at hw
    split at hw
    · rw [List.mem_singleton.mp hw]; exact Nat.le_of_ble_eq_true rfl
    · contradiction

theorem sound (Φ : Paths.CNF n) (p : Probe n A d) (w : Sparse.Word (X n A d))
    (hw : w ∈ emit Φ p) : Rel A d (clauses Φ) (eval FreeGroup.of w) := by
  rcases p with ⟨s,t,u,v,a,b,i⟩
  rcases (emit_iff ..).mp hw with rfl|⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩|hw
  · rw [mul_eval]
    exact .mul s.val s.property a b
  · rw [com_eval]
    exact .bad s.val t.val s.property t.property h a b
  · rw [same_eval]
    exact .same _ _ _ _ _ _ _ _ h a b
  · rw [com_eval]
    exact .kill s.val s.property h a b
  cases i with
  | none => simp [splitAt] at hw
  | some i =>
    rw [splitAt] at hw
    split at hw
    next h =>
      rw [List.mem_singleton.mp hw,split_eval]
      exact .split _ h.1 i (fun j => by cases j; exact h.2.1; exact h.2.2) a b
    next => contradiction

theorem complete (Φ : Paths.CNF n) (r : FreeGroup (X n A d)) (hr : Rel A d (clauses Φ) r) :
    ∃ (p : Probe n A d) (w : Sparse.Word (X n A d)), w ∈ emit Φ p ∧ eval FreeGroup.of w = r := by
  cases hr with
  | mul s hs a b =>
    let S : R n d := ⟨s,hs⟩
    exact ⟨(S,S,S,S,a,b,none),_,(emit_iff ..).mpr (.inl rfl),mul_eval S a b⟩
  | bad s t hs ht h a b =>
    let S : R n d := ⟨s,hs⟩
    let T : R n d := ⟨t,ht⟩
    exact ⟨(S,T,S,T,a,b,none),_,(emit_iff ..).mpr (.inr (.inl ⟨h,rfl⟩)),com_eval (S,a) (T,b)⟩
  | same s t u v hs ht hu hv h a b =>
    exact ⟨(⟨s,hs⟩,⟨t,ht⟩,⟨u,hu⟩,⟨v,hv⟩,a,b,none),_,
      (emit_iff ..).mpr (.inr (.inr (.inl ⟨h,rfl⟩))),same_eval _ _ _ _ _ _⟩
  | kill s hs h a b =>
    let S : R n d := ⟨s,hs⟩
    exact ⟨(S,S,S,S,a,b,none),_,(emit_iff ..).mpr (.inr (.inr (.inr (.inl ⟨h,rfl⟩)))),
      com_eval (S,a) (S,b)⟩
  | split s hs i hi a b =>
    let S : R n d := ⟨s,hs.le⟩
    refine ⟨(S,S,S,S,a,b,some i),_,(emit_iff ..).mpr (.inr (.inr (.inr (.inr ?_)))),
      split_eval S hs i a b⟩
    rw [splitAt,dite_eq_left (show S.val.card < d ∧ _ from ⟨hs,hi false,hi true⟩)]
    exact List.mem_singleton.mpr rfl

def words (e : Thin.Alphabet A k) (d : ℕ) (Φ : Paths.CNF n) :=
  (probes (rows n d) e).flatMap (emit Φ)

theorem words_ok (e : Thin.Alphabet A k) (d : ℕ) (Φ : Paths.CNF n) :
    rels (words e d Φ) = relators A d (clauses Φ) := by
  ext r
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp hw
    exact sound Φ p w hp
  · intro h
    obtain ⟨p,w,hw,he⟩ := complete Φ r h
    exact ⟨w,List.mem_flatMap.mpr ⟨p,probes_full e p,hw⟩,he⟩

end GroupMaps.Machine.Laws
