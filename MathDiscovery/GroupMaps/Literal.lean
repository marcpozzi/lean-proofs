import MathDiscovery.GroupMaps.Boolean
import MathDiscovery.GroupMaps.Transfer
import MathDiscovery.GroupMaps.SparseMaps

/-! From CNF to literal signed words with an explicit linear size bound. -/
noncomputable section
open scoped Classical
namespace GroupMaps

variable {X I T G : Type} [Group T] [Group G]

def Word.expand : Word X → Sparse.Word X
  | .atom x => [(x,true)]
  | .one => []
  | .mul u v => u.expand ++ v.expand
  | .inv u => Sparse.invWord u.expand
  | .power u n => (List.replicate n u.expand).flatten

theorem Word.expand_length (w : Word X) : w.expand.length = w.letters := by
  induction w with
  | power u n h =>
    simp only [expand,letters]
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.flatten_cons, List.length_append,
                         h, ih, Nat.mul_succ, Nat.add_comm]
  | _ => simp [expand,letters, *]

theorem Word.expand_eval (w : Word X) :
    Sparse.eval FreeGroup.of w.expand = w.raw := by
  induction w with
  | power u n h =>
    simp only [expand,raw]
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.flatten_cons, Sparse.eval_append, h, ih, pow_succ']
  | _ => simp [expand,raw,Sparse.sign, *]

namespace Network
variable [Finite I] [Finite T] (N : Network I) (a b : T) (m : ℕ)

def blocks : List (Slot N T) := by
  let _ := Fintype.ofFinite (Slot N T)
  exact Finset.univ.toList

omit [Group T] in
@[simp] theorem mem_blocks (j : Slot N T) : j ∈ N.blocks (T := T) := by simp [blocks]

omit [Group T] in
theorem len_blocks : (N.blocks (T := T)).length = Nat.card (Slot N T) := by
  let _ := Fintype.ofFinite (Slot N T)
  simp [blocks,Nat.card_eq_fintype_card]

def literal (S : Finset T) : Sparse.Pres (Name I T) :=
  ((N.blocks (T := T)).map fun j => (N.law a b m j).expand) ++
    S.toList.map fun t => (z I t).expand

theorem realize (S : Finset T) :
    Sparse.rels (N.literal a b m S) = N.queryRels a b m S := by
  ext r
  simp only [Sparse.rels, Set.mem_image, Set.mem_ofPred_eq,literal,List.mem_append]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases hw with h|h
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact Or.inl ⟨j,(Word.expand_eval _).symm⟩
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨t,Finset.mem_toList.mp ht,(Word.expand_eval (z I t)).symm⟩
  · rintro (⟨j,rfl⟩|⟨t,ht,rfl⟩)
    · exact ⟨_,Or.inl (List.mem_map.mpr ⟨j,N.mem_blocks j,rfl⟩),Word.expand_eval _⟩
    · exact ⟨_,Or.inr (List.mem_map.mpr ⟨t,Finset.mem_toList.mpr ht,rfl⟩),
        Word.expand_eval (z I t)⟩

theorem length_literal (S : Finset T) :
    (N.literal a b m S).length = Nat.card (Slot N T) + S.card := by
  simp [literal, len_blocks]

theorem bound_literal (S : Finset T) :
    ∀ w ∈ N.literal a b m S, w.length ≤ max 12 m := by
  intro w hw
  rcases List.mem_append.mp hw with h|h
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    rw [Word.expand_length]
    exact N.law_length a b m j
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    simp [Word.expand_length,z,Word.letters]

omit [Group T] in
theorem alphabet [Fintype (Name I T)] :
    Fintype.card (Name I T) = Nat.card T + Nat.card I * 2 := by
  rw [← Nat.card_eq_fintype_card]
  simp only [Name, Nat.card_sum, Nat.card_prod]
  simp

theorem letter_bound (l : List (List X)) (c : ℕ) (h : ∀ w ∈ l, w.length ≤ c) :
    l.flatten.length ≤ l.length*c := by
  induction l with
  | nil => simp
  | cons w l ih =>
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))) (h _ (by simp))

/-- Affine in n with t and m fixed. Includes unused generators and empty words. -/
def bound (t m n : ℕ) : ℕ :=
  t + n * 2 + (t*t + (n*(t*2) + (n*4 + n)) + t) * (max 12 m + 1)

theorem literal_size [Fintype (Name I T)] (S : Finset T) {n : ℕ}
    (hn : N.complexity ≤ n) :
    Sparse.size (N.literal a b m S) ≤ bound (Nat.card T) m n := by
  have h := letter_bound _ _ (N.bound_literal a b m S)
  have hs : S.card ≤ Nat.card T := by
    let _ := Fintype.ofFinite T
    simpa [Nat.card_eq_fintype_card] using S.card_le_univ
  unfold complexity at hn
  have hi : Nat.card I ≤ n := by omega
  have he : N.gates.card + N.pins.card ≤ n := by omega
  have hlen : (N.literal a b m S).length ≤
      Nat.card T * Nat.card T + (n * (Nat.card T * 2) + (n * 4 + n)) + Nat.card T := by
    rw [length_literal,slot_count]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add
      (Nat.mul_le_mul_right _ hi) (Nat.add_le_add (Nat.mul_le_mul_right _ hi) he)) _) hs
  have htot := Nat.mul_le_mul_right (max 12 m + 1) hlen
  rw [Nat.mul_add, Nat.mul_one] at htot
  unfold Sparse.size Sparse.letters bound
  rw [alphabet]
  omega

end Network

/-- Bundle a signed presentation with any finite alphabet. -/
structure Input where
  X : Type
  fin : Fintype X
  eq : DecidableEq X
  words : Sparse.Pres X

namespace Input
attribute [local instance] fin eq

def size (P : Input) := @Sparse.size P.X P.fin P.words

def three (P : Input) : Prop :=
  let _ := P.eq
  Sparse.Short P.words ∧ ∀ x, Sparse.occ P.words x ≤ 3

def value (P : Input) (G : Type) [Group G] (b : Bool) :=
  Nat.card (Maps (PresentedGroup (Sparse.rels P.words)) G b)

theorem convert (P : Input) :
    ∃ Q : Input, Q.three ∧ Q.size ≤ 25 * P.size ∧
      ∀ (G : Type) [Group G] (b : Bool), Q.value G b = P.value G b := by
  let _ := P.fin
  obtain ⟨Y,fY,bY,lY,Q,hq,hs,ho,hcost⟩ := Sparse.sparse_presentation P.words
  let _ := fY
  let _ := bY
  let _ := lY
  let d : DecidableEq Y := fun x y => decidable_of_iff (x == y) beq_iff_eq
  refine ⟨⟨Y,fY,d,Q⟩,⟨hs,?_⟩,hcost,fun G _ b => (hq.maps (G := G) b).symm⟩
  change ∀ y, @Sparse.occ Y (@instBEqOfDecidableEq Y d) Q y ≤ 3
  have be : @instBEqOfDecidableEq Y d = bY := by
    congr
  rwa [be]

end Input

namespace Input

def thin (P : Input) : Input := Classical.choose P.convert

theorem thin_spec (P : Input) :
    P.thin.three ∧ P.thin.size ≤ 25 * P.size ∧
      ∀ (G : Type) [Group G] (b : Bool), P.thin.value G b = P.value G b :=
  Classical.choose_spec P.convert

end Input

namespace Plan
variable [Finite T] [Finite I] (D : Plan T) (N : Network I)

def terms (S : Finset T) : Input :=
  ⟨Network.Name I T,Fintype.ofFinite _,Classical.typeDecidableEq _,N.literal D.a D.b D.m S⟩

theorem terms_ok (S : Finset T) (G : Type) [Group G] (b : Bool) :
    (D.terms N S).thin.value G b = Nat.card (Maps (D.Source N S) G b) := by
  rw [((D.terms N S).thin_spec).2.2]
  change Nat.card (Maps (PresentedGroup (Sparse.rels (N.literal D.a D.b D.m S))) G b) = _
  rw [Network.realize]

theorem terms_size (S : Finset T) {n : ℕ} (h : N.complexity ≤ n) :
    (D.terms N S).thin.three ∧ (D.terms N S).thin.size ≤
      25 * Network.bound (Nat.card T) D.m n := by
  let _ := Fintype.ofFinite (Network.Name I T)
  exact ⟨(D.terms N S).thin_spec.1,(D.terms N S).thin_spec.2.1.trans
    (Nat.mul_le_mul_left _ (N.literal_size D.a D.b D.m S h))⟩

end Plan
end GroupMaps
end
