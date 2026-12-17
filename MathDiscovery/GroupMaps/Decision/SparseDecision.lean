import MathDiscovery.GroupMaps.Decision.Agreement
import MathDiscovery.GroupMaps.Decision.Promise
import MathDiscovery.GroupMaps.Decision.Output
import MathDiscovery.GroupMaps.SparseMaps

/-! The decision reductions with two simultaneous restrictions on literal input:
every word has length at most three and every name occurs at most three times.
The class-two, exponent-four and perfect-source properties are transported by
group isomorphisms.  We also transport both counts for every target. -/

noncomputable section
namespace GroupMaps.Decision.SparseDecision

open Sparse SAT
variable {X Y I G A : Type} [Group G] [Group A]

/-- A signed list has the same interpretation under the two word interfaces. -/
theorem eval_free (w : Sparse.Word X) : Sparse.eval FreeGroup.of w = FreeGroup.mk w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rw [Sparse.eval_cons, ih]
    have hs : Sparse.sign t.2 (FreeGroup.of t.1) = FreeGroup.mk [t] := by
      rcases t with ⟨x,b⟩
      cases b <;> rfl
    rw [hs, FreeGroup.mul_mk]
    rfl

/-- Write each distinct group relator once, using its reduced signed word. -/
def literal [DecidableEq X] (R : Set (FreeGroup X)) (h : R.Finite) : Pres X :=
  h.toFinset.toList.map FreeGroup.toWord

theorem rels_literal [DecidableEq X] (R : Set (FreeGroup X)) (h : R.Finite) :
    rels (literal R h) = R := by
  ext r
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    rw [eval_free, FreeGroup.mk_toWord]
    exact h.mem_toFinset.mp (Finset.mem_toList.mp hx)
  · intro hr
    exact ⟨r.toWord, List.mem_map.mpr ⟨r,Finset.mem_toList.mpr
      (h.mem_toFinset.mpr hr),rfl⟩, (eval_free r.toWord).trans FreeGroup.mk_toWord⟩

private theorem letters_bound (P : Pres X) (m : ℕ) (h : ∀ w ∈ P, w.length ≤ m) :
    letters P ≤ P.length * m := by
  induction P with
  | nil => simp [letters]
  | cons w p ih =>
    have hf := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have hw := h w (List.mem_cons_self ..)
    simp only [letters,List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul] at hf ⊢
    omega

theorem literal_size [Fintype X] [DecidableEq X]
    (R : Set (FreeGroup X)) (h : R.Finite) (m : ℕ) (hm : ∀ r ∈ R, r.norm ≤ m) :
    size (literal R h) ≤ Nat.card X + R.ncard + R.ncard * m := by
  have hc : (literal R h).length = R.ncard := by
    rw [literal, List.length_map, Finset.length_toList, Set.ncard_eq_toFinset_card R h]
  rw [size, ← hc, Nat.card_eq_fintype_card]
  apply Nat.add_le_add_left
  apply letters_bound
  intro w hw
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
  exact hm r (h.mem_toFinset.mp (Finset.mem_toList.mp hr))

/-- Actual signed word and occurrence bounds, including occurrences of inverses.
The size also charges one unit for each generator and each relator. -/
def Tight [Fintype Y] [BEq Y] (Q : Pres Y) (B : ℕ) : Prop :=
  Short Q ∧ (∀ y, occ Q y ≤ 3) ∧ size Q ≤ B

/-- One output at once for all targets and for both counting conventions. -/
structure Transfer (R : Set (FreeGroup X)) (Q : Pres Y) : Prop where
  iso : Nonempty (PresentedGroup R ≃* PresentedGroup (rels Q))
  counts : ∀ (G : Type) [Group G] (onto : Bool),
    Nat.card (Maps (PresentedGroup R) G onto) =
    Nat.card (Maps (PresentedGroup (rels Q)) G onto)

theorem convert [Finite X] [DecidableEq X] (R : Set (FreeGroup X)) (h : R.Finite)
    (m : ℕ) (hm : ∀ r ∈ R, r.norm ≤ m) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : BEq Y) (_ : LawfulBEq Y) (Q : Pres Y),
      Tight Q (25 * (Nat.card X + R.ncard + R.ncard * m)) ∧ Transfer R Q := by
  let _ := Fintype.ofFinite X
  obtain ⟨Y,fy,by',ly,Q,same,hs,ho,sz⟩ := sparse_presentation (literal R h)
  refine ⟨Y,fy,by',ly,Q,⟨hs,ho,sz.trans (Nat.mul_le_mul_left _ (literal_size R h m hm))⟩,?_,?_⟩
  · have iso := same.2
    rwa [rels_literal] at iso
  · intro T _ b
    have he := same.maps (G := T) b
    rwa [rels_literal] at he

variable {R : Set (FreeGroup X)} {Q : Pres Y}

theorem Transfer.epi (h : Transfer R Q) (G : Type) [Group G] :
    (∃ f : PresentedGroup R →* G, Function.Surjective f) ↔
    (∃ f : PresentedGroup (rels Q) →* G, Function.Surjective f) := by
  obtain ⟨e⟩ := h.iso
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨f.comp e.symm.toMonoidHom,hf.comp e.symm.surjective⟩
  · rintro ⟨f,hf⟩
    exact ⟨f.comp e.toMonoidHom,hf.comp e.surjective⟩

theorem Transfer.nontrivial (h : Transfer R Q) (G : Type) [Group G] :
    (∃ f : PresentedGroup R →* G, f ≠ 1) ↔
    (∃ f : PresentedGroup (rels Q) →* G, f ≠ 1) := by
  obtain ⟨e⟩ := h.iso
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨f.comp e.symm.toMonoidHom, fun he => hf ?_⟩
    exact (MonoidHom.cancel_right (f := e.symm.toMonoidHom) e.symm.surjective).mp he
  · rintro ⟨f,hf⟩
    refine ⟨f.comp e.toMonoidHom, fun he => hf ?_⟩
    exact (MonoidHom.cancel_right (f := e.toMonoidHom) e.surjective).mp he

theorem Transfer.perfect (h : Transfer R Q) (hp : Group.IsPerfect (PresentedGroup R)) :
    Group.IsPerfect (PresentedGroup (rels Q)) := by
  obtain ⟨e⟩ := h.iso
  apply Group.isPerfect_def.mpr
  rw [← map_commutator_of_surjective (f := e.toMonoidHom) e.surjective,
    Group.isPerfect_def.mp hp, Subgroup.map_top, MonoidHom.range_eq_top]
  exact e.surjective

theorem Transfer.restricted (h : Transfer R Q) (hr : Promise.Restricted (PresentedGroup R)) :
    Promise.Restricted (PresentedGroup (rels Q)) := by
  obtain ⟨e⟩ := h.iso
  obtain ⟨fin,h₂,hc,h₄⟩ := hr
  refine ⟨Finite.of_equiv _ e.toEquiv, h₂.of_equiv e,?_,?_⟩
  · rw [← map_commutator_of_surjective (f := e.toMonoidHom) e.surjective]
    rintro _ ⟨z,hz,rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro t
    obtain ⟨y,rfl⟩ := e.surjective t
    change e y * e z = e z * e y
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp (hc hz) y]
  · intro x
    obtain ⟨z,rfl⟩ := e.surjective x
    rw [← map_pow,h₄,map_one]

/-- Number of row-label pairs at the given depth, bounded by the slot encoding. -/
def alphabet (n k d : ℕ) := (n * 2 + 1)^d * k

/-- The four shape families of the five agreement laws. -/
def constraints (n k d : ℕ) :=
  let w := (n * 2 + 1)^d
  w*(k*k) + (w*(w*(k*k)) + (w*(w*(w*(w*(k*k)))) + w*(n*(k*k))))

def cost (n k d : ℕ) :=
  let m := alphabet n k d
  let r := constraints n k d
  25 * (m + r + r * 12)

def restrictedCost (n k d : ℕ) :=
  let m := alphabet n k d
  let r := constraints n k d + (m + (m*m + m*(m*m)))
  25 * (m + r + r * 12)

variable [DecidableEq I] [Finite I]

theorem rows (A : Type) [Group A] [Finite A] [DecidableEq A] (d : ℕ) (C : Set (Row I)) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : BEq Y) (_ : LawfulBEq Y) (Q : Pres Y),
      Tight Q (cost (Nat.card I) (Nat.card A) d) ∧ Transfer (relators A d C) Q := by
  obtain ⟨_,alpha,fin,bound,lh⟩ := size_bound A d C
  obtain ⟨Y,yf,yb,yl,Q,⟨hs,ho,sz⟩,he⟩ := convert (relators A d C) fin 12 lh
  exact ⟨Y,yf,yb,yl,Q,⟨hs,ho,sz.trans (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.add_le_add alpha bound) (Nat.mul_le_mul_right _ bound)))⟩,he⟩

/-- Nonabelian targets. The returned presentation itself satisfies both syntactic bounds. -/
theorem epi (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (hn : ∃ a b : G, a*b ≠ b*a) {d : ℕ} (hd : compact G ≤ d)
    (Φ : CNF I) (hw : ∀ c ∈ Φ, c.length ≤ 3) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : BEq Y) (_ : LawfulBEq Y) (Q : Pres Y),
      Tight Q (cost (Nat.card I) (Nat.card G) d) ∧
      Transfer (relators G d (clauses Φ)) Q ∧
      (Holds Φ ↔ ∃ f : PresentedGroup (rels Q) →* G, Function.Surjective f) := by
  obtain ⟨Y,yf,yb,yl,Q,ht,he⟩ := rows G d (clauses Φ)
  exact ⟨Y,yf,yb,yl,Q,ht,he,(epi_reduction hd hn Φ hw).2.trans (he.epi G)⟩

/-- Nonsolvable targets. The label group is fixed before the input, and
the group defined by the sparse presentation is perfect. -/
theorem nontrivial (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (hn : ¬Group.IsSolvable G) :
    ∃ K : Subgroup G, K ≠ ⊥ ∧ Group.IsPerfect ↥K ∧
    ∀ d : ℕ, compact G ≤ d →
    ∀ (I : Type) [DecidableEq I] [Finite I] (Φ : CNF I), (∀ c ∈ Φ, c.length ≤ 3) →
    ∃ (Y : Type) (_ : Fintype Y) (_ : BEq Y) (_ : LawfulBEq Y) (Q : Pres Y),
      Tight Q (cost (Nat.card I) (Nat.card K) d) ∧
      Transfer (relators ↥K d (clauses Φ)) Q ∧
      Group.IsPerfect (PresentedGroup (rels Q)) ∧
      (Holds Φ ↔ ∃ f : PresentedGroup (rels Q) →* G, f ≠ 1) := by
  obtain ⟨n,hk,_,hp,hh⟩ := stable_term G hn
  refine ⟨Subgroup.derivedSeries G n,hk,hp,?_⟩
  intro d hd I _ _ Φ hw
  obtain ⟨_,hp',e⟩ := hh d hd I Φ hw
  obtain ⟨Y,yf,yb,yl,Q,ht,he⟩ := rows ↥(Subgroup.derivedSeries G n) d (clauses Φ)
  exact ⟨Y,yf,yb,yl,Q,ht,he,he.perfect hp',e.trans (he.nontrivial G)⟩

/-- Use the central square and commutator quotient before shortening. -/
theorem restricted_epi (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (h : Promise.Identities (id : G → G) ∧ (∃ a b : G, a*b ≠ b*a))
    {d : ℕ} (hd : compact G ≤ d) (Φ : CNF I) (hw : ∀ c ∈ Φ, c.length ≤ 3) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : BEq Y) (_ : LawfulBEq Y) (Q : Pres Y),
      Tight Q (restrictedCost (Nat.card I) (Nat.card G) d) ∧
      Transfer (relators G d (clauses Φ) ∪ Promise.extra (Letter I G d)) Q ∧
      Promise.Restricted (PresentedGroup (rels Q)) ∧
      (Holds Φ ↔ ∃ f : PresentedGroup (rels Q) →* G, Function.Surjective f) := by
  let L := Letter I G d
  let R := relators G d (clauses Φ)
  let T := R ∪ Promise.extra L
  obtain ⟨⟨_,alpha,fin,bound,lh⟩,sat⟩ := epi_reduction hd h.2 Φ hw
  obtain ⟨exfin,xb⟩ := Promise.extra_bound L
  obtain ⟨res,he⟩ := Promise.add_relations R h.1
  have length : ∀ t ∈ T, t.norm ≤ 12 := fun t ht =>
    ht.elim (lh t) (fun u => (Promise.extra_length t u).trans (by decide))
  have m : Nat.card L ≤ alphabet (Nat.card I) (Nat.card G) d := alpha
  have c : R.ncard ≤ constraints (Nat.card I) (Nat.card G) d := bound
  have hbound : T.ncard ≤
      let z := alphabet (Nat.card I) (Nat.card G) d
      constraints (Nat.card I) (Nat.card G) d + (z + (z*z + z*(z*z))) :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add c (xb.trans (Nat.add_le_add m
      (Nat.add_le_add (Nat.mul_le_mul m m) (Nat.mul_le_mul m (Nat.mul_le_mul m m))))))
  obtain ⟨Y,yf,yb,yl,Q,⟨hs,ho,sz⟩,eqv⟩ := convert T (fin.union exfin) 12 length
  exact ⟨Y,yf,yb,yl,Q,⟨hs,ho,sz.trans (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.add_le_add m hbound) (Nat.mul_le_mul_right _ hbound)))⟩,
    eqv,eqv.restricted res,sat.trans (he.trans (eqv.epi G))⟩

def OrderEightCase (G : Type) [Group G] (Φ : CNF I) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (_ : BEq Y) (_ : LawfulBEq Y) (Q : Pres Y),
    Tight Q (restrictedCost (Nat.card I) 8 9) ∧
    Transfer (relators G 9 (clauses Φ) ∪ Promise.extra (Letter I G 9)) Q ∧
    Promise.Restricted (PresentedGroup (rels Q)) ∧
    (Holds Φ ↔ ∃ f : PresentedGroup (rels Q) →* G, Function.Surjective f)

/-- In both concrete order-eight cases the row depth is nine. -/
theorem order_eight (Φ : CNF I) (hw : ∀ c ∈ Φ, c.length ≤ 3) :
    OrderEightCase (DihedralGroup 4) Φ ∧ OrderEightCase (QuaternionGroup 2) Φ := by
  have hD : Fintype.card (DihedralGroup 4) = 8 := DihedralGroup.card
  have hQ : Fintype.card (QuaternionGroup 2) = 8 := QuaternionGroup.card
  have d := restricted_epi (DihedralGroup 4) Promise.dihedral (d := 9) (by
    rw [compact,budget,hD]; decide) Φ hw
  have q := restricted_epi (QuaternionGroup 2) Promise.quaternion (d := 9) (by
    rw [compact,budget,hQ]; decide) Φ hw
  rw [Nat.card_eq_fintype_card (α := DihedralGroup 4),hD] at d
  rw [Nat.card_eq_fintype_card (α := QuaternionGroup 2),hQ] at q
  exact ⟨d,q⟩

section Padding

variable {n : ℕ}

/-- Free generators stay in the declared alphabet even when they have no
occurrences. This operation does not change any original letter positions. -/
def pad (P : Pres (Fin n)) (k : ℕ) : Pres (Fin n ⊕ Fin k) :=
  P.map (Sparse.rename Sum.inl)

theorem pad_rels (P : Pres (Fin n)) (k : ℕ) :
    rels (pad P k) = Epi.enlarged (rels P) k := by
  have h (w : Sparse.Word (Fin n)) :
      Sparse.eval FreeGroup.of (Sparse.rename (Sum.inl : Fin n → Fin n ⊕ Fin k) w) =
        FreeGroup.map Sum.inl (Sparse.eval FreeGroup.of w) := by
    rw [eval_rename,map_eval]
    rfl
  ext r
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact ⟨_,⟨v,hv,rfl⟩,(h v).symm⟩
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨_,List.mem_map_of_mem hw,h w⟩

private theorem pad_flatten (P : Pres (Fin n)) (k : ℕ) :
    (pad P k).flatten = P.flatten.map (fun t => ((Sum.inl t.1 : Fin n ⊕ Fin k),t.2)) := by
  rw [List.map_flatten]
  rfl

theorem pad_size (P : Pres (Fin n)) (k : ℕ) :
    size (pad P k) = size P + k := by
  rw [size,letters,pad_flatten,List.length_map,pad,List.length_map,Fintype.card_sum,Fintype.card_fin k,
    size,letters]
  omega

theorem pad_tight (P : Pres (Fin n)) (k : ℕ) (hs : Short P) (ho : ∀ i, occ P i ≤ 3) :
    Tight (pad P k) (size P + k) := by
  refine ⟨?_,?_, (pad_size P k).le⟩
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    simpa only [Sparse.rename,List.length_map] using hs v hv
  · have he : names (pad P k).flatten =
        (names P.flatten).map (Sum.inl : Fin n → Fin n ⊕ Fin k) := by
      simp only [pad_flatten,names,List.map_map]
      rfl
    intro i
    rw [occ, he]
    cases i with
    | inl j =>
      rw [List.count_map_of_injective _ _ Sum.inl_injective]
      exact ho j
    | inr j => rw [List.count_eq_zero_of_not_mem (by simp)]; decide

theorem raw_query (G : Type) [Group G] [Finite G] (P : Pres (Fin n)) :
    let g := Nat.card G
    let k := Epi.padding g n
    let E := Nat.card (Maps (PresentedGroup (rels (pad P k))) G true)
    (E + g ^ k - 1) / g ^ k = Nat.card (PresentedGroup (rels P) →* G) := by
  dsimp only
  rw [pad_rels]
  have card (H : Type) [Group H] : Nat.card (Maps H G true) = Nat.card (Epi.Surjections H G) :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun f => by simp [Accept]))
  rw [card]
  exact Epi.presentation_recovery G (rels P)

/-- One bounded query suffices for an unrestricted input, with a linear
bound in the original signed presentation size plus the free padding. -/
theorem one_query (G : Type) [Group G] [Finite G] (P : Pres (Fin n)) :
    let g := Nat.card G
    let k := Epi.padding g n
    ∃ (Y : Type) (_ : Fintype Y) (_ : BEq Y) (_ : LawfulBEq Y) (Q : Pres Y),
      Tight Q (25 * (size P + k)) ∧ Same (pad P k) Q ∧
      (Nat.card (Maps (PresentedGroup (rels Q)) G true) + g^k - 1) / g^k =
        Nat.card (PresentedGroup (rels P) →* G) := by
  intro g k
  obtain ⟨Y,yf,yb,yl,Q,he,hs,ho,sz⟩ := sparse_presentation (pad P k)
  rw [pad_size] at sz
  refine ⟨Y,yf,yb,yl,Q,⟨hs,ho,sz⟩,he,?_⟩
  rw [← he.maps]
  exact raw_query G P

end Padding

end GroupMaps.Decision.SparseDecision
end
