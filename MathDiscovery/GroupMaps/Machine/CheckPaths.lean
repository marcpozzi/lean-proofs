import MathDiscovery.GroupMaps.Machine.CheckBranch

/-! Actual binary-branch path counts for the uniform checking machine. -/
namespace GroupMaps.Machine.Check
open Code Verifier Sparse
variable {G : Type} {k : ℕ}

namespace Table
variable (T : Table G k)

theorem fill (x : Bool) (s : Bits) (l : Pairs k)
    (i : ℕ) (hi : i ≤ k) (n : ℕ) :
    Edge.paths T.edge (n+i) (.guess (x::s) l (zero k)) =
    ∑ u : Block i, Edge.paths T.edge n (.guess (x::s) l ⟨⟨i,Nat.lt_succ_of_le hi⟩,u⟩) := by
  induction i generalizing n with
  | zero =>
    rw [Fintype.sum_subsingleton _ (Fin.elim0 : Block 0)]
    rfl
  | succ i ih =>
    rw [show n+(i+1) = n+1+i by omega,ih (by omega) (n+1),
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (i+1) => Bool)),Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro b _
    rw [Fintype.sum_bool,Edge.paths,edge]
    conv => rhs; rw [Nat.add_comm]
    rw [dite_eq_left (show i < k by omega)]
    rfl

theorem column (x : Bool) (s : Bits) (l : Pairs k) (n : ℕ) :
    Edge.paths T.edge (n+1+k) (.guess (x::s) l (zero k)) =
    ∑ u : Block k, Edge.paths T.edge n (.guess s ((x,u)::l) (zero k)) := by
  rw [fill T x s l k le_rfl]
  apply Finset.sum_congr rfl
  intro b _
  rw [Edge.paths,edge,dite_eq_right (show ¬k < k from lt_irrefl _)]
  have hh : full (k := k) ⟨⟨k,Nat.lt_succ_self _⟩,b⟩ = b := by
    funext i
    simp [full,i.isLt]
  rw [hh]

theorem scan (s : Bits) (l : Pairs k) (n : ℕ) (h : clock k s + 4*l.length ≤ n) :
    Edge.paths T.edge n (.guess s l (zero k)) =
    ∑ w : Fin s.length → Block k,
      if T.run (T.init ((l.map Prod.fst).reverse ++ s)
        ((l.map Prod.snd).reverse ++ List.ofFn w)) then 1 else 0 := by
  induction s generalizing n l with
  | nil =>
    cases n with
    | zero => simp [clock] at h
    | succ n =>
      rw [Edge.paths,edge,List.length_nil,Fintype.sum_unique]
      exact T.unwind n l [] [] (by simp [clock] at h; simp; omega)
  | cons x s ih =>
    simp only [clock,List.length_cons,Nat.mul_succ] at h
    let n' := n - (k+1)
    have he : n = n'+1+k := by unfold n'; omega
    rw [he,column,List.length_cons,← Equiv.sum_comp (Fin.consEquiv
      (fun _ : Fin (s.length+1) => Block k)),Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    rw [ih ((x,b)::l) n' (by simp only [clock,List.length_cons]; unfold n'; omega)]
    apply Finset.sum_congr rfl
    intro w _
    have hc : List.ofFn (Fin.consEquiv (fun _ : Fin (s.length+1) => Block k) (b,w)) =
        b :: List.ofFn w := List.ofFn_cons b w
    simp only [hc,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem path_count (s : Bits) {t : ℕ} (ht : clock k s ≤ t) :
    Edge.paths T.edge t (boot G k s) = T.count s := by
  classical
  have h : Edge.paths T.edge t (boot G k s) =
      ∑ w : Fin s.length → Block k,
        if T.run (T.init s (List.ofFn w)) then 1 else 0 := by
    simpa [boot] using T.scan s [] t (by simpa using ht)
  rw [h,Finset.sum_boole,Nat.cast_id]
  let A := {w : Fin s.length → Block k // T.run (T.init s (List.ofFn w)) = true}
  have e : A ≃ T.Histories s := (Equiv.vectorEquivFin (Block k) s.length).symm.subtypeEquiv
    (fun w => by
      change _ ↔ T.Accept s (List.Vector.ofFn w).toList
      rw [List.Vector.toList_ofFn,T.accept_iff])
  rw [count,← Nat.card_congr e]
  unfold A
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem path_yes (s : Bits) {t : ℕ} (ht : clock k s ≤ t) :
    0 < Edge.paths T.edge t (boot G k s) ↔
      ∃ w : Choices k s, T.Accept s w.val := by
  rw [T.path_count s ht,count,Nat.card_pos_iff]
  exact ⟨fun ⟨⟨x⟩,_⟩ => ⟨x.val,x.property⟩,fun ⟨x,h⟩ => ⟨⟨⟨x,h⟩⟩,inferInstance⟩⟩

end Table

end GroupMaps.Machine.Check

namespace GroupMaps.Machine.Check
open Code Verifier

variable {G : Type} [Group G] {k : ℕ} (C : G ↪ Block k) (m : Mode)

theorem actual_count {s : Bits} {D : Packet} (h : parse s = some D)
    {t : ℕ} (ht : Table.clock k s ≤ t) :
    Edge.paths (machine C m).edge t (Table.boot G k s) =
      Nat.card {f : Binary.Source D →* G // test m f.range} := by
  rw [Table.path_count _ _ ht,Table.count]
  exact Nat.card_congr (mapHistory C m h).symm

theorem actual_empty {s : Bits} (h : parse s = none) {t : ℕ} (ht : Table.clock k s ≤ t) :
    Edge.paths (machine C m).edge t (Table.boot G k s) = 0 :=
  ((machine C m).path_count s ht).trans (count_zero _ _ h)

variable (G : Type) [Group G] [Fintype G]

/-- One finite binary branching stack machine for each target and mode.
    Its path count is unchanged at every later clock, with malformed
    inputs rejected. This is a stack model, with constant-size stack
    alphabets and a single raw input at boot. -/
theorem membership :
    let k := (Fintype.card G).size
    ∃ T : Mode → Table G k, ∀ s : Bits,
      (∀ m, Edge.done (T m).edge ((k+5)*s.length+3) (Table.boot G k s)) ∧
      ∀ t ≥ (k+5)*s.length+3,
        (parse s = none → ∀ m, Edge.paths (T m).edge t (Table.boot G k s) = 0) ∧
        (∀ D, parse s = some D → ∀ m,
          Edge.paths (T m).edge t (Table.boot G k s) =
            Nat.card {f : Binary.Source D →* G // test m f.range}) ∧
        (∀ m, 0 < Edge.paths (T m).edge t (Table.boot G k s) ↔ Endpoints.yes G m s) ∧
        (∀ b, Edge.paths (T (mode b)).edge t (Table.boot G k s) = Endpoints.oracle G b s) := by
  intro k
  let T := machine (codebook G)
  refine ⟨T,fun s => ⟨fun _ => Table.all_halt _ _,fun _ ht =>
    ⟨fun h m => actual_empty _ _ h ht, fun _ h _ => actual_count _ _ h ht,?_,
      fun b => (Table.path_count _ s ht).trans (counts G b s)⟩⟩⟩
  intro m
  rw [(T m).path_yes s ht,← decides]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w.val,hw⟩
  · rintro ⟨w,hw⟩
    exact ⟨⟨w,canonical _ _ hw⟩,hw⟩

end GroupMaps.Machine.Check
