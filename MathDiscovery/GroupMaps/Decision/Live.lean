module
public import MathDiscovery.GroupMaps.Decision.Growth

@[expose] public section
/-!
A row is live when the two selected generator images fail to commute.
An attempted assignment that violates a clause yields two incompatible
live extensions. Continue along the shorter one, keeping the first image
of the other as a witness. At each failure the order of the witness subgroup at least doubles.
-/
namespace GroupMaps.Decision.SAT

variable {I G : Type} [DecidableEq I] [Group G] {d : ℕ}

/-- Assign some value to every variable occurring on a list of literals,
while preserving liveness and using at most one new entry per literal. -/
private theorem extendLive (a b : Row I → G)
    (split : ∀ s : Row I, s.card < d → ∀ i : I, (∀ j : Bool, (i,j) ∉ s) →
      ¬Commute (a s) (b s) → ∃ j : Bool, ¬Commute (a (insert (i,j) s)) (b (insert (i,j) s)))
    (s : Row I) (live : ¬Commute (a s) (b s)) (c : Row I) (room : s.card + c.card ≤ d) :
    ∃ u : Row I, s ⊆ u ∧ u.card ≤ s.card + c.card ∧ ¬Commute (a u) (b u) ∧
      ∀ w ∈ c, ∃ j : Bool, (w.1,j) ∈ u := by
  induction c using Finset.induction_on with
  | empty => exact ⟨s,Finset.Subset.refl _,by simp,live,by simp⟩
  | @insert w c fresh ih =>
    rw [Finset.card_insert_of_notMem fresh] at room ⊢
    obtain ⟨u,su,bound,hu,covered⟩ := ih (by omega)
    by_cases seen : ∃ j : Bool, (w.1,j) ∈ u
    · refine ⟨u,su,by omega,hu,?_⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact seen
      · exact covered t ht
    · push Not at seen
      obtain ⟨j,hj⟩ := split u (by omega) w.1 seen hu
      refine ⟨insert (w.1,j) u,su.trans (Finset.subset_insert _ _),?_,hj,?_⟩
      · exact (Finset.card_insert_le _ _).trans (by omega)
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact ⟨j,Finset.mem_insert_self _ _⟩
        · obtain ⟨k,hk⟩ := covered t ht
          exact ⟨k,Finset.mem_insert_of_mem hk⟩

/-- A failed assignment always leaves a one-step continuation and a second
live witness that is incompatible with the whole continuation. -/
private theorem forkLive {C : Set (Row I)} (hc : ∀ s ∈ C, s.card ≤ 3)
    (a b : Row I → G)
    (kill : ∀ s : Row I, s.card ≤ d → (∃ c ∈ C, c ⊆ s) → Commute (a s) (b s))
    (split : ∀ s : Row I, s.card < d → ∀ i : I, (∀ j : Bool, (i,j) ∉ s) →
      ¬Commute (a s) (b s) → ∃ j : Bool, ¬Commute (a (insert (i,j) s)) (b (insert (i,j) s)))
    (unsat : ¬Satisfiable C) (s : Row I) (room : s.card + 3 ≤ d)
    (consistent : ok s) (live : ¬Commute (a s) (b s)) :
    ∃ r u : Row I, s ⊆ r ∧ r.card ≤ s.card+1 ∧ ok r ∧ ¬Commute (a r) (b r) ∧
      s ⊆ u ∧ u.card ≤ d ∧ ¬Commute (a u) (b u) ∧
      ∀ t : Row I, r ⊆ t → ¬ok (u ∪ t) := by
  classical
  obtain ⟨base,hbase⟩ := consistent
  have pick (i : I) : ∃ j : Bool, (∀ k : Bool, (i,k) ∈ s → j = k) ∧
       ((∀ k : Bool, (i,k) ∉ s) → ¬Commute (a (insert (i,j) s)) (b (insert (i,j) s))) := by
    by_cases fresh : ∀ k : Bool, (i,k) ∉ s
    · obtain ⟨j,hj⟩ := split s (by omega) i fresh live
      exact ⟨j,fun k hk => (fresh k hk).elim,fun _ => hj⟩
    · exact ⟨base i,fun k hk => hbase (i,k) hk,fun contra => (fresh contra).elim⟩
  choose assignment prescribed step using pick
  have failed : ∃ c ∈ C, Agrees assignment c := by
    by_contra! h
    exact unsat ⟨assignment,h⟩
  obtain ⟨c,clause,matched⟩ := failed
  have short := hc c clause
  obtain ⟨u,su,ub,ulive,cover⟩ := extendLive a b split s live c (by omega)
  have ud : u.card ≤ d := by omega
  have missing : ¬c ⊆ u := fun h => ulive (kill u ud ⟨c,clause,h⟩)
  obtain ⟨⟨i,j⟩,member,absent⟩ := Finset.not_subset.mp missing
  have chosen : assignment i = j := matched (i,j) member
  have fresh : ∀ k : Bool, (i,k) ∉ s := by
    intro k hk
    have jk : j = k := chosen.symm.trans (prescribed i k hk)
    subst k
    exact absent (su hk)
  have rlive := step i fresh
  rw [chosen] at rlive
  refine ⟨insert (i,j) s,u,Finset.subset_insert _ _,Finset.card_insert_le _ _,
    ⟨assignment,?_⟩,rlive,su,ud,ulive,?_⟩
  · rintro ⟨k,v⟩ hw
    rcases Finset.mem_insert.mp hw with h | h
    · exact h.symm ▸ matched (i,j) member
    · exact prescribed k v h
  · rintro t rt ⟨valuation,agree⟩
    obtain ⟨k,hk⟩ := cover (i,j) member
    have atK : valuation i = k := agree (i,k) (Finset.mem_union_left t hk)
    have atJ : valuation i = j := agree (i,j) (Finset.mem_union_right u (rt
      (Finset.mem_insert_self _ _)))
    have kj : k = j := atK.symm.trans atJ
    rw [kj] at hk
    exact absent hk

theorem extract [Fintype G] (hd : compact G ≤ d) {C : Set (Finset (I × Bool))} (hc : ∀ s ∈ C, s.card ≤ 3)
    (a b : Finset (I × Bool) → G)
    (bad : ∀ s t : Row I, s.card ≤ d → t.card ≤ d → ¬ok (s ∪ t) →
      Commute (a s) (b t))
    (kill : ∀ s : Row I, s.card ≤ d → (∃ c ∈ C, c ⊆ s) → Commute (a s) (b s))
    (split : ∀ s : Row I, s.card < d → ∀ i : I, (∀ j : Bool, (i,j) ∉ s) →
      ¬Commute (a s) (b s) → ∃ j : Bool, ¬Commute (a (insert (i,j) s)) (b (insert (i,j) s)))
    (start : ∃ s : Row I, s.card ≤ budget G ∧ ok s ∧ ¬Commute (a s) (b s)) :
    Satisfiable C := by
  classical
  by_contra unsat
  unfold compact at hd
  have grow (n : ℕ) (hn : n ≤ budget G + 1) :
      ∃ (s : Row I) (D : Finset G), 2^n ≤ Nat.card (Subgroup.closure (D : Set G)) ∧ s.card ≤ budget G + n ∧
        ok s ∧ ¬Commute (a s) (b s) ∧
        ∀ t : Row I, s ⊆ t → t.card ≤ d → ∀ x ∈ D, Commute x (b t) := by
    induction n with
    | zero =>
      obtain ⟨s,hs,consistent,live⟩ := start
      exact ⟨s,∅,by rw [pow_zero]; exact Nat.card_pos,hs,consistent,live,by simp⟩
    | succ n ih =>
      obtain ⟨s,D,size,bound,good,live,comm⟩ := ih (by omega)
      have room : s.card + 3 ≤ d := by omega
      obtain ⟨r,u,sr,rb,rg,rl,su,ub,ul,conflict⟩ :=
        forkLive hc a b kill split unsat s room good live
      have growD := doubles (D : Set G) ul (comm u su ub)
      refine ⟨r,insert (a u) D,?_,by omega,rg,rl,?_⟩
      · rw [Finset.coe_insert, pow_succ]
        exact (Nat.mul_le_mul_right 2 size).trans growD
      · intro t rt tb x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact bad u t ub tb (conflict t rt)
        · exact comm t (sr.trans rt) tb x hx
  obtain ⟨_,D,size,_⟩ := grow (budget G + 1) le_rfl
  have := within_budget size
  omega

end GroupMaps.Decision.SAT
