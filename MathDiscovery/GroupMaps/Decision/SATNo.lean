module
public import MathDiscovery.GroupMaps.Decision.Live
public import MathDiscovery.GroupMaps.Decision.MinUnion

@[expose] public section
namespace GroupMaps.Decision.SAT

variable {I G A : Type} [DecidableEq I] [Group A] [Group G] [Fintype G]
  {C : Set (Row I)} {f : Row I → A → G}

/-- An unsatisfiable instance forces all generator images to commute.
The proof only needs the four commutator constraints. -/
theorem forced {d : ℕ} (hd : compact G ≤ d) (hc : ∀ s ∈ C, s.card ≤ 3) (h : ¬ Satisfiable C)
    (hf : Laws (d) C f) (s t : Row I) (hs : s.card ≤ d) (ht : t.card ≤ d)
    (a b : A) : Commute (f s a) (f t b) := by
  by_contra hn
  let x (u : Row I) := f u a
  let y (u : Row I) := f u b
  have hered : ∀ {u v : Row I}, u ⊆ v → ok v → ok u := by
    rintro u v hsub ⟨z,hz⟩
    exact ⟨z, fun w hw => hz w (hsub hw)⟩
  have bad : ∀ u v : Row I, u.card ≤ d → v.card ≤ d →
      ¬ok (u ∪ v) → Commute (x u) (y v) :=
    fun u v hu hv hp => commutatorElement_eq_one_iff_commute.mp (hf.bad u v hu hv hp a b)
  have small : budget G < d := by unfold compact at hd; omega
  have start := minUnion hered small x y bad (by
    intro i j u v hi hj hu hv eq
    rw [← commutatorElement_eq_one_iff_commute, ← commutatorElement_eq_one_iff_commute]
    exact iff_of_eq (congrArg (· = 1) (hf.same i j u v hi hj hu hv eq a b)))
    ⟨s,t,hs,ht,hn⟩
  apply h
  refine extract hd hc x y bad (fun u hu hp =>
      commutatorElement_eq_one_iff_commute.mp (hf.kill u hu hp a b)) ?_ start
  intro u hu i fresh live
  by_contra! dead
  apply live
  apply commutatorElement_eq_one_iff_commute.mp
  exact (hf.split u hu i fresh a b).trans (by
    rw [commutatorElement_eq_one_iff_commute.mpr (show Commute
      (f (insert (i,false) u) a) (f (insert (i,false) u) b) from dead false),
      commutatorElement_eq_one_iff_commute.mpr (show Commute
      (f (insert (i,true) u) a) (f (insert (i,true) u) b) from dead true), one_mul])

variable {P : Type} [Group P]
omit [Fintype G] in
theorem extend_commute (k : Set P) (hk : Subgroup.closure k = ⊤)
    (φ : P →* G) (g : G) (base : ∀ x ∈ k, Commute (φ x) g) (x : P) : Commute (φ x) g := by
  have hx : x ∈ Subgroup.closure k := hk.symm ▸ Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem u hu => exact base u hu
  | one => rw [map_one]; exact Commute.one_left _
  | mul u v _ _ hu hv => rw [map_mul]; exact hu.mul_left hv
  | inv u _ hu => rw [map_inv]; exact hu.inv_left
end GroupMaps.Decision.SAT
