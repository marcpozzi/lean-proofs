module
public import MathDiscovery.GroupMaps.Decision.SATPres
public import MathDiscovery.GroupMaps.Decision.SATYes
public import MathDiscovery.GroupMaps.Decision.SATNo

@[expose] public section
/-! Both finite-presentation decision reductions. Clauses are forbidden
sets of at most three variable-value pairs. A positive literal i has falsifying
pair (i,false), and a negative literal i has falsifying pair (i,true). -/
namespace GroupMaps.Decision.SAT
variable {I A G : Type} [DecidableEq I] [Group A] [Group G] [Fintype G] {C : Set (Row I)} {d : ℕ}

theorem unsat_abelian (hd : compact G ≤ d) (hc : ∀ s ∈ C, s.card ≤ 3) (h : ¬ Satisfiable C)
    (φ : P A d C →* G) (x y : P A d C) : Commute (φ x) (φ y) := by
  obtain ⟨f,hf,he⟩ := readout φ
  apply extend_commute _ (generate A d C) φ
  rintro _ ⟨s,hs,a,rfl⟩
  apply Commute.symm
  apply extend_commute _ (generate A d C) φ
  rintro _ ⟨t,ht,b,rfl⟩
  rw [he,he]
  exact forced hd hc h hf t s ht hs b a

/-- A surjection exists exactly when there is a satisfying assignment. -/
theorem epi_iff (hd : compact G ≤ d) (hn : ∃ a b : G, a*b ≠ b*a) (hc : ∀ s ∈ C, s.card ≤ 3) :
    Satisfiable C ↔ ∃ φ : P G d C →* G, Function.Surjective φ := by
  constructor
  · intro h
    obtain ⟨f,hf,he⟩ := yes d (MonoidHom.id G) h
    obtain ⟨φ,hφ⟩ := present hf
    exact ⟨φ, fun a => ⟨gen G d C ∅ (by simp) a, (hφ _ _ _).trans (he a)⟩⟩
  · rintro ⟨φ,onto⟩
    by_contra h
    obtain ⟨a,b,nc⟩ := hn
    obtain ⟨x,rfl⟩ := onto a
    obtain ⟨y,rfl⟩ := onto b
    exact nc (unsat_abelian hd hc h φ x y)

/-- For any nontrivial perfect subgroup used as labels, every negative
instance has only the trivial homomorphism. -/
theorem nontrivial_iff (hd : compact G ≤ d) (K : Subgroup G) (hk : K ≠ ⊥) [Group.IsPerfect ↥K]
    (hc : ∀ s ∈ C, s.card ≤ 3) :
    Satisfiable C ↔ ∃ φ : P ↥K d C →* G, φ ≠ 1 := by
  constructor
  · intro h
    obtain ⟨f,hf,he⟩ := yes d K.subtype h
    obtain ⟨φ,hφ⟩ := present hf
    obtain ⟨k,hk'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hk
    refine ⟨φ,fun h1 => hk' (K.subtype_injective ?_)⟩
    rw [← he k, ← hφ ∅ (by simp) k,h1,map_one]
    rfl
  · rintro ⟨φ,hφ⟩
    by_contra h
    obtain ⟨f,hf,he⟩ := readout φ
    apply hφ
    apply MonoidHom.ext
    intro x
    change φ x = 1
    have hx : x ∈ Subgroup.closure {u | ∃ (s : Row I) (hs : s.card ≤ d) (a : ↥K),
        gen ↥K d C s hs a = u} := by rw [generate]; trivial
    induction hx using Subgroup.closure_induction with
    | mem u hu =>
      obtain ⟨s,hs,a,rfl⟩ := hu
      rw [he]
      exact trivial_of_commuting (f s) (hf.mul s hs) (forced hd hc h hf s s hs hs) a
    | one => exact map_one _
    | mul u v _ _ hu hv => rw [map_mul,hu,hv,one_mul]
    | inv u _ hu => rw [map_inv,hu,inv_one]

theorem nonsolvable_reduction (G : Type) [Group G] [Fintype G] (hd : compact G ≤ d)
    (hn : ¬ Group.IsSolvable G) :
    ∃ K : Subgroup G, K ≠ ⊥ ∧ Group.IsPerfect ↥K ∧
      ∀ (I : Type) [DecidableEq I] [Finite I] (C : Set (Row I)), (∀ s ∈ C, s.card ≤ 3) →
        (relators ↥K d C).Finite ∧
        (Satisfiable C ↔ ∃ φ : P ↥K d C →* G, φ ≠ 1) := by
  have existsPerfect : ∃ K : Subgroup G, K ≠ ⊥ ∧ Group.IsPerfect ↥K := by
    by_contra h
    apply hn
    apply Group.isSolvable_iff_commutator_lt.mpr
    intro K hK
    exact (Subgroup.commutator_le_self K).lt_of_ne
      (fun he => h ⟨K, hK, Subgroup.isPerfect_iff.mpr he⟩)
  obtain ⟨K,hk,hp⟩ := existsPerfect
  let _ : Group.IsPerfect ↥K := hp
  exact ⟨K,hk,hp,fun _ _ _ C hc => ⟨relators_finite _ _ C, nontrivial_iff hd K hk hc⟩⟩

end GroupMaps.Decision.SAT
