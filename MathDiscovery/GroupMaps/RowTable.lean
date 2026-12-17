import MathDiscovery.GroupMaps.Sparse
import Mathlib.GroupTheory.Index

/-! Precomputation for an abelian row solver. The table depends only on G.
A representative is a finite expression in the images present in one row.
No search over the subgroup of full assignments is used. -/
namespace GroupMaps.Row

inductive Expr (G : Type)
  | unit
  | letter (b : G)
  | mul (u v : Expr G)
  | inv (u : Expr G)

variable {G V : Type} [Group G] [Group V]

def Expr.run (r : G → V) : Expr G → V
  | .unit => 1
  | .letter b => r b
  | .mul u v => u.run r * v.run r
  | .inv u => (u.run r)⁻¹

def Valid (C : Finset G) (b : G) (w : Expr G) : Prop :=
  ∀ (U : Type) [Group U] (K : Subgroup U) (f : U →* G) (r : G → U),
    (∀ y ∈ C, r y ∈ K ∧ f (r y) = y) → w.run r ∈ K ∧ f (w.run r) = b

theorem word_exists (C : Finset G) (b : G) (h : b ∈ Subgroup.closure (C : Set G)) :
    ∃ w, Valid C b w := by
  induction h using Subgroup.closure_induction with
  | mem y hy => exact ⟨.letter y,fun _ _ _ _ _ hr => hr y hy⟩
  | one => exact ⟨.unit,fun _ _ K f _ _ => ⟨K.one_mem,map_one f⟩⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    refine ⟨.mul u v,?_⟩
    intro U _ K f r hr
    obtain ⟨um,uf⟩ := hu U K f r hr
    obtain ⟨vm,vf⟩ := hv U K f r hr
    exact ⟨K.mul_mem um vm,by rw [Expr.run,map_mul,uf,vf]⟩
  | inv x _ hx =>
    obtain ⟨u,hu⟩ := hx
    refine ⟨.inv u,?_⟩
    intro U _ K f r hr
    obtain ⟨um,uf⟩ := hu U K f r hr
    exact ⟨K.inv_mem um,by rw [Expr.run,map_inv,uf]⟩

structure Table (G : Type) [Group G] where
  letters : Finset G → List G
  mem : ∀ C y, y ∈ letters C ↔ y ∈ Subgroup.closure (C : Set G)
  distinct : ∀ C, (letters C).Nodup
  expr : Finset G → G → Expr G
  valid : ∀ (C : Finset G) y, y ∈ Subgroup.closure (C : Set G) → Valid C y (expr C y)

theorem precompute (G : Type) [Group G] [Finite G] : Nonempty (Table G) := by
  classical
  let F := fun C : Finset G => (Set.toFinite (Subgroup.closure (C : Set G) : Set G)).toFinset
  refine ⟨⟨fun C => (F C).toList,by simp [F],fun C => Finset.nodup_toList _,
    fun C y => if h : y ∈ Subgroup.closure (C : Set G) then (word_exists C y h).choose
               else .unit, ?_⟩⟩
  intro C y h
  rw [dite_eq_left h]
  exact (word_exists C y h).choose_spec

def span (L : List V) := Subgroup.closure {x | x ∈ L}

variable [DecidableEq G] (f : V →* G)

def pick (b : G) : List V → V
  | [] => 1
  | x :: L => if f x = b then x else pick b L

def codes (L : List V) := (L.map f).toFinset

theorem pick_ok (L : List V) (b : G) (h : b ∈ codes f L) :
    pick f b L ∈ span L ∧ f (pick f b L) = b := by
  suffices pick f b L ∈ L ∧ f (pick f b L) = b from
    ⟨Subgroup.subset_closure this.1,this.2⟩
  induction L with
  | nil => simp [codes] at h
  | cons x L ih =>
    rw [pick]
    split
    · exact ⟨by simp,by assumption⟩
    · rename_i he
      have h' : b ∈ codes f L := by simpa [codes,Ne.symm he] using h
      exact ⟨List.mem_cons_of_mem _ (ih h').1,(ih h').2⟩

variable (T : Table G) (L : List V)

def rep (b : G) := (T.expr (codes f L) b).run (fun y => pick f y L)
def vals := T.letters (codes f L)

theorem section_ok {b : G} (h : b ∈ vals f T L) :
    rep f T L b ∈ span L ∧ f (rep f T L b) = b :=
  T.valid _ _ ((T.mem _ _).mp h) V (span L) f _ (pick_ok f L)

theorem values_iff (b : G) : b ∈ vals f T L ↔ b ∈ (span L).map f := by
  refine ⟨fun h => ⟨_,section_ok f T L h⟩,?_⟩
  rintro ⟨x,hx,rfl⟩
  apply (T.mem _ _).mpr
  have h : span L ≤ (Subgroup.closure (codes f L : Set G)).comap f := by
    apply (Subgroup.closure_le _).mpr
    exact fun a ha => Subgroup.subset_closure
      (show f a ∈ codes f L from List.mem_toFinset.mpr (List.mem_map_of_mem ha))
  exact h hx

theorem length_vals [Finite G] :
    (vals f T L).length = Nat.card ((span L).map f) := by
  classical
  let _ := Fintype.ofFinite G
  let K := (span L).map f
  have he : (vals f T L).toFinset = (K : Set G).toFinset := by
    ext b
    rw [List.mem_toFinset, Set.mem_toFinset]
    exact values_iff f T L b
  have hd : (vals f T L).Nodup := T.distinct _
  rw [← List.toFinset_card_of_nodup hd,he,Set.toFinset_card]
  exact (Nat.card_eq_fintype_card (α := ↥(K : Set G))).symm

end GroupMaps.Row
