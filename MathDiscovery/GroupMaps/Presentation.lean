import MathDiscovery.GroupMaps.Circuit

/-! Explicit presentations. Expanded word lengths count both signs.
An unused centralizer slot is the empty word, so each target uses fixed templates. -/
noncomputable section
open scoped Classical commutatorElement
namespace GroupMaps
open CommutatorNand

inductive Word (X : Type)
| atom (x : X)
| one
| mul (u v : Word X)
| inv (u : Word X)
| power (u : Word X) (m : ℕ)

namespace Word
variable {X H : Type} [Group H]

def comm (u v : Word X) : Word X := ((u.mul v).mul u.inv).mul v.inv
def eqn (u v : Word X) : Word X := u.mul v.inv

def letters : Word X → ℕ
  | atom _ => 1
  | one => 0
  | mul u v => u.letters + v.letters
  | inv u => u.letters
  | power u m => u.letters * m

def raw : Word X → FreeGroup X
  | atom x => FreeGroup.of x
  | one => 1
  | mul u v => u.raw * v.raw
  | inv u => u.raw⁻¹
  | power u m => u.raw ^ m

def val (f : X → H) : Word X → H
  | atom x => f x
  | one => 1
  | mul u v => val f u * val f v
  | inv u => (val f u)⁻¹
  | power u m => val f u ^ m

theorem eval (f : FreeGroup X →* H) (w : Word X) :
    f w.raw = val (fun x => f (FreeGroup.of x)) w := by
  induction w <;> simp [raw,val, *]

@[simp] theorem val_comm (f : X → H) (u v : Word X) :
    val f (comm u v) = ⁅val f u,val f v⁆ := rfl

@[simp] theorem val_eqn (f : X → H) (u v : Word X) :
    val f (eqn u v) = 1 ↔ val f u = val f v := by
  exact mul_inv_eq_one

end Word

namespace Network
open Word

variable {I T : Type} [Group T]
abbrev Name (I T : Type) := T ⊕ (I × Bool)
abbrev Slot (N : Network I) (T : Type) :=
  (T × T) ⊕ (I × T × Bool) ⊕ (I × Bool × Bool) ⊕ ↥N.gates ⊕ ↥N.pins

def z (I : Type) (t : T) : Word (Name I T) := atom (.inl t)
def u (T : Type) (i : I) : Word (Name I T) := atom (.inr (i,false))
def v (T : Type) (i : I) : Word (Name I T) := atom (.inr (i,true))

def law (N : Network I) (a b : T) (m : ℕ) : Slot N T → Word (Name I T)
  | .inl (s,t) => eqn (z I (s*t)) ((z I s).mul (z I t))
  | .inr (.inl (i,t,false)) => if Commute a t then comm (u T i) (z I t) else .one
  | .inr (.inl (i,t,true)) => if Commute b t then comm (v T i) (z I t) else .one
  | .inr (.inr (.inl (i,false,false))) => (u T i).power m
  | .inr (.inr (.inl (i,false,true))) => (v T i).power m
  | .inr (.inr (.inl (i,true,false))) => comm (u T i) (v T i)
  | .inr (.inr (.inl (i,true,true))) =>
      comm ((u T i).inv.mul (z I a)) ((z I b).mul (v T i).inv)
  | .inr (.inr (.inr (.inl e))) =>
      eqn (comm (u T e.val.1) ((z I b).mul (v T e.val.2.1).inv))
        (comm ((u T e.val.2.2).inv.mul (z I a)) (z I b))
  | .inr (.inr (.inr (.inr e))) =>
      comm (if e.val.2 then (u T e.val.1).inv.mul (z I a) else u T e.val.1) (z I b)

variable (N : Network I) (a b : T) (m : ℕ)

def rels : Set (FreeGroup (Name I T)) := Set.range fun j => (N.law a b m j).raw

abbrev Base := PresentedGroup (N.rels a b m)

theorem law_length (j : Slot N T) : (N.law a b m j).letters ≤ max 12 m := by
  rcases j with ⟨s,t⟩ | (⟨i,t,_|_⟩ | (⟨i,(_|_),(_|_)⟩ | (e|e))) <;>
    simp [law, u,v,z,Word.comm,eqn,letters, apply_ite Word.letters] <;>
    split_ifs <;> omega

omit [Group T] in
theorem slot_count [Finite I] [Finite T] :
    Nat.card (Slot N T) =
      Nat.card T * Nat.card T + (Nat.card I * (Nat.card T * 2) +
       (Nat.card I * 4 + (N.gates.card + N.pins.card))) := by
  simp [Slot, Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card]

def table : T →* N.Base a b m :=
  MonoidHom.mk' (fun t => PresentedGroup.of (.inl t)) (by
    intro s t
    have h := PresentedGroup.one_of_mem (rels := N.rels a b m)
      (Set.mem_range_self (f := fun j => (N.law a b m j).raw) (.inl (s,t)))
    rw [Word.eval] at h
    exact (val_eqn _ _ _).mp h)

def readPair {H : Type} (f : Name I T → H) (i : I) : H × H :=
  (f (.inr (i,false)),f (.inr (i,true)))

def assign (w : I → T × T) : Name I T → T
  | .inl t => t
  | .inr (i,false) => (w i).1
  | .inr (i,true) => (w i).2

variable {a b m}
theorem laws_iff (ha : Maximal a) (hab : ¬Commute a b) (w : I → T × T) :
    (∀ j, val (assign w) (N.law a b m j) = 1) ↔ Encoded N a b m w := by
  constructor
  · intro h
    have good (i : I) : ValidWire a b m (w i) := by
      refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
      · intro x hx
        simpa only [law, ite_eq_left hx, val_comm, u, z, val, assign,
          commutatorElement_eq_one_iff_commute] using h (.inr (.inl (i,x,false)))
      · exact commutatorElement_eq_one_iff_commute.mp (h (.inr (.inr (.inl (i,true,false)))))
      · exact commutatorElement_eq_one_iff_commute.mp (h (.inr (.inr (.inl (i,true,true)))))
      · intro x hx
        simpa only [law, ite_eq_left hx, val_comm, v, z, val, assign,
          commutatorElement_eq_one_iff_commute] using h (.inr (.inl (i,x,true)))
      · exact h (.inr (.inr (.inl (i,false,false))))
      · exact h (.inr (.inr (.inl (i,false,true))))
    refine ⟨good,?_,?_⟩
    · intro e he
      apply (gate_iff ha hab (good e.1) (good e.2.1) (good e.2.2)).mp
      exact (val_eqn _ _ _).mp (h (.inr (.inr (.inr (.inl ⟨e,he⟩)))))
    · rintro ⟨i,x⟩ hp
      apply (pin_iff ha hab (good i) x).mp
      have e := h (.inr (.inr (.inr (.inr ⟨(i,x),hp⟩))))
      cases x <;> exact commutatorElement_eq_one_iff_commute.mp e
  · rintro ⟨good,hg,hp⟩ j
    rcases j with ⟨s,t⟩ | (⟨i,t,_|_⟩ | (⟨i,(_|_),(_|_)⟩ | (e|e)))
    · exact (val_eqn _ _ _).mpr rfl
    · by_cases ht : Commute a t
      · simpa only [law, ite_eq_left ht, val_comm, u,z,val,assign,
          commutatorElement_eq_one_iff_commute] using (good i).1.1 t ht
      · simp [law,ht,val]
    · by_cases ht : Commute b t
      · simpa only [law, ite_eq_left ht, val_comm, v,z,val,assign,
          commutatorElement_eq_one_iff_commute] using (good i).2.1 t ht
      · simp [law,ht,val]
    · exact (good i).2.2.1
    · exact (good i).2.2.2
    · exact (good i).1.2.1.commutator_eq
    · exact (good i).1.2.2.commutator_eq
    · exact (val_eqn _ _ _).mpr ((gate_iff ha hab (good _) (good _) (good _)).mpr
        (hg e.val e.property))
    · rcases e with ⟨⟨i,x⟩,hx⟩
      have h := (pin_iff ha hab (good i) x).mpr (hp (i,x) hx)
      cases x <;> exact h.commutator_eq

def pinEquiv (ha : Maximal a) (hab : ¬Commute a b) :
    Pinned (N.table a b m) ≃ {w : I → T × T // Encoded N a b m w} := by
  let read (f : Pinned (N.table a b m)) := readPair (fun x => f.val (PresentedGroup.of x))
  have get (f : Pinned (N.table a b m)) (x : Name I T) :
      f.val (PresentedGroup.of x) = assign (read f) x := by
    rcases x with t | ⟨i,_|_⟩
    · exact f.property t
    · rfl
    · rfl
  have ok (f : Pinned (N.table a b m)) : Encoded N a b m (read f) := by
    apply (N.laws_iff ha hab _).mp
    intro j
    let h := f.val.comp (PresentedGroup.mk (N.rels a b m))
    have mapeq : (fun x => h (FreeGroup.of x)) = assign (read f) := funext (get f)
    rw [← mapeq, ← Word.eval]
    exact (congrArg f.val (PresentedGroup.one_of_mem (rels := N.rels a b m)
      (Set.mem_range_self j))).trans (map_one _)
  let F (f : Pinned (N.table a b m)) : {w : I → T × T // Encoded N a b m w} := ⟨read f,ok f⟩
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro f g he
    have eq : read f = read g := congrArg Subtype.val he
    exact Subtype.ext (PresentedGroup.ext fun x => by rw [get f, get g,eq])
  · rintro ⟨w,hw⟩
    have valid : ∀ r ∈ N.rels a b m, FreeGroup.lift (assign w) r = 1 := by
      rintro _ ⟨j,rfl⟩
      rw [Word.eval]
      simpa only [FreeGroup.lift_apply_of] using (N.laws_iff ha hab w).mpr hw j
    let f : Pinned (N.table a b m) :=
      ⟨PresentedGroup.toGroup valid,fun t => PresentedGroup.toGroup.of valid⟩
    exact ⟨f,Subtype.ext (funext fun i => Prod.ext
      (PresentedGroup.toGroup.of (x := .inr (i,false)) valid)
      (PresentedGroup.toGroup.of (x := .inr (i,true)) valid))⟩

theorem pins_count [Finite I] [Finite T] {c : ℕ} (ha : Maximal a) (hab : ¬Commute a b)
    (hc : Balanced a b m c) :
    Nat.card (Pinned (N.table a b m)) = c ^ Nat.card I * N.count := by
  rw [Nat.card_congr (N.pinEquiv ha hab), encoded_card N hc]

end Network
end GroupMaps
end
