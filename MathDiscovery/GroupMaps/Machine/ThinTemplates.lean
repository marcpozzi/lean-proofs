import MathDiscovery.GroupMaps.Machine.ThinNetwork

/-! Direct signed-list templates. These definitions use the supplied order
of target labels and the supplied gate and pin lists. Repeated input rows
are retained, and the only tests in a template are in the fixed group. -/
namespace GroupMaps.Machine.Thin
open Sparse

theorem Alphabet.complete {T : Type} {t : ℕ} (A : Alphabet T t) (x : T) : x ∈ A.symbols := by
  obtain ⟨e,he⟩ := A.order
  rw [he]
  exact List.mem_map.mpr ⟨e x,List.mem_finRange _,e.symm_apply_apply x⟩

theorem Alphabet.card {T : Type} {t : ℕ} (A : Alphabet T t) : Nat.card T = t := by
  obtain ⟨e,_⟩ := A.order
  exact (Nat.card_congr e).trans (Nat.card_fin _)

namespace Layout
open Network

variable {T : Type} {n t : ℕ}

/-- Generate all numbered names by an explicit recursion on a unary count. -/
def wires : (n : ℕ) → Work (List (Fin n))
  | 0 => ⟨[],1⟩
  | k+1 =>
    let r := wires k
    ⟨0 :: r.val.map Fin.succ,r.steps+k+2⟩

theorem wires_ok (n : ℕ) :
    (wires n).val = List.finRange n ∧ (wires n).steps ≤ (n+1)*(n+1) := by
  induction n with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ k ih =>
    simp only [wires,ih.1,List.finRange_succ]
    refine ⟨trivial,?_⟩
    rw [Nat.succ_mul (k+1),Nat.mul_succ (k+1)]
    omega

def flags : List Bool := [false,true]

variable (A : Alphabet T t)

def allNames (n : ℕ) : List (Name (Fin n) T) :=
  A.symbols.map Sum.inl ++ ((wires n).val ×ˢ flags).map Sum.inr

theorem allNames_len (n : ℕ) : (allNames A n).length = t + n*2 := by
  simp [allNames,flags,(wires_ok n).1,A.len,List.length_product]

theorem allNames_mem (x : Name (Fin n) T) : x ∈ allNames A n := by
  rcases x with x|⟨i,_|_⟩ <;> simp [allNames,flags,(wires_ok n).1,A.complete]

def allOrder [Finite T] (n : ℕ) : Alphabet (Name (Fin n) T) (allNames A n).length := by
  let l := allNames A n
  refine ⟨l,?_⟩
  have h : Function.Bijective l.get := by
    apply (Nat.bijective_iff_surjective_and_card _).mpr
    refine ⟨fun x => List.mem_iff_get.mp (allNames_mem A x),?_⟩
    simp [l,allNames_len,Nat.card_sum,A.card]
  let e := Equiv.ofBijective l.get h
  refine ⟨e.symm,?_⟩
  change l = (List.finRange l.length).map l.get
  rw [← List.ofFn_eq_map,List.ofFn_get]

variable (L : Layout n)

def gates' : List (↥L.network.gates) :=
  L.gates.attach.map fun e => ⟨e.val,List.mem_toFinset.mpr e.property⟩

def pins' : List (↥L.network.pins) :=
  L.pins.attach.map fun e => ⟨e.val,List.mem_toFinset.mpr e.property⟩

theorem gate_mem (e : ↥L.network.gates) : e ∈ L.gates' :=
  List.mem_map.mpr ⟨⟨e.val,List.mem_toFinset.mp e.property⟩,List.mem_attach _ _,rfl⟩

theorem pin_mem (e : ↥L.network.pins) : e ∈ L.pins' :=
  List.mem_map.mpr ⟨⟨e.val,List.mem_toFinset.mp e.property⟩,List.mem_attach _ _,rfl⟩

def slots : List (Slot L.network T) :=
  let is := (wires n).val
  (A.symbols ×ˢ A.symbols).map Sum.inl ++
  (is ×ˢ (A.symbols ×ˢ flags)).map (fun x => .inr (.inl x)) ++
  (is ×ˢ (flags ×ˢ flags)).map (fun x => .inr (.inr (.inl x))) ++
  L.gates'.map (fun x => .inr (.inr (.inr (.inl x)))) ++
  L.pins'.map (fun x => .inr (.inr (.inr (.inr x))))

def lengthBound (t n g p : ℕ) := t*t+n*(t*2)+n*4+g+p

theorem slots_len : (L.slots A).length = lengthBound t n L.gates.length L.pins.length := by
  simp [slots,lengthBound,flags,gates',pins',(wires_ok n).1,A.len,List.length_product,Nat.add_assoc]

theorem slots_mem (z : Slot L.network T) : z ∈ L.slots A := by
  rcases z with ⟨s,r⟩ | (⟨i,r,_|_⟩ | (⟨i,(_|_),(_|_)⟩ | (e|e))) <;>
    simp [slots,flags,(wires_ok n).1,A.complete,L.gate_mem,L.pin_mem]

variable [Group T] [DecidableEq T]

private def c (x : T) (b : Bool) : Name (Fin n) T × Bool := (.inl x,b)
private def u (i : Fin n) (b : Bool) : Name (Fin n) T × Bool := (.inr (i,false),b)
private def v (i : Fin n) (b : Bool) : Name (Fin n) T × Bool := (.inr (i,true),b)

def template (a b : T) (m : ℕ) : Slot L.network T → Sparse.Word (Name (Fin n) T)
  | .inl (s,r) => [c (s*r) true,c r false,c s false]
  | .inr (.inl (i,r,false)) =>
      if a*r = r*a then [u i true,c r true,u i false,c r false] else []
  | .inr (.inl (i,r,true)) =>
      if b*r = r*b then [v i true,c r true,v i false,c r false] else []
  | .inr (.inr (.inl (i,false,false))) => List.replicate m (u i true)
  | .inr (.inr (.inl (i,false,true))) => List.replicate m (v i true)
  | .inr (.inr (.inl (i,true,false))) => [u i true,v i true,u i false,v i false]
  | .inr (.inr (.inl (i,true,true))) =>
      [u i false,c a true,c b true,v i false,c a false,u i true,v i true,c b false]
  | .inr (.inr (.inr (.inl e))) =>
      let i := e.val.1
      let j := e.val.2.1
      let k := e.val.2.2
      [u i true,c b true,v j false,u i false,v j true,c b false,
       c b true,u k false,c a true,c b false,c a false,u k true]
  | .inr (.inr (.inr (.inr e))) =>
      let i := e.val.1
      if e.val.2 then [u i false,c a true,c b true,c a false,u i true,c b false]
      else [u i true,c b true,u i false,c b false]

private theorem reps {X : Type} (x : X) (m : ℕ) :
    List.replicate m x = (List.replicate m [x]).flatten := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ,List.replicate_succ,List.flatten_cons,← ih]; rfl

theorem template_ok (a b : T) (m : ℕ) (z : Slot L.network T) :
    L.template a b m z = (L.network.law a b m z).expand := by
  rcases z with ⟨s,r⟩ | (⟨i,r,_|_⟩ | (⟨i,(_|_),(_|_)⟩ | (e|e)))
  · rfl
  · by_cases h : Commute a r
    · rw [template,law,ite_eq_left h.eq,ite_eq_left h]; rfl
    · rw [template,law,ite_eq_right (show a*r ≠ r*a from h),ite_eq_right h]; rfl
  · by_cases h : Commute b r
    · rw [template,law,ite_eq_left h.eq,ite_eq_left h]; rfl
    · rw [template,law,ite_eq_right (show b*r ≠ r*b from h),ite_eq_right h]; rfl
  · exact reps _ _
  · exact reps _ _
  · rfl
  · rfl
  · rfl
  · rcases e with ⟨⟨i,_|_⟩,_⟩ <;> rfl

def marked (S : Finset T) := A.symbols.filter (fun x => decide (x ∈ S))

def raw (a b : T) (m : ℕ) (S : Finset T) : Pres (Name (Fin n) T) :=
  (L.slots A).map (L.template a b m) ++
    (marked A S).map (fun x => [c x true])

theorem raw_ok (a b : T) (m : ℕ) (S : Finset T) :
    rels (L.raw A a b m S) = L.network.queryRels a b m S := by
  ext r
  simp only [Sparse.rels,Set.mem_image,Set.mem_ofPred_eq,raw,List.mem_append]
  constructor
  · rintro ⟨w,hw,rfl⟩
    rcases hw with hl|hr
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hl
      exact Or.inl ⟨z,by rw [template_ok,Word.expand_eval]⟩
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
      exact Or.inr ⟨x,of_decide_eq_true (List.mem_filter.mp hx).2,by simp [c,sign]⟩
  · rintro (⟨z,rfl⟩|⟨x,hx,rfl⟩)
    · exact ⟨_,Or.inl (List.mem_map.mpr ⟨z,L.slots_mem A z,rfl⟩),
        by rw [template_ok,Word.expand_eval]⟩
    · exact ⟨_,Or.inr (List.mem_map.mpr ⟨x,List.mem_filter.mpr
        ⟨A.complete x,decide_eq_true hx⟩,rfl⟩),by simp [c,sign]⟩

theorem raw_len (a b : T) (m : ℕ) (S : Finset T) :
    (L.raw A a b m S).length ≤ lengthBound t n L.gates.length L.pins.length + t := by
  have h : (marked A S).length ≤ t :=
    (List.length_filter_le _ _).trans_eq A.len
  simpa only [raw,List.length_append,List.length_map,slots_len] using
    Nat.add_le_add_left h (lengthBound t n L.gates.length L.pins.length)

theorem raw_width (a b : T) (m : ℕ) (S : Finset T) (w : Sparse.Word (Name (Fin n) T))
    (hw : w ∈ L.raw A a b m S) : w.length ≤ max 12 m := by
  rcases List.mem_append.mp hw with h|h
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    rw [template_ok,Word.expand_length]
    exact L.network.law_length a b m z
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    simp

theorem slot_bound : lengthBound t n L.gates.length L.pins.length ≤
    t*t+(L.mass*(t*2)+(L.mass*4+L.mass)) := by
  unfold lengthBound mass
  have h := Nat.mul_le_mul_right (t*2) (show n ≤ n+L.gates.length+L.pins.length by omega)
  omega

theorem raw_size [Finite T] [Fintype (Name (Fin n) T)] (a b : T) (m : ℕ) (S : Finset T) :
    size (L.raw A a b m S) ≤ Network.bound t m L.mass := by
  have h := (L.raw_len A a b m S).trans (Nat.add_le_add_right (L.slot_bound (t:=t)) t)
  have hv := letter_bound _ _ (L.raw_width A a b m S)
  have hg := Nat.mul_le_mul_right (max 12 m) h
  unfold size letters Network.bound
  rw [Network.alphabet,Nat.card_fin,A.card,Nat.mul_add,Nat.mul_one]
  have he : n ≤ L.mass := by unfold mass; omega
  omega

end Layout

end GroupMaps.Machine.Thin
