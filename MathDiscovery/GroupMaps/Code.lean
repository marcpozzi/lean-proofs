import MathDiscovery.GroupMaps.Literal

/-! A self-delimiting generator count and a list of delimited signed words.
The generator indices are unary. Explicit generators make the cost polynomial. -/
namespace GroupMaps.Code
open Sparse
abbrev Bits := List Bool
abbrev Packet := (n : ℕ) × Pres (Fin n)

def unary : ℕ → Bits
  | 0 => [false]
  | n+1 => true :: unary n

def readNum : Bits → Option (ℕ × Bits)
  | [] => none
  | false :: t => some (0,t)
  | true :: t => (readNum t).map (fun (n,r) => (n+1,r))

theorem num (n : ℕ) (t : Bits) : readNum (unary n ++ t) = some (n,t) := by
  induction n <;> simp [unary,readNum, *]

@[simp] theorem len (n : ℕ) : (unary n).length = n+1 := by
  induction n <;> simp [unary, *]

variable {n : ℕ}

def word : Sparse.Word (Fin n) → Bits
  | [] => [false]
  | (i,b) :: w => true :: b :: (unary i.val ++ word w)

def readWord (n : ℕ) : ℕ → Bits → Option (Sparse.Word (Fin n) × Bits)
  | 0, _ => none
  | _+1, false :: t => some ([],t)
  | k+1, true :: b :: t => do
    let (i,r) ← readNum t
    if h : i < n then
      let (w,u) ← readWord n k r
      some ((⟨i,h⟩,b)::w,u)
    else none
  | _+1, _ => none

theorem read_word (w : Sparse.Word (Fin n)) (t : Bits) (k : ℕ) (hk : w.length < k) :
    readWord n k (word w ++ t) = some (w,t) := by
  induction w generalizing k with
  | nil => cases k with
    | zero => omega
    | succ => rfl
  | cons l w ih =>
    rcases l with ⟨i,b⟩
    cases k with
    | zero => omega
    | succ k =>
      rw [List.length_cons] at hk
      simp [word,readWord,num,i.isLt,ih k (by omega)]

theorem word_cost (w : Sparse.Word (Fin n)) :
    w.length + 1 ≤ (word w).length ∧ (word w).length ≤ 1 + w.length * (n+3) := by
  induction w with
  | nil => simp [word]
  | cons l w ih =>
    rcases l with ⟨i,b⟩
    simp only [word,List.length_cons,List.length_append,len,Nat.add_mul,one_mul]
    omega

def payload (P : Pres (Fin n)) := P.flatMap word

def readPres (n : ℕ) : ℕ → Bits → Option (Pres (Fin n))
  | _, [] => some []
  | 0, _ :: _ => none
  | k+1, b :: t => do
    let (w,r) ← readWord n (k+1) (b::t)
    let P ← readPres n k r
    some (w::P)

theorem payload_cost (P : Pres (Fin n)) :
    P.length + letters P ≤ (payload P).length ∧
    (payload P).length ≤ P.length + letters P * (n+3) := by
  induction P with
  | nil => simp [letters,payload]
  | cons w P ih =>
    have hh := word_cost w
    have eq : payload (w :: P) = word w ++ payload P := by simp [payload]
    have h : letters (w :: P) = w.length + letters P := by simp [letters]
    rw [h,eq,List.length_append,List.length_cons,Nat.add_mul]
    omega

theorem read_pres (P : Pres (Fin n)) (k : ℕ) (hk : (payload P).length ≤ k) :
    readPres n k (payload P) = some P := by
  induction P generalizing k with
  | nil => cases k <;> rfl
  | cons w P ih =>
    have eq : payload (w :: P) = word w ++ payload P := by simp [payload]
    rw [eq,List.length_append] at hk
    have hh := (word_cost w).1
    cases k with
    | zero => omega
    | succ k =>
      have a := read_word w (payload P) (k+1) (by omega)
      have b := ih k (by omega)
      rw [eq]
      generalize he : word w ++ payload P = z at a ⊢
      cases z with
      | nil => have h := congrArg List.length he; rw [List.length_append,List.length_nil] at h; omega
      | cons => simp [readPres,a,b]

def pack (D : Packet) : Bits := unary D.1 ++ payload D.2

def parse (s : Bits) : Option Packet := do
  let (n,r) ← readNum s
  let P ← readPres n r.length r
  some ⟨n,P⟩

theorem roundtrip (D : Packet) : parse (pack D) = some D := by
  obtain ⟨n,P⟩ := D
  simp [parse,pack,num,read_pres P _ le_rfl]

theorem bounds (P : Pres (Fin n)) :
    size P ≤ (pack ⟨n,P⟩).length ∧
    (pack ⟨n,P⟩).length ≤ (size P + 1) * (size P + 3) := by
  have h := payload_cost P
  simp only [pack,List.length_append,len,size,Fintype.card_fin]
  constructor
  · omega
  · have h1 := Nat.mul_le_mul_left (letters P) (show n+3 ≤ n + P.length + letters P + 3 by omega)
    have h2 := Nat.mul_le_mul_left (n + P.length + 1)
      (show 1 ≤ n + P.length + letters P + 3 by omega)
    rw [Nat.mul_one] at h2
    rw [show n + P.length + letters P + 1 = n + P.length + 1 + letters P by omega, Nat.add_mul]
    omega

end GroupMaps.Code

namespace GroupMaps.Code
open Sparse

variable {X Y : Type} (e : X ≃ Y) (P : Pres X)

theorem reindex : Same P (P.map (rename e)) := by
  have back {G : Type} [Group G] (g : X → G) (h : Sat P g) :
      Sat (P.map (rename e)) (g ∘ e.symm) := by
    rw [sat_rename]
    simpa [Function.comp_def] using h
  constructor
  · intro G _
    let F : Solutions G P ≃ Solutions G (P.map (rename e)) := {
      toFun := fun x => ⟨x.val ∘ e.symm,back _ x.property⟩
      invFun := fun y => ⟨y.val ∘ e,(sat_rename _ _ _).mp y.property⟩
      left_inv := fun x => Subtype.ext (by funext i; simp)
      right_inv := fun y => Subtype.ext (by funext i; simp) }
    refine ⟨F,fun s => ?_⟩
    change image s.val = image (s.val ∘ e.symm)
    simp [image,Set.range_comp]
  · let A := PresentedGroup (rels P)
    let B := PresentedGroup (rels (P.map (rename e)))
    let a : X → A := PresentedGroup.of
    let b : Y → B := PresentedGroup.of
    have ha : Sat P a := (asSolution P A (MonoidHom.id _)).property
    have hb : Sat (P.map (rename e)) b := (asSolution _ B (MonoidHom.id _)).property
    let F : A →* B := PresentedGroup.toGroup (lift_sat ((sat_rename _ _ _).mp hb))
    let D : B →* A := PresentedGroup.toGroup (lift_sat (back a ha))
    have hf (x : X) : F (a x) = b (e x) := PresentedGroup.toGroup.of _
    have hd (y : Y) : D (b y) = a (e.symm y) := PresentedGroup.toGroup.of _
    refine ⟨F.toMulEquiv D (PresentedGroup.ext ?_) (PresentedGroup.ext ?_)⟩
    · intro x
      change D (F (a x)) = a x
      rw [hf,hd,e.symm_apply_apply]
    · intro y
      change F (D (b y)) = b y
      rw [hd,hf,e.apply_symm_apply]

theorem reindex_size [Fintype X] [Fintype Y] : size (P.map (rename e)) = size P := by
  have h : List.length ∘ rename e = List.length := by funext w; simp [rename]
  simp [size,letters,List.length_flatten,h,Fintype.card_congr e]

theorem reindex_three [BEq X] [LawfulBEq X] [DecidableEq Y]
    (hs : Short P) (ho : ∀ x, occ P x ≤ 3) :
    Short (P.map (rename e)) ∧ ∀ y, occ (P.map (rename e)) y ≤ 3 := by
  constructor
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    simpa [rename] using hs w hw
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    have h (w : Sparse.Word X) : (names (rename e w)).count (e x) = (names w).count x := by
      induction w with
      | nil => simp [names,rename]
      | cons a w ih =>
        change ((e a.1) :: names (rename e w)).count (e x) = (a.1 :: names w).count x
        rw [List.count_cons,List.count_cons,ih]
        have he : (e a.1 == e x) = (a.1 == x) := by
          exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,beq_iff_eq,e.injective.eq_iff])
        rw [he]
    have he : (P.map (rename e)).flatten = rename e P.flatten := by
      unfold rename
      rw [List.map_flatten]
    rw [occ,he,h]
    exact ho x

end GroupMaps.Code
