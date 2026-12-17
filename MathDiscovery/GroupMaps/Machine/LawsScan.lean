import MathDiscovery.GroupMaps.Machine.LawsWords

namespace GroupMaps.Machine.Laws
open Sparse Code Decision Decision.SAT
open scoped commutatorElement
variable {n d k : ℕ} {A : Type}

open Thin (Work)
variable {B : Type}

/-- List product, charging each mapped and appended cell. -/
def cart (ys : List B) : List A → Work (List (A × B))
  | [] => ⟨[],1⟩
  | x::xs =>
    let t := cart ys xs
    ⟨ys.map (Prod.mk x) ++ t.val,2*ys.length+3+t.steps⟩

theorem cart_ok (ys : List B) (xs : List A) :
    (cart ys xs).val = xs ×ˢ ys ∧
    (cart ys xs).steps = xs.length*(2*ys.length+3)+1 := by
  induction xs with
  | nil => simp [cart]
  | cons x xs ih =>
    rw [cart,List.length_cons,Nat.succ_mul xs.length]
    exact ⟨by simp [ih.1],by dsimp; rw [ih.2]; omega⟩

def cross (x : Work (List A)) (y : Work (List B)) : Work (List (A × B)) :=
  let t := cart y.val x.val
  ⟨t.val,t.steps+x.steps+y.steps+1⟩

def pairCost (x y : ℕ) := x * (2*y+3) + 1 + x + y + 1

structure Table (l : List A) (t : Work (List A)) (b : ℕ) : Prop where
  out : t.val = l
  time : t.steps ≤ b
  count : l.length ≤ b

theorem Table.product {xs : List A} {ys : List B} {u : Work (List A)} {v : Work (List B)}
    {a b : ℕ} (h : Table xs u a) (g : Table ys v b) :
    Table (xs ×ˢ ys) (cross u v) (pairCost a b) := by
  constructor
  · exact (cart_ok v.val u.val).1.trans (by rw [h.out,g.out])
  · change (cart v.val u.val).steps + u.steps + v.steps + 1 ≤ _
    rw [(cart_ok ..).2,h.out,g.out]
    have := h.count
    have := g.count
    have := h.time
    have := g.time
    unfold pairCost
    gcongr
  · rw [List.length_product]
    exact (Nat.mul_le_mul h.count (g.count.trans (show b ≤ 2*b+3 by omega))).trans
      (by unfold pairCost; omega)

def slotCost (n : ℕ) := 12*n+4

/-- Slots allocate a finRange, pair its entries with two signs, then wrap
them in some. Fixed depth operations on a bounded row cost one row tick. -/
def rowTable (n : ℕ) : (d : ℕ) → Work (List (R n d))
  | 0 => ⟨[⟨∅,by simp⟩],1⟩
  | d+1 =>
    let t := cross (rowTable n d) ⟨slots n,slotCost n⟩
    ⟨t.val.map grow,t.steps+t.val.length+1⟩

def rowCost (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => 2 * pairCost (rowCost n d) (slotCost n) + 1

theorem rowTable_ok (n d : ℕ) : Table (rows n d) (rowTable n d) (rowCost n d) := by
  induction d with
  | zero => exact ⟨rfl,le_rfl,le_rfl⟩
  | succ d ih =>
    have slots_ok : Table (slots n) ⟨slots n,slotCost n⟩ (slotCost n) :=
      ⟨rfl,le_rfl,by simp [slots,slotCost,List.length_product]; omega⟩
    obtain ⟨a,b,c⟩ := ih.product slots_ok
    rw [rowTable,rows,rowCost]
    constructor
    · exact congrArg (List.map grow) a
    · simp only [a]; omega
    · rw [List.length_map]; omega

def fixed (e : Thin.Alphabet A k) : Work (List A) := ⟨e.symbols,1⟩
theorem fixed_ok (e : Thin.Alphabet A k) : Table e.symbols (fixed e) (k+1) :=
  ⟨rfl,by simp [fixed],by rw [e.len]; omega⟩

def sweep (e : Thin.Alphabet A k) (t : Work (List (R n d))) : Work (List (Probe n A d)) :=
  cross t (cross t (cross t (cross t (cross (fixed e) (cross (fixed e)
    ⟨none :: (List.finRange n).map some,3*n+3⟩)))))

def sweepCost (n k d : ℕ) :=
  let r := rowCost n d
  pairCost r (pairCost r (pairCost r (pairCost r (pairCost (k+1) (pairCost (k+1) (3*n+3))))))

theorem sweep_ok (e : Thin.Alphabet A k) (n d : ℕ) :
    Table (probes (rows n d) e) (sweep e (rowTable n d)) (sweepCost n k d) := by
  have t := rowTable_ok n d
  have l := fixed_ok e
  have h : Table (none :: (List.finRange n).map some)
      ⟨none :: (List.finRange n).map some,3*n+3⟩ (3*n+3) :=
    ⟨rfl,le_rfl,by simp; omega⟩
  exact t.product (t.product (t.product (t.product (l.product (l.product h)))))

def unique [DecidableEq A] : List A → Work (List A)
  | [] => ⟨[],1⟩
  | x::xs =>
    let t := unique xs
    ⟨if x ∈ t.val then t.val else x :: t.val,t.steps+t.val.length+2⟩

def uniqueCost (b : ℕ) := b*(b+2)+1

theorem unique_ok [DecidableEq A] (l : List A) :
    (unique l).val = l.dedup ∧ (unique l).steps ≤ uniqueCost l.length := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs ih =>
    obtain ⟨he,ht⟩ := ih
    have hh := (List.dedup_sublist xs).length_le
    rw [unique]
    simp only [he,List.dedup_cons',List.length_cons]
    unfold uniqueCost at *
    rw [Nat.succ_mul xs.length,Nat.mul_add _ (xs.length+2) 1]
    simp only [Nat.mul_one]
    exact ⟨trivial,by omega⟩

def dictionary [DecidableEq A] (e : Thin.Alphabet A k) (n d : ℕ) : Work (List (X n A d)) :=
  let q := cross (rowTable n d) (fixed e)
  let u := unique q.val
  ⟨u.val,q.steps+u.steps+1⟩

def dictCost (n k d : ℕ) :=
  let b := pairCost (rowCost n d) (k+1)
  b + uniqueCost b + 1

theorem dictionary_ok [DecidableEq A] (e : Thin.Alphabet A k) (n d : ℕ) :
    (dictionary e n d).val = (listing e n d).dedup ∧
    (dictionary e n d).steps ≤ dictCost n k d := by
  obtain ⟨h,g,i⟩ := (rowTable_ok n d).product (fixed_ok e)
  obtain ⟨a,b⟩ := unique_ok (cross (rowTable n d) (fixed e)).val
  rw [← h] at i
  exact ⟨a.trans (congrArg _ h),Nat.succ_le_succ (Nat.add_le_add g (b.trans
    (by unfold uniqueCost; gcongr)))⟩

def lettersOrder [DecidableEq A] (e : Thin.Alphabet A k) (n d : ℕ) :
    Thin.Alphabet (X n A d) (dictionary e n d).val.length :=
  enum (dictionary e n d).val
    (by rw [(dictionary_ok e n d).1]; exact List.nodup_dedup _)
    (by rw [(dictionary_ok e n d).1]; exact fun x => full (names e n d) x)

def dataCost : Paths.CNF n → ℕ
  | [] => 1
  | c::l => c.length+2+dataCost l

theorem dataCost_le (Φ : Paths.CNF n) (hw : ∀ c ∈ Φ, c.length ≤ 3) :
    dataCost Φ ≤ 5*Φ.length+1 := by
  induction Φ with
  | nil => simp [dataCost]
  | cons c cs ih =>
    have := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    have := hw c (List.mem_cons_self ..)
    rw [dataCost,List.length_cons]
    omega

/-- A probe uses a fixed list of local row tests and word templates,
one scan of all variables and one scan of the input clauses. Full scan
charges apply even when an existential test short-circuits. -/
def probeCost (n m : ℕ) := 100+5*n+m

def write [Group A] (Φ : Paths.CNF n) : List (Probe n A d) → Work (Pres (X n A d))
  | [] => ⟨[],1⟩
  | p::ps =>
    let w := emit Φ p
    let t := write Φ ps
    ⟨w ++ t.val,probeCost n (dataCost Φ)+w.length+2+t.steps⟩

theorem write_ok [Group A] (Φ : Paths.CNF n) (ps : List (Probe n A d)) :
    (write Φ ps).val = ps.flatMap (emit Φ) ∧
    (write Φ ps).steps ≤ ps.length*(probeCost n (dataCost Φ)+7)+1 ∧
    (write Φ ps).val.length ≤ ps.length*5 ∧
    letters (write Φ ps).val ≤ ps.length*60 := by
  have aux (ws : Pres (X n A d)) (h : ∀ w ∈ ws, w.length ≤ 12) : letters ws ≤ ws.length*12 := by
    induction ws with
    | nil => simp [letters]
    | cons w ws ih =>
      have t := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have := h w (List.mem_cons_self ..)
      simp only [letters,List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul] at t ⊢
      omega
  induction ps with
  | nil => simp [write,letters]
  | cons p ps ih =>
    obtain ⟨he,ht,hl,hc⟩ := ih
    have a := emit_length Φ p
    have b := aux _ (emit_short Φ p)
    rw [write,List.flatMap_cons]
    refine ⟨congrArg (emit Φ p ++ ·) he,?_,?_,?_⟩
    · simp only [List.length_cons,Nat.succ_mul ps.length]; omega
    · simp only [List.length_cons,Nat.succ_mul ps.length,List.length_append]; omega
    · simp only [letters,List.flatten_append,List.length_append,List.length_cons,Nat.succ_mul
        ps.length] at hc b ⊢
      omega

end GroupMaps.Machine.Laws
