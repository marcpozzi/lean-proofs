import MathDiscovery.GroupMaps.Machine.Parser
import MathDiscovery.GroupMaps.SparseCompile
namespace GroupMaps.Machine.SparseBuild
open Sparse Sparse.Compiler
variable {n : ℕ}

abbrev W (n : ℕ) := Sparse.Word (Fin n)
abbrev Input (n : ℕ) := Pres (Fin n)

def short : Input n → Meter Bool
  | [] => ⟨true,1⟩
  | w::P =>
    let r := short P
    ⟨decide (w.length ≤ 2) && r.val,w.length+4+r.steps⟩

theorem short_ok (P : Input n) :
    ((short P).val ↔ Short2 P) ∧ (short P).steps = letters P+4*P.length+1 := by
  induction P with
  | nil => simp [short,Short2,letters]
  | cons w P ih =>
    simp only [short,Bool.and_eq_true,decide_eq_true_eq,ih.1,ih.2]
    exact ⟨by simp [Short2],by simp [letters]; omega⟩

/-- One pass over the presentation for each declared generator. Both
end markers and all n unary positions are covered at each comparison. -/
def counts (P : Input n) : List (Fin n) → Meter Bool
  | [] => ⟨true,1⟩
  | i::is =>
    let r := counts P is
    ⟨decide (occ P i ≤ 2) && r.val,(letters P+P.length+1)*(n+10)+r.steps⟩

theorem counts_ok (P : Input n) (l : List (Fin n)) :
    ((counts P l).val ↔ ∀ i ∈ l, occ P i ≤ 2) ∧
    (counts P l).steps = l.length*((letters P+P.length+1)*(n+10))+1 := by
  induction l with
  | nil => simp [counts]
  | cons i l ih =>
    simp only [counts,Bool.and_eq_true,decide_eq_true_eq,ih.1,ih.2]
    exact ⟨by simp,by rw [List.length_cons,Nat.succ_mul l.length]; omega⟩

def check (P : Input n) : Meter Bool :=
  let a := short P
  let b := counts P (List.finRange n)
  ⟨a.val || b.val,a.steps+b.steps+4*(n+1)⟩

def checkCost (s : ℕ) := s+4*s+1 + (s*((s+s+1)*(s+10))+1) + 4*(s+1)

theorem check_ok (P : Input n) :
    ((check P).val ↔ Sparse.Compiler.Easy P) ∧ (check P).steps ≤ checkCost (size P) := by
  simp only [check,Bool.or_eq_true,(short_ok P).1,(short_ok P).2,(counts_ok P _).1,
    (counts_ok P _).2,List.length_finRange]
  refine ⟨by simp [Sparse.Compiler.Easy,Quadratic,List.mem_finRange],?_⟩
  unfold checkCost size
  rw [Fintype.card_fin]
  gcongr <;> omega

/-- Recursion in places prepends to each suffix focus, copying one
prefix cell per list element of the preceding result. -/
def locateSteps {α : Type} : List α → ℕ
  | [] => 1
  | _::l => 4*(l.length+1) + locateSteps l

def loc (s : ℕ) := 1+s*(4*(s+1))

theorem locate_le {α : Type} {l : List α} {s : ℕ} (h : l.length ≤ s) :
    locateSteps l ≤ loc s := by
  suffices locateSteps l ≤ 1+l.length*(4*(s+1)) by unfold loc; exact this.trans (by gcongr)
  induction l with
  | nil => simp [locateSteps]
  | cons x l ih =>
    rw [List.length_cons] at h ⊢
    have := ih (by omega)
    rw [locateSteps,Nat.succ_mul l.length]
    omega

def enumerate {α β : Type} (l : List α) (f : Focus α → List β) :=
  locateSteps l + ((places l).map fun p => locateSteps (f p)+6*((f p).length+1)).sum

def scan (s : ℕ) := loc s + s*(loc s+6*(s+1))

theorem enumerate_le {α β : Type} {s : ℕ} (l : List α) (f : Focus α → List β)
    (h : l.length ≤ s) (g : ∀ a ∈ places l, (f a).length ≤ s) :
    enumerate l f ≤ scan s := by
  apply Nat.add_le_add (locate_le h)
  refine (List.sum_le_length_nsmul _ (loc s+6*(s+1)) ?_).trans (by
    simp only [List.length_map,places_length,smul_eq_mul]; gcongr)
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  have := g _ ha
  exact Nat.add_le_add (locate_le this) (by gcongr)

def pinScan (P : Input n) :=
  enumerate P (fun p => p.2.1) +
    (pins P).length*((letters P+1)*(n+12))

def chordScan (w : W n) :=
  enumerate w (fun p => p.2.2) +
    (intervals w).length*(n+6*w.length+12) +
    loc w.length + w.length*(n+4)

def pinCost (s : ℕ) := scan s + s*((s+1)*(s+12))
def chordCost (s : ℕ) := scan s+s*s*(s+6*s+12)+loc s+s*(s+4)

theorem pin_le (P : Input n) {s : ℕ} (h : allowance P ≤ s) : pinScan P ≤ pinCost s := by
  simp only [allowance,Fintype.card_fin] at h
  unfold pinScan pinCost
  rw [pins_length]
  refine Nat.add_le_add (enumerate_le _ _ (by omega) ?_) (by gcongr <;> omega)
  rintro ⟨U,w,V⟩ hw
  rw [mem_places] at hw
  subst P
  simp only [letters,List.flatten_append,List.flatten_cons,List.length_append] at h
  exact show w.length ≤ s by omega

theorem chord_le (w : W n) {s : ℕ} (hn : n ≤ s) (hw : w.length ≤ s) :
    chordScan w ≤ chordCost s := by
  have e := enumerate_le w (fun p => p.2.2) hw (by
    rintro ⟨U,x,V⟩ h
    rw [mem_places] at h
    subst w
    simp only [List.length_append,List.length_cons] at hw
    exact show V.length ≤ s by omega)
  have b := (intervals_bound w).trans (Nat.mul_le_mul hw hw)
  unfold chordScan chordCost loc
  gcongr

/-- Per-node allowance for copying, checks, filtering duplicate squares,
inversion, substitution and updating the unary probe field. The latter
has at most s budget s units, including in recursive subplans. -/
def localCost (s : ℕ) := 64*((s+1)*((s+1)*(s+1)) + s*Compiler.budget s + 1)

def unitCost (s : ℕ) := pinCost s + chordCost s + localCost s

def cutTime (s : ℕ) (P : Input n) (w : W n) (hp : Paired P w) : ℕ :=
  if hn : w = [] then 0
  else
    let a := stepWord w hp hn
    chordScan w + localCost s + cutTime s P a.val.1 a.property.2.2.1
termination_by w.length
decreasing_by exact (stepWord w hp hn).property.1

theorem cuts_le (s : ℕ) (P : Input n) (w : W n) (hp : Paired P w)
    (hn : n ≤ s) (hw : w.length ≤ s) :
    cutTime s P w hp ≤ w.length*unitCost s := by
  rw [cutTime]
  split
  · exact Nat.zero_le _
  next h =>
    let a := stepWord w hp h
    have dec : a.val.1.length < w.length := a.property.1
    have ih := cuts_le s P a.val.1 a.property.2.2.1 hn (by omega)
    have e := Nat.mul_le_mul_right (unitCost s) dec
    rw [Nat.succ_mul] at e
    have t : chordScan w + localCost s ≤ unitCost s := by
      have := chord_le w hn hw
      unfold unitCost
      omega
    exact (Nat.add_le_add t ih).trans (by rw [Nat.add_comm]; exact e)
termination_by w.length

def pairTime (s : ℕ) : (P : Input n) → Quadratic P → Whole P → ℕ
  | [],_,_ => 0
  | w::P,h,g =>
    let hp : Paired P w := fun x => ⟨g _ (by simp) x,by simpa only [occ_cons] using h x⟩
    let hq : Quadratic P := fun x => by have := hp x; omega
    cutTime s P w hp + localCost s +
      pairTime s P hq (fun v hv => g v (List.mem_cons_of_mem _ hv))

theorem pairs_le (s : ℕ) (P : Input n) (h : Quadratic P) (g : Whole P)
    (hn : n ≤ s) (hm : letters P+P.length ≤ s) :
    pairTime s P h g ≤ (letters P+P.length)*unitCost s := by
  induction P with
  | nil => simp [pairTime]
  | cons w P ih =>
    have hp : Paired P w := fun x => ⟨g _ (by simp) x,by simpa only [occ_cons] using h x⟩
    have hq : Quadratic P := fun x => by have := hp x; omega
    have hl : letters (w::P) = w.length + letters P := by simp [letters]
    rw [hl,List.length_cons] at hm ⊢
    have a := cuts_le s P w hp hn (by omega)
    have b := ih hq (fun v hv => g v (List.mem_cons_of_mem _ hv)) (by omega)
    have c : localCost s ≤ unitCost s := Nat.le_add_left _ _
    rw [pairTime]
    refine (Nat.add_le_add (Nat.add_le_add a c) b).trans ?_
    rw [← Nat.succ_mul,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)

end GroupMaps.Machine.SparseBuild
