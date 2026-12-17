import MathDiscovery.GroupMaps.Machine.Lift

/-! Construct every cell of each new vector before moving to the next row.
This realizes the pair terms of the restricted kernel as well as the
individual reductions. -/
namespace GroupMaps.Machine.Linear
open Row Sparse
variable {X Y G : Type} [CommGroup G] [DecidableEq G] {k n : ℕ}

def scan (f : X → Meter Y) : List X → Meter (List Y)
  | [] => ⟨[],1⟩
  | x::l =>
    let a := f x
    let t := scan f l
    ⟨a.val::t.val,a.steps+t.steps+2⟩

theorem scan_ok {l : List X} {f : X → Meter Y} {g : X → Y} {c : ℕ}
    (h : ∀ a ∈ l, (f a).val = g a ∧ (f a).steps ≤ c) :
    (scan f l).val = l.map g ∧ (scan f l).steps ≤ l.length*(c+2)+1 := by
  induction l with
  | nil => simp [scan]
  | cons x l ih =>
    obtain ⟨e,t⟩ := h x (by simp)
    obtain ⟨a,b⟩ := ih (fun u hu => h u (by simp [hu]))
    simp only [scan,e,a,List.map_cons,List.length_cons,Nat.succ_mul]
    exact ⟨trivial,by omega⟩

abbrev Job (G : Type) (n : ℕ) := Vec G n ⊕ G × G

variable (T : Table G) (w : Sparse.Word (Fin n)) (L : Matrix G n)

def jobs (C : Finset G) : List (Job G n) :=
  L.map Sum.inl ++ ((T.letters C) ×ˢ (T.letters C)).map Sum.inr
def cell (C : Finset G) (z : Job G n) (i : Fin n) : Meter (Fin n × G) :=
  let liftOne := fun a => express w i L (T.expr C a)
  match z with
  | .inl v =>
    let a := dot v w
    let b := access i v
    let q := liftOne a.val
    ⟨(i,b.val/q.val),a.steps+b.steps+q.steps+n+6⟩
  | .inr (a,b) =>
    let p := liftOne a
    let q := liftOne b
    let r := liftOne (a*b)
    ⟨(i,p.val*q.val/r.val),p.steps+q.steps+r.steps+n+6⟩

def output : Job G n → Fin n → G
  | .inl v => load v / rep (row w) T (L.map load) (row w (load v))
  | .inr (a,b) =>
    let r := rep (row w) T (L.map load)
    r a * r b / r (a*b)

def price (n l r k : ℕ) :=
  testCost n l + readCost n + 3*(k*(seekCost n l r+1)) + n+6

theorem cell_ok (hl : Fits L) (ht : Cap T k) (z : Job G n)
    (hz : z ∈ jobs T L (codes (row w) (L.map load))) (i : Fin n) :
    let p := cell T w L (codes (row w) (L.map load)) z i
    p.val = (i,output T w L z i) ∧ p.steps ≤ price n w.length L.length k := by
  let C := codes (row w) (L.map load)
  have hh (a : G) := express_spec w i L hl (T.expr C a)
  have t (a : G) := (hh a).2.trans (Nat.mul_le_mul_right _ (ht C a))
  cases z with
  | inl v =>
    have hv : v ∈ L := by simpa [jobs] using hz
    obtain ⟨he,hw⟩ := dot_spec w v (hl _ hv)
    have ha : (access i v).steps ≤ readCost n :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ (hl _ hv))
    have h := t (row w (load v))
    simp only [cell,output,he,price]
    exact ⟨by rw [(hh _).1]; rfl,by unfold C at h; omega⟩
  | inr p =>
    obtain ⟨a,b⟩ := p
    have ha := t a
    have hb := t b
    have hc := t (a*b)
    simp only [cell,output,price]
    refine ⟨?_,by unfold C at ha hb hc; omega⟩
    rw [(hh a).1,(hh b).1,(hh (a*b)).1]
    rfl

def block (C : Finset G) :=
  scan (fun z => scan (cell T w L C z) (List.finRange n)) (jobs T L C)

def blockCost (n l r k g : ℕ) := (r+g^2)*(n*(price n l r k+2)+1+2)+1

theorem block_ok [Finite G] (hl : Fits L) (ht : Cap T k) :
    let p := block T w L (codes (row w) (L.map load))
    p.val = (tighten (row w) T (L.map load)).map (store (List.finRange n)) ∧
    p.steps ≤ blockCost n w.length L.length k (Nat.card G) := by
  let C := codes (row w) (L.map load)
  have h := scan_ok (l := jobs T L C)
    (f := fun z => scan (cell T w L C z) (List.finRange n))
    (g := fun z => store (List.finRange n) (output T w L z))
    (c := n*(price n w.length L.length k+2)+1) (by
      intro z hz
      have hh := scan_ok (l := List.finRange n) (g := fun i => (i,output T w L z i))
        (fun i _ => cell_ok T w L hl ht z hz i)
      simpa only [List.length_finRange,store] using hh)
  have he : (jobs T L C).map (output T w L) = tighten (row w) T (L.map load) := by
    simp only [jobs,List.map_append,List.map_map,tighten]
    rfl
  have hs := congrArg List.length he
  rw [List.length_map] at hs
  have hw := width (row w) T (L.map load)
  rw [List.length_map] at hw
  constructor
  · rw [← he,List.map_map]
    exact h.1
  · exact h.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hs.le.trans hw)) 1)

end GroupMaps.Machine.Linear
