import MathDiscovery.GroupMaps.Machine.Update
import Mathlib.Tactic.GCongr

/-! Evaluation of a complete abelian input, with binary counts and no
deferred vectors. The only precomputed quantities depend on the target. -/
namespace GroupMaps.Machine.Linear
open Row Sparse Code

variable {G : Type} [CommGroup G] [DecidableEq G] {n k : ℕ}
    (T : Table G) (gs : List G)

/-- Nested loops over n*g elementary vectors and n coordinates, unary
coordinate tests and copies. Includes list headers for empty dimensions. -/
def initTime (n g : ℕ) := 16*(n+1)*(g+1)*(n+1)*(n+4)
def overhead (n r g b : ℕ) := 16*(r+g^2+g+n+b+1)

def solveRows : Pres (Fin n) → Meter (Matrix G n × Bits)
  | [] =>
    let x := Digits.start gs.length n
    let ls := ((List.finRange n ×ˢ gs).map
      (fun (x,g) => Pi.mulSingle (M := fun _ => G) x g)).map (store (List.finRange n))
    ⟨(ls,x.val),x.steps+initTime n gs.length⟩
  | w::P =>
    let a := solveRows P
    let c := mask w a.val.1
    let b := block T w a.val.1 c.val
    let z := Digits.divide a.val.2 (T.letters c.val).length
    ⟨(b.val,z),a.steps+c.steps+b.steps+
      overhead n a.val.1.length gs.length a.val.2.length⟩

def boundary (g s : ℕ) := s*g+s*g^2
def roundTime (g k s : ℕ) :=
  let r := boundary g s
  r*(testCost s s+2)+1 + blockCost s s r k g + overhead s r g (1+s*g.size)

def cost (g k s : ℕ) :=
  1+s*(4*(2+s*g.size)) + initTime s g + s*roundTime g k s

theorem growth [Finite G] (hg : Enum gs) (P : Pres (Fin n)) :
    let L := (cells T (List.finRange n) gs P).1
    Fits L ∧ L.length ≤ n*gs.length + P.length*gs.length^2 := by
  rw [cells_eq T (Easy.numbering n)]
  simp only [Fits,List.forall_mem_map,store,List.length_map,List.length_finRange,
    hg.len,le_refl,forall_const,true_and,implies_true]
  simpa only [Nat.card_fin,hg.len] using (Row.solve T (Easy.numbering n) hg P).2.1

variable [Finite G] (hg : Enum gs) (ht : Cap T k)

include hg ht in
theorem iteration (P : Pres (Fin n)) (s : ℕ) (hs : size P ≤ s) :
    let a := solveRows T gs P
    let y := cells T (List.finRange n) gs P
    a.val.1 = y.1 ∧ Decode.val a.val.2 = y.2 ∧ a.val.2.length ≤ 1+n*gs.length.size ∧
    a.steps ≤ 1+s*(4*(2+s*gs.length.size)) + initTime s gs.length +
      P.length*roundTime gs.length k s := by
  have ns : n ≤ s := by simp [size] at hs; omega
  induction P with
  | nil =>
    simp only [solveRows,cells,List.length_finRange,List.length_nil,Nat.zero_mul,Nat.add_zero]
    obtain ⟨hv,hl,hc⟩ := Digits.start_spec gs.length n
    refine ⟨rfl,hv,hl.le, ?_⟩
    refine Nat.add_le_add (hc.trans ?_) ?_
    · gcongr
    · unfold initTime; gcongr
  | cons w P ih =>
    have h : n + (P.length+1) + (w.length+letters P) ≤ s := by
      simpa [size,letters] using hs
    obtain ⟨ha,he,hl,hc⟩ := ih (by simp only [size,Fintype.card_fin]; omega)
    obtain ⟨hf,hr⟩ := growth T gs hg P
    obtain ⟨hm,htm⟩ := mask_spec w _ hf
    obtain ⟨hb,htb⟩ := block_ok T w _ hf ht
    let u := solveRows T gs P
    let L := (cells T (List.finRange n) gs P).1
    have hr' : L.length ≤ boundary gs.length s :=
      hr.trans (by unfold boundary; gcongr; omega)
    have hw : w.length ≤ s := by omega
    have hz := Digits.divide_spec u.val.2 (vals (row w) T (L.map load)).length
    rw [solveRows,cells]
    simp only [ha,hm,hb,List.length_cons]
    refine ⟨trivial,hz.1.trans (congrArg (· / _) he),hz.2.trans hl,?_⟩
    rw [Nat.succ_mul P.length,← Nat.add_assoc]

    have i : (mask w L).steps ≤ boundary gs.length s * (testCost s s+2)+1 :=
      htm.trans (by unfold testCost readCost; gcongr)
    have j : (block T w L (codes (row w) (L.map load))).steps ≤
        blockCost s s (boundary gs.length s) k gs.length := by
      refine htb.trans ?_
      rw [hg.len]
      have rr := hr'
      rw [hg.len] at rr
      unfold blockCost price seekCost testCost readCost
      gcongr
    have v : overhead n L.length gs.length u.val.2.length ≤
        overhead s (boundary gs.length s) gs.length (1+s*gs.length.size) := by
      have hℓ : u.val.2.length ≤ 1+s*gs.length.size :=
        hl.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ns) _)
      unfold overhead
      gcongr
    have z : (mask w L).steps + (block T w L (codes (row w) (L.map load))).steps +
        overhead n L.length gs.length u.val.2.length ≤ roundTime gs.length k s :=
      Nat.add_le_add (Nat.add_le_add i j) v
    unfold L u at z
    omega

theorem polynomial (g k : ℕ) : Poly (cost g k) := by
  have s := Poly.n
  have one := Poly.c 1
  have a := Poly.c g
  have u := Poly.c (g^2)
  have h := s.add one
  have r := (s.mul a).add (s.mul u)
  have d := h.mul (s.add (.c 4))
  have x := h.mul (d.add (.c 5))
  have b := (r.add one).mul ((x.add d).add (.c 3))
  have p := (((x.add d).add ((Poly.c 3).mul ((Poly.c k).mul (b.add one)))).add s).add (.c 6)
  have q := ((r.add u).mul (((s.mul (p.add (.c 2))).add one).add (.c 2))).add one
  have v := s.mul (.c g.size)
  have o := (Poly.c 16).mul (((((r.add u).add a).add s).add (one.add v)).add one)
  have t := (((r.mul (x.add (.c 2))).add one).add q).add o
  have i := ((((Poly.c 16).mul h).mul (a.add one)).mul h).mul (s.add (.c 4))
  exact ((one.add (s.mul ((Poly.c 4).mul ((Poly.c 2).add v)))).add i).add (s.mul t)

def count (d : Easy.Target) (P : Pres (Fin n)) : Meter Bits :=
  let _ := d.group
  let _ := d.dec
  let y := solveRows d.table d.elements P
  ⟨y.val.2,y.steps⟩

theorem evaluation (d : Easy.Target) :
    ∃ k, ∀ {n s : ℕ} (P : Pres (Fin n)), size P ≤ s →
      Decode.val (count d P).val = d.value (List.finRange n) P ∧
      (count d P).val.length ≤ 1+s*d.elements.length.size ∧
      (count d P).steps ≤ cost d.elements.length k s := by
  let _ := d.group
  let _ := d.dec
  let _ := d.finite
  obtain ⟨j,hj⟩ := cap_exists d.table
  refine ⟨j,fun {n s} P hs => ?_⟩
  obtain ⟨_,h,hb,ht⟩ := iteration _ _ d.complete hj P s hs
  simp only [size,Fintype.card_fin] at hs
  refine ⟨h,hb.trans (by gcongr; omega),ht.trans ?_⟩
  unfold cost
  gcongr
  omega

end GroupMaps.Machine.Linear
