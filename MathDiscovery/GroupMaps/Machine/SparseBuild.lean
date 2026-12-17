import MathDiscovery.GroupMaps.Machine.SparseBuildScan

/-! Work profile of the compiler for presentations with relators of
length at most two, or at most two occurrences per generator. -/
namespace GroupMaps.Machine.SparseBuild
open Sparse Sparse.Compiler
variable {n : ℕ}

/- Local restatement of the private substitution bounds of SparseCompile.
The profile follows the same head of singles, so it needs the same
letter-count invariant after the selected substitution. -/
section
variable {X : Type} [DecidableEq X] [Fintype X]
private theorem letters_sum (P : Pres X) : ∑ x, occ P x = letters P := by
  have hc (s : List X) : ∑ x : X, s.count x = s.length := by
    induction s with
    | nil => simp
    | cons y s ih =>
      simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, ih]
      simp
  simpa only [occ,names,letters,List.length_map] using hc (names P.flatten)

private theorem sub_quad {P : Pres X} {x : X} {s : Bool} {A B : Sparse.Word X}
    (h : Quadratic ((A ++ (x,s) :: B) :: P)) :
    Quadratic (P.map (replace x (solve s A B))) ∧
    letters (P.map (replace x (solve s A B))) ≤ letters ((A ++ (x,s) :: B) :: P) := by
  have ho (y : X) :
      occ (P.map (replace x (solve s A B))) y ≤ occ ((A ++ (x,s) :: B) :: P) y := by
    have hx := h x
    have hh := occ_replace x y (solve s A B) P
    have he : cnt y (solve s A B) = cnt y B + cnt y A := by cases s <;> simp [solve]
    simp only [occ_cons,cnt_append,cnt_cons,ite_true] at hx ⊢
    rw [he] at hh
    have hq : occ P x ≤ 1 := by omega
    have hm := Nat.mul_le_mul_right (cnt y B + cnt y A) hq
    rw [one_mul] at hm
    omega
  refine ⟨fun x => (ho x).trans (h x),?_⟩
  rw [← letters_sum, ← letters_sum]
  exact Finset.sum_le_sum fun y _ => ho y

private theorem sub_easy (U V : Pres X) (x : X) (s : Bool) (A B : Sparse.Word X)
    (h : Compiler.Easy (U ++ (A ++ (x,s) :: B) :: V)) :
    Compiler.Easy ((U ++ V).map (replace x (solve s A B))) ∧
      letters ((U ++ V).map (replace x (solve s A B))) ≤
      letters (U ++ (A ++ (x,s) :: B) :: V) := by
  have hl : letters (U ++ (A ++ (x,s) :: B) :: V) =
      letters ((A ++ (x,s) :: B) :: (U ++ V)) := by simp [letters]; omega
  rw [hl]
  rcases h with hs|hq
  · have hw := hs (A ++ (x,s) :: B) (by simp)
    have hr : (solve s A B).length ≤ 1 := by
      simp only [List.length_append,List.length_cons] at hw
      cases s <;> simp [solve] <;> omega
    refine ⟨Or.inl ?_,?_⟩
    · intro v hv
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      exact (short_replace _ _ _ hr).trans (hs _ (by simp at hu ⊢; tauto))
    · have hh : letters ((U ++ V).map (replace x (solve s A B))) ≤ letters (U ++ V) := by
        simp only [letters,List.length_flatten,List.map_map]
        exact List.sum_le_sum (fun u _ => short_replace _ _ _ hr)
      exact hh.trans (by simp [letters]; omega)
  · have hh : Quadratic ((A ++ (x,s) :: B) :: (U ++ V)) := by
      intro y
      have hy := hq y
      simp only [occ,names,List.flatten_cons,List.flatten_append,List.map_append,
        List.count_append] at hy ⊢
      omega
    obtain ⟨ha,hb⟩ := sub_quad hh
    exact ⟨Or.inr ha,hb⟩


end

def trim : Pin (Fin n) → Input n
  | (U,V,A,(x,b),B) => (U ++ V).map (replace x (solve b A B))

theorem trim_ok (P : Input n) (h : Compiler.Easy P) (q : Pin (Fin n)) (hq : q ∈ singles P) :
    Compiler.Easy (trim q) ∧ allowance (trim q) < allowance P := by
  rcases q with ⟨U,V,A,⟨x,b⟩,B⟩
  obtain ⟨rfl,_,_⟩ := (mem_singles ..).mp hq
  obtain ⟨hh,hl⟩ := sub_easy U V x b A B h
  refine ⟨hh,?_⟩
  simp only [trim,allowance,List.length_map,List.length_append,List.length_cons]
  omega

def phase (s : ℕ) (P : Input n) (h : Compiler.Easy P) : ℕ :=
  pinScan P + localCost s +
    if e : singles P = [] then
      if t : Short2 P then
        pairTime s (Compiler.normalize P) (normalized P).1 (normalized P).2.1
      else pairTime s P (h.resolve_left t) (whole_of_empty P e)
    else
      let q := (singles P).head e
      phase s (trim q) (trim_ok P h q (List.head_mem e)).1
termination_by allowance P
decreasing_by exact (trim_ok P h _ (List.head_mem e)).2

theorem phase_le (s : ℕ) (P : Input n) (h : Compiler.Easy P) (hs : allowance P ≤ s) :
    phase s P h ≤ allowance P * unitCost s := by
  have hn : n ≤ s := by simp only [allowance,Fintype.card_fin] at hs; omega
  have a : pinScan P + localCost s ≤ unitCost s := by
    have := pin_le P hs
    unfold unitCost
    omega
  have put {b t : ℕ} (ht : t ≤ b*unitCost s) (hb : b < allowance P) :
      pinScan P + localCost s + t ≤ allowance P * unitCost s := by
    have := Nat.mul_le_mul_right (unitCost s) hb
    rw [Nat.succ_mul] at this
    omega
  rw [phase]
  split
  next e =>
    split
    next t =>
      obtain ⟨hq,hu,hl⟩ := normalized P
      apply put (pairs_le s _ hq hu hn (by unfold allowance at hs; omega))
      unfold allowance
      omega
    next t =>
      apply put (pairs_le s P (h.resolve_left t) (whole_of_empty P e) hn
        (by unfold allowance at hs; omega))
      unfold allowance
      omega
  next e =>
    let q := (singles P).head e
    obtain ⟨ok,dec⟩ := trim_ok P h q (List.head_mem e)
    exact put (phase_le s _ ok (dec.le.trans hs)) dec
termination_by allowance P
decreasing_by exact dec

def room (s : ℕ) := 3*s+1

theorem room_ok (P : Input n) : allowance P ≤ room (size P) := by
  unfold allowance room size
  omega

/-- Executable applicability check and construction. Meter annotations
follow the singleton and chord choices of build, in the list cost model.
The initial charge includes forming the size and copying the unary bound. -/
def compile (P : Input n) : Meter (Option Compiler.Plan) :=
  let a := check P
  let s := room (size P)
  let u := a.steps + 12*(s+1)
  if e : a.val then
    let h := (check_ok P).1.mp e
    ⟨some (build s P h (room_ok P)).val,u + phase s P h⟩
  else ⟨none,u⟩

theorem compile_eq (P : Input n) : (compile P).val = Compiler.compile? P := by
  simp only [compile,Compiler.compile?]
  by_cases h : Compiler.Easy P
  · rw [dite_eq_left ((check_ok P).1.mpr h),dite_eq_left h]
    rfl
  · rw [dite_eq_right (mt (check_ok P).1.mp h),dite_eq_right h]

def cost (s : ℕ) := checkCost s + 12*(room s+1) + room s * unitCost (room s)

theorem compile_time (P : Input n) : (compile P).steps ≤ cost (size P) := by
  have hc := (check_ok P).2
  have h := room_ok P
  simp only [compile,cost]
  split
  next e =>
    exact Nat.add_le_add (Nat.add_le_add hc le_rfl)
      ((phase_le _ P ((check_ok P).1.mp e) h).trans (Nat.mul_le_mul_right _ h))
  next => exact (Nat.add_le_add hc le_rfl).trans (Nat.le_add_right _ _)

theorem poly_unit {f} (p : Poly f) : Poly fun x => unitCost (f x) := by
  have one := p.add (.c 1)
  have l := (Poly.c 1).add (p.mul ((Poly.c 4).mul one))
  have s := l.add (p.mul (l.add ((Poly.c 6).mul one)))
  have pins := s.add (p.mul (one.mul (p.add (.c 12))))
  have chords := ((s.add ((p.mul p).mul ((p.add ((Poly.c 6).mul p)).add (.c 12)))).add l).add
    (p.mul (p.add (.c 4)))
  have b := ((p.mul p).add p).add (.c 1)
  have localOps := (Poly.c 64).mul (((one.mul (one.mul one)).add (p.mul b)).add (.c 1))
  exact (pins.add chords).add localOps

theorem polynomial : Poly cost := by
  have p := Poly.n
  have r := ((Poly.c 3).mul p).add (.c 1)
  have test := (((p.add ((Poly.c 4).mul p)).add (.c 1)).add
    ((p.mul (((p.add p).add (.c 1)).mul (p.add (.c 10)))).add (.c 1))).add
      ((Poly.c 4).mul (p.add (.c 1)))
  exact (test.add ((Poly.c 12).mul (r.add (.c 1)))).add (r.mul (poly_unit r))

theorem emitted (P : Input n) :
    ((compile P).val = none ↔ ¬Compiler.Easy P) ∧
    ∀ p, (compile P).val = some p →
      p.ops.length ≤ room (size P) ∧ p.probes ≤ room (size P) * Compiler.budget (room (size P)) ∧
      Correct P (room (size P)) (allowance P) p := by
  rw [compile_eq]
  refine ⟨rejected _,fun p e => ?_⟩
  have h : Compiler.Easy P := by
    by_contra hh
    rw [(rejected P).mpr hh] at e
    contradiction
  obtain ⟨q,hq,hc⟩ := compiled P h
  rw [hq] at e
  cases e
  exact ⟨hc.1.trans (room_ok P),hc.2.1.trans (Nat.mul_le_mul_right _ (room_ok P)),hc⟩

def rawTime (x : Code.Bits) := Parser.steps x + match Code.parse x with
  | none => 1
  | some D => (compile D.2).steps

theorem fast : Fast rawTime := by
  refine Parser.fast.add (Fast.lift (polynomial.add (.c 1)) (fun x => ?_))
  cases h : Code.parse x with
  | none => exact Nat.le_add_left _ _
  | some D =>
    exact ((compile_time D.2).trans (polynomial.mono (Parser.size_ok h))).trans
      (Nat.le_succ _)

end GroupMaps.Machine.SparseBuild
