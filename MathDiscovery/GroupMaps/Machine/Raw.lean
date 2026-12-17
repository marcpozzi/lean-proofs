import MathDiscovery.GroupMaps.Machine.Parser

/-! Running the row machine on raw strings. The zero list is internal
on malformed inputs. Public answers retain the parse failure. -/
namespace GroupMaps.Machine.Raw
open Code

def digits (t : Easy.Target) (x : Bits) : Meter Bits :=
  let a := match parse x with
    | none => (⟨[],1⟩ : Meter Bits)
    | some D => Linear.count t D.2
  ⟨a.val,Parser.steps x+a.steps+1⟩

theorem value (t : Easy.Target) {x : Bits} {D : Packet} (h : parse x = some D) :
    Decode.val (digits t x).val = t.value (List.finRange D.1) D.2 := by
  obtain ⟨_,he⟩ := Linear.evaluation t
  simpa only [digits,h] using (he D.2 (Parser.size_ok h)).1

theorem constant (c : ℕ) : Fast (fun _ => c) := Fast.lift (.c c) (fun _ => le_rfl)

theorem run (t : Easy.Target) :
    Fast (fun x => (digits t x).steps) ∧ Fast (fun x => (digits t x).val.length) := by
  obtain ⟨k,h⟩ := Linear.evaluation t
  have ht : Fast (fun x => Linear.cost t.elements.length k x.length) :=
    Fast.lift (Linear.polynomial _ _) (fun _ => le_rfl)
  constructor
  · refine ((Parser.fast.add ht).add (constant 2)).down (fun x => ?_)
    unfold digits
    cases e : parse x with
    | none => simp only; omega
    | some D => exact Nat.add_le_add (Nat.add_le_add le_rfl
        (h D.2 (Parser.size_ok e)).2.2) (by decide)
  · refine Fast.lift ((Poly.c 1).add (Poly.n.mul (.c t.elements.length.size))) (fun x => ?_)
    unfold digits
    cases e : parse x with
    | none => exact Nat.zero_le _
    | some D => exact (h D.2 (Parser.size_ok e)).2.1

theorem batch {I : Type*} (l : List I) (f : I → Bits → ℕ)
    (h : ∀ i, Fast (f i)) : Fast fun x => (l.map (fun i => f i x)).sum := by
  induction l with
  | nil => simpa using constant 0
  | cons i l ih => simpa using (h i).add ih

theorem any (s : Bits) : s.any id = decide (0 < Decode.val s) := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    cases a <;> simp [Decode.val,ih]

def larger : Bits → Bool
  | [] => false
  | _::s => s.any id

theorem larger_ok (s : Bits) : larger s = decide (1 < Decode.val s) := by
  cases s with
  | nil => rfl
  | cons a t =>
    rw [larger,any,Decode.val]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    cases a <;> simp [Bool.toNat]; omega

def rem {p : ℕ} (hp : 0 < p) (s : Bits) := (Decode.divPass hp s).1.val

theorem rem_ok {p : ℕ} (hp : 0 < p) (s : Bits) : rem hp s = Decode.val s % p := by
  have h := (Decode.div_invariant hp s).2
  rw [Decode.div_spec] at h
  have := Nat.mod_add_div (Decode.val s) p
  unfold rem
  omega

def time (t : Easy.Target) (s : Bits) := (digits t s).steps + 8*((digits t s).val.length+1)

theorem timed (t : Easy.Target) : Fast (time t) :=
  (run t).1.add ((run t).2.apply ((Poly.c 8).mul (Poly.n.add (.c 1))))

def test (ts : List Easy.Target) (s : Bits) : Meter (Option Bool) :=
  ⟨(parse s).map fun _ => ts.any (fun t => larger (digits t s).val),
    Parser.steps s + (ts.map (fun t => time t s)).sum + ts.length+1⟩

theorem solvable (G : Type) [Group G] [Finite G] [Group.IsSolvable G] :
    ∃ ts, Fast (fun x => (test ts x).steps) ∧ ∀ x,
      ((test ts x).val = none ↔ parse x = none) ∧
      ∀ D, parse x = some D → ((test ts x).val = some true ↔ ∃ f : Binary.Source D →* G, f ≠ 1) := by
  obtain ⟨ts,_,h⟩ := Binary.solvable_spec G
  refine ⟨ts,((Parser.fast.add (batch ts time timed)).add (constant ts.length)).add (constant 1),
    fun x => ?_⟩
  have e : (test ts x).val = Binary.solvable ts x := by
    unfold test Binary.solvable
    cases hp : parse x with
    | none => rfl
    | some D => simp [larger_ok,value _ hp,Easy.detect]
  rw [e]
  exact h x

def reduce (t : Easy.Target) {p : ℕ} (hp : 0 < p) (x : Bits) : Meter (Option ℕ) :=
  ⟨(parse x).map fun _ => rem hp (digits t x).val,Parser.steps x + time t x⟩

attribute [local instance] Target.grp Target.fin

theorem residue {A B : Target} {p n : ℕ} [hp : Fact p.Prime] (q : Target.Path p A B n)
    (hc : ∀ a b : B.X, Commute a b) :
    ∃ t, Fast (fun x => (reduce t hp.out.pos x).steps) ∧ ∀ x,
      ((reduce t hp.out.pos x).val = none ↔ parse x = none) ∧
      ∀ D, parse x = some D →
        (reduce t hp.out.pos x).val = some (Nat.card (Binary.Source D →* A.X) % p) := by
  obtain ⟨t,h⟩ := Binary.residue_spec q hc
  refine ⟨t,Parser.fast.add (timed t),fun x => ?_⟩
  have e : (reduce t hp.out.pos x).val = Binary.residue t x p := by
    unfold reduce Binary.residue
    cases hs : parse x with
    | none => rfl
    | some D => simp [rem_ok,value _ hs]
  rw [e]
  exact h x

theorem zero (G : Type) [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (h : p ∣ Nat.card (MulAut G)) :
    Fast (fun x => Parser.steps x + 1) ∧ ∀ x D, parse x = some D →
      (parse x).map (fun _ => 0) = some (Nat.card (Maps (Binary.Source D) G true) % p) :=
  ⟨Parser.fast.add (constant 1),Binary.zero_spec G h⟩

end GroupMaps.Machine.Raw
