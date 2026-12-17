import MathDiscovery.GroupMaps.Machine.LocalComplete

/-!
Exact one-tape nondeterministic Turing machine simulation of any finite-alphabet
local branching machine (`Local A`), closing the reverse inclusion
`LocalCount f → PathFunction f` and proving `PathFunction f ↔ LocalCount f`.

Architecture of the simulating one-tape TM (`simTM`):
- Phase 1 (deterministic polynomial-time unary clock & arena setup):
  Computes the unary clock length `t = C * (x.length + 1) ^ d` directly on the
  single tape by initializing a `src` track to `[0, C)` and performing `d`
  unary multiplication passes by `(x.length + 1)` using the unmodified input
  track `inp`, then initializes the active arena `0 .. t` with
  `L.start x j = g (decide (j = 0)) x[j]?`.
- Phase 2 (shrinking-light-cone 2-pass sweep):
  For `r = t, t - 1, ..., 1` remaining rounds, at cell `1` branches once on
  `b ∈ {false, true}`, sweeps right across active cells `1 .. r` computing and
  storing `new[j - 1] = L.advance ...` in cell `j`, clears the right boundary
  `active r := false`, and sweeps left committing `new[j]` into cell `j`.
  When `r = 0` (`active 1 = false`), halts immediately with `L.accept c0`.
  Every branch halts in the exact same polynomial step count and preserves
  accepting path counts 1-to-1.

Composing `pathFunction_iff_localCount` with `LocalComplete.*` upgrades all six
hard completeness endpoints (`onto`, `nontrivial`, exact `#Hom`, exact `#Epi`,
modular `#Epi mod p`, modular `#Hom mod p`) so both membership and hardness
live in the single standard clocked one-tape NTM class (`PathFunction`,
`Language`, `Modular`).
-/

namespace GroupMaps.Machine.Simulate
open Tape Code Thin Decision.SAT

/-! ### Deterministic execution combinator and halting monotonicity -/

section GenericTM
variable {Q Γ : Type} [Fintype Q] [Fintype Γ]

/-- Deterministic multi-step execution along `.single` transitions. -/
def DetRun (M : TM Q Γ) : ℕ → Config Q Γ → Config Q Γ → Prop
  | 0, c, c' => c = c'
  | k + 1, c, c' => ∃ a, M.fetch c = .single a ∧ DetRun M k (c.move a) c'

theorem DetRun.refl {M : TM Q Γ} {c : Config Q Γ} : DetRun M 0 c c := rfl

theorem DetRun.step {M : TM Q Γ} {k : ℕ} {c c' : Config Q Γ} {a : Move Q Γ}
    (hf : M.fetch c = .single a) (hr : DetRun M k (c.move a) c') :
    DetRun M (k + 1) c c' :=
  ⟨a, hf, hr⟩

theorem DetRun.step_eq {M : TM Q Γ} {k : ℕ} {c c1 c' : Config Q Γ} {a : Move Q Γ}
    (hf : M.fetch c = .single a) (hm : c.move a = c1) (hr : DetRun M k c1 c') :
    DetRun M (k + 1) c c' :=
  ⟨a, hf, hm.symm ▸ hr⟩

theorem DetRun.single {M : TM Q Γ} {c : Config Q Γ} {a : Move Q Γ} (hf : M.fetch c = .single a) :
    DetRun M 1 c (c.move a) :=
  ⟨a, hf, rfl⟩

theorem DetRun.single_eq {M : TM Q Γ} {c c' : Config Q Γ} {a : Move Q Γ}
    (hf : M.fetch c = .single a) (hm : c.move a = c') :
    DetRun M 1 c c' :=
  ⟨a, hf, hm⟩

theorem DetRun.trans {M : TM Q Γ} {k1 k2 : ℕ} {c1 c2 c3 : Config Q Γ}
    (h1 : DetRun M k1 c1 c2) (h2 : DetRun M k2 c2 c3) :
    DetRun M (k1 + k2) c1 c3 := by
  induction k1 generalizing c1 with
  | zero =>
    subst h1
    simpa using h2
  | succ k1 ih =>
    obtain ⟨a, hf, hr⟩ := h1
    rw [Nat.succ_add]
    exact ⟨a, hf, ih hr⟩

theorem DetRun.haltedBy {M : TM Q Γ} {k m : ℕ} {c c' : Config Q Γ}
    (h : DetRun M k c c') (hm : M.haltedBy m c') :
    M.haltedBy (k + m) c := by
  induction k generalizing c with
  | zero =>
    subst h
    simpa using hm
  | succ k ih =>
    obtain ⟨a, hf, hr⟩ := h
    rw [Nat.succ_add, TM.haltedBy, hf]
    exact ih hr

theorem DetRun.count {M : TM Q Γ} {k m : ℕ} {c c' : Config Q Γ}
    (h : DetRun M k c c') :
    M.count (k + m) c = M.count m c' := by
  induction k generalizing c with
  | zero =>
    subst h
    simp
  | succ k ih =>
    obtain ⟨a, hf, hr⟩ := h
    rw [Nat.succ_add, TM.count, hf]
    exact ih hr

theorem haltedBy_mono {M : TM Q Γ} {t1 t2 : ℕ} {c : Config Q Γ}
    (hle : t1 ≤ t2) (h : M.haltedBy t1 c) : M.haltedBy t2 c := by
  induction t1 generalizing t2 c with
  | zero =>
    cases t2 with
    | zero => exact h
    | succ t2 =>
      simp only [TM.haltedBy] at h ⊢
      cases e : M.fetch c <;> simp [e] at h ⊢
  | succ t1 ih =>
    cases t2 with
    | zero => omega
    | succ t2 =>
      simp only [TM.haltedBy] at h ⊢
      cases e : M.fetch c with
      | stop b => trivial
      | single a =>
        rw [e] at h
        exact ih (Nat.le_of_succ_le_succ hle) h
      | branch a b =>
        rw [e] at h
        exact ⟨ih (Nat.le_of_succ_le_succ hle) h.1, ih (Nat.le_of_succ_le_succ hle) h.2⟩

end GenericTM

/-! ### Tape alphabet, control states, and the simulating one-tape TM -/

/-- Multi-track tape symbol. Track `inp` preserves the input tape permanently. -/
structure Sym (A : Type) where
  inp : Option Bool
  isOrig : Bool
  src : Bool
  dst : Bool
  inpMark : Bool
  active : Bool
  val : A
  saved : A

instance instFiniteSym {A : Type} [Finite A] : Finite (Sym A) := by
  let code : Sym A → Option Bool × Bool × Bool × Bool × Bool × Bool × A × A :=
    fun s => (s.inp, s.isOrig, s.src, s.dst, s.inpMark, s.active, s.val, s.saved)
  exact Finite.of_injective code (by
    rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ h
    simp [code] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl)

/-- Finite control states for the one-tape simulator of `(L, g, C, d)`. -/
inductive State (A : Type) (C d : ℕ)
  | bootMark
  | initC (i : Fin (C + 1))
  | initRewind
  | popSrc (s : Fin d)
  | scanSrc (s : Fin d)
  | clearSrc (s : Fin d)
  | rewindSrc (s : Fin d)
  | findInp (s : Fin d)
  | appendMore (s : Fin d)
  | rewindKeep (s : Fin d)
  | appendLast (s : Fin d)
  | rewindClear (s : Fin d)
  | copyDst (s : Fin d)
  | rewindCopy (s : Fin d)
  | initArena
  | rewindArena
  | peek1 (c0 : A)
  | fwd (b : Bool) (c0 prev cur : A)
  | turn
  | bwd (inc : A)

instance instFiniteState {A : Type} [Finite A] {C d : ℕ} : Finite (State A C d) := by
  let code : State A C d →
      Fin 5 ⊕ Fin (C + 1) ⊕ (Fin 11 × Fin d) ⊕ (Bool × A) ⊕ (Bool × A × A × A)
    | .bootMark => .inl 0
    | .initRewind => .inl 1
    | .initArena => .inl 2
    | .rewindArena => .inl 3
    | .turn => .inl 4
    | .initC i => .inr (.inl i)
    | .popSrc s => .inr (.inr (.inl (0, s)))
    | .scanSrc s => .inr (.inr (.inl (1, s)))
    | .clearSrc s => .inr (.inr (.inl (2, s)))
    | .rewindSrc s => .inr (.inr (.inl (3, s)))
    | .findInp s => .inr (.inr (.inl (4, s)))
    | .appendMore s => .inr (.inr (.inl (5, s)))
    | .rewindKeep s => .inr (.inr (.inl (6, s)))
    | .appendLast s => .inr (.inr (.inl (7, s)))
    | .rewindClear s => .inr (.inr (.inl (8, s)))
    | .copyDst s => .inr (.inr (.inl (9, s)))
    | .rewindCopy s => .inr (.inr (.inl (10, s)))
    | .peek1 c0 => .inr (.inr (.inr (.inl (false, c0))))
    | .bwd inc => .inr (.inr (.inr (.inl (true, inc))))
    | .fwd b c0 prev cur => .inr (.inr (.inr (.inr (b, c0, prev, cur))))
  exact Finite.of_injective code (by
    intro a b h
    cases a <;> cases b <;> simp [code] at h ⊢
    all_goals exact h)

/-- Entry state of multiply stage `s` (or `initArena` once all `d` stages finish). -/
def stageEntry {A : Type} {C : ℕ} (d s : ℕ) : State A C d :=
  if h : s < d then .popSrc ⟨s, h⟩ else .initArena

/-- Injective input symbol embedding into `Sym A`. -/
def symEmbed {A : Type} (a0 : A) : Option Bool ↪ Sym A :=
  ⟨fun b => ⟨b, false, false, false, false, false, a0, a0⟩,
    fun _ _ h => congrArg Sym.inp h⟩

/-- Transition table of the simulating one-tape TM. -/
def simProg {A : Type} (L : Local A) (g : Bool → Option Bool → A) (C d : ℕ) :
    State A C d → Sym A → Instruction (State A C d) (Sym A)
  | .bootMark, sym =>
    .single ⟨.initC ⟨0, Nat.zero_lt_succ C⟩, { sym with isOrig := true }, .stay⟩
  | .initC i, sym =>
    if h : i.val < C then
      .single ⟨.initC ⟨i.val + 1, Nat.succ_lt_succ h⟩, { sym with src := true }, .right⟩
    else
      .single ⟨.initRewind, sym, .stay⟩
  | .initRewind, sym =>
    if sym.isOrig then
      .single ⟨stageEntry d 0, sym, .stay⟩
    else
      .single ⟨.initRewind, sym, .left⟩
  | .popSrc s, sym =>
    if sym.src then
      .single ⟨.scanSrc s, sym, .right⟩
    else
      .single ⟨.copyDst s, sym, .stay⟩
  | .scanSrc s, sym =>
    if sym.src then
      .single ⟨.scanSrc s, sym, .right⟩
    else
      .single ⟨.clearSrc s, sym, .left⟩
  | .clearSrc s, sym =>
    .single ⟨.rewindSrc s, { sym with src := false }, .stay⟩
  | .rewindSrc s, sym =>
    if sym.isOrig then
      .single ⟨.findInp s, sym, .stay⟩
    else
      .single ⟨.rewindSrc s, sym, .left⟩
  | .findInp s, sym =>
    if sym.inpMark then
      .single ⟨.findInp s, sym, .right⟩
    else if sym.inp.isSome then
      .single ⟨.appendMore s, { sym with inpMark := true }, .stay⟩
    else
      .single ⟨.appendLast s, sym, .stay⟩
  | .appendMore s, sym =>
    if sym.dst then
      .single ⟨.appendMore s, sym, .right⟩
    else
      .single ⟨.rewindKeep s, { sym with dst := true }, .stay⟩
  | .rewindKeep s, sym =>
    if sym.isOrig then
      .single ⟨.findInp s, sym, .stay⟩
    else
      .single ⟨.rewindKeep s, sym, .left⟩
  | .appendLast s, sym =>
    if sym.dst then
      .single ⟨.appendLast s, sym, .right⟩
    else
      .single ⟨.rewindClear s, { sym with dst := true }, .stay⟩
  | .rewindClear s, sym =>
    if sym.isOrig then
      .single ⟨.popSrc s, { sym with inpMark := false }, .stay⟩
    else
      .single ⟨.rewindClear s, { sym with inpMark := false }, .left⟩
  | .copyDst s, sym =>
    if sym.dst then
      .single ⟨.copyDst s, { sym with src := true, dst := false }, .right⟩
    else
      .single ⟨.rewindCopy s, sym, .stay⟩
  | .rewindCopy s, sym =>
    if sym.isOrig then
      .single ⟨stageEntry d (s.val + 1), sym, .stay⟩
    else
      .single ⟨.rewindCopy s, sym, .left⟩
  | .initArena, sym =>
    let v := g sym.isOrig sym.inp
    if sym.src then
      .single ⟨.initArena, { sym with active := true, val := v }, .right⟩
    else
      .single ⟨.rewindArena, { sym with active := true, val := v }, .stay⟩
  | .rewindArena, sym =>
    if sym.isOrig then
      .single ⟨.peek1 sym.val, sym, .right⟩
    else
      .single ⟨.rewindArena, sym, .left⟩
  | .peek1 c0, sym =>
    if sym.active then
      let newF := L.advance true false c0 c0 c0 sym.val
      let newT := L.advance true true c0 c0 c0 sym.val
      .branch
        ⟨.fwd false c0 c0 sym.val, { sym with saved := newF }, .right⟩
        ⟨.fwd true c0 c0 sym.val, { sym with saved := newT }, .right⟩
    else
      .stop (L.accept c0)
  | .fwd b c0 prev cur, sym =>
    if sym.active then
      let newPrev := L.advance false b c0 prev cur sym.val
      .single ⟨.fwd b c0 cur sym.val, { sym with saved := newPrev }, .right⟩
    else
      .single ⟨.turn, sym, .left⟩
  | .turn, sym =>
    .single ⟨.bwd sym.saved, { sym with active := false }, .left⟩
  | .bwd inc, sym =>
    if sym.isOrig then
      .single ⟨.peek1 inc, { sym with val := inc }, .right⟩
    else
      .single ⟨.bwd sym.saved, { sym with val := inc }, .left⟩

/-- The one-tape TM simulating `(L, g, C, d)`. -/
def simTM {A : Type} (L : Local A) (g : Bool → Option Bool → A) (C d : ℕ)
    [Fintype (State A C d)] [Fintype (Sym A)] : TM (State A C d) (Sym A) where
  initial := .bootMark
  symbol := symEmbed (g false none)
  program := simProg L g C d

/-! ### Track predicates and Phase 1 exact tape helpers -/

/-- Characteristic indicator of `[0, k)` on `ℤ`. -/
def pref (k : ℕ) (z : ℤ) : Bool := decide (0 ≤ z ∧ z < (k : ℤ))

/-- Characteristic indicator of `[j, k)` on `ℤ`. -/
def seg (j k : ℕ) (z : ℤ) : Bool := decide ((j : ℤ) ≤ z ∧ z < (k : ℤ))

/-- Permanent input track induced by `x : List Bool`. -/
def inpTrack (x : List Bool) (z : ℤ) : Option Bool :=
  if z < 0 then none else x[z.toNat]?

/-- Phase 1 tape parameterized by its four mutable boolean tracks. -/
def p1Tape {A : Type} (x : List Bool) (a0 : A)
    (isOrig src dst inpMark : ℤ → Bool) : ℤ → Sym A :=
  fun z => ⟨inpTrack x z, isOrig z, src z, dst z, inpMark z, false, a0, a0⟩

private theorem ite_self_tape {α : Type} (tape : ℤ → α) (p : ℤ) :
    (fun z : ℤ => if z = p then tape p else tape z) = tape := by
  funext z; split_ifs with hz <;> [rw [hz]; rfl]

private theorem pref_zero (z : ℤ) : pref 0 z = false := by
  simp only [pref, Nat.cast_zero, decide_eq_false_iff_not]; omega

private theorem pref_at_lt {j k : ℕ} (h : j < k) : pref k (j : ℤ) = true := by
  simp only [pref, decide_eq_true_eq]; omega

private theorem pref_at_self (k : ℕ) : pref k (k : ℤ) = false := by
  simp only [pref, decide_eq_false_iff_not]; omega

private theorem pref_one_zero : pref 1 (0 : ℤ) = true := by
  simp only [pref, decide_eq_true_eq]; omega

private theorem pref_one_succ (j : ℕ) : pref 1 ((j + 1 : ℕ) : ℤ) = false := by
  simp only [pref, decide_eq_false_iff_not]; omega

private theorem seg_zero (k : ℕ) : seg 0 k = pref k := by
  funext z; simp [seg, pref]

private theorem seg_self (k : ℕ) : seg k k = pref 0 := by
  funext z; simp only [seg, pref, Nat.cast_zero, decide_eq_decide]; omega

private theorem seg_at_lt {j k : ℕ} (h : j < k) : seg j k (j : ℤ) = true := by
  simp only [seg, decide_eq_true_eq]; omega

private theorem inpTrack_nat (x : List Bool) (j : ℕ) : inpTrack x (j : ℤ) = x[j]? := by
  simp [inpTrack]

private theorem p1Tape_set_isOrig {A : Type} (x : List Bool) (a0 : A) (src dst inpMark : ℤ → Bool) :
    (fun z : ℤ => if z = 0 then { p1Tape x a0 (pref 0) src dst inpMark 0 with isOrig := true }
      else p1Tape x a0 (pref 0) src dst inpMark z) =
    p1Tape x a0 (pref 1) src dst inpMark := by
  funext z
  by_cases hz : z = 0
  · subst hz; simp [p1Tape, pref]
  · simp only [hz, ↓reduceIte, p1Tape, Sym.mk.injEq, true_and, and_true]
    simp only [pref, Nat.cast_zero, Nat.cast_one, decide_eq_decide]; omega

private theorem p1Tape_set_src {A : Type} (x : List Bool) (a0 : A) (isOrig dst inpMark : ℤ → Bool)
    (j : ℕ) :
    (fun z : ℤ => if z = (j : ℤ) then { p1Tape x a0 isOrig (pref j) dst inpMark (j : ℤ) with src := true }
      else p1Tape x a0 isOrig (pref j) dst inpMark z) =
    p1Tape x a0 isOrig (pref (j + 1)) dst inpMark := by
  funext z
  by_cases hz : z = (j : ℤ)
  · subst hz; simp only [↓reduceIte, p1Tape, Sym.mk.injEq, true_and, and_true]; exact (pref_at_lt (Nat.lt_succ_self j)).symm
  · simp only [hz, ↓reduceIte, p1Tape, Sym.mk.injEq, true_and, and_true]
    simp only [pref, decide_eq_decide]; omega

private theorem p1Tape_clear_src {A : Type} (x : List Bool) (a0 : A) (isOrig dst inpMark : ℤ → Bool)
    (j : ℕ) :
    (fun z : ℤ => if z = (j : ℤ) then { p1Tape x a0 isOrig (pref (j + 1)) dst inpMark (j : ℤ) with src := false }
      else p1Tape x a0 isOrig (pref (j + 1)) dst inpMark z) =
    p1Tape x a0 isOrig (pref j) dst inpMark := by
  funext z
  by_cases hz : z = (j : ℤ)
  · subst hz; simp only [↓reduceIte, p1Tape, Sym.mk.injEq, true_and, and_true]; exact (pref_at_self j).symm
  · simp only [hz, ↓reduceIte, p1Tape, Sym.mk.injEq, true_and, and_true]
    simp only [pref, decide_eq_decide]; omega

private theorem p1Tape_set_dst {A : Type} (x : List Bool) (a0 : A) (isOrig src inpMark : ℤ → Bool)
    (j : ℕ) :
    (fun z : ℤ => if z = (j : ℤ) then { p1Tape x a0 isOrig src (pref j) inpMark (j : ℤ) with dst := true }
      else p1Tape x a0 isOrig src (pref j) inpMark z) =
    p1Tape x a0 isOrig src (pref (j + 1)) inpMark := by
  funext z
  by_cases hz : z = (j : ℤ)
  · subst hz; simp only [↓reduceIte, p1Tape, Sym.mk.injEq, true_and, and_true]; exact (pref_at_lt (Nat.lt_succ_self j)).symm
  · simp only [hz, ↓reduceIte, p1Tape, Sym.mk.injEq, true_and, and_true]
    simp only [pref, decide_eq_decide]; omega

private theorem p1Tape_set_inpMark {A : Type} (x : List Bool) (a0 : A) (isOrig src dst : ℤ → Bool)
    (j : ℕ) :
    (fun z : ℤ => if z = (j : ℤ) then { p1Tape x a0 isOrig src dst (pref j) (j : ℤ) with inpMark := true }
      else p1Tape x a0 isOrig src dst (pref j) z) =
    p1Tape x a0 isOrig src dst (pref (j + 1)) := by
  funext z
  by_cases hz : z = (j : ℤ)
  · subst hz; simp only [↓reduceIte, p1Tape, Sym.mk.injEq, true_and, and_true]; exact (pref_at_lt (Nat.lt_succ_self j)).symm
  · simp only [hz, ↓reduceIte, p1Tape, Sym.mk.injEq, true_and, and_true]
    simp only [pref, decide_eq_decide]; omega

private theorem p1Tape_clear_inpMark {A : Type} (x : List Bool) (a0 : A) (isOrig src dst : ℤ → Bool)
    (n j : ℕ) :
    (fun z : ℤ => if z = (j : ℤ) then { p1Tape x a0 isOrig src dst (pref (min n (j + 1))) (j : ℤ) with inpMark := false }
      else p1Tape x a0 isOrig src dst (pref (min n (j + 1))) z) =
    p1Tape x a0 isOrig src dst (pref (min n j)) := by
  funext z
  by_cases hz : z = (j : ℤ)
  · subst hz
    simp only [↓reduceIte, p1Tape, Sym.mk.injEq, true_and, and_true]
    symm; simp only [pref, decide_eq_false_iff_not]; omega
  · simp only [hz, ↓reduceIte, p1Tape, Sym.mk.injEq, true_and, and_true]
    simp only [pref, decide_eq_decide]; omega

private theorem p1Tape_copy_dst {A : Type} (x : List Bool) (a0 : A) (isOrig inpMark : ℤ → Bool)
    (j M : ℕ) :
    (fun z : ℤ => if z = (j : ℤ) then { p1Tape x a0 isOrig (pref j) (seg j M) inpMark (j : ℤ) with src := true, dst := false }
      else p1Tape x a0 isOrig (pref j) (seg j M) inpMark z) =
    p1Tape x a0 isOrig (pref (j + 1)) (seg (j + 1) M) inpMark := by
  funext z
  by_cases hz : z = (j : ℤ)
  · subst hz
    simp only [↓reduceIte, p1Tape, Sym.mk.injEq, true_and, and_true]
    refine ⟨(pref_at_lt (Nat.lt_succ_self j)).symm, ?_⟩
    symm; simp only [seg, decide_eq_false_iff_not]; omega
  · simp only [hz, ↓reduceIte, p1Tape, Sym.mk.injEq, true_and, and_true]
    refine ⟨?_, ?_⟩
    · simp only [pref, decide_eq_decide]; omega
    · simp only [seg, decide_eq_decide]; omega

/-! ### Exact step-count functions and polynomial upper bounds -/

/-- Remaining steps inside `addNPlus1` starting at index `n - m`. -/
def addNPlus1Rem (n k : ℕ) : ℕ → ℕ
  | 0 => 2 * k + 2 * n + 3
  | m + 1 => (2 * k + 2 * (n - (m + 1)) + 3) + addNPlus1Rem n k m

/-- Exact step count of one `addNPlus1` pass on input length `n` with current `dst` length `k`. -/
def addNPlus1Time (n k : ℕ) : ℕ := addNPlus1Rem n k n

/-- Exact step count of the `popSrc`..`addNPlus1` loop for `rem` remaining `src` marks. -/
def stageLoopTime (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | rem + 1, k => (2 * (rem + 1) + 2) + addNPlus1Time n k + stageLoopTime n rem (k + (n + 1))

/-- Exact step count of one full multiply stage starting from `src` length `L`. -/
def stageTime (n L : ℕ) : ℕ :=
  stageLoopTime n L 0 + (2 * (L * (n + 1)) + 2)

/-- Exact step count of the last `m` multiply stages (out of `d`). -/
def remStagesTime (C d n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => stageTime n (C * (n + 1) ^ (d - (m + 1))) + remStagesTime C d n m

/-- Exact step count of Phase 1 (clock computation + arena initialization). -/
def phase1Time (C d n : ℕ) : ℕ :=
  (2 * C + 3) + remStagesTime C d n d + (2 * (C * (n + 1) ^ d) + 2)

/-- Exact step count of Phase 2 for `r` rounds. -/
def phase2Time : ℕ → ℕ
  | 0 => 0
  | r + 1 => 1 + ((r + 1) + 1 + (r + 1)) + phase2Time r

/-- Exact total step count of `simTM` on any input of length `n`. -/
def totalTime (C d n : ℕ) : ℕ :=
  phase1Time C d n + phase2Time (C * (n + 1) ^ d)

private theorem addNPlus1Rem_le (n k m : ℕ) :
    addNPlus1Rem n k m ≤ (m + 1) * (2 * k + 2 * n + 3) := by
  induction m with
  | zero => simp [addNPlus1Rem]
  | succ m ih =>
    unfold addNPlus1Rem
    have h1 : 2 * k + 2 * (n - (m + 1)) + 3 ≤ 2 * k + 2 * n + 3 := by omega
    have h2 : (m + 1 + 1) * (2 * k + 2 * n + 3) =
        (2 * k + 2 * n + 3) + (m + 1) * (2 * k + 2 * n + 3) := by ring
    omega

private theorem addNPlus1Time_le (n k : ℕ) :
    addNPlus1Time n k ≤ (n + 1) * (2 * k + 2 * n + 3) :=
  addNPlus1Rem_le n k n

private theorem stageLoopTime_le (n rem k : ℕ) :
    stageLoopTime n rem k ≤
      1 + rem * ((2 * rem + 2) + (n + 1) * (2 * (k + rem * (n + 1)) + 2 * n + 3)) := by
  induction rem generalizing k with
  | zero => simp [stageLoopTime]
  | succ rem ih =>
    unfold stageLoopTime
    set B := (2 * (rem + 1) + 2) + (n + 1) * (2 * (k + (rem + 1) * (n + 1)) + 2 * n + 3)
    have ha : addNPlus1Time n k ≤ (n + 1) * (2 * (k + (rem + 1) * (n + 1)) + 2 * n + 3) :=
      (addNPlus1Time_le n k).trans (Nat.mul_le_mul_left _ (by omega))
    have hih := ih (k + (n + 1))
    have hshift : k + (n + 1) + rem * (n + 1) = k + (rem + 1) * (n + 1) := by ring
    rw [hshift] at hih
    have hB : (2 * rem + 2) + (n + 1) * (2 * (k + (rem + 1) * (n + 1)) + 2 * n + 3) ≤ B := by
      dsimp only [B]; omega
    have hih' : stageLoopTime n rem (k + (n + 1)) ≤ 1 + rem * B :=
      hih.trans (Nat.add_le_add_left (Nat.mul_le_mul_left rem hB) 1)
    have hmul : (rem + 1) * B = B + rem * B := by ring
    have hstep : (2 * (rem + 1) + 2) + addNPlus1Time n k ≤ B := by
      dsimp only [B]; omega
    omega

/-- Clean polynomial upper bound for one multiply stage. -/
def stageBound (n L : ℕ) : ℕ :=
  1 + L * ((2 * L + 2) + (n + 1) * (2 * (L * (n + 1)) + 2 * n + 3)) + (2 * (L * (n + 1)) + 2)

private theorem stageTime_le (n L : ℕ) : stageTime n L ≤ stageBound n L := by
  unfold stageTime stageBound
  have h := stageLoopTime_le n L 0
  simp only [Nat.zero_add] at h
  omega

/-- Clean polynomial upper bound for the last `m` multiply stages. -/
def remStagesBound (C d n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => stageBound n (C * (n + 1) ^ (d - (m + 1))) + remStagesBound C d n m

private theorem remStagesTime_le (C d n m : ℕ) :
    remStagesTime C d n m ≤ remStagesBound C d n m := by
  induction m with
  | zero => simp [remStagesTime, remStagesBound]
  | succ m ih =>
    unfold remStagesTime remStagesBound
    exact Nat.add_le_add (stageTime_le n _) ih

private theorem phase2Time_eq (r : ℕ) : phase2Time r = r * r + 3 * r := by
  induction r with
  | zero => simp [phase2Time]
  | succ r ih =>
    unfold phase2Time
    rw [ih]
    ring

/-- Polynomial upper bound for the entire simulation on input length `n`. -/
def totalBound (C d n : ℕ) : ℕ :=
  (2 * C + 3) + remStagesBound C d n d + (2 * (C * (n + 1) ^ d) + 2) +
    ((C * (n + 1) ^ d) * (C * (n + 1) ^ d) + 3 * (C * (n + 1) ^ d))

private theorem totalTime_le_bound (C d n : ℕ) : totalTime C d n ≤ totalBound C d n := by
  unfold totalTime phase1Time totalBound
  rw [phase2Time_eq]
  have h := remStagesTime_le C d n d
  omega

private theorem poly_clock_fn (C s : ℕ) : Poly (fun n => C * (n + 1) ^ s) :=
  .mul (.c C) (.pow (.add .n (.c 1)) s)

private theorem poly_stageBound {L : ℕ → ℕ} (hL : Poly L) :
    Poly (fun n => stageBound n (L n)) := by
  unfold stageBound
  have hn1 : Poly (fun n => n + 1) := .add .n (.c 1)
  have hLn1 : Poly (fun n => L n * (n + 1)) := .mul hL hn1
  exact .add (.add (.c 1)
    (.mul hL (.add (.add (.mul (.c 2) hL) (.c 2))
      (.mul hn1 (.add (.add (.mul (.c 2) hLn1) (.mul (.c 2) .n)) (.c 3))))))
    (.add (.mul (.c 2) hLn1) (.c 2))

private theorem poly_remStagesBound (C d m : ℕ) :
    Poly (fun n => remStagesBound C d n m) := by
  induction m with
  | zero => exact .c 0
  | succ m ih =>
    exact .add (poly_stageBound (poly_clock_fn C (d - (m + 1)))) ih

private theorem poly_totalBound (C d : ℕ) : Poly (totalBound C d) := by
  unfold totalBound
  have ht := poly_clock_fn C d
  exact .add (.add (.add (.c (2 * C + 3)) (poly_remStagesBound C d d))
    (.add (.mul (.c 2) ht) (.c 2)))
    (.add (.mul ht ht) (.mul (.c 3) ht))

/-! ### Phase 1 verification (deterministic clock computation and arena setup) -/

section SimProof
variable {A : Type} (L : Local A) (g : Bool → Option Bool → A) (C d : ℕ)
variable [Fintype (State A C d)] [Fintype (Sym A)]

private abbrev M := simTM L g C d
private abbrev a0 := g false none

private theorem boot_eq (x : List Bool) :
    (M L g C d).boot x =
      ⟨.bootMark, 0, p1Tape x (a0 g) (pref 0) (pref 0) (pref 0) (pref 0)⟩ := by
  dsimp only [M, simTM, TM.boot, symEmbed, a0]
  congr 1
  funext z
  simp only [p1Tape, inpTrack, pref_zero]
  rfl

private theorem initRewind_run (tape : ℤ → Sym A)
    (horig : ∀ z, (tape z).isOrig = pref 1 z) (j : ℕ) :
    DetRun (M L g C d) (j + 1) ⟨.initRewind, (j : ℤ), tape⟩ ⟨stageEntry d 0, 0, tape⟩ := by
  induction j with
  | zero =>
    apply DetRun.single_eq (a := ⟨stageEntry d 0, tape 0, .stay⟩)
    · simp only [TM.fetch, M, simTM, simProg, Nat.cast_zero, horig 0, pref_one_zero, ↓reduceIte]
    · simp [Config.move, ite_self_tape]
  | succ j ih =>
    apply DetRun.step_eq (a := ⟨.initRewind, tape ((j + 1 : ℕ) : ℤ), .left⟩) (c1 := ⟨.initRewind, (j : ℤ), tape⟩)
    · simp only [TM.fetch, M, simTM, simProg, horig ((j + 1 : ℕ) : ℤ), pref_one_succ, Bool.false_eq_true, ↓reduceIte]
    · simp [Config.move, ite_self_tape]
    · exact ih

private theorem initC_run (x : List Bool) (m : ℕ) (hm : m ≤ C) :
    DetRun (M L g C d) (m + 1)
      ⟨.initC ⟨C - m, by omega⟩, ((C - m : ℕ) : ℤ),
        p1Tape x (a0 g) (pref 1) (pref (C - m)) (pref 0) (pref 0)⟩
      ⟨.initRewind, (C : ℤ),
        p1Tape x (a0 g) (pref 1) (pref C) (pref 0) (pref 0)⟩ := by
  induction m with
  | zero =>
    apply DetRun.single_eq (a := ⟨.initRewind, p1Tape x (a0 g) (pref 1) (pref C) (pref 0) (pref 0) (C : ℤ), .stay⟩)
    · simp [TM.fetch, M, simTM, simProg]
    · simp [Config.move, ite_self_tape]
  | succ m ih =>
    have hlt : C - (m + 1) < C := by omega
    have hsucc : C - (m + 1) + 1 = C - m := by omega
    apply DetRun.step_eq
      (a := ⟨.initC ⟨C - (m + 1) + 1, by omega⟩,
        { p1Tape x (a0 g) (pref 1) (pref (C - (m + 1))) (pref 0) (pref 0) ((C - (m + 1) : ℕ) : ℤ) with src := true },
        .right⟩)
      (c1 := ⟨.initC ⟨C - m, by omega⟩, ((C - m : ℕ) : ℤ),
        p1Tape x (a0 g) (pref 1) (pref (C - m)) (pref 0) (pref 0)⟩)
    · simp [TM.fetch, M, simTM, simProg, hlt]
    · simp only [Config.move, p1Tape_set_src]
      congr 1
      · simp [hsucc]
      · exact_mod_cast hsucc
      · rw [hsucc]
    · exact ih (by omega)

private theorem phase1a_run (x : List Bool) :
    DetRun (M L g C d) (2 * C + 3)
      ((M L g C d).boot x)
      ⟨stageEntry d 0, 0, p1Tape x (a0 g) (pref 1) (pref C) (pref 0) (pref 0)⟩ := by
  rw [boot_eq]
  have hboot : DetRun (M L g C d) 1
      ⟨.bootMark, 0, p1Tape x (a0 g) (pref 0) (pref 0) (pref 0) (pref 0)⟩
      ⟨.initC ⟨0, Nat.zero_lt_succ C⟩, (0 : ℤ),
        p1Tape x (a0 g) (pref 1) (pref 0) (pref 0) (pref 0)⟩ := by
    apply DetRun.single_eq
      (a := ⟨.initC ⟨0, Nat.zero_lt_succ C⟩,
        { p1Tape x (a0 g) (pref 0) (pref 0) (pref 0) (pref 0) 0 with isOrig := true }, .stay⟩)
    · simp [TM.fetch, M, simTM, simProg]
    · simp only [Config.move, p1Tape_set_isOrig]
  have hc := initC_run L g C d x C le_rfl
  simp only [Nat.sub_self, Nat.cast_zero] at hc
  have hr := initRewind_run L g C d
    (p1Tape x (a0 g) (pref 1) (pref C) (pref 0) (pref 0)) (fun _ => rfl) C
  have h := (hboot.trans hc).trans hr
  have hlen : 1 + (C + 1) + (C + 1) = 2 * C + 3 := by omega
  rwa [hlen] at h

private theorem findInp_scan (x : List Bool) (s : Fin d) (src dst : ℤ → Bool) (i m : ℕ)
    (hm : m ≤ i) :
    DetRun (M L g C d) m
      ⟨.findInp s, ((i - m : ℕ) : ℤ), p1Tape x (a0 g) (pref 1) src dst (pref i)⟩
      ⟨.findInp s, (i : ℤ), p1Tape x (a0 g) (pref 1) src dst (pref i)⟩ := by
  induction m with
  | zero =>
    simp [DetRun]
  | succ m ih =>
    have hlt : i - (m + 1) < i := by omega
    have hsucc : i - (m + 1) + 1 = i - m := by omega
    apply DetRun.step_eq
      (a := ⟨.findInp s, p1Tape x (a0 g) (pref 1) src dst (pref i) ((i - (m + 1) : ℕ) : ℤ), .right⟩)
      (c1 := ⟨.findInp s, ((i - m : ℕ) : ℤ), p1Tape x (a0 g) (pref 1) src dst (pref i)⟩)
    · simp only [TM.fetch, M, simTM, simProg, p1Tape, pref_at_lt hlt, ↓reduceIte]
    · simp only [Config.move, ite_self_tape]
      congr 1
      exact_mod_cast hsucc
    · exact ih (by omega)

private theorem appendMore_run (x : List Bool) (s : Fin d) (src inpMark : ℤ → Bool)
    (k m : ℕ) (hm : m ≤ k) :
    DetRun (M L g C d) (m + 1)
      ⟨.appendMore s, ((k - m : ℕ) : ℤ), p1Tape x (a0 g) (pref 1) src (pref k) inpMark⟩
      ⟨.rewindKeep s, (k : ℤ), p1Tape x (a0 g) (pref 1) src (pref (k + 1)) inpMark⟩ := by
  induction m with
  | zero =>
    apply DetRun.single_eq
      (a := ⟨.rewindKeep s,
        { p1Tape x (a0 g) (pref 1) src (pref k) inpMark (k : ℤ) with dst := true }, .stay⟩)
    · simp only [Nat.sub_zero, TM.fetch, M, simTM, simProg, p1Tape, pref_at_self, Bool.false_eq_true, ↓reduceIte]
    · simp only [Nat.sub_zero, Config.move, p1Tape_set_dst]
  | succ m ih =>
    have hlt : k - (m + 1) < k := by omega
    have hsucc : k - (m + 1) + 1 = k - m := by omega
    apply DetRun.step_eq
      (a := ⟨.appendMore s,
        p1Tape x (a0 g) (pref 1) src (pref k) inpMark ((k - (m + 1) : ℕ) : ℤ), .right⟩)
      (c1 := ⟨.appendMore s, ((k - m : ℕ) : ℤ), p1Tape x (a0 g) (pref 1) src (pref k) inpMark⟩)
    · simp only [TM.fetch, M, simTM, simProg, p1Tape, pref_at_lt hlt, ↓reduceIte]
    · simp only [Config.move, ite_self_tape]
      congr 1
      exact_mod_cast hsucc
    · exact ih (by omega)

private theorem rewindKeep_run (s : Fin d) (tape : ℤ → Sym A)
    (horig : ∀ z, (tape z).isOrig = pref 1 z) (j : ℕ) :
    DetRun (M L g C d) (j + 1) ⟨.rewindKeep s, (j : ℤ), tape⟩ ⟨.findInp s, 0, tape⟩ := by
  induction j with
  | zero =>
    apply DetRun.single_eq (a := ⟨.findInp s, tape 0, .stay⟩)
    · simp only [TM.fetch, M, simTM, simProg, Nat.cast_zero, horig 0, pref_one_zero, ↓reduceIte]
    · simp [Config.move, ite_self_tape]
  | succ j ih =>
    apply DetRun.step_eq
      (a := ⟨.rewindKeep s, tape ((j + 1 : ℕ) : ℤ), .left⟩)
      (c1 := ⟨.rewindKeep s, (j : ℤ), tape⟩)
    · simp only [TM.fetch, M, simTM, simProg, horig ((j + 1 : ℕ) : ℤ), pref_one_succ, Bool.false_eq_true, ↓reduceIte]
    · simp [Config.move, ite_self_tape]
    · exact ih

private theorem appendLast_run (x : List Bool) (s : Fin d) (src inpMark : ℤ → Bool)
    (k m : ℕ) (hm : m ≤ k) :
    DetRun (M L g C d) (m + 1)
      ⟨.appendLast s, ((k - m : ℕ) : ℤ), p1Tape x (a0 g) (pref 1) src (pref k) inpMark⟩
      ⟨.rewindClear s, (k : ℤ), p1Tape x (a0 g) (pref 1) src (pref (k + 1)) inpMark⟩ := by
  induction m with
  | zero =>
    apply DetRun.single_eq
      (a := ⟨.rewindClear s,
        { p1Tape x (a0 g) (pref 1) src (pref k) inpMark (k : ℤ) with dst := true }, .stay⟩)
    · simp only [Nat.sub_zero, TM.fetch, M, simTM, simProg, p1Tape, pref_at_self, Bool.false_eq_true, ↓reduceIte]
    · simp only [Nat.sub_zero, Config.move, p1Tape_set_dst]
  | succ m ih =>
    have hlt : k - (m + 1) < k := by omega
    have hsucc : k - (m + 1) + 1 = k - m := by omega
    apply DetRun.step_eq
      (a := ⟨.appendLast s,
        p1Tape x (a0 g) (pref 1) src (pref k) inpMark ((k - (m + 1) : ℕ) : ℤ), .right⟩)
      (c1 := ⟨.appendLast s, ((k - m : ℕ) : ℤ), p1Tape x (a0 g) (pref 1) src (pref k) inpMark⟩)
    · simp only [TM.fetch, M, simTM, simProg, p1Tape, pref_at_lt hlt, ↓reduceIte]
    · simp only [Config.move, ite_self_tape]
      congr 1
      exact_mod_cast hsucc
    · exact ih (by omega)

private theorem rewindClear_run (x : List Bool) (s : Fin d) (src dst : ℤ → Bool) (n j : ℕ) :
    DetRun (M L g C d) (j + 1)
      ⟨.rewindClear s, (j : ℤ), p1Tape x (a0 g) (pref 1) src dst (pref (min n (j + 1)))⟩
      ⟨.popSrc s, 0, p1Tape x (a0 g) (pref 1) src dst (pref 0)⟩ := by
  induction j with
  | zero =>
    apply DetRun.single_eq
      (a := ⟨.popSrc s,
        { p1Tape x (a0 g) (pref 1) src dst (pref (min n 1)) (0 : ℤ) with inpMark := false }, .stay⟩)
    · simp only [TM.fetch, M, simTM, simProg, p1Tape, Nat.cast_zero, pref_one_zero, ↓reduceIte]
    · have hc := p1Tape_clear_inpMark x (a0 g) (pref 1) src dst n 0
      simp only [Nat.cast_zero, Nat.min_zero] at hc
      simp only [Config.move, Nat.cast_zero, hc]
  | succ j ih =>
    apply DetRun.step_eq
      (a := ⟨.rewindClear s,
        { p1Tape x (a0 g) (pref 1) src dst (pref (min n (j + 2))) ((j + 1 : ℕ) : ℤ) with inpMark := false },
        .left⟩)
      (c1 := ⟨.rewindClear s, (j : ℤ), p1Tape x (a0 g) (pref 1) src dst (pref (min n (j + 1)))⟩)
    · simp only [TM.fetch, M, simTM, simProg, p1Tape, pref_one_succ, Bool.false_eq_true, ↓reduceIte]
    · simp only [Config.move, p1Tape_clear_inpMark]
      simp
    · exact ih

private theorem addNPlus1_loop (x : List Bool) (s : Fin d) (src : ℤ → Bool) (k m : ℕ)
    (hm : m ≤ x.length) :
    DetRun (M L g C d) (addNPlus1Rem x.length k m)
      ⟨.findInp s, 0, p1Tape x (a0 g) (pref 1) src (pref (k + (x.length - m))) (pref (x.length - m))⟩
      ⟨.popSrc s, 0, p1Tape x (a0 g) (pref 1) src (pref (k + (x.length + 1))) (pref 0)⟩ := by
  induction m with
  | zero =>
    simp only [Nat.sub_zero, addNPlus1Rem]
    have h1 := findInp_scan L g C d x s src (pref (k + x.length)) x.length x.length le_rfl
    simp only [Nat.sub_self, Nat.cast_zero] at h1
    have hnone : x[x.length]? = none := List.getElem?_eq_none le_rfl
    have h2 : DetRun (M L g C d) 1
        ⟨.findInp s, (x.length : ℤ), p1Tape x (a0 g) (pref 1) src (pref (k + x.length)) (pref x.length)⟩
        ⟨.appendLast s, (x.length : ℤ), p1Tape x (a0 g) (pref 1) src (pref (k + x.length)) (pref x.length)⟩ := by
      apply DetRun.single_eq
        (a := ⟨.appendLast s,
          p1Tape x (a0 g) (pref 1) src (pref (k + x.length)) (pref x.length) (x.length : ℤ), .stay⟩)
      · simp only [TM.fetch, M, simTM, simProg, p1Tape, pref_at_self, inpTrack_nat, hnone,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      · simp [Config.move, ite_self_tape]
    have h3 := appendLast_run L g C d x s src (pref x.length) (k + x.length) k (by omega)
    have hsub : k + x.length - k = x.length := by omega
    rw [hsub] at h3
    have hmin : min x.length (k + x.length + 1) = x.length := by omega
    have h4 := rewindClear_run L g C d x s src (pref (k + x.length + 1)) x.length (k + x.length)
    rw [hmin] at h4
    have hall := ((h1.trans h2).trans h3).trans h4
    have hlen : x.length + 1 + (k + 1) + (k + x.length + 1) = 2 * k + 2 * x.length + 3 := by omega
    have hadd : k + x.length + 1 = k + (x.length + 1) := by omega
    rwa [hlen, hadd] at hall
  | succ m ih =>
    set i := x.length - (m + 1)
    have hilt : i < x.length := by omega
    have hisucc : i + 1 = x.length - m := by omega
    have h1 := findInp_scan L g C d x s src (pref (k + i)) i i le_rfl
    simp only [Nat.sub_self, Nat.cast_zero] at h1
    have hsome : (x[i]?).isSome = true := by simp [List.getElem?_eq_getElem hilt]
    have h2 : DetRun (M L g C d) 1
        ⟨.findInp s, (i : ℤ), p1Tape x (a0 g) (pref 1) src (pref (k + i)) (pref i)⟩
        ⟨.appendMore s, (i : ℤ), p1Tape x (a0 g) (pref 1) src (pref (k + i)) (pref (i + 1))⟩ := by
      apply DetRun.single_eq
        (a := ⟨.appendMore s,
          { p1Tape x (a0 g) (pref 1) src (pref (k + i)) (pref i) (i : ℤ) with inpMark := true }, .stay⟩)
      · simp only [TM.fetch, M, simTM, simProg, p1Tape, pref_at_self, inpTrack_nat, hsome,
          Bool.false_eq_true, ↓reduceIte]
      · simp only [Config.move, p1Tape_set_inpMark]
    have h3 := appendMore_run L g C d x s src (pref (i + 1)) (k + i) k (by omega)
    have hsub : k + i - k = i := by omega
    rw [hsub] at h3
    have h4 := rewindKeep_run L g C d s
      (p1Tape x (a0 g) (pref 1) src (pref (k + i + 1)) (pref (i + 1))) (fun _ => rfl) (k + i)
    have hiter := ((h1.trans h2).trans h3).trans h4
    have hlen : i + 1 + (k + 1) + (k + i + 1) = 2 * k + 2 * i + 3 := by omega
    rw [hlen] at hiter
    have hki : k + i + 1 = k + (x.length - m) := by omega
    rw [hki, hisucc] at hiter
    exact hiter.trans (ih (by omega))

private theorem addNPlus1_run (x : List Bool) (s : Fin d) (src : ℤ → Bool) (k : ℕ) :
    DetRun (M L g C d) (addNPlus1Time x.length k)
      ⟨.findInp s, 0, p1Tape x (a0 g) (pref 1) src (pref k) (pref 0)⟩
      ⟨.popSrc s, 0, p1Tape x (a0 g) (pref 1) src (pref (k + (x.length + 1))) (pref 0)⟩ := by
  have h := addNPlus1_loop L g C d x s src k x.length le_rfl
  simpa [addNPlus1Time] using h

private theorem scanSrc_run (x : List Bool) (s : Fin d) (dst : ℤ → Bool) (rem m : ℕ)
    (hm : m ≤ rem) :
    DetRun (M L g C d) (m + 1)
      ⟨.scanSrc s, ((rem + 1 - m : ℕ) : ℤ), p1Tape x (a0 g) (pref 1) (pref (rem + 1)) dst (pref 0)⟩
      ⟨.clearSrc s, (rem : ℤ), p1Tape x (a0 g) (pref 1) (pref (rem + 1)) dst (pref 0)⟩ := by
  induction m with
  | zero =>
    apply DetRun.single_eq
      (a := ⟨.clearSrc s,
        p1Tape x (a0 g) (pref 1) (pref (rem + 1)) dst (pref 0) ((rem + 1 : ℕ) : ℤ), .left⟩)
    · simp only [Nat.sub_zero, TM.fetch, M, simTM, simProg, p1Tape, pref_at_self, Bool.false_eq_true, ↓reduceIte]
    · simp [Config.move, ite_self_tape]
  | succ m ih =>
    have hlt : rem + 1 - (m + 1) < rem + 1 := by omega
    have hsucc : rem + 1 - (m + 1) + 1 = rem + 1 - m := by omega
    apply DetRun.step_eq
      (a := ⟨.scanSrc s,
        p1Tape x (a0 g) (pref 1) (pref (rem + 1)) dst (pref 0) ((rem + 1 - (m + 1) : ℕ) : ℤ), .right⟩)
      (c1 := ⟨.scanSrc s, ((rem + 1 - m : ℕ) : ℤ),
        p1Tape x (a0 g) (pref 1) (pref (rem + 1)) dst (pref 0)⟩)
    · simp only [TM.fetch, M, simTM, simProg, p1Tape, pref_at_lt hlt, ↓reduceIte]
    · simp only [Config.move, ite_self_tape]
      congr 1
      exact_mod_cast hsucc
    · exact ih (by omega)

private theorem rewindSrc_run (s : Fin d) (tape : ℤ → Sym A)
    (horig : ∀ z, (tape z).isOrig = pref 1 z) (j : ℕ) :
    DetRun (M L g C d) (j + 1) ⟨.rewindSrc s, (j : ℤ), tape⟩ ⟨.findInp s, 0, tape⟩ := by
  induction j with
  | zero =>
    apply DetRun.single_eq (a := ⟨.findInp s, tape 0, .stay⟩)
    · simp only [TM.fetch, M, simTM, simProg, Nat.cast_zero, horig 0, pref_one_zero, ↓reduceIte]
    · simp [Config.move, ite_self_tape]
  | succ j ih =>
    apply DetRun.step_eq
      (a := ⟨.rewindSrc s, tape ((j + 1 : ℕ) : ℤ), .left⟩)
      (c1 := ⟨.rewindSrc s, (j : ℤ), tape⟩)
    · simp only [TM.fetch, M, simTM, simProg, horig ((j + 1 : ℕ) : ℤ), pref_one_succ, Bool.false_eq_true, ↓reduceIte]
    · simp [Config.move, ite_self_tape]
    · exact ih

private theorem stageLoop_run (x : List Bool) (s : Fin d) (rem k : ℕ) :
    DetRun (M L g C d) (stageLoopTime x.length rem k)
      ⟨.popSrc s, 0, p1Tape x (a0 g) (pref 1) (pref rem) (pref k) (pref 0)⟩
      ⟨.copyDst s, 0, p1Tape x (a0 g) (pref 1) (pref 0) (pref (k + rem * (x.length + 1))) (pref 0)⟩ := by
  induction rem generalizing k with
  | zero =>
    simp only [stageLoopTime, Nat.zero_mul, Nat.add_zero]
    apply DetRun.single_eq
      (a := ⟨.copyDst s, p1Tape x (a0 g) (pref 1) (pref 0) (pref k) (pref 0) 0, .stay⟩)
    · simp only [TM.fetch, M, simTM, simProg, p1Tape, pref_zero, Bool.false_eq_true, ↓reduceIte]
    · simp [Config.move, ite_self_tape]
  | succ rem ih =>
    unfold stageLoopTime
    have hpop : DetRun (M L g C d) 1
        ⟨.popSrc s, 0, p1Tape x (a0 g) (pref 1) (pref (rem + 1)) (pref k) (pref 0)⟩
        ⟨.scanSrc s, (1 : ℤ), p1Tape x (a0 g) (pref 1) (pref (rem + 1)) (pref k) (pref 0)⟩ := by
      have h0 : pref (rem + 1) (0 : ℤ) = true := pref_at_lt (Nat.zero_lt_succ rem)
      apply DetRun.single_eq
        (a := ⟨.scanSrc s, p1Tape x (a0 g) (pref 1) (pref (rem + 1)) (pref k) (pref 0) 0, .right⟩)
      · simp only [TM.fetch, M, simTM, simProg, p1Tape, h0, ↓reduceIte]
      · simp [Config.move, ite_self_tape]
    have hscan := scanSrc_run L g C d x s (pref k) rem rem le_rfl
    have hsub : rem + 1 - rem = 1 := by omega
    rw [hsub] at hscan
    simp only [Nat.cast_one] at hscan
    have hclear : DetRun (M L g C d) 1
        ⟨.clearSrc s, (rem : ℤ), p1Tape x (a0 g) (pref 1) (pref (rem + 1)) (pref k) (pref 0)⟩
        ⟨.rewindSrc s, (rem : ℤ), p1Tape x (a0 g) (pref 1) (pref rem) (pref k) (pref 0)⟩ := by
      apply DetRun.single_eq
        (a := ⟨.rewindSrc s,
          { p1Tape x (a0 g) (pref 1) (pref (rem + 1)) (pref k) (pref 0) (rem : ℤ) with src := false },
          .stay⟩)
      · simp [TM.fetch, M, simTM, simProg]
      · simp only [Config.move, p1Tape_clear_src]
    have hrew := rewindSrc_run L g C d s
      (p1Tape x (a0 g) (pref 1) (pref rem) (pref k) (pref 0)) (fun _ => rfl) rem
    have hpopall := ((hpop.trans hscan).trans hclear).trans hrew
    have hlen : 1 + (rem + 1) + 1 + (rem + 1) = 2 * (rem + 1) + 2 := by omega
    rw [hlen] at hpopall
    have hadd := addNPlus1_run L g C d x s (pref rem) k
    have hrest := ih (k + (x.length + 1))
    have htot := (hpopall.trans hadd).trans hrest
    have hmul : k + (x.length + 1) + rem * (x.length + 1) = k + (rem + 1) * (x.length + 1) := by ring
    rwa [hmul] at htot

private theorem copyDst_run (x : List Bool) (s : Fin d) (K m : ℕ) (hm : m ≤ K) :
    DetRun (M L g C d) (m + 1)
      ⟨.copyDst s, ((K - m : ℕ) : ℤ), p1Tape x (a0 g) (pref 1) (pref (K - m)) (seg (K - m) K) (pref 0)⟩
      ⟨.rewindCopy s, (K : ℤ), p1Tape x (a0 g) (pref 1) (pref K) (pref 0) (pref 0)⟩ := by
  induction m with
  | zero =>
    simp only [Nat.sub_zero, seg_self]
    apply DetRun.single_eq
      (a := ⟨.rewindCopy s, p1Tape x (a0 g) (pref 1) (pref K) (pref 0) (pref 0) (K : ℤ), .stay⟩)
    · simp only [TM.fetch, M, simTM, simProg, p1Tape, pref_zero, Bool.false_eq_true, ↓reduceIte]
    · simp [Config.move, ite_self_tape]
  | succ m ih =>
    have hlt : K - (m + 1) < K := by omega
    have hsucc : K - (m + 1) + 1 = K - m := by omega
    apply DetRun.step_eq
      (a := ⟨.copyDst s,
        { p1Tape x (a0 g) (pref 1) (pref (K - (m + 1))) (seg (K - (m + 1)) K) (pref 0) ((K - (m + 1) : ℕ) : ℤ)
          with src := true, dst := false },
        .right⟩)
      (c1 := ⟨.copyDst s, ((K - m : ℕ) : ℤ),
        p1Tape x (a0 g) (pref 1) (pref (K - m)) (seg (K - m) K) (pref 0)⟩)
    · simp only [TM.fetch, M, simTM, simProg, p1Tape, seg_at_lt hlt, ↓reduceIte]
    · simp only [Config.move, p1Tape_copy_dst]
      congr 1
      · exact_mod_cast hsucc
      · rw [hsucc]
    · exact ih (by omega)

private theorem rewindCopy_run (s : Fin d) (tape : ℤ → Sym A)
    (horig : ∀ z, (tape z).isOrig = pref 1 z) (j : ℕ) :
    DetRun (M L g C d) (j + 1)
      ⟨.rewindCopy s, (j : ℤ), tape⟩
      ⟨stageEntry d (s.val + 1), 0, tape⟩ := by
  induction j with
  | zero =>
    apply DetRun.single_eq (a := ⟨stageEntry d (s.val + 1), tape 0, .stay⟩)
    · simp only [TM.fetch, M, simTM, simProg, Nat.cast_zero, horig 0, pref_one_zero, ↓reduceIte]
    · simp [Config.move, ite_self_tape]
  | succ j ih =>
    apply DetRun.step_eq
      (a := ⟨.rewindCopy s, tape ((j + 1 : ℕ) : ℤ), .left⟩)
      (c1 := ⟨.rewindCopy s, (j : ℤ), tape⟩)
    · simp only [TM.fetch, M, simTM, simProg, horig ((j + 1 : ℕ) : ℤ), pref_one_succ, Bool.false_eq_true, ↓reduceIte]
    · simp [Config.move, ite_self_tape]
    · exact ih

private theorem stage_run (x : List Bool) (s : Fin d) (len : ℕ) :
    DetRun (M L g C d) (stageTime x.length len)
      ⟨.popSrc s, 0, p1Tape x (a0 g) (pref 1) (pref len) (pref 0) (pref 0)⟩
      ⟨stageEntry d (s.val + 1), 0,
        p1Tape x (a0 g) (pref 1) (pref (len * (x.length + 1))) (pref 0) (pref 0)⟩ := by
  unfold stageTime
  have h1 := stageLoop_run L g C d x s len 0
  simp only [Nat.zero_add] at h1
  have h2 := copyDst_run L g C d x s (len * (x.length + 1)) (len * (x.length + 1)) le_rfl
  simp only [Nat.sub_self, Nat.cast_zero, seg_zero] at h2
  have h3 := rewindCopy_run L g C d s
    (p1Tape x (a0 g) (pref 1) (pref (len * (x.length + 1))) (pref 0) (pref 0))
    (fun _ => rfl) (len * (x.length + 1))
  have h23 := h2.trans h3
  have hlen : len * (x.length + 1) + 1 + (len * (x.length + 1) + 1) =
      2 * (len * (x.length + 1)) + 2 := by omega
  rw [hlen] at h23
  exact h1.trans h23

private theorem phase1b_run (x : List Bool) (m : ℕ) (hm : m ≤ d) :
    DetRun (M L g C d) (remStagesTime C d x.length m)
      ⟨stageEntry d (d - m), 0,
        p1Tape x (a0 g) (pref 1) (pref (C * (x.length + 1) ^ (d - m))) (pref 0) (pref 0)⟩
      ⟨.initArena, 0,
        p1Tape x (a0 g) (pref 1) (pref (C * (x.length + 1) ^ d)) (pref 0) (pref 0)⟩ := by
  induction m with
  | zero =>
    simp [remStagesTime, stageEntry, DetRun]
  | succ m ih =>
    unfold remStagesTime
    have hlt : d - (m + 1) < d := by omega
    have hsucc : d - (m + 1) + 1 = d - m := by omega
    have hentry : stageEntry (A := A) (C := C) d (d - (m + 1)) = .popSrc ⟨d - (m + 1), hlt⟩ := by
      simp [stageEntry, hlt]
    rw [hentry]
    have hst := stage_run L g C d x ⟨d - (m + 1), hlt⟩ (C * (x.length + 1) ^ (d - (m + 1)))
    have hpow : C * (x.length + 1) ^ (d - (m + 1)) * (x.length + 1) =
        C * (x.length + 1) ^ (d - m) := by
      rw [Nat.mul_assoc, ← pow_succ, hsucc]
    simp only [hsucc, hpow] at hst
    exact hst.trans (ih (by omega))

/-! ### Phase 1c (arena initialization) and Phase 2 (shrinking-light-cone sweep) -/

/-- Phase 2 loop invariant at cell `1`, state `peek1`, with `r` remaining rounds
    and most-recent-first branch history `bs`. -/
def Phase2Inv (x : List Bool) (bs : List Bool) (r : ℕ) (tape : ℤ → Sym A) : Prop :=
  (∀ z : ℤ, (tape z).isOrig = pref 1 z) ∧
  (∀ z : ℤ, (tape z).active = pref (r + 1) z) ∧
  (∀ j : ℕ, j ≤ r → (tape (j : ℤ)).val = L.row x bs j)

/-- Intermediate invariant during `initArena` at position `j ≤ t`. -/
private def InitArenaInv (x : List Bool) (t j : ℕ) (tape : ℤ → Sym A) : Prop :=
  (∀ z : ℤ, (tape z).inp = inpTrack x z) ∧
  (∀ z : ℤ, (tape z).isOrig = pref 1 z) ∧
  (∀ z : ℤ, (tape z).src = pref t z) ∧
  (∀ z : ℤ, (tape z).active = pref j z) ∧
  (∀ k : ℕ, k < j → (tape (k : ℤ)).val = g (decide (k = 0)) x[k]?)

private theorem initArena_run (x : List Bool)
    (hg : ∀ x j, L.start x j = g (decide (j = 0)) x[j]?)
    (t m : ℕ) (hm : m ≤ t) (tape : ℤ → Sym A)
    (hinv : InitArenaInv g x t (t - m) tape) :
    ∃ tape', Phase2Inv L x [] t tape' ∧
      DetRun (M L g C d) (m + 1) ⟨.initArena, ((t - m : ℕ) : ℤ), tape⟩
        ⟨.rewindArena, (t : ℤ), tape'⟩ := by
  induction m generalizing tape with
  | zero =>
    simp only [Nat.sub_zero] at hinv ⊢
    rcases hinv with ⟨hinp, horig, hsrc, hact, hval⟩
    let wsym : Sym A := { tape (t : ℤ) with active := true, val := g (tape (t : ℤ)).isOrig (tape (t : ℤ)).inp }
    let tape' : ℤ → Sym A := fun z => if z = (t : ℤ) then wsym else tape z
    refine ⟨tape', ⟨?_, ?_, ?_⟩, ?_⟩
    · intro z
      by_cases hz : z = (t : ℤ)
      · subst hz; simp [tape', wsym, horig]
      · simp [tape', hz, horig]
    · intro z
      by_cases hz : z = (t : ℤ)
      · subst hz; simp only [tape', ↓reduceIte, wsym]; exact (pref_at_lt (Nat.lt_succ_self t)).symm
      · simp only [tape', hz, ↓reduceIte, hact z, pref, decide_eq_decide]; omega
    · intro j hj
      rw [Local.row, hg]
      by_cases hjt : j = t
      · subst hjt
        simp only [tape', ↓reduceIte, wsym, horig (j : ℤ), hinp (j : ℤ), inpTrack_nat]
        have hdec : pref 1 (j : ℤ) = decide (j = 0) := by
          simp only [pref, decide_eq_decide]; omega
        rw [hdec]
      · have hlt : j < t := by omega
        have hne : (j : ℤ) ≠ (t : ℤ) := by omega
        simp [tape', hne, hval j hlt]
    · apply DetRun.single_eq (a := ⟨.rewindArena, wsym, .stay⟩)
      · simp only [TM.fetch, M, simTM, simProg, hsrc (t : ℤ), pref_at_self, Bool.false_eq_true, ↓reduceIte, wsym]
      · simp [Config.move, tape']
  | succ m ih =>
    set j := t - (m + 1)
    have hjlt : j < t := by omega
    have hjsucc : j + 1 = t - m := by omega
    rcases hinv with ⟨hinp, horig, hsrc, hact, hval⟩
    let wsym : Sym A := { tape (j : ℤ) with active := true, val := g (tape (j : ℤ)).isOrig (tape (j : ℤ)).inp }
    let tape1 : ℤ → Sym A := fun z => if z = (j : ℤ) then wsym else tape z
    have hinv1 : InitArenaInv g x t (t - m) tape1 := by
      rw [← hjsucc]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro z; dsimp only [tape1]; split_ifs with hz <;> [rw [hz]; skip] <;> simp [wsym, hinp]
      · intro z; dsimp only [tape1]; split_ifs with hz <;> [rw [hz]; skip] <;> simp [wsym, horig]
      · intro z; dsimp only [tape1]; split_ifs with hz <;> [rw [hz]; skip] <;> simp [wsym, hsrc]
      · intro z
        by_cases hz : z = (j : ℤ)
        · subst hz; simp only [tape1, ↓reduceIte, wsym]; exact (pref_at_lt (Nat.lt_succ_self j)).symm
        · simp only [tape1, hz, ↓reduceIte, hact z, pref, decide_eq_decide]; omega
      · intro k hk
        by_cases hkj : k = j
        · rw [hkj]
          simp only [tape1, ↓reduceIte, wsym, horig (j : ℤ), hinp (j : ℤ), inpTrack_nat]
          have hdec : pref 1 (j : ℤ) = decide (j = 0) := by
            simp only [pref, decide_eq_decide]; omega
          rw [hdec]
        · have hne : (k : ℤ) ≠ (j : ℤ) := by omega
          simp only [tape1, hne, ↓reduceIte]
          exact hval k (by omega)
    obtain ⟨tape', hp2, hrun⟩ := ih (by omega) tape1 hinv1
    refine ⟨tape', hp2, ?_⟩
    apply DetRun.step_eq (a := ⟨.initArena, wsym, .right⟩)
      (c1 := ⟨.initArena, ((t - m : ℕ) : ℤ), tape1⟩)
    · simp only [TM.fetch, M, simTM, simProg, hsrc (j : ℤ), pref_at_lt hjlt, ↓reduceIte, wsym]
    · simp only [Config.move, tape1]
      congr 1
      exact_mod_cast hjsucc
    · exact hrun

private theorem rewindArena_run (x : List Bool) (t j : ℕ) (tape : ℤ → Sym A)
    (hp2 : Phase2Inv L x [] t tape) :
    DetRun (M L g C d) (j + 1)
      ⟨.rewindArena, (j : ℤ), tape⟩
      ⟨.peek1 (L.row x [] 0), 1, tape⟩ := by
  induction j with
  | zero =>
    have hv0 : (tape 0).val = L.row x [] 0 := by simpa using hp2.2.2 0 (Nat.zero_le t)
    apply DetRun.single_eq (a := ⟨.peek1 (tape 0).val, tape 0, .right⟩)
    · simp only [TM.fetch, M, simTM, simProg, Nat.cast_zero, hp2.1 0, pref_one_zero, ↓reduceIte]
    · simp [Config.move, hv0, ite_self_tape]
  | succ j ih =>
    apply DetRun.step_eq
      (a := ⟨.rewindArena, tape ((j + 1 : ℕ) : ℤ), .left⟩)
      (c1 := ⟨.rewindArena, (j : ℤ), tape⟩)
    · simp only [TM.fetch, M, simTM, simProg, hp2.1 ((j + 1 : ℕ) : ℤ), pref_one_succ, Bool.false_eq_true, ↓reduceIte]
    · simp [Config.move, ite_self_tape]
    · exact ih

private theorem phase1c_run (x : List Bool)
    (hg : ∀ x j, L.start x j = g (decide (j = 0)) x[j]?) (t : ℕ) :
    ∃ tape, Phase2Inv L x [] t tape ∧
      DetRun (M L g C d) (2 * t + 2)
        ⟨.initArena, 0, p1Tape x (a0 g) (pref 1) (pref t) (pref 0) (pref 0)⟩
        ⟨.peek1 (L.row x [] 0), 1, tape⟩ := by
  have hinv0 : InitArenaInv g x t 0 (p1Tape x (a0 g) (pref 1) (pref t) (pref 0) (pref 0)) :=
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun z => (pref_zero z).symm, fun k hk => by omega⟩
  have h1 := initArena_run L g C d x hg t t le_rfl _ (by simpa using hinv0)
  simp only [Nat.sub_self, Nat.cast_zero] at h1
  obtain ⟨tape, hp2, hrun1⟩ := h1
  have hrun2 := rewindArena_run L g C d x t t tape hp2
  have htot := hrun1.trans hrun2
  have hlen : t + 1 + (t + 1) = 2 * t + 2 := by omega
  rw [hlen] at htot
  exact ⟨tape, hp2, htot⟩

private theorem phase1_run (x : List Bool)
    (hg : ∀ x j, L.start x j = g (decide (j = 0)) x[j]?) :
    ∃ tape, Phase2Inv L x [] (clock C d x) tape ∧
      DetRun (M L g C d) (phase1Time C d x.length)
        ((M L g C d).boot x)
        ⟨.peek1 (L.row x [] 0), 1, tape⟩ := by
  have ha := phase1a_run L g C d x
  have hb := phase1b_run L g C d x d le_rfl
  simp only [Nat.sub_self, pow_zero, Nat.mul_one] at hb
  obtain ⟨tape, hp2, hc⟩ := phase1c_run L g C d x hg (clock C d x)
  exact ⟨tape, hp2, (ha.trans hb).trans hc⟩

/-- Forward sweep of round `r + 1`, from cell `j = r + 2 - m` to `turn` at cell `r + 1`. -/
private theorem fwd_run (x : List Bool) (bs : List Bool) (b : Bool) (r m : ℕ) (hm : m ≤ r)
    (tape : ℤ → Sym A)
    (horig : ∀ z : ℤ, (tape z).isOrig = pref 1 z)
    (hact : ∀ z : ℤ, (tape z).active = pref (r + 2) z)
    (hval : ∀ k : ℕ, k ≤ r + 1 → (tape (k : ℤ)).val = L.row x bs k)
    (hsaved : ∀ k : ℕ, 1 ≤ k → k < r + 2 - m → (tape (k : ℤ)).saved = L.row x (b :: bs) (k - 1)) :
    ∃ tape',
      (∀ z : ℤ, (tape' z).isOrig = pref 1 z) ∧
      (∀ z : ℤ, (tape' z).active = pref (r + 2) z) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ r + 1 → (tape' (k : ℤ)).saved = L.row x (b :: bs) (k - 1)) ∧
      DetRun (M L g C d) (m + 1)
        ⟨.fwd b (L.row x bs 0) (L.row x bs (r + 2 - m - 2)) (L.row x bs (r + 2 - m - 1)),
          ((r + 2 - m : ℕ) : ℤ), tape⟩
        ⟨.turn, ((r + 1 : ℕ) : ℤ), tape'⟩ := by
  induction m generalizing tape with
  | zero =>
    simp only [Nat.sub_zero] at hsaved ⊢
    refine ⟨tape, horig, hact, fun k hk1 hk2 => hsaved k hk1 (by omega), ?_⟩
    apply DetRun.single_eq (a := ⟨.turn, tape ((r + 2 : ℕ) : ℤ), .left⟩)
    · simp only [TM.fetch, M, simTM, simProg, hact ((r + 2 : ℕ) : ℤ), pref_at_self, Bool.false_eq_true, ↓reduceIte]
    · simp only [Config.move, ite_self_tape]
      congr 1; omega
  | succ m ih =>
    set j := r + 2 - (m + 1)
    have hjlt : j < r + 2 := by omega
    have hjsucc : j + 1 = r + 2 - m := by omega
    have hnew : L.advance false b (L.row x bs 0) (L.row x bs (j - 2)) (L.row x bs (j - 1)) (tape (j : ℤ)).val =
        L.row x (b :: bs) (j - 1) := by
      rw [hval j (by omega), Local.row]
      have hne : decide (j - 1 = 0) = false := by simp; omega
      have hm1 : j - 1 - 1 = j - 2 := by omega
      have hp1 : j - 1 + 1 = j := by omega
      rw [hne, hm1, hp1]
    let wsym : Sym A := { tape (j : ℤ) with saved := L.row x (b :: bs) (j - 1) }
    let tape1 : ℤ → Sym A := fun z => if z = (j : ℤ) then wsym else tape z
    have horig1 : ∀ z : ℤ, (tape1 z).isOrig = pref 1 z := by
      intro z; dsimp only [tape1]; split_ifs with hz <;> [rw [hz]; skip] <;> simp [wsym, horig]
    have hact1 : ∀ z : ℤ, (tape1 z).active = pref (r + 2) z := by
      intro z; dsimp only [tape1]; split_ifs with hz <;> [rw [hz]; skip] <;> simp [wsym, hact]
    have hval1 : ∀ k : ℕ, k ≤ r + 1 → (tape1 (k : ℤ)).val = L.row x bs k := by
      intro k hk
      by_cases hkj : k = j
      · rw [hkj]; simp [tape1, wsym, hval j (by omega)]
      · have hne : (k : ℤ) ≠ (j : ℤ) := by omega
        simp only [tape1, hne, ↓reduceIte]
        exact hval k hk
    have hsaved1 : ∀ k : ℕ, 1 ≤ k → k < r + 2 - m → (tape1 (k : ℤ)).saved = L.row x (b :: bs) (k - 1) := by
      intro k hk1 hk2
      by_cases hkj : k = j
      · rw [hkj]; simp [tape1, wsym]
      · have hne : (k : ℤ) ≠ (j : ℤ) := by omega
        simp only [tape1, hne, ↓reduceIte]
        exact hsaved k hk1 (by omega)
    obtain ⟨tape', horig', hact', hsaved', hrun⟩ := ih (by omega) tape1 horig1 hact1 hval1 hsaved1
    refine ⟨tape', horig', hact', hsaved', ?_⟩
    apply DetRun.step_eq
      (a := ⟨.fwd b (L.row x bs 0) (L.row x bs (j - 1)) (tape (j : ℤ)).val, wsym, .right⟩)
      (c1 := ⟨.fwd b (L.row x bs 0) (L.row x bs (r + 2 - m - 2)) (L.row x bs (r + 2 - m - 1)),
        ((r + 2 - m : ℕ) : ℤ), tape1⟩)
    · simp only [TM.fetch, M, simTM, simProg, hact (j : ℤ), pref_at_lt hjlt, ↓reduceIte, hnew, wsym]
    · simp only [Config.move, hval j (by omega), tape1]
      congr 1
      exact_mod_cast hjsucc
    · exact hrun

/-- Backward sweep of round `r + 1`, committing `saved` values from cell `j` down to `0`. -/
private theorem bwd_run (x : List Bool) (bs : List Bool) (b : Bool) (r j : ℕ) (hj : j ≤ r)
    (tape : ℤ → Sym A)
    (horig : ∀ z : ℤ, (tape z).isOrig = pref 1 z)
    (hact : ∀ z : ℤ, (tape z).active = pref (r + 1) z)
    (hsaved : ∀ k : ℕ, 1 ≤ k → k ≤ j → (tape (k : ℤ)).saved = L.row x (b :: bs) (k - 1))
    (hval : ∀ k : ℕ, j < k → k ≤ r → (tape (k : ℤ)).val = L.row x (b :: bs) k) :
    ∃ tape', Phase2Inv L x (b :: bs) r tape' ∧
      DetRun (M L g C d) (j + 1)
        ⟨.bwd (L.row x (b :: bs) j), (j : ℤ), tape⟩
        ⟨.peek1 (L.row x (b :: bs) 0), 1, tape'⟩ := by
  induction j generalizing tape with
  | zero =>
    let wsym : Sym A := { tape 0 with val := L.row x (b :: bs) 0 }
    let tape' : ℤ → Sym A := fun z => if z = 0 then wsym else tape z
    have hp2 : Phase2Inv L x (b :: bs) r tape' := by
      refine ⟨?_, ?_, ?_⟩
      · intro z; dsimp only [tape']; split_ifs with hz <;> [rw [hz]; skip] <;> simp [wsym, horig]
      · intro z; dsimp only [tape']; split_ifs with hz <;> [rw [hz]; skip] <;> simp [wsym, hact]
      · intro k hk
        cases k with
        | zero => simp [tape', wsym]
        | succ k =>
          have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
          simp only [tape', hne, ↓reduceIte]
          exact hval (k + 1) (Nat.zero_lt_succ k) hk
    refine ⟨tape', hp2, ?_⟩
    apply DetRun.single_eq (a := ⟨.peek1 (L.row x (b :: bs) 0), wsym, .right⟩)
    · simp only [TM.fetch, M, simTM, simProg, Nat.cast_zero, horig 0, pref_one_zero, ↓reduceIte, wsym]
    · simp [Config.move, tape']
  | succ j ih =>
    let wsym : Sym A := { tape ((j + 1 : ℕ) : ℤ) with val := L.row x (b :: bs) (j + 1) }
    have hsj : (tape ((j + 1 : ℕ) : ℤ)).saved = L.row x (b :: bs) j :=
      hsaved (j + 1) (Nat.succ_pos j) le_rfl
    let tape1 : ℤ → Sym A := fun z => if z = ((j + 1 : ℕ) : ℤ) then wsym else tape z
    have horig1 : ∀ z : ℤ, (tape1 z).isOrig = pref 1 z := by
      intro z; dsimp only [tape1]; split_ifs with hz <;> [rw [hz]; skip] <;> simp [wsym, horig]
    have hact1 : ∀ z : ℤ, (tape1 z).active = pref (r + 1) z := by
      intro z; dsimp only [tape1]; split_ifs with hz <;> [rw [hz]; skip] <;> simp [wsym, hact]
    have hsaved1 : ∀ k : ℕ, 1 ≤ k → k ≤ j → (tape1 (k : ℤ)).saved = L.row x (b :: bs) (k - 1) := by
      intro k hk1 hk2
      have hne : (k : ℤ) ≠ ((j + 1 : ℕ) : ℤ) := by omega
      simp only [tape1, hne, ↓reduceIte]
      exact hsaved k hk1 (by omega)
    have hval1 : ∀ k : ℕ, j < k → k ≤ r → (tape1 (k : ℤ)).val = L.row x (b :: bs) k := by
      intro k hk1 hk2
      by_cases hkj : k = j + 1
      · rw [hkj]; simp [tape1, wsym]
      · have hne : (k : ℤ) ≠ ((j + 1 : ℕ) : ℤ) := by omega
        simp only [tape1, hne, ↓reduceIte]
        exact hval k (by omega) hk2
    obtain ⟨tape', hp2, hrun⟩ := ih (by omega) tape1 horig1 hact1 hsaved1 hval1
    refine ⟨tape', hp2, ?_⟩
    apply DetRun.step_eq (a := ⟨.bwd (L.row x (b :: bs) j), wsym, .left⟩)
      (c1 := ⟨.bwd (L.row x (b :: bs) j), (j : ℤ), tape1⟩)
    · simp only [TM.fetch, M, simTM, simProg, horig ((j + 1 : ℕ) : ℤ), pref_one_succ, Bool.false_eq_true, ↓reduceIte, hsj, wsym]
    · simp [Config.move, tape1]
    · exact hrun

/-- Deterministic remainder of round `r + 1` after branching on `b` at cell `1`. -/
private theorem round_after_branch (x : List Bool) (bs : List Bool) (b : Bool) (r : ℕ)
    (tape : ℤ → Sym A) (hp2 : Phase2Inv L x bs (r + 1) tape) :
    let wsym : Sym A := { tape 1 with saved := L.row x (b :: bs) 0 }
    let tape0 : ℤ → Sym A := fun z => if z = 1 then wsym else tape z
    ∃ tape', Phase2Inv L x (b :: bs) r tape' ∧
      DetRun (M L g C d) ((r + 1) + 1 + (r + 1))
        ⟨.fwd b (L.row x bs 0) (L.row x bs 0) (L.row x bs 1), 2, tape0⟩
        ⟨.peek1 (L.row x (b :: bs) 0), 1, tape'⟩ := by
  intro wsym tape0
  have horig0 : ∀ z : ℤ, (tape0 z).isOrig = pref 1 z := by
    intro z; dsimp only [tape0]; split_ifs with hz <;> [rw [hz]; skip] <;> simp [wsym, hp2.1]
  have hact0 : ∀ z : ℤ, (tape0 z).active = pref (r + 2) z := by
    intro z; dsimp only [tape0]; split_ifs with hz <;> [rw [hz]; skip] <;> simp [wsym, hp2.2.1]
  have hval0 : ∀ k : ℕ, k ≤ r + 1 → (tape0 (k : ℤ)).val = L.row x bs k := by
    intro k hk
    by_cases hk1 : k = 1
    · subst hk1; simpa [tape0, wsym] using hp2.2.2 1 hk
    · have hne : (k : ℤ) ≠ 1 := by omega
      simp only [tape0, hne, ↓reduceIte]
      exact hp2.2.2 k hk
  have hsaved0 : ∀ k : ℕ, 1 ≤ k → k < r + 2 - r → (tape0 (k : ℤ)).saved = L.row x (b :: bs) (k - 1) := by
    intro k hk1 hk2
    have hkeq : k = 1 := by omega
    subst hkeq
    simp [tape0, wsym]
  have hfwd := fwd_run L g C d x bs b r r le_rfl tape0 horig0 hact0 hval0 hsaved0
  have hsub2 : r + 2 - r = 2 := by omega
  simp only [hsub2] at hfwd
  obtain ⟨tape1, horig1, hact1, hsaved1, hrun1⟩ := hfwd
  let tsym : Sym A := { tape1 ((r + 1 : ℕ) : ℤ) with active := false }
  have hsr : (tape1 ((r + 1 : ℕ) : ℤ)).saved = L.row x (b :: bs) r :=
    hsaved1 (r + 1) (Nat.succ_pos r) le_rfl
  let tape2 : ℤ → Sym A := fun z => if z = ((r + 1 : ℕ) : ℤ) then tsym else tape1 z
  have hturn : DetRun (M L g C d) 1
      ⟨.turn, ((r + 1 : ℕ) : ℤ), tape1⟩
      ⟨.bwd (L.row x (b :: bs) r), (r : ℤ), tape2⟩ := by
    apply DetRun.single_eq (a := ⟨.bwd (L.row x (b :: bs) r), tsym, .left⟩)
    · simp only [TM.fetch, M, simTM, simProg, hsr, tsym]
    · simp [Config.move, tape2]
  have horig2 : ∀ z : ℤ, (tape2 z).isOrig = pref 1 z := by
    intro z; dsimp only [tape2]; split_ifs with hz <;> [rw [hz]; skip] <;> simp [tsym, horig1]
  have hact2 : ∀ z : ℤ, (tape2 z).active = pref (r + 1) z := by
    intro z
    by_cases hz : z = ((r + 1 : ℕ) : ℤ)
    · subst hz; simp only [tape2, ↓reduceIte, tsym]; exact (pref_at_self (r + 1)).symm
    · simp only [tape2, hz, ↓reduceIte, hact1 z, pref, decide_eq_decide]; omega
  have hsaved2 : ∀ k : ℕ, 1 ≤ k → k ≤ r → (tape2 (k : ℤ)).saved = L.row x (b :: bs) (k - 1) := by
    intro k hk1 hk2
    have hne : (k : ℤ) ≠ ((r + 1 : ℕ) : ℤ) := by omega
    simp only [tape2, hne, ↓reduceIte]
    exact hsaved1 k hk1 (by omega)
  have hval2 : ∀ k : ℕ, r < k → k ≤ r → (tape2 (k : ℤ)).val = L.row x (b :: bs) k := by
    intro k hk1 hk2; omega
  obtain ⟨tape', hp2', hrun2⟩ := bwd_run L g C d x bs b r r le_rfl tape2 horig2 hact2 hsaved2 hval2
  exact ⟨tape', hp2', (hrun1.trans hturn).trans hrun2⟩

private theorem bits_snoc_append {r : ℕ} (b : Bool) (w : Fin r → Bool) (bs : List Bool) :
    List.ofFn (Fin.snocEquiv (fun _ : Fin (r + 1) => Bool) (b, w)) ++ bs =
      List.ofFn w ++ (b :: bs) := by
  rw [List.ofFn_succ']
  simp [Fin.snocEquiv]

/-- Main Phase 2 induction: exact halting and exact accepting-path count over all `2^r` branches. -/
private theorem phase2_spec (x : List Bool) (r : ℕ) :
    ∀ (bs : List Bool) (tape : ℤ → Sym A), Phase2Inv L x bs r tape →
      (M L g C d).haltedBy (phase2Time r) ⟨.peek1 (L.row x bs 0), 1, tape⟩ ∧
      (M L g C d).count (phase2Time r) ⟨.peek1 (L.row x bs 0), 1, tape⟩ =
        ∑ w : Fin r → Bool, if L.test x (List.ofFn w ++ bs) then 1 else 0 := by
  induction r with
  | zero =>
    intro bs tape hp2
    have hact1 : (tape 1).active = false := by
      simpa using (hp2.2.1 1).trans (pref_at_self 1)
    have hf : (M L g C d).fetch ⟨.peek1 (L.row x bs 0), 1, tape⟩ =
        .stop (L.accept (L.row x bs 0)) := by
      simp [TM.fetch, M, simTM, simProg, hact1]
    constructor
    · simp [phase2Time, TM.haltedBy, hf]
    · rw [Fintype.sum_unique]
      simp [phase2Time, TM.count, TM.final, hf, Local.test]
  | succ r ih =>
    intro bs tape hp2
    have hact1 : (tape 1).active = true := by
      simpa using (hp2.2.1 1).trans (pref_at_lt (show 1 < r + 2 by omega))
    have hval1 : (tape 1).val = L.row x bs 1 := by
      simpa using hp2.2.2 1 (show 1 ≤ r + 1 by omega)
    have hnew (b : Bool) :
        L.advance true b (L.row x bs 0) (L.row x bs 0) (L.row x bs 0) (L.row x bs 1) =
          L.row x (b :: bs) 0 := rfl
    let aF : Move (State A C d) (Sym A) :=
      ⟨.fwd false (L.row x bs 0) (L.row x bs 0) (L.row x bs 1),
        { tape 1 with saved := L.row x (false :: bs) 0 }, .right⟩
    let aT : Move (State A C d) (Sym A) :=
      ⟨.fwd true (L.row x bs 0) (L.row x bs 0) (L.row x bs 1),
        { tape 1 with saved := L.row x (true :: bs) 0 }, .right⟩
    have hf : (M L g C d).fetch ⟨.peek1 (L.row x bs 0), 1, tape⟩ = .branch aF aT := by
      simp [TM.fetch, M, simTM, simProg, hact1, hval1, hnew, aF, aT]
    obtain ⟨tapeF, hpF, hrunF⟩ := round_after_branch L g C d x bs false r tape hp2
    obtain ⟨tapeT, hpT, hrunT⟩ := round_after_branch L g C d x bs true r tape hp2
    have hmF : (⟨.peek1 (L.row x bs 0), 1, tape⟩ : Config (State A C d) (Sym A)).move aF =
        ⟨.fwd false (L.row x bs 0) (L.row x bs 0) (L.row x bs 1), 2,
          fun z => if z = 1 then { tape 1 with saved := L.row x (false :: bs) 0 } else tape z⟩ := by
      simp [Config.move, aF]
    have hmT : (⟨.peek1 (L.row x bs 0), 1, tape⟩ : Config (State A C d) (Sym A)).move aT =
        ⟨.fwd true (L.row x bs 0) (L.row x bs 0) (L.row x bs 1), 2,
          fun z => if z = 1 then { tape 1 with saved := L.row x (true :: bs) 0 } else tape z⟩ := by
      simp [Config.move, aT]
    have hihF := ih (false :: bs) tapeF hpF
    have hihT := ih (true :: bs) tapeT hpT
    have hstep_eq : phase2Time (r + 1) = (((r + 1) + 1 + (r + 1)) + phase2Time r) + 1 := by
      simp only [phase2Time]; omega
    constructor
    · rw [hstep_eq, TM.haltedBy, hf]
      dsimp only
      rw [hmF, hmT]
      exact ⟨hrunF.haltedBy hihF.1, hrunT.haltedBy hihT.1⟩
    · rw [hstep_eq, TM.count, hf]
      dsimp only
      rw [hmF, hmT, hrunF.count, hrunT.count, hihF.2, hihT.2]
      rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (r + 1) => Bool)),
        Fintype.sum_prod_type, Fintype.sum_bool, Nat.add_comm]
      simp only [bits_snoc_append]

/-- Combined exact halting and exact path count of `simTM` on any input `x`. -/
private theorem simTM_exact (x : List Bool)
    (hg : ∀ x j, L.start x j = g (decide (j = 0)) x[j]?) :
    (M L g C d).haltedBy (totalTime C d x.length) ((M L g C d).boot x) ∧
    (M L g C d).count (totalTime C d x.length) ((M L g C d).boot x) =
      Nat.card {w : Fin (clock C d x) → Bool // L.test x (List.ofFn w) = true} := by
  obtain ⟨tape, hp2, h1⟩ := phase1_run L g C d x hg
  obtain ⟨hh2, hc2⟩ := phase2_spec L g C d x (clock C d x) [] tape hp2
  constructor
  · exact h1.haltedBy hh2
  · rw [totalTime, ← clock, h1.count, hc2]
    simp only [List.append_nil]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter]
    simp

end SimProof

/-! ### Headline equivalence and one-tape completeness theorems -/

/-- Reverse inclusion: every finite-alphabet local counting problem is computed
    by a clocked one-tape binary-branching Turing machine. -/
theorem local_to_tape {f : Bits → ℕ} (h : LocalCount f) : PathFunction f := by
  obtain ⟨A, hfin, L, C, d, ⟨g, hg⟩, hf⟩ := h
  let : Fintype (State A C d) := Fintype.ofFinite _
  let : Fintype (Sym A) := Fintype.ofFinite _
  obtain ⟨C', d', hpoly⟩ := (poly_totalBound C d).bound
  refine ⟨State A C d, Sym A, inferInstance, inferInstance, simTM L g C d, C', d', ?_, ?_⟩
  · intro x
    have hle : totalTime C d x.length ≤ clock C' d' x :=
      (totalTime_le_bound C d x.length).trans (hpoly x.length)
    exact haltedBy_mono hle (simTM_exact L g C d x hg).1
  · intro x
    have hle : totalTime C d x.length ≤ clock C' d' x :=
      (totalTime_le_bound C d x.length).trans (hpoly x.length)
    have hadd : clock C' d' x = totalTime C d x.length + (clock C' d' x - totalTime C d x.length) := by
      omega
    rw [hf x, TM.paths, hadd,
      (simTM L g C d).stable (simTM_exact L g C d x hg).1 _,
      (simTM_exact L g C d x hg).2]

/-- Exact machine-model equivalence: clocked one-tape NTM path functions coincide
    with finite-alphabet local branching counts. -/
theorem pathFunction_iff_localCount (f : Bits → ℕ) :
    PathFunction f ↔ LocalCount f :=
  ⟨tape_inclusion, local_to_tape⟩

/-- Exact equivalence of the decision classes `Language` and `LocalComplete.DecisionClass`. -/
theorem language_iff_decisionClass (L : Bits → Prop) :
    Language L ↔ LocalComplete.DecisionClass L :=
  ⟨fun ⟨f, hf, hL⟩ => ⟨f, tape_inclusion hf, hL⟩,
   fun ⟨f, hf, hL⟩ => ⟨f, local_to_tape hf, hL⟩⟩

/-- Exact equivalence of the modular counting classes `Modular` and `LocalComplete.ModClass`. -/
theorem modular_iff_modClass (p : ℕ) (f : Bits → ZMod p) :
    Modular p f ↔ LocalComplete.ModClass p f :=
  ⟨fun ⟨g, hg, hf⟩ => ⟨g, tape_inclusion hg, hf⟩,
   fun ⟨g, hg, hf⟩ => ⟨g, local_to_tape hg, hf⟩⟩

/-- Every group-map counting, decision, and modular endpoint belongs to the
    standard clocked one-tape NTM class. -/
theorem one_tape_membership (G : Type) [Group G] [Fintype G] :
    (∀ flag, PathFunction (Endpoints.oracle G flag)) ∧
    (∀ m, Language (Endpoints.yes G m)) ∧
    (∀ (p : ℕ) (flag : Bool), Modular p (fun x => (Endpoints.oracle G flag x : ZMod p))) := by
  obtain ⟨hcount, hdec⟩ := Screen.membership G
  refine ⟨fun flag => local_to_tape (hcount flag),
    fun m => (language_iff_decisionClass _).2 (hdec m),
    fun p flag => ⟨_, local_to_tape (hcount flag), fun _ => rfl⟩⟩

variable (G : Type) [Group G] [Fintype G] [DecidableEq G]

/-- One-tape NTM completeness for surjective homomorphism decision (`onto`). -/
theorem one_tape_epi (hn : ∃ a b : G, a * b ≠ b * a) :
    Language (Endpoints.yes G .onto) ∧
    ∃ A : Alphabet G (Fintype.card G), ∀ L, Language L →
      ∃ b : Builder, b.Affordable A (compact G) ∧
        ∀ x, L x ↔ Endpoints.yes G .onto (b.ballot A (compact G) x).val := by
  obtain ⟨hmem, A, hhard⟩ := LocalComplete.epi G hn
  exact ⟨(language_iff_decisionClass _).2 hmem, A,
    fun L hL => hhard L ((language_iff_decisionClass L).1 hL)⟩

/-- One-tape NTM completeness for nontrivial homomorphism decision (`nontrivial`). -/
theorem one_tape_nontrivial (hn : ¬Group.IsSolvable G) :
    Language (Endpoints.yes G .nontrivial) ∧
    ∃ (K : Subgroup G) (k : ℕ) (A : Alphabet K k), K ≠ ⊥ ∧ Group.IsPerfect ↥K ∧
      ∀ L, Language L →
        ∃ b : Builder, b.Affordable A (compact G) ∧ ∀ x,
          (L x ↔ Endpoints.yes G .nontrivial (b.ballot A (compact G) x).val) ∧
          ∃ D, parse (b.ballot A (compact G) x).val = some D ∧
            Group.IsPerfect (PresentedGroup (Sparse.rels D.2)) := by
  obtain ⟨hmem, K, k, A, hk, hp, hhard⟩ := LocalComplete.nontrivial G hn
  exact ⟨(language_iff_decisionClass _).2 hmem, K, k, A, hk, hp,
    fun L hL => hhard L ((language_iff_decisionClass L).1 hL)⟩

/-- One-tape NTM completeness for exact homomorphism and surjection counting
    (`#Hom` at `flag = false` and `#Epi` at `flag = true`). -/
theorem one_tape_exact (hn : ∃ a b : G, ¬Commute a b) :
    (∀ flag, PathFunction (Endpoints.oracle G flag)) ∧
    ∃ (D : Plan G) (A : Alphabet G (Fintype.card G)),
      ∀ f, PathFunction f → ∃ b : Builder, b.Exact D A f := by
  obtain ⟨hmem, D, A, hhard⟩ := LocalComplete.exact G hn
  exact ⟨fun flag => local_to_tape (hmem flag), D, A,
    fun f hf => hhard f (tape_inclusion hf)⟩

section ModularEndpoints
variable {p : ℕ} [Fact p.Prime]

/-- One-tape NTM completeness for modular surjection counting (`#Epi mod p`). -/
theorem one_tape_mod_epi (hr : ¬p ∣ Nat.card (MulAut G)) (hn : ∃ a b : G, ¬Commute a b) :
    Modular p (fun x => (Endpoints.oracle G true x : ZMod p)) ∧
    ∃ (D : Plan G) (A : Alphabet G (Fintype.card G)),
      ∀ f, Modular p f → ∃ b : Builder, b.Residue D A G true f := by
  obtain ⟨hmem, D, A, hhard⟩ := LocalComplete.mod_epi G hr hn
  exact ⟨(modular_iff_modClass p _).2 hmem, D, A,
    fun f hf => hhard f ((modular_iff_modClass p f).1 hf)⟩

attribute [local instance] Target.grp Target.fin

/-- One-tape NTM completeness for modular homomorphism counting (`#Hom mod p`). -/
theorem one_tape_mod_hom {X Y : Target} [Fintype X.X] [DecidableEq Y.X] {l : ℕ}
    (q : Target.Path p X Y l) (hr : Target.rigid p Y) (hn : ∃ a b : Y.X, ¬Commute a b) :
    Modular p (fun x => (Endpoints.oracle X.X false x : ZMod p)) ∧
    ∃ (D : Plan Y.X) (k : ℕ) (A : Alphabet Y.X k),
      ∀ f, Modular p f → ∃ b : Builder, b.Residue D A X.X false f := by
  obtain ⟨hmem, D, k, A, hhard⟩ := LocalComplete.mod_hom q hr hn
  exact ⟨(modular_iff_modClass p _).2 hmem, D, k, A,
    fun f hf => hhard f ((modular_iff_modClass p f).1 hf)⟩

end ModularEndpoints

attribute [local instance] Target.grp Target.fin

/-- Unified one-tape NTM completeness across all six hard endpoints:
    (1) decision `onto`, (2) decision `nontrivial`, (3) exact `#Hom`,
    (4) exact `#Epi`, (5) modular `#Epi mod p`, and (6) modular `#Hom mod p`. -/
theorem one_tape_complete_all_six :
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], (∃ a b : G, a * b ≠ b * a) →
      Language (Endpoints.yes G .onto) ∧
      ∃ A : Alphabet G (Fintype.card G), ∀ L, Language L →
        ∃ b : Builder, b.Affordable A (compact G) ∧
          ∀ x, L x ↔ Endpoints.yes G .onto (b.ballot A (compact G) x).val) ∧
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], ¬Group.IsSolvable G →
      Language (Endpoints.yes G .nontrivial) ∧
      ∃ (K : Subgroup G) (k : ℕ) (A : Alphabet K k), K ≠ ⊥ ∧ Group.IsPerfect ↥K ∧
        ∀ L, Language L →
          ∃ b : Builder, b.Affordable A (compact G) ∧ ∀ x,
            (L x ↔ Endpoints.yes G .nontrivial (b.ballot A (compact G) x).val) ∧
            ∃ D, parse (b.ballot A (compact G) x).val = some D ∧
              Group.IsPerfect (PresentedGroup (Sparse.rels D.2))) ∧
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], (∃ a b : G, ¬Commute a b) →
      PathFunction (Endpoints.oracle G false) ∧
      ∃ (D : Plan G) (A : Alphabet G (Fintype.card G)),
        ∀ f, PathFunction f → ∃ b : Builder, b.Exact D A f) ∧
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], (∃ a b : G, ¬Commute a b) →
      PathFunction (Endpoints.oracle G true) ∧
      ∃ (D : Plan G) (A : Alphabet G (Fintype.card G)),
        ∀ f, PathFunction f → ∃ b : Builder, b.Exact D A f) ∧
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (p : ℕ) [Fact p.Prime],
      ¬p ∣ Nat.card (MulAut G) → (∃ a b : G, ¬Commute a b) →
      Modular p (fun x => (Endpoints.oracle G true x : ZMod p)) ∧
      ∃ (D : Plan G) (A : Alphabet G (Fintype.card G)),
        ∀ f, Modular p f → ∃ b : Builder, b.Residue D A G true f) ∧
    (∀ (p : ℕ) [Fact p.Prime] (X Y : Target) [Fintype X.X] [DecidableEq Y.X] (l : ℕ),
      Target.Path p X Y l → Target.rigid p Y → (∃ a b : Y.X, ¬Commute a b) →
      Modular p (fun x => (Endpoints.oracle X.X false x : ZMod p)) ∧
      ∃ (D : Plan Y.X) (k : ℕ) (A : Alphabet Y.X k),
        ∀ f, Modular p f → ∃ b : Builder, b.Residue D A X.X false f) :=
  ⟨fun G _ _ _ hn => one_tape_epi G hn,
   fun G _ _ _ hn => one_tape_nontrivial G hn,
   fun G _ _ _ hn => ⟨(one_tape_exact G hn).1 false, (one_tape_exact G hn).2⟩,
   fun G _ _ _ hn => ⟨(one_tape_exact G hn).1 true, (one_tape_exact G hn).2⟩,
   fun G _ _ _ _ _ hr hn => one_tape_mod_epi G hr hn,
   fun _ _ _ _ _ _ _ q hr hn => one_tape_mod_hom q hr hn⟩

end GroupMaps.Machine.Simulate
