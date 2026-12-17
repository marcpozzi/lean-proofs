import MathDiscovery.GroupMaps.Machine.Tape

/-! Canonical branch-only certificates and physical tape bounds.
    The compressed lists here are chronological. Local.row reads the
    corresponding full list in reverse chronological order. -/

namespace GroupMaps.Machine.Tape.TM

variable {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : TM Q Γ)

def fork : Option (Config Q Γ) → Bool
  | none => false
  | some c => match M.fetch c with
    | .branch _ _ => true
    | _ => false

/-- Keep a bit precisely when the machine took a binary choice. -/
def compress : Option (Config Q Γ) → List Bool → List Bool
  | _,[] => []
  | c,b::bs =>
    let rest := compress (M.tick b c) bs
    if M.fork c then b::rest else rest

/-- Reconstruct the full schedule from the list of branch labels. The
    history must have exactly the right length and must end in acceptance. -/
def schedule : ℕ → Option (Config Q Γ) → List Bool → Option (List Bool)
  | 0,c,h => if M.final c ∧ h = [] then some [] else none
  | t+1,c,h =>
    if M.fork c then
      match h with
      | [] => none
      | b::bs => (schedule t (M.tick b c) bs).map (b :: ·)
    else (schedule t (M.tick false c) h).map (false :: ·)

theorem schedule_length {t : ℕ} {c : Option (Config Q Γ)} {h bs : List Bool}
    (e : M.schedule t c h = some bs) : bs.length = t := by
  induction t generalizing c h bs with
  | zero =>
    rw [schedule] at e
    split at e
    · simp at e; subst bs; rfl
    · contradiction
  | succ t ih =>
    cases h <;> rw [schedule] at e <;> split at e
    · contradiction
    all_goals
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [List.length_cons,ih hv]

private theorem tick_true {c : Option (Config Q Γ)} (h : M.fork c = false) :
    M.tick true c = none := by
  cases c with
  | none => rfl
  | some c => cases e : M.fetch c <;> simp [fork,tick,e] at h ⊢

@[simp] private theorem run_none (bs : List Bool) : M.run none bs = none := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [run,ih]; rfl

private theorem run_rev (c : Option (Config Q Γ)) (b : Bool) (bs : List Bool) :
    M.run c (b::bs).reverse = M.run (M.tick b c) bs.reverse := by
  rw [List.reverse_cons, ← List.concat_eq_append,snoc]

theorem schedule_iff (c : Option (Config Q Γ)) (h bs : List Bool) :
    M.schedule bs.length c h = some bs ↔
      M.final (M.run c bs.reverse) = true ∧ M.compress c bs = h := by
  induction bs generalizing c h with
  | nil => simp [schedule,run,compress]
  | cons b bs ih =>
    rw [List.length_cons,schedule.eq_def,run_rev,compress]
    dsimp only
    cases e : M.fork c with
    | false =>
      cases b with
      | false => simp [Option.map_eq_some_iff,ih]
      | true => simp [Option.map_eq_some_iff,tick_true M e,final]
    | true =>
      cases h with
      | nil => simp
      | cons a h =>
        by_cases he : a = b
        · subst a; simp [Option.map_eq_some_iff,ih]
        · simp [Option.map_eq_some_iff,he,Ne.symm he]

theorem canonical (x : List Bool) (t : ℕ) (w : Fin t → Bool) (h : List Bool) :
    M.schedule t (some (M.boot x)) h = some (List.ofFn w).reverse ↔
      M.rule.test x (List.ofFn w) = true ∧
      M.compress (some (M.boot x)) (List.ofFn w).reverse = h := by
  simpa only [List.length_reverse,List.length_ofFn,List.reverse_reverse,test_correct] using
    M.schedule_iff (some (M.boot x)) h (List.ofFn w).reverse

abbrev Accepted (x : List Bool) (t : ℕ) :=
  {w : Fin t → Bool // M.rule.test x (List.ofFn w) = true}

abbrev History (x : List Bool) (t : ℕ) :=
  {h : List Bool // (M.schedule t (some (M.boot x)) h).isSome = true}

def extract (x : List Bool) (t : ℕ) (w : M.Accepted x t) : M.History x t :=
  ⟨M.compress (some (M.boot x)) (List.ofFn w.val).reverse,
    by rw [(M.canonical x t w.val _).mpr ⟨w.property,rfl⟩]; rfl⟩

theorem extract_bijective (x : List Bool) (t : ℕ) :
    Function.Bijective (M.extract x t) := by
  constructor
  · intro u v h
    have eu := (M.canonical x t u.val (M.extract x t u).val).mpr ⟨u.property,rfl⟩
    have ev := (M.canonical x t v.val (M.extract x t v).val).mpr ⟨v.property,rfl⟩
    rw [h] at eu
    have he := congrArg List.reverse (Option.some.inj (eu.symm.trans ev))
    apply Subtype.ext
    simpa using he
  · rintro ⟨h,hh⟩
    obtain ⟨bs,hb⟩ := Option.isSome_iff_exists.mp hh
    have length := M.schedule_length hb
    have witness : ∃ w : Fin t → Bool, (List.ofFn w).reverse = bs := by
      have hr : bs.reverse.length = t := by simp [length]
      rw [← hr]
      exact ⟨bs.reverse.get,by rw [List.ofFn_get,List.reverse_reverse]⟩
    obtain ⟨w,hw⟩ := witness
    rw [← hw] at hb
    obtain ⟨ha,he⟩ := (M.canonical _ _ _ _).mp hb
    exact ⟨⟨w,ha⟩,Subtype.ext he⟩

theorem branch_count (x : List Bool) (t : ℕ) :
    M.paths x t = Nat.card (M.History x t) := by
  rw [paths_eq]
  exact Nat.card_congr (Equiv.ofBijective _ (M.extract_bijective x t))

/-- After t steps, all potentially nonblank tape squares are in
    [-t, x.length+t).  The head itself stays in [-t,t]. -/
def confined (x : List Bool) (t : ℕ) (c : Config Q Γ) : Prop :=
  -(t : ℤ) ≤ c.head ∧ c.head ≤ t ∧
  ∀ z : ℤ, z < -(t : ℤ) ∨ (x.length : ℤ) + t ≤ z → c.tape z = M.symbol none

private theorem boot_confined (x : List Bool) : M.confined x 0 (M.boot x) := by
  refine ⟨le_rfl,le_rfl,?_⟩
  intro z hz
  change M.symbol (if z < 0 then none else x[z.toNat]?) = M.symbol none
  split
  · rfl
  · rw [List.getElem?_eq_none (by omega)]

private theorem wait_confined {x : List Bool} {t : ℕ} {c : Config Q Γ}
    (h : M.confined x t c) : M.confined x (t+1) c := by
  obtain ⟨hl,hr,ht⟩ := h
  exact ⟨by omega,by omega,fun z hz => ht z (by omega)⟩

private theorem move_confined {x : List Bool} {t : ℕ} {c : Config Q Γ}
    (h : M.confined x t c) (a : Move Q Γ) : M.confined x (t+1) (c.move a) := by
  obtain ⟨hl,hr,ht⟩ := h
  refine ⟨?_,?_,?_⟩
  · cases e : a.dir <;> simp only [Config.move,e] <;> omega
  · cases e : a.dir <;> simp only [Config.move,e] <;> omega
  · intro z hz
    have e : z ≠ c.head := by omega
    simp only [Config.move,ite_eq_right e]
    exact ht z (by omega)

theorem support (x : List Bool) (bs : List Bool) {c : Config Q Γ}
    (h : M.run (some (M.boot x)) bs = some c) : M.confined x bs.length c := by
  induction bs generalizing c with
  | nil =>
    simp only [run,Option.some.injEq] at h
    subst c
    exact M.boot_confined x
  | cons b bs ih =>
    rw [run] at h
    cases hp : M.run (some (M.boot x)) bs with
    | none => rw [hp,tick] at h; contradiction
    | some old =>
      have prev := ih hp
      rw [hp,tick] at h
      cases e : M.fetch old <;> cases b <;> simp [e] at h <;> subst c <;>
        first | exact M.wait_confined prev | exact M.move_confined prev _

end GroupMaps.Machine.Tape.TM
