import MathDiscovery.GroupMaps.Machine.ThinScan

/-! A deterministic sparse-presentation compiler on numbered literal lists.
The steps are local immutable-list operations in the model of ThinScan.
No group, assignment, or oracle participates in the construction. -/
namespace GroupMaps.Machine.Thin
open Sparse Code

def Ready (D : Packet) : Prop := Short D.2 ∧ ∀ x, occ D.2 x ≤ 3

def Change (D E : Packet) : Prop :=
  Same D.2 E.2 ∧ load E + 1 = load D ∧ size E.2 = size D.2 + 4

def Outcome (D : Packet) : Option Packet → Prop
  | none => Ready D
  | some E => Change D E

def step (D : Packet) : Work (Option Packet) :=
  let r := scan D.2
  match r.val with
  | some z =>
    let u := reduce z
    let e := number u.val
    ⟨some e.val,r.steps + u.steps + e.steps + 1⟩
  | none =>
    let a := search D.2
    match a.val with
    | none => ⟨none,r.steps + a.steps + 1⟩
    | some x =>
      let u := copy x D.2
      let e := number u.val
      ⟨some e.val,r.steps + a.steps + u.steps + e.steps + 1⟩

def allowance (s : ℕ) := 32*(s+1) + 2*(s*(s+1)) + s*(s*(s+1)+2)

theorem step_ok (D : Packet) :
    Outcome D (step D).val ∧ (step D).steps + 1 ≤ allowance (size D.2) := by
  rcases D with ⟨n,P⟩
  obtain ⟨hc,ht⟩ := scan_ok P
  have h := seek_ok P
  have hs : n + P.length + letters P = size P := by simp [size]
  have hm : letters P * (n+1) ≤ size P * (size P+1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hq : letters P * (letters P * (n+1) + 2) ≤ size P * (size P * (size P+1) + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  simp only [step,hc]
  cases he : seek P with
  | some z =>
    rw [he] at h
    obtain ⟨hu,hv⟩ := reduce_ok h
    obtain ⟨hi,hj⟩ := number_ok z.out
    obtain ⟨ha,hb,hd⟩ := cut_ok h
    obtain ⟨hf,hg,hl⟩ := index_ok z.out
    simp only [hu,hi]
    refine ⟨⟨ha.trans hf,?_,hg.trans hd⟩,?_⟩
    · change load (index z.out) + 1 = excess P + overload P
      rw [hl,cut_load h]
      omega
    · unfold allowance
      omega
  | none =>
    rw [he] at h
    change Short P at h
    obtain ⟨hh,hhb⟩ := search_ok P
    cases ea : (search P).val with
    | none =>
      rw [ea] at hh
      refine ⟨⟨h,hh⟩,?_⟩
      simp only [allowance]
      omega
    | some x =>
      rw [ea] at hh
      obtain ⟨hu,hv⟩ := copy_ok x P
      obtain ⟨hi,hj⟩ := number_ok (duplicate x P)
      obtain ⟨ha,hb,hd,he'⟩ := duplicate_ok P h x hh
      obtain ⟨hf,hg,hl⟩ := index_ok (duplicate x P)
      simp only [hu,hi]
      refine ⟨⟨ha.trans hf,?_,hg.trans he'⟩,?_⟩
      · change load (index (duplicate x P)) + 1 = excess P + overload P
        rw [hl,short_zero _ hb,short_zero _ h,zero_add,zero_add,hd]
      · unfold allowance
        omega

def loop : ℕ → Packet → Work Packet
  | 0,D => ⟨D,1⟩
  | k+1,D =>
    let r := step D
    match r.val with
    | none => ⟨D,r.steps+1⟩
    | some E =>
      let t := loop k E
      ⟨t.val,r.steps+1+t.steps⟩

theorem loop_ok (k : ℕ) (D : Packet) (h : load D ≤ k) :
    Same D.2 (loop k D).val.2 ∧ Ready (loop k D).val ∧
    size (loop k D).val.2 ≤ size D.2 + 4*k ∧
    (loop k D).steps ≤ (k+1)*allowance (size D.2 + 4*k) := by
  induction k generalizing D with
  | zero =>
    have hc := (step_ok D).1
    cases he : (step D).val with
    | none =>
      rw [he] at hc
      refine ⟨Same.refl _,hc,by simp [loop]; exact le_rfl,?_⟩
      simp [loop,allowance]
      omega
    | some E =>
      rw [he] at hc
      change Change D E at hc
      have := hc.2.1
      omega
  | succ k ih =>
    have ha : allowance (size D.2) ≤ allowance (size D.2 + 4*(k+1)) := by
      unfold allowance
      gcongr <;> omega
    obtain ⟨hc,ht⟩ := step_ok D
    rw [loop]
    cases he : (step D).val with
    | none =>
      rw [he] at hc
      refine ⟨Same.refl _,hc,Nat.le_add_right _ _,?_⟩
      dsimp only
      rw [Nat.succ_mul]
      omega
    | some E =>
      rw [he] at hc
      obtain ⟨heq,hp,hs⟩ := (show Change D E from hc)
      obtain ⟨hr,hu,hb,hw⟩ := ih E (by omega)
      refine ⟨heq.trans hr,hu,?_,?_⟩
      · dsimp only
        omega
      · rw [show size E.2 + 4*k = size D.2 + 4*(k+1) by omega] at hw
        dsimp only
        rw [Nat.succ_mul]
        omega

/-- Fuel comes from the literal letters, including both signs. -/
def run (D : Packet) : Work Packet :=
  let r := measure D.2
  let t := loop (r.val+r.val) D
  ⟨t.val,r.steps+r.val+2+t.steps⟩

def budget (s : ℕ) := 4*s + 3 + (2*s+1)*allowance (9*s)

theorem spec (D : Packet) :
    Same D.2 (run D).val.2 ∧ Ready (run D).val ∧
    size (run D).val.2 ≤ 9 * size D.2 ∧ (run D).steps ≤ budget (size D.2) := by
  obtain ⟨he,hs⟩ := measure_ok D.2
  have h : load D ≤ letters D.2 + letters D.2 :=
    Nat.add_le_add (excess_bound _) (overload_bound _)
  obtain ⟨hh,hr,hb,hw⟩ := loop_ok _ D h
  have hsize : D.2.length + letters D.2 ≤ size D.2 := by unfold size; omega
  have hv : (run D).val = (loop (letters D.2 + letters D.2) D).val := by
    change (loop _ D).val = _
    rw [he]
  rw [hv]
  simp only [run,he,hs]
  refine ⟨hh,hr,by omega,?_⟩
  unfold budget
  refine Nat.add_le_add (by omega) (hw.trans ?_)
  unfold allowance
  gcongr <;> omega

end GroupMaps.Machine.Thin
