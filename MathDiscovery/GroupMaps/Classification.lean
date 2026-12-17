import MathDiscovery.GroupMaps.Counting
import MathDiscovery.GroupMaps.AbelianImages

/-! The actual order-p moves, including their length and *every* terminal choice.
The hard branch queries the starting group. The easy branch computes its
residue from the terminal group's Smith formula. -/
noncomputable section
namespace GroupMaps

structure Target where
  X : Type
  grp : Group X
  fin : Finite X

namespace Target
attribute [local instance] grp fin

def next (A : Target) (a : MulAut A.X) : Target :=
  ⟨Orbit.fixed (Subgroup.zpowers a),inferInstance,inferInstance⟩

def rigid (p : ℕ) (A : Target) : Prop := ¬ p ∣ Nat.card (MulAut A.X)

inductive Path (p : ℕ) : Target → Target → ℕ → Prop
 | nil (A : Target) : Path p A A 0
 | step {A B : Target} {n : ℕ} (a : MulAut A.X) (ha : orderOf a = p)
     (tail : Path p (A.next a) B n) : Path p A B (n+1)

variable {p : ℕ} [Fact p.Prime] {A B C : Target} {n k : ℕ}

private theorem decreases (a : MulAut A.X) (ha : orderOf a = p) :
    Nat.card (A.next a).X < Nat.card A.X :=
  Orbit.smaller a fun he =>
    (Fact.out : p.Prime).ne_one (ha.symm.trans (orderOf_eq_one_iff.mpr he))

theorem terminates (p : ℕ) [Fact p.Prime] (A : Target) :
    ∃ B n, Path p A B n ∧ rigid p B := by
  induction t : Nat.card A.X using Nat.strong_induction_on generalizing A with
  | ind t ih =>
    by_cases h : p ∣ Nat.card (MulAut A.X)
    · obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' p h
      obtain ⟨B,n,q,hr⟩ := ih _ ((decreases (A := A) a ha).trans_eq t) (A.next a) rfl
      exact ⟨B,n+1,.step a ha q,hr⟩
    · exact ⟨A,0,.nil _,h⟩

theorem Path.bound (q : Path p A B n) : Nat.card B.X + n ≤ Nat.card A.X := by
  induction q with
  | nil => simp
  | @step A B n a ha _ ih =>
    have h := decreases (A := A) a ha
    omega

theorem Path.residue (q : Path p A B n) (P : Type) [Group P] [Group.FG P] :
    (Nat.card (P →* A.X) : ZMod p) = Nat.card (P →* B.X) := by
  induction q with
  | nil => rfl
  | step a ha _ ih =>
    have hp : IsPGroup p (Subgroup.zpowers a) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers,ha,pow_one])
    exact (Orbit.count _ P hp).trans ih

theorem Path.unique (q : Path p A B n) (r : Path p A C k)
    (hb : rigid p B) (hc : rigid p C) : Nonempty (B.X ≃* C.X) := by
  apply rigid_unique hb hc
  intro P _ _
  let _ : Group.FG P := Group.fg_iff.mpr ⟨Set.univ,by simp,Set.finite_univ⟩
  exact (q.residue P).symm.trans (r.residue P)

open Abelian

theorem Path.easy (q : Path p A B n) (comm : ∀ a b : B.X, Commute a b) :
    let _ : CommGroup B.X := {B.grp with mul_comm := fun a b => (comm a b).eq}
    ∀ P : Input, let _ := P.eq
                 let _ := P.fin
                 (∃ r, Nonempty (Module.Basis.SmithNormalForm (rows (Sparse.rels P.words)) P.X r)) ∧
                   ∀ r (s : Module.Basis.SmithNormalForm (rows (Sparse.rels P.words)) P.X r),
                     (P.value A.X false : ZMod p) = ((finiteFactors B.X).value (padded s) : ZMod p) := by
  intro inst P _ _
  let R := Sparse.rels P.words
  let _ := pres_fg R
  obtain ⟨r,s⟩ := (rows R).smithNormalForm (Pi.basisFun ℤ P.X)
  refine ⟨⟨r,⟨s⟩⟩,?_⟩
  intro r s
  rw [Input.value,allMaps, q.residue, ← allMaps, (finiteFactors B.X).count s]

theorem Path.hard (q : Path p A B n) (hr : rigid p B)
    (hn : ∃ a b : B.X, ¬Commute a b) :
    ∃ D : Plan B.X, D.R.powerset.card ≤ 2 ^ Nat.card (MinNormal B.X) ∧
      ∀ (I : Type) [Finite I] (φ : Clauses I),
        (∀ S, (D.query φ S).three ∧ (D.query φ S).size ≤
          25 * Network.bound (Nat.card B.X) D.m (budget φ)) ∧
        (D.scale (wireCount φ) : ZMod p) ≠ 0 ∧
        D.decoder p (wireCount φ)
          (fun S => ((D.query φ S).value A.X false : ZMod p)) = sharpSAT φ :=
  modular_hom hr hn q.residue

end Target
end GroupMaps
end
