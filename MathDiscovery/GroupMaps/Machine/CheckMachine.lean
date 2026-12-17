import MathDiscovery.GroupMaps.Machine.CheckAccept

/-! Uniform binary-packet verification. The finite table is chosen before
    the packet and certificate. Neither parsing nor constructing a branching
    program is a step of this machine. -/
noncomputable section
namespace GroupMaps.Machine.Check
open Code Verifier Sparse
variable {G : Type} [Group G] {k : ℕ} (C : G ↪ Block k) (m : Mode)

theorem compiled {s : Bits} {D : Packet} (h : parse s = some D) :
    (machine C m).count s = (compile C D.2 m).count := by
  rw [Table.count,compile_count,accepted]
  exact Nat.card_congr ((mapHistory C m h).symm.trans (mapCodes C D.2 m))

theorem empty {s : Bits} (h : parse s = none) : IsEmpty ((machine C m).Histories s) :=
  ⟨fun w => bad C m h _ w.property⟩

theorem count_zero {s : Bits} (h : parse s = none) : (machine C m).count s = 0 := by
  let _ := empty C m h
  simp [Table.count]

theorem yes_valid {s : Bits} {D : Packet} (h : parse s = some D) :
    (∃ w, (machine C m).Accept s w) ↔
      ∃ f : Binary.Source D →* G, test m f.range := by
  constructor
  · rintro ⟨w,ha⟩
    let f := (mapHistory C m h).symm ⟨⟨w,canonical C m ha⟩,ha⟩
    exact ⟨f.val,f.property⟩
  · rintro ⟨f,hf⟩
    let w := mapHistory C m h ⟨f,hf⟩
    exact ⟨w.val.val,w.property⟩

variable (G : Type) [Group G] [Fintype G]

theorem decides (s : Bits) :
    (∃ w, (machine (codebook G) m).Accept s w) ↔ Endpoints.yes G m s := by
  unfold Endpoints.yes
  cases h : parse s with
  | none => exact iff_of_false (fun ⟨w,ha⟩ => bad _ _ h w ha) id
  | some D => exact (yes_valid _ _ h).trans (compile_decision _ _ _).symm

theorem counts (flag : Bool) (s : Bits) :
    (machine (codebook G) (mode flag)).count s = Endpoints.oracle G flag s := by
  unfold Endpoints.oracle
  cases h : parse s with
  | none => exact count_zero _ _ h
  | some D => exact compiled _ _ h

/-- All three modes use one fixed-width binary witness format, one column
    per input bit. The bound even holds on arbitrary unequal stream lengths. -/
theorem verification :
    let k := (Fintype.card G).size
    ∃ T : Mode → Table G k, ∀ s : Bits,
      Nat.card (Table.Choices k s) = 2 ^ (s.length*k) ∧
      (∀ m w, ∃ b : Bool, (T m).steps (3*s.length+1) ((T m).init s w) = some b) ∧
      (∀ m w, (T m).Accept s w → w.length = s.length) ∧
      (parse s = none → ∀ m w, ¬ (T m).Accept s w) ∧
      (∀ D, parse s = some D → ∀ m,
        Nonempty ({f : Binary.Source D →* G // test m f.range} ≃ (T m).Histories s)) ∧
      (∀ m, (∃ w, (T m).Accept s w) ↔ Endpoints.yes G m s) ∧
      (∀ b, (T (mode b)).count s = Endpoints.oracle G b s) := by
  intro k
  exact ⟨machine (codebook G),fun s =>
    ⟨Table.choices _ s,fun _ w => ⟨_,Table.runtime _ s w⟩,fun _ _ => canonical _ _,
      fun h _ w => bad _ _ h w, fun _ h _ => ⟨mapHistory _ _ h⟩,
      fun m => decides m G s,fun b => counts G b s⟩⟩

/-- The same encodings of arbitrary literal presentations used by the
    reductions. No completeness or format promise on the invoked machine. -/
theorem sealed {X : Type} [Fintype X] (P : Pres X) :
    let T := machine (codebook G)
    let s := Endpoints.send P
    (∀ b, (T (mode b)).count s = Nat.card (Maps (PresentedGroup (rels P)) G b)) ∧
    ((∃ w, (T .onto).Accept s w) ↔
      ∃ f : PresentedGroup (rels P) →* G, Function.Surjective f) ∧
    ((∃ w, (T .nontrivial).Accept s w) ↔
      ∃ f : PresentedGroup (rels P) →* G, f ≠ 1) := by
  exact ⟨fun b => (counts _ _ _).trans (Endpoints.answer G P b),
    (decides _ _ _).trans (Endpoints.onto G P),
    (decides _ _ _).trans (Endpoints.nontrivial G P)⟩

end GroupMaps.Machine.Check
end
