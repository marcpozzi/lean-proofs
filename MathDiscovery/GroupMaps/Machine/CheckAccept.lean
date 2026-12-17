import MathDiscovery.GroupMaps.Machine.CheckWords

/-! Correctness on all raw packets and arbitrarily long or short certificate
    streams. In the accepting case the history is uniquely padded to one
    k-track column per input bit. -/
noncomputable section
namespace GroupMaps.Machine.Check
open Code Verifier Sparse
variable {G : Type} {k : ℕ}

namespace Table
variable (T : Table G k)

def Accept (s : Bits) (w : Cert k) : Prop :=
  T.steps (3*s.length + 1) (T.init s w) = some true

theorem accept_iff (s : Bits) (w : Cert k) :
    T.Accept s w ↔ T.run (T.init s w) = true := by rw [Accept,T.runtime,Option.some.injEq]

/-- Exactly k binary choices at each of the input positions. -/
abbrev Choices (k : ℕ) (s : Bits) := List.Vector (Block k) s.length

def Histories (s : Bits) := {w : Choices k s // T.Accept s w.val}

def bits (k : ℕ) (s : Bits) : Choices k s ≃ (Fin s.length × Fin k → Bool) :=
  (Equiv.vectorEquivFin (Block k) s.length).trans (Equiv.curry _ _ _).symm

theorem choices (k : ℕ) (s : Bits) :
    Nat.card (Choices k s) = 2 ^ (s.length*k) := by
  rw [Nat.card_congr (bits k s), Nat.card_fun]
  simp

instance (s : Bits) : Finite (T.Histories s) := by
  let _ : Finite (Choices k s) := Finite.of_equiv _ (bits k s).symm
  exact Subtype.finite

def count (s : Bits) := Nat.card (T.Histories s)

theorem count_bound (s : Bits) : T.count s ≤ 2 ^ (s.length*k) := by
  have : Finite (Choices k s) := Finite.of_equiv _ (bits k s).symm
  rw [← choices]
  exact Nat.card_le_card_of_injective (fun x : T.Histories s => x.val) Subtype.val_injective

end Table

variable [Group G] (C : G ↪ Block k) (m : Mode) {n : ℕ}

def history (P : Pres (Fin n)) (f : Fin n → G) : Cert k :=
  (List.ofFn f).map C ++ blank :: pad k (payload P).length

omit [Group G] in
theorem history_length (P : Pres (Fin n)) (f : Fin n → G) :
    (history C P f).length = (pack ⟨n,P⟩).length := by
  simp [history,pad,pack, Nat.add_assoc,Nat.add_comm]

omit [Group G] in
theorem history_injective (P : Pres (Fin n)) : Function.Injective (history C P) := by
  intro f g h
  apply List.ofFn_inj.mp
  apply List.map_injective_iff.mpr C.injective
  exact (List.append_inj h (by simp)).1

omit [Group G] in
private theorem seen_eq (f : Fin n → G) : seen (List.ofFn f) = Set.range f := by
  ext x
  simp [seen,List.mem_ofFn]

theorem valid_history (P : Pres (Fin n)) (f : Fin n → G) :
    (machine C m).Accept (pack ⟨n,P⟩) (history C P f) ↔
      Sat P f ∧ test m (image f) := by
  rw [Table.accept_iff]
  change ok C m .header 1 ∅ [] [] (unary n ++ payload P)
    ((List.ofFn f).map C ++ blank :: pad k (payload P).length) ↔ _
  have h := header_ok C m ∅ [] (payload P) (pad k (payload P).length) (List.ofFn f)
  simpa [seen_eq,payload_ok,image] using h

theorem sound (s : Bits) (w : Cert k) (h : (machine C m).Accept s w) :
    ∃ (D : Packet) (f : Fin D.1 → G), parse s = some D ∧
      w = history C D.2 f ∧ Sat D.2 f ∧ test m (image f) := by
  obtain ⟨Y,t,v,hs,hw,hy⟩ := header_sound C m ∅ [] s w
    (((machine C m).accept_iff s w).mp h)
  let f := Y.get
  have he : List.ofFn f = Y := List.ofFn_get Y
  have hz : ok C m (.tag true) 1 (Set.range f) [] (List.ofFn f) t v := by
    rw [← seen_eq,he]
    simpa using hy
  obtain ⟨hv,hu,hp⟩ := payload_sound C m _ f true 1 t v hz
  obtain ⟨P,ht,hf⟩ := TailSpec.start f hp
  refine ⟨⟨Y.length,P⟩,f,Binary.parse_iff.mpr ?_,?_,hf,hu⟩
  · rw [hs,ht]; rfl
  · simp only [hw,hv,ht,history,he]

theorem accept_packet {s : Bits} {D : Packet} (h : parse s = some D) (w : Cert k) :
    (machine C m).Accept s w ↔
    ∃ f : Fin D.1 → G, w = history C D.2 f ∧ Sat D.2 f ∧ test m (image f) := by
  constructor
  · intro ha
    obtain ⟨D',f,hs,hf⟩ := sound C m s w ha
    obtain rfl := Option.some.inj (hs.symm.trans h)
    exact ⟨f,hf⟩
  · rintro ⟨f,rfl,hf⟩
    rw [Binary.parse_iff.mp h]
    exact (valid_history C m D.2 f).mpr hf

theorem bad {s : Bits} (h : parse s = none) (w : Cert k) :
    ¬ (machine C m).Accept s w := by
  intro ha
  obtain ⟨D,_,hd,_⟩ := sound C m s w ha
  rw [h] at hd
  contradiction

theorem canonical {s : Bits} {w : Cert k} (h : (machine C m).Accept s w) :
    w.length = s.length := by
  obtain ⟨D,f,hp,rfl,_⟩ := sound C m s w h
  rw [history_length,Binary.parse_iff.mp hp]

def solutionHistory {s : Bits} {D : Packet} (h : parse s = some D) :
    {x : Solutions G D.2 // test m (image x.val)} ≃ (machine C m).Histories s := by
  let F : {x : Solutions G D.2 // test m (image x.val)} → (machine C m).Histories s :=
    fun x =>
      let w := history C D.2 x.val.val
      have ha : (machine C m).Accept s w :=
        (accept_packet C m h w).mpr ⟨x.val.val,rfl,x.val.property,x.property⟩
      ⟨⟨w,canonical C m ha⟩,ha⟩
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro x y he
    exact Subtype.ext (Subtype.ext (history_injective C D.2
      (congrArg (fun t => t.val.val) he)))
  · intro a
    obtain ⟨f,hw,hf,ht⟩ := (accept_packet C m h a.val.val).mp a.property
    exact ⟨⟨⟨f,hf⟩,ht⟩,Subtype.ext (Subtype.ext hw.symm)⟩

def mapHistory {s : Bits} {D : Packet} (h : parse s = some D) :
    {f : Binary.Source D →* G // test m f.range} ≃ (machine C m).Histories s :=
  ((asSolution D.2 G).subtypeEquiv (fun f => by rw [image_range])).trans (solutionHistory C m h)

end GroupMaps.Machine.Check
end
