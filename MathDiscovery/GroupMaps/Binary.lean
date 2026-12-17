import MathDiscovery.GroupMaps.Easy
import MathDiscovery.GroupMaps.Endpoints

/-! Soundness of the decoder on arbitrary (also malformed) bit strings.
The parser induction was contributed during the independent endpoint review. -/
open GroupMaps.Code GroupMaps.Sparse

namespace GroupMaps.Binary

theorem number {s t : Bits} {n : ℕ} (h : readNum s = some (n,t)) :
    s = unary n ++ t := by
  induction s generalizing n with
  | nil => simp [readNum] at h
  | cons x s ih =>
    cases x with
    | false => simp [readNum] at h; obtain ⟨rfl,rfl⟩ := h; rfl
    | true =>
      cases q : readNum s with
      | none => simp [readNum,q] at h
      | some u =>
        obtain ⟨k,r⟩ := u
        simp [readNum,q] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [ih q]
        rfl

theorem letters {n k : ℕ} {s t : Bits} {w : GroupMaps.Sparse.Word (Fin n)}
    (h : readWord n k s = some (w,t)) : s = word w ++ t := by
  induction k generalizing s w with
  | zero => simp [readWord] at h
  | succ k ih =>
    match s with
    | [] => simp [readWord] at h
    | false::s => simp [readWord] at h; obtain ⟨rfl,rfl⟩ := h; rfl
    | [true] => simp [readWord] at h
    | true::b::s =>
      cases q : readNum s with
      | none => simp [readWord,q] at h
      | some u =>
        obtain ⟨i,r⟩ := u
        by_cases hi : i < n
        · cases p : readWord n k r with
          | none => simp [readWord,q,hi,p] at h
          | some u =>
            obtain ⟨v,r'⟩ := u
            simp [readWord,q,hi,p] at h
            obtain ⟨rfl,rfl⟩ := h
            rw [number q,ih p]
            simp [word]
        · simp [readWord,q,hi] at h

theorem words {n k : ℕ} {s : Bits} {P : Pres (Fin n)}
    (h : readPres n k s = some P) : s = payload P := by
  induction k generalizing s P with
  | zero =>
    cases s with
    | nil => simp [readPres] at h; subst P; rfl
    | cons => simp [readPres] at h
  | succ k ih =>
    cases s with
    | nil => simp [readPres] at h; subst P; rfl
    | cons b s =>
      cases p : readWord n (k+1) (b :: s) with
      | none => simp [readPres,p] at h
      | some u =>
        obtain ⟨w,t⟩ := u
        cases q : readPres n k t with
        | none => simp [readPres,p,q] at h
        | some R =>
          simp [readPres,p,q] at h
          subst P
          rw [GroupMaps.Binary.letters p,ih q]
          simp [payload]

theorem complete {s : Bits} {D : Packet} (h : parse s = some D) :
    s = pack D ∧ size D.2 ≤ s.length := by
  suffices e : s = pack D from ⟨e,e.symm ▸ (bounds D.2).1⟩
  cases p : readNum s with
  | none => simp [parse,p] at h
  | some u =>
    obtain ⟨n,t⟩ := u
    cases q : readPres n t.length t with
    | none => simp [parse,p,q] at h
    | some P =>
      simp [parse,p,q] at h
      subst D
      rw [number p,words q]
      rfl

end GroupMaps.Binary

namespace GroupMaps.Binary

theorem parse_iff {s : Bits} {D : Packet} : parse s = some D ↔ s = pack D :=
  ⟨fun h => (complete h).1,fun e => e.symm ▸ roundtrip D⟩

def abelian (d : Easy.Data) (s : Bits) (k : ℕ) : Option Compiler.Answers :=
  (parse s).map (fun D => d.read (List.finRange D.1) D.2 k)

def sparse (d : Compiler.Data) (s : Bits) (k : ℕ) : Option Compiler.Answers :=
  (parse s).bind (fun D => d.solve? D.2 k)

def solvable (tests : List Easy.Target) (s : Bits) : Option Bool :=
  (parse s).map (fun D => Easy.detect tests (List.finRange D.1) D.2)

def residue (t : Easy.Target) (s : Bits) (p : ℕ) : Option ℕ :=
  (parse s).map (fun D => t.value (List.finRange D.1) D.2 % p)

abbrev Source (D : Packet) := PresentedGroup (rels D.2)

theorem abelian_spec (G : Type) [CommGroup G] [Finite G] :
    ∃ d, ∀ s k, (abelian d s k = none ↔ parse s = none) ∧
      ∀ D, parse s = some D →
        ∃ a, abelian d s k = some a ∧ Compiler.Specification (Source D) G k a := by
  obtain ⟨d,hd⟩ := Easy.abelian G
  refine ⟨d,fun s k => ⟨by simp [abelian],?_⟩⟩
  intro D h
  exact ⟨_,by simp [abelian,h],hd _ _ (Easy.numbering _) _ _⟩

theorem sparse_spec (G : Type) [Group G] [Finite G] :
    ∃ d, ∀ s k, (parse s = none → sparse d s k = none) ∧
      ∀ D, parse s = some D →
        (sparse d s k = none ↔ ¬Compiler.Easy D.2) ∧
        (Compiler.Easy D.2 →
          ∃ a, sparse d s k = some a ∧ Compiler.Specification (Source D) G k a) := by
  obtain ⟨d,hd⟩ := Compiler.six G
  refine ⟨d,fun s k => ⟨fun h => by simp [sparse,h],?_⟩⟩
  intro D h
  simp only [sparse,h,Option.bind_some]
  exact ⟨by simp [Compiler.Data.solve?],hd _ _ _⟩

theorem solvable_spec (G : Type) [Group G] [Finite G] [Group.IsSolvable G] :
    ∃ tests, tests.length = (Nat.card G).primeFactors.card ∧
      ∀ s, (solvable tests s = none ↔ parse s = none) ∧
        ∀ D, parse s = some D →
          (solvable tests s = some true ↔ ∃ f : Source D →* G, f ≠ 1) := by
  obtain ⟨tests,hl,ht⟩ := Easy.solvable G
  refine ⟨tests,hl,fun s => ⟨by simp [solvable],?_⟩⟩
  intro D h
  simpa [solvable,h] using ht _ _ (Easy.numbering D.1) D.2

attribute [local instance] Target.grp Target.fin

theorem residue_spec {A B : Target} {p n : ℕ} [Fact p.Prime]
    (q : Target.Path p A B n) (comm : ∀ a b : B.X, Commute a b) :
    ∃ t, ∀ s, (residue t s p = none ↔ parse s = none) ∧
      ∀ D, parse s = some D →
        residue t s p = some (Nat.card (Source D →* A.X) % p) := by
  obtain ⟨t,ht⟩ := Easy.modular_hom q comm
  refine ⟨t,fun s => ⟨by simp [residue],?_⟩⟩
  intro D h
  simp [residue,h,ht _ _ (Easy.numbering _),Source]

theorem zero_spec (G : Type) [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hd : p ∣ Nat.card (MulAut G)) (s : Bits) (D : Packet) (h : parse s = some D) :
    (parse s).map (fun _ => 0) = some (Nat.card (Maps (Source D) G true) % p) := by
  rw [h,Easy.modular_epi G hd D.2]
  rfl

theorem witness_bounds (G : Type) [Group G] [Fintype G] {s : Bits} {D : Packet}
    (h : parse s = some D) :
    let k := (Fintype.card G).size
    Nat.card (Fin D.1 × Fin k) ≤ s.length * k ∧
      ∀ m, (Verifier.compile (Verifier.codebook G) D.2 m).rows.length ≤ (k+1) * s.length := by
  have hl := (complete h).2
  obtain ⟨hw,_,hr,_⟩ := Verifier.verifier_spec G D.2
  exact ⟨hw.trans (Nat.mul_le_mul_right _ hl), fun m => (hr m).trans_le (Nat.mul_le_mul_left _ hl)⟩

end GroupMaps.Binary
