import MathDiscovery.GroupMaps.Machine.CheckRun

/-! Header scan, unary addressing and inversion of successful scans. -/
namespace GroupMaps.Machine.Check
open Code Verifier Sparse

variable {G : Type} [Group G] {k : ℕ} (C : G ↪ Block k) (m : Mode)
    (U : Set G) (l : List G) (s : Bits) (w : Cert k)

def seen (Y : List G) : Set G := {x | x ∈ Y}

omit [Group G] in
private theorem grow (Y : List G) (x : G) :
    U ∪ seen (x::Y) = insert x U ∪ seen Y := by
  ext y
  simp [seen, or_assoc, or_comm, or_left_comm]

theorem header_ok (Y : List G) :
    ok C m .header 1 U l [] (unary Y.length ++ s) (Y.map C ++ blank::w) ↔
    ok C m (.tag true) 1 (U ∪ seen Y) [] (l.reverse ++ Y) s w := by
  induction Y generalizing U l with
  | nil => simp [unary,ok.delimiter,seen]
  | cons x Y ih =>
    simp [unary,ok.header,C.injective.eq_iff,ih,grow]

theorem header_sound (h : ok C m .header 1 U l [] s w) :
    ∃ (Y : List G) (t : Bits) (v : Cert k),
      s = unary Y.length ++ t ∧ w = Y.map C ++ blank::v ∧
      ok C m (.tag true) 1 (U ∪ seen Y) [] (l.reverse ++ Y) t v := by
  induction s generalizing U l w with
  | nil => cases w <;> simp [ok.eof] at h
  | cons b s ih =>
    cases w with
    | nil => simp at h
    | cons c w =>
      cases b with
      | false =>
        obtain ⟨rfl,ht⟩ := (ok.delimiter ..).mp h
        exact ⟨[],s,w,rfl,rfl,by simpa [seen] using ht⟩
      | true =>
        obtain ⟨x,rfl,ht⟩ := (ok.header ..).mp h
        obtain ⟨Y,t,v,rfl,rfl,hu⟩ := ih _ _ _ ht
        exact ⟨x::Y,t,v,rfl,rfl,by simpa [grow] using hu⟩

variable (d : Bool) (g : G)

theorem seek_ok (a : List G) (x : G) (b : List G) :
    ok C m (.index d) g U l (a ++ x::b)
      (unary a.length ++ s) (pad k (a.length+1) ++ w) ↔
    ok C m (.tag false) (g * sign d x) U [] (l.reverse ++ a ++ x::b) s w := by
  induction a generalizing l with
  | nil => simp [unary,pad_succ,ok.hit]
  | cons y a ih =>
    rw [List.cons_append,List.length_cons,unary,List.cons_append,pad_succ,
      List.cons_append,ok.shift,ih]
    simp

theorem seek_sound (r : List G) (h : ok C m (.index d) g U l r s w) :
    ∃ (a : List G) (x : G) (b : List G) (t : Bits) (v : Cert k),
      r = a ++ x::b ∧ s = unary a.length ++ t ∧ w = pad k (a.length+1) ++ v ∧
      ok C m (.tag false) (g * sign d x) U [] (l.reverse ++ r) t v := by
  induction s generalizing l r w with
  | nil => cases w <;> simp [ok.eof] at h
  | cons c s ih =>
    cases w with
    | nil => simp at h
    | cons y w =>
      cases r with
      | nil => exact (ok.overrun _ _ _ _ _ _ _ _ _ _ h).elim
      | cons x r =>
        cases c with
        | false =>
          obtain ⟨rfl,ht⟩ := (ok.hit ..).mp h
          exact ⟨[],x,r,s,w,rfl,rfl,rfl,ht⟩
        | true =>
          obtain ⟨rfl,ht⟩ := (ok.shift ..).mp h
          obtain ⟨a,z,b,t,v,rfl,rfl,rfl,hu⟩ := ih _ _ _ ht
          exact ⟨x::a,z,b,t,v,rfl,rfl,by rw [List.length_cons,pad_succ (a.length+1),List.cons_append],
            by simpa using hu⟩

variable {n : ℕ}

theorem index_ok (f : Fin n → G) (i : Fin n) :
    ok C m (.index d) g U [] (List.ofFn f)
      (unary i.val ++ s) (pad k (i.val+1) ++ w) ↔
    ok C m (.tag false) (g * sign d (f i)) U [] (List.ofFn f) s w := by
  let L := List.ofFn f
  have h : i.val < L.length := by simp [L]
  have e : L.take i.val ++ f i :: L.drop (i.val+1) = L := by
    have q : f i = L[i.val] := by simp [L]
    rw [q,← List.drop_eq_getElem_cons h,List.take_append_drop]
  have y := seek_ok C m U [] s w d g (L.take i.val) (f i) (L.drop (i.val+1))
  rwa [List.reverse_nil,List.nil_append,e,List.length_take,min_eq_left h.le] at y

theorem index_sound (f : Fin n → G) (h : ok C m (.index d) g U [] (List.ofFn f) s w) :
    ∃ (i : Fin n) (t : Bits) (v : Cert k),
      s = unary i.val ++ t ∧ w = pad k (i.val+1) ++ v ∧
      ok C m (.tag false) (g * sign d (f i)) U [] (List.ofFn f) t v := by
  obtain ⟨a,x,b,t,v,he,rfl,rfl,hu⟩ := seek_sound C m U [] s w d g _ h
  have hl := congrArg List.length he
  simp only [List.length_ofFn,List.length_append,List.length_cons] at hl
  let i : Fin n := ⟨a.length,by omega⟩
  have h1 : a.length < (List.ofFn f).length := by rw [List.length_ofFn]; exact i.isLt
  have h2 : f i = (List.ofFn f)[a.length] := by simp [i]
  have hx : f i = x := by
    rw [h2]
    simp [he]
  exact ⟨i,t,v,rfl,rfl,by simpa [hx] using hu⟩

end GroupMaps.Machine.Check
