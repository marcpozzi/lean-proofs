import MathDiscovery.GroupMaps.Machine.CheckRead

/-! Relator evaluation and the converse on arbitrary bit streams. -/
namespace GroupMaps.Machine.Check
open Code Verifier Sparse

variable {G : Type} [Group G] {k n : ℕ} (C : G ↪ Block k) (m : Mode)
    (U : Set G) (f : Fin n → G) (fresh : Bool) (g : G)

theorem word_ok (z : Sparse.Word (Fin n)) (s : Bits) (w : Cert k) :
    ok C m (.tag fresh) g U [] (List.ofFn f)
      (word z ++ s) (pad k (word z).length ++ w) ↔
    g * eval f z = 1 ∧ ok C m (.tag true) 1 U [] (List.ofFn f) s w := by
  induction z generalizing fresh g with
  | nil => simp [word,pad_succ,ok.close]
  | cons i z ih =>
    obtain ⟨i,b⟩ := i
    rw [word, List.length_cons,List.length_cons,List.length_append,Code.len,
      pad_succ (_+1),pad_succ (i.val+1+_),pad_add (i.val+1),List.cons_append,
      List.cons_append,List.append_assoc,List.cons_append,List.cons_append,List.append_assoc,
      ok.more,ok.polarity,index_ok,ih]
    simp [mul_assoc]

theorem payload_ok (P : Pres (Fin n)) :
    ok C m (.tag true) 1 U [] (List.ofFn f)
      (payload P) (pad k (payload P).length) ↔
    Sat P f ∧ test m (Subgroup.closure U) := by
  induction P with
  | nil => simp [payload,ok.eof,Sat]
  | cons z P ih =>
    have h : payload (z::P) = word z ++ payload P := by simp [payload]
    rw [h,List.length_append,pad_add,word_ok,ih]
    simp [and_assoc]

/-- At a tag the only successful continuations are a complete boundary
    at end of input, or completion of the pending word and valid remaining
    relators. In particular an unterminated word cannot succeed at EOF. -/
def TailSpec (s : Bits) : Prop :=
  (fresh = true ∧ s = []) ∨
    ∃ (z : Sparse.Word (Fin n)) (P : Pres (Fin n)),
      s = word z ++ payload P ∧ g * eval f z = 1 ∧ Sat P f

theorem TailSpec.start {s : Bits} (h : TailSpec f true 1 s) :
    ∃ P : Pres (Fin n), s = payload P ∧ Sat P f := by
  rcases h with ⟨_,rfl⟩|⟨z,P,rfl,he,hp⟩
  · exact ⟨[],rfl,by simp [Sat]⟩
  · exact ⟨z::P,by simp [payload],(sat_cons ..).mpr ⟨by simpa using he,hp⟩⟩

theorem payload_sound (s : Bits) (w : Cert k)
    (h : ok C m (.tag fresh) g U [] (List.ofFn f) s w) :
    w = pad k s.length ∧ test m (Subgroup.closure U) ∧ TailSpec f fresh g s := by
  induction len : s.length using Nat.strong_induction_on generalizing s w g fresh with
  | ind L ih =>
    rw [← len]
    cases s with
    | nil =>
      cases w with
      | nil =>
        obtain ⟨h1,h2⟩ := (ok.eof ..).mp h
        exact ⟨rfl,h2,Or.inl ⟨Phase.tag.inj h1,rfl⟩⟩
      | cons => simp at h
    | cons b s =>
      cases w with
      | nil => simp at h
      | cons c w =>
        cases b with
        | false =>
          obtain ⟨rfl,_,ht⟩ := (ok.close ..).mp h
          have lt : s.length < L := by simp only [List.length_cons] at len; omega
          obtain ⟨hw,hu,hs⟩ := ih _ lt true 1 s w ht rfl
          obtain ⟨P,hp,hf⟩ := TailSpec.start _ hs
          refine ⟨by rw [hw,List.length_cons,pad_succ s.length],hu,Or.inr ⟨[],P,?_,?_,hf⟩⟩
          · rw [hp]; rfl
          · exact (by simpa using ((ok.close ..).mp h).2.1)
        | true =>
          obtain ⟨rfl,hc⟩ := (ok.more ..).mp h
          cases s with
          | nil => cases w <;> simp [ok.eof] at hc
          | cons d s =>
            cases w with
            | nil => simp at hc
            | cons e w =>
              obtain ⟨rfl,hd⟩ := (ok.polarity ..).mp hc
              obtain ⟨i,t,v,rfl,rfl,hi⟩ := index_sound C m U s w d g f hd
              have lt : t.length < L := by
                simp only [List.length_cons,List.length_append,Code.len] at len
                omega
              obtain ⟨hv,hu,hs⟩ := ih _ lt false _ t v hi rfl
              rcases hs with ⟨he,_⟩|⟨z,P,hp,he,hf⟩
              · contradiction
              refine ⟨?_,hu,Or.inr ⟨(i,d)::z,P,?_,?_,hf⟩⟩
              · simp only [List.length_cons,List.length_append,Code.len]
                rw [hv,pad_succ (_+1),pad_succ (i.val+1+_),pad_add (i.val+1)]
              · rw [hp,word,List.cons_append,List.cons_append,List.append_assoc]
              · simpa [mul_assoc] using he

end GroupMaps.Machine.Check
