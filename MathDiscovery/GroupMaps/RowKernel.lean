import MathDiscovery.GroupMaps.RowTable

/-! Replace one generator per old generator and add at most |G|² carry terms.
This additive overhead uses commutativity. Iterating ordinary Schreier bounds
would allow the length to grow by a constant factor at each step. -/
namespace GroupMaps.Row

variable {V G : Type} [CommGroup V] [CommGroup G] [DecidableEq G]
    (f : V →* G) (T : Table G) (L : List V)

def tighten : List V :=
  let r := rep f T L
  let B := vals f T L
  L.map (fun x => x / r (f x)) ++
    (B ×ˢ B).map (fun (b,c) => r b * r c / r (b*c))

theorem width [Finite G] :
    (tighten f T L).length ≤ L.length + Nat.card G ^ 2 := by
  have h : (vals f T L).length ≤ Nat.card G := by
    rw [length_vals]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  simp only [tighten,List.length_append,List.length_map,List.length_product,sq]
  exact Nat.add_le_add_left (Nat.mul_le_mul h h) _

theorem span_tighten : span (tighten f T L) = span L ⊓ f.ker := by
  let K := span L
  let B := vals f T L
  let r := rep f T L
  let H := span (tighten f T L)
  have val (x : V) (hx : x ∈ K) : f x ∈ B :=
    (values_iff f T L _).mpr ⟨x,hx,rfl⟩
  have prod {b c : G} (hb : b ∈ B) (hc : c ∈ B) : b*c ∈ B :=
    (values_iff f T L _).mpr ((K.map f).mul_mem
      ((values_iff f T L _).mp hb) ((values_iff f T L _).mp hc))
  have one : (1 : G) ∈ B := (values_iff f T L _).mpr (K.map f).one_mem
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    change x ∈ tighten f T L at hx
    simp only [tighten,List.mem_append,List.mem_map] at hx
    rcases hx with ⟨y,hy,rfl⟩|⟨⟨b,c⟩,hbc,rfl⟩
    · have hy' : y ∈ K := Subgroup.subset_closure hy
      obtain ⟨hm,he⟩ := section_ok f T L (val y hy')
      exact ⟨K.div_mem hy' hm,MonoidHom.mem_ker.mpr (by rw [map_div,he,div_self'])⟩
    · obtain ⟨hb,hc⟩ := List.mem_product.mp hbc
      obtain ⟨bm,be⟩ := section_ok f T L hb
      obtain ⟨cm,ce⟩ := section_ok f T L hc
      obtain ⟨pm,pe⟩ := section_ok f T L (prod hb hc)
      exact ⟨K.div_mem (K.mul_mem bm cm) pm,MonoidHom.mem_ker.mpr
        (by rw [map_div,map_mul,be,ce,pe,div_self'])⟩
  · have carry {b c : G} (hb : b ∈ B) (hc : c ∈ B) : r b * r c / r (b*c) ∈ H := by
      apply Subgroup.subset_closure
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(b,c),List.mem_product.mpr ⟨hb,hc⟩,rfl⟩)
    have r1 : r 1 ∈ H := by simpa using carry one one
    have red (x : V) (hx : x ∈ span L) : x / r (f x) ∈ H := by
      induction hx using Subgroup.closure_induction with
      | mem y hy =>
        apply Subgroup.subset_closure
        exact List.mem_append_left _ (List.mem_map.mpr ⟨y,hy,rfl⟩)
      | one => simpa using H.inv_mem r1
      | mul x y hx hy ix iy =>
        rw [map_mul]
        convert H.mul_mem (H.mul_mem ix iy) (carry (val x hx) (val y hy)) using 1
        rw [div_mul_div_comm, div_mul_div_cancel]
      | inv x hx ix =>
        have hi : (f x)⁻¹ ∈ B := by rw [← map_inv]; exact val _ (K.inv_mem hx)
        have hh := carry (val x hx) hi
        rw [mul_inv_cancel] at hh
        rw [map_inv]
        convert H.inv_mem (H.mul_mem ix (H.mul_mem hh r1)) using 1
        rw [div_mul_cancel, ← mul_assoc,div_mul_cancel,mul_inv,div_eq_mul_inv]
    rintro x ⟨hx,hf⟩
    have hh := red x hx
    rw [MonoidHom.mem_ker.mp hf] at hh
    simpa using H.mul_mem hh r1

theorem count_step [Finite G] [Finite V] :
    Nat.card (span (tighten f T L)) * (vals f T L).length = Nat.card (span L) := by
  let F := f.comp (span L).subtype
  let e : F.ker ≃ ↥(span L ⊓ f.ker : Subgroup V) :=
    ⟨fun x => ⟨x.val.val,x.val.property,x.property⟩,
     fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩,fun _ => rfl,fun _ => rfl⟩
  have h := F.ker.card_mul_index
  rw [Subgroup.index_ker,Nat.card_congr e] at h
  have he : F.range = (span L).map f := by
    unfold F
    rw [MonoidHom.range_comp,Subgroup.range_subtype]
  rw [span_tighten,length_vals,← he]
  exact h

end GroupMaps.Row
