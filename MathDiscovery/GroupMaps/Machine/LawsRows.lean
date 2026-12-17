import MathDiscovery.GroupMaps.Machine.ThinPoly

namespace GroupMaps.Machine.Laws
open Sparse Code Decision Decision.SAT
open scoped commutatorElement
variable {n d k : ℕ} {A : Type}

abbrev R (n d : ℕ) := BRow (Fin n) d
abbrev X (n : ℕ) (A : Type) (d : ℕ) := Letter (Fin n) A d

def slots (n : ℕ) : List (Option (Fin n × Bool)) :=
  none :: ((List.finRange n ×ˢ [false,true]).map some)

def grow : R n d × Option (Fin n × Bool) → R n (d+1)
  | (s,none) => ⟨s.val,Nat.le.step s.property⟩
  | (s,some x) => ⟨insert x s.val,(Finset.card_insert_le ..).trans
      (Nat.succ_le_succ s.property)⟩

def rows (n : ℕ) : (d : ℕ) → List (R n d)
  | 0 => [⟨∅,by simp⟩]
  | d+1 => ((rows n d) ×ˢ slots n).map grow

theorem slots_full (x : Option (Fin n × Bool)) : x ∈ slots n := by
  rcases x with _|⟨i,b⟩
  · simp [slots]
  · cases b <;> simp [slots,List.mem_finRange]

theorem rows_full (s : R n d) : s ∈ rows n d := by
  induction d with
  | zero =>
    obtain ⟨s,h⟩ := s
    have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    subst s
    simp [rows]
  | succ d ih =>
    obtain ⟨s,hs⟩ := s
    rw [rows,List.mem_map]
    by_cases h : s.card ≤ d
    · exact ⟨(⟨s,h⟩,none),List.mem_product.mpr ⟨ih _,slots_full _⟩,rfl⟩
    · obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
      let t : R n d := ⟨s.erase x,by rw [Finset.card_erase_of_mem hx]; omega⟩
      exact ⟨(t,some x),List.mem_product.mpr ⟨ih _,slots_full _⟩,
        Subtype.ext (Finset.insert_erase hx)⟩

def width (n d : ℕ) := (n*2+1)^d

theorem rows_length (n d : ℕ) : (rows n d).length = width n d := by
  induction d with
  | zero => simp [rows,width]
  | succ d ih => rw [rows,List.length_map,List.length_product,ih]; simp [width,pow_succ,slots,List.length_product]

theorem full (e : Thin.Alphabet A k) (a : A) : a ∈ e.symbols := by
  obtain ⟨u,h⟩ := e.order
  rw [h]
  exact List.mem_map.mpr ⟨u a,List.mem_finRange _,u.symm_apply_apply _⟩

def listing (e : Thin.Alphabet A k) (n d : ℕ) :=
  rows n d ×ˢ e.symbols

def enum (l : List A) (h : l.Nodup) (g : ∀ a, a ∈ l) : Thin.Alphabet A l.length :=
  ⟨l,by
    have hb : Function.Bijective l.get :=
      ⟨fun _ _ he => h.get_inj_iff.mp he,fun a => List.mem_iff_get.mp (g a)⟩
    exact ⟨(Equiv.ofBijective _ hb).symm,(List.map_get_finRange l).symm⟩⟩

def names [DecidableEq A] (e : Thin.Alphabet A k) (n d : ℕ) :
    Thin.Alphabet (X n A d) (listing e n d).dedup.length :=
  enum _ (List.nodup_dedup _) fun _ =>
    List.mem_dedup.mpr (List.mem_product.mpr ⟨rows_full _,full _ _⟩)

abbrev Probe (n : ℕ) (A : Type) (d : ℕ) :=
  R n d × R n d × R n d × R n d × A × A × Option (Fin n)

def probes (l : List (R n d)) (e : Thin.Alphabet A k) : List (Probe n A d) :=
  l ×ˢ (l ×ˢ (l ×ˢ (l ×ˢ (e.symbols ×ˢ (e.symbols ×ˢ
    (none :: (List.finRange n).map some))))))

theorem probes_full (e : Thin.Alphabet A k) (p : Probe n A d) :
    p ∈ probes (rows n d) e := by
  rcases p with ⟨s,t,u,v,a,b,i⟩
  simp only [probes,List.mem_product,rows_full,full,true_and]
  cases i <;> simp [List.mem_finRange]

def visits (n k d : ℕ) :=
  let w := width n d
  w*(w*(w*(w*(k*(k*(n+1))))))

theorem probes_length (e : Thin.Alphabet A k) (n d : ℕ) :
    (probes (rows n d) e).length = visits n k d := by
  simp [probes,visits,rows_length,e.len,List.length_product]

end GroupMaps.Machine.Laws
