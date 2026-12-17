import MathDiscovery.GroupMaps.SparseSix
import MathDiscovery.GroupMaps.Machine.SumBits

/-! Fixed coordinate templates and materialized rows for sparse programs. -/
namespace GroupMaps.Machine.SparseEval
open Sparse Sparse.Compiler Code Decode
open scoped commutatorElement
attribute [local instance] Sparse.Compiler.Target.grp Sparse.Compiler.Target.enum Sparse.Compiler.Target.eqDec

variable (t : Sparse.Compiler.Target)

abbrev g := Fintype.card t.T
def coords : List t.T := List.ofFn t.rank.symm

theorem coords_len : (coords t).length = g t := by simp [coords,g]

theorem coord_sum (f : t.T → ℕ) : ((coords t).map f).sum = ∑ x, f x := by
  rw [coords,List.map_ofFn,Fin.sum_ofFn]
  exact Fintype.sum_equiv t.rank.symm _ _ (fun _ => rfl)

abbrev Row := List Bits

def read (r : Row) (x : t.T) : Bits := r[(t.rank x).val]?.getD []

/-- Materialize one evaluation per entry. Later passes only read val.
Steps are a cost annotation on the materialized list. -/
def build (f : t.T → Meter Bits) : Meter Row :=
  let entries := (coords t).map f
  ⟨entries.map (·.val),(entries.map (·.steps)).sum + 4*(g t+1)⟩

theorem read_build (f : t.T → Meter Bits) (x : t.T) :
    read t (build t f).val x = (f x).val := by
  simp [read,build,coords]

theorem build_steps (f : t.T → Meter Bits) {c : ℕ} (h : ∀ x, (f x).steps ≤ c) :
    (build t f).steps ≤ g t * c + 4*(g t+1) := by
  simp only [build,List.map_map,coord_sum]
  apply Nat.add_le_add_right
  simpa [g] using Finset.sum_le_card_nsmul Finset.univ ((fun z : Meter Bits => z.steps) ∘ f)
    c (fun x _ => h x)

def keys (op : Sparse.Op) (x : t.T) : List t.T :=
  match op with
  | .square => (coords t).map (fun z => (z*z)⁻¹*x)
  | .crossing => (coords t).flatMap (fun a => (coords t).map (fun b => ⁅a,b⁆⁻¹*x))
  | .drop => [x]
  | .test => if x = 1 then [1] else []

def denom : Sparse.Op → ℕ
  | .square | .drop => g t
  | .crossing => g t * g t
  | .test => 1

def slots := g t*g t+g t+1


theorem keys_length (op : Sparse.Op) (x : t.T) : (keys t op x).length ≤ slots t := by
  have h (xs : List t.T) :
      (xs.flatMap (fun a => (coords t).map (fun b => ⁅a,b⁆⁻¹*x))).length = xs.length*g t := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,coords_len,ih,
        List.length_cons,Nat.succ_mul,add_comm]
  cases op <;> simp only [keys,slots,List.length_map,h,coords_len,List.length_cons,List.length_nil]
  · omega
  · omega
  · omega
  · split <;> simp

theorem keys_value (op : Sparse.Op) (x : t.T) (f : t.T → ℕ) :
    ((keys t op x).map f).sum / denom t op = op.run f x := by
  have h (xs : List t.T) :
      ((xs.flatMap (fun a => (coords t).map (fun b => ⁅a,b⁆⁻¹*x))).map f).sum =
        (xs.map (fun a => ∑ b : t.T, f (⁅a,b⁆⁻¹*x))).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_map,coord_sum,
        List.map_cons,List.sum_cons]
      rfl
  cases op with
  | square => rw [keys,List.map_map,coord_sum]; rfl
  | crossing => rw [keys,h,coord_sum]; rfl
  | drop => simp [keys,denom,Sparse.Op.run,g]
  | test => simp only [keys,denom,Sparse.Op.run]; split <;> simp

end GroupMaps.Machine.SparseEval
