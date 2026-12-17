import MathDiscovery.GroupMaps.Rows

/-! Store complete assignment vectors between steps. Evaluating a coordinate
requires a scan of a single stored vector, with no recursive evaluation of
earlier rows. Counts below measure stored cells, separately from bit cost. -/
namespace GroupMaps.Row
open Sparse

variable {X G : Type} [CommGroup G] [DecidableEq G] [DecidableEq X]

def store (xs : List X) (v : X → G) := xs.map (fun x => (x,v x))

def load (l : List (X × G)) (x : X) := (l.lookup x).getD 1

omit [DecidableEq G] in
theorem read_store (xs : List X) (v : X → G) (x : X) (h : x ∈ xs) :
    load (store xs v) x = v x := by
  induction xs with
  | nil => simp at h
  | cons y l ih =>
    by_cases he : x = y
    · subst y
      simp [store,load]
    · have hm : x ∈ l := by simpa [he] using h
      simpa [store,load,List.lookup_cons,show (x == y) = false by simp [he]] using ih hm

def cells (T : Table G) (xs : List X) (gs : List G) : Pres X → List (List (X × G)) × ℕ
  | [] => (((run T xs gs []).1).map (store xs), gs.length ^ xs.length)
  | w :: P =>
    let (ls,n) := cells T xs gs P
    let L := ls.map load
    let f : (X → G) →* G := row w
    ((tighten f T L).map (store xs), n / (vals f T L).length)

def materialize (T : Table G) (xs : List X) (gs : List G) (P : Pres X) :=
  let (ls,n) := cells T xs gs P
  (ls.map load,n)

variable (T : Table G) {xs : List X} (hx : Enum xs)
include hx

theorem cells_eq (gs : List G) (P : Pres X) :
    cells T xs gs P = ((run T xs gs P).1.map (store xs),(run T xs gs P).2) := by
  have he : load ∘ store xs = (id : (X → G) → (X → G)) :=
    funext fun v => funext fun x => read_store _ _ _ (hx.mem x)
  induction P with
  | nil => rfl
  | cons w P ih => simp only [cells,ih,List.map_map,he,List.map_id,run]

theorem materialize_eq (gs : List G) (P : Pres X) :
    materialize T xs gs P = run T xs gs P := by
  have he : load ∘ store xs = (id : (X → G) → (X → G)) :=
    funext fun v => funext fun x => read_store _ _ _ (hx.mem x)
  simp [materialize,cells_eq T hx,he]

theorem space [Finite X] [Finite G] {gs : List G} (hg : Enum gs) (P : Pres X) :
    (cells T xs gs P).1.flatten.length ≤
      (Nat.card X * Nat.card G + P.length * Nat.card G ^ 2) * Nat.card X ∧
    (cells T xs gs P).2.size ≤ (Nat.card G).size * Nat.card X + 1 := by
  rw [cells_eq T hx]
  obtain ⟨_,h1,h2⟩ := solve T hx hg P
  refine ⟨?_,h2⟩
  have h (L : List (X → G)) :
      (L.map (store xs)).flatten.length = L.length * Nat.card X := by
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons,List.flatten_cons,List.length_append,ih,List.length_cons,
        Nat.add_mul,one_mul]
      simp [store,hx.len, Nat.add_comm]
  rw [h]
  exact Nat.mul_le_mul_right _ h1

end GroupMaps.Row
