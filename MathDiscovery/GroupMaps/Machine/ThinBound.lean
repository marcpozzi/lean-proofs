import MathDiscovery.GroupMaps.Machine.ThinAssembly

/-! Polynomial work for every query with fixed target labels and plan. -/
namespace GroupMaps.Machine.Thin
namespace Layout
variable {f g : ℕ → ℕ}

theorem grid_poly (h : Poly f) (k : Poly g) : Poly fun s => grid (f s) (g s) :=
  (h.mul (((Poly.c 2).mul k).add (.c 3))).add (.c 1)

theorem poly_network (t m : ℕ) (h : Poly f) :
    Poly fun s => Network.bound t m (f s) :=
  ((Poly.c t).add (h.mul (.c 2))).add ((((Poly.c (t*t)).add
    ((h.mul (.c (t*2))).add ((h.mul (.c 4)).add h))).add (.c t)).mul (.c (max 12 m + 1)))

theorem polynomial (t m : ℕ) (h : Poly f) : Poly fun s => limit t m (f s) := by
  have w := (h.add (.c 1)).mul (h.add (.c 1))
  have q := h.mul (.c 2)
  have a := (Poly.c t).add q
  have sy := ((((((w.add (grid_poly h (.c 2))).add (.c (t+1))).add
      (q.add (.c 1))).add (.c (t+1))).add (a.add (.c 1))).add (.c 1))
  have sl := ((((Poly.c (t*t)).add (h.mul (.c (t*2)))).add (h.mul (.c 4))).add h).add h
  have s0 := ((((w.add (.c (grid t t))).add (.c (grid t 2))).add
    (grid_poly h (.c (t*2)))).add (.c (grid 2 2))).add (grid_poly h (.c 4))
  have s1 := (s0.add (sl.add (.c 5))).add ((Poly.c 2).mul (h.add (.c 1)))
  have sw := (s1.add ((Poly.c 2).mul (h.add (.c 1)))).add ((Poly.c 4).mul (sl.add (.c 1)))
  have r0 := sw.add ((sl.add (.c 1)).mul (.c (max 12 m + 8)))
  have rw := (((r0.add (.c (t*(t+2)))).add (.c 1)).add (.c (2*t+1))).add (sl.add (.c 1))
  exact ((sy.add rw).add ((h.add (.c 3)).mul (poly_listCost (poly_network t m h)))).add (.c 1)

theorem monotone (t m : ℕ) : Monotone (limit t m) := (polynomial t m Poly.n).mono

theorem proper {n t : ℕ} {T : Type} [Group T] [DecidableEq T] [Finite T]
    (A : Alphabet T t) (L : Layout n) (D : Plan T) (S : Finset T) :
    Endpoints.proper (L.request A D S).val (9*Network.bound t D.m L.mass) :=
  (L.assembled A D.a D.b D.m S).2.1

end Layout

end GroupMaps.Machine.Thin
