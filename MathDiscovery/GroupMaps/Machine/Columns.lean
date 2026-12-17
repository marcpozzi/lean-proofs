import MathDiscovery.GroupMaps.Machine.Branch

/-! A column stores exactly one symbol of each stack and the finite
control. No head positions, lists, numbers of input-dependent width or
input-dependent functions are part of the column alphabet. -/
namespace GroupMaps.Machine.Screen
open Check Code Verifier

variable {G : Type} {k : ℕ}

inductive Mode (G : Type) (k : ℕ)
  | guess (v : Buffer k)
  | flip
  | back (f : Bool) (g : G) (U : Set G)
  | work (p : Phase) (g : G) (U : Set G)
  | done (a : Bool)

structure Col (G : Type) (k : ℕ) where
  mode : Mode G k
  bit : Option Bool
  aux : Option (Bool × Block k)
  cert : Option (Block k)
  l : Option G
  r : Option G

instance [Finite G] : Finite (Mode G k) := by
  let code : Mode G k → Buffer k ⊕ Bool ⊕ (Bool ⊕ Phase) × G × Set G ⊕ Unit
    | .guess v => .inl v
    | .flip => .inr (.inr (.inr ()))
    | .back f g U => .inr (.inr (.inl (.inl f,g,U)))
    | .work p g U => .inr (.inr (.inl (.inr p,g,U)))
    | .done a => .inr (.inl a)
  exact Finite.of_injective code (by intro a b; cases a <;> cases b <;> simp [code])

instance [Finite G] : Finite (Col G k) :=
  Finite.of_injective (fun c : Col G k => (c.mode,c.bit,c.aux,c.cert,c.l,c.r))
    (by rintro ⟨a,b,c,d,e,f⟩ ⟨u,v,w,x,y,z⟩; simp)

def done (a : Bool) : Col G k := ⟨.done a,none,none,none,none,none⟩
def guess (v : Buffer k) (x : Option Bool) (a : Option (Bool × Block k)) : Col G k :=
  ⟨.guess v,x,a,none,none,none⟩
def flip (a : Option (Bool × Block k)) (x : Option Bool) (c : Option (Block k)) : Col G k :=
  ⟨.flip,x,a,c,none,none⟩

def column : Bool ⊕ Stage G k → ℕ → Col G k
  | .inl a, _ => done a
  | .inr (.guess s l v), j => guess v s[j]? l[j]?
  | .inr (.flip l s w), j => flip l[j]? s[j]? w[j]?
  | .inr (.check (.back f g U l r s w)), j =>
    ⟨.back f g U,s[j]?,none,w[j]?,l[j]?,r[j]?⟩
  | .inr (.check (.work p g U l r s w)), j =>
    ⟨.work p g U,s[j]?,none,w[j]?,l[j]?,r[j]?⟩

variable (T : Table G k)

def add {X : Type} (z : Bool) (x : X) (prev : Option X) := if z then some x else prev

theorem put {X : Type} (x : X) (l : List X) (j : ℕ) :
    add (decide (j=0)) x l[j-1]? = (x::l)[j]? := by
  cases j <;> simp [add]

def action (z : Bool) (l c r : Col G k) (p : Phase) (g : G) (U : Set G)
    (top : Option G) : Act G → Col G k
  | .reject => done false
  | .next q => ⟨.work q g U,r.bit,none,r.cert,c.l,c.r⟩
  | .save a => ⟨.work p g (insert a U),r.bit,none,r.cert,add z a l.l,c.r⟩
  | .shift => match top with
    | none => done false
    | some a => ⟨.work p g U,r.bit,none,r.cert,add z a l.l,r.r⟩
  | .reset f a => ⟨.back f a U,r.bit,none,r.cert,c.l,c.r⟩

def next (z b : Bool) (o l c r : Col G k) : Col G k :=
  let guard := fun a => if b then done false else a
  match o.mode with
  | .done a => done (a && !b)
  | .guess v =>
    match o.bit with
    | none => guard (flip c.aux none none)
    | some x =>
      if h : v.1.val < k then guess (push v h b) c.bit c.aux
      else guard (guess (zero k) r.bit (add z (x,full v) l.aux))
  | .flip =>
    guard (match o.aux with
      | none => ⟨.work .header T.start ∅,c.bit,none,c.cert,none,none⟩
      | some (x,a) => flip r.aux (add z x l.bit) (add z a l.cert))
  | .back f g U =>
    guard (match o.l with
      | none => ⟨.work (.tag f) g U,c.bit,none,c.cert,none,c.r⟩
      | some a => ⟨.back f g U,c.bit,none,c.cert,r.l,add z a l.r⟩)
  | .work p g U =>
    guard (match o.bit,o.cert with
      | none,none => done (T.final p U)
      | some x,some a => action z l c r p g U o.r (T.act p g x a o.r)
      | _,_ => done false)

def rule : Local (Col G k) where
  start x j := guess (zero k) x[j]? none
  advance := next T
  accept c := match c.mode with
    | .done a => a
    | _ => false

theorem works (b : Bool) (p : Phase) (g : G) (U : Set G) (l r : List G)
    (s : Bits) (w : Cert k) (j : ℕ) :
    let c : Bool ⊕ Stage G k := .inr (.check (.work p g U l r s w))
    next T (decide (j=0)) b (column c 0) (column c (j-1)) (column c j) (column c (j+1)) =
      column (Branch.move T.edge b c) j := by
  cases s with
  | nil => cases w <;> cases b <;> simp [next,column,Branch.move,Table.edge,Table.tick]
  | cons x s =>
    cases w with
    | nil => cases b <;> simp [next,column,Branch.move,Table.edge,Table.tick]
    | cons a w =>
      cases h : T.act p g x a r.head? with
      | shift =>
        cases r <;> simp only [List.head?_nil,List.head?_cons] at h <;> cases b <;>
          simp [next,column,Branch.move,Table.edge,Table.tick,h,action,put]
      | _ =>
        cases b <;> simp [next,column,Branch.move,Table.edge,Table.tick,
          show r[0]? = r.head? by cases r <;> rfl,h,action,put]

theorem step (b : Bool) (c : Bool ⊕ Stage G k) (j : ℕ) :
    (rule T).advance (decide (j=0)) b (column c 0) (column c (j-1)) (column c j)
      (column c (j+1)) = column (Branch.move T.edge b c) j := by
  cases c with
  | inl a => rfl
  | inr a =>
    cases a with
    | guess s l v =>
      cases s with
      | nil => cases b <;> simp [rule,next,column,guess,Branch.move,Table.edge]
      | cons x s =>
        by_cases h : v.1.val < k <;> cases b <;>
          simp [rule,next,column,guess,Branch.move,Table.edge,h,put]
    | flip l s w =>
      cases l with
      | nil => cases b <;> simp [rule,next,column,flip,Branch.move,Table.edge,Table.init]
      | cons a l =>
        obtain ⟨x,a⟩ := a
        cases b <;> simp [rule,next,column,flip,Branch.move,Table.edge,put]
    | check u =>
      cases u with
      | work => exact works T b _ _ _ _ _ _ _ _
      | back f g U l r s w =>
        cases l <;> cases b <;>
          simp [rule,next,column,Branch.move,Table.edge,Table.tick,put]

theorem history (x : Bits) (t : ℕ) :
    Edge.paths T.edge t (Table.boot G k x) =
      Nat.card {w : Fin t → Bool // (rule T).test x (List.ofFn w) = true} := by
  refine Branch.observed T.edge (rule T) column (step T) ?_ x _ (fun _ => rfl) t
  rintro (a|c)
  · rfl
  · cases c with
    | check y => cases y <;> rfl
    | _ => rfl

theorem local_count [Finite G] : LocalCount
    (fun s => Edge.paths T.edge (Tape.clock (k+5) 1 s) (Table.boot G k s)) :=
  ⟨Col G k,inferInstance,rule T,k+5,1,
    ⟨fun _ x => guess (zero k) x none,fun _ _ => rfl⟩,fun x => history T x _⟩

theorem membership (G : Type) [Group G] [Fintype G] :
    (∀ flag, LocalCount (Endpoints.oracle G flag)) ∧
    ∀ m, ∃ f, LocalCount f ∧ ∀ s, Endpoints.yes G m s ↔ 0 < f s := by
  let q := (Fintype.card G).size
  obtain ⟨U,hU⟩ := Check.membership G
  have bound (s : Bits) : (q+5)*s.length+3 ≤ Tape.clock (q+5) 1 s := by
    rw [Tape.clock,pow_one,Nat.mul_succ]
    omega
  constructor
  · intro flag
    have he : Endpoints.oracle G flag = fun s =>
        Edge.paths (U (Verifier.mode flag)).edge (Tape.clock (q+5) 1 s) (Table.boot G q s) :=
      funext fun s => ((hU s).2 _ (bound s)).2.2.2 flag |>.symm
    rw [he]
    exact local_count _
  · intro m
    exact ⟨_,local_count (U m),fun s => ((hU s).2 _ (bound s)).2.2.1 m |>.symm⟩

end GroupMaps.Machine.Screen
