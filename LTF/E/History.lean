import LTF.E.Formula
import LTF.E.Transfer

/-! A trial carrying a formula and a choice of old parameters. Its
record is constructed before the query position or names are supplied. -/
namespace LTF.E
open Laver Laver.Columns

structure History where
  D : Type
  X : Type
  s : Nat
  H : Nat
  b : Nat
  e : Nat
  r : Nat
  n : Nat
  len : Nat
  P : Nat
  B : Col
  T : Nat → Col
  sync : Sync s H len B P T
  M : Slots s (B H+1) D
  L : Slots s (B H+1) X
  cell : X → Cell
  low : X → Col → Prop
  pre : Nat → X → X → Prop
  elig : D × Cell × Cell → Col → Prop
  A : Two ((Cell.bundle M).prod (L.prod L)) r
  formula : Formula (Cell.bundle M) L b e n elig low pre cell A
  p : D
  d : Cell
  m : Nat
  a : Fin 6 → Nat
  domain : Domain s H B P T d m a
  param : M.ok (T 0 0) p
  old : elig (p,d,.pos m a) (T 0)
  fit : qualifiedIndex 2 (guardCost n) ≤ len

namespace History
variable (w : History)

abbrev g := guardCost w.n
abbrev data := w.D × Cell × Cell
abbrev oldSlots := Cell.bundle w.M
def tuple : w.data := (w.p,w.d,.pos w.m w.a)
def source : Source w.data := origin w.T w.P w.tuple (w.a 0)
def record : Binary w.data := ⟨w.source,Cell.column w.a⟩

def full (z : Binary w.data) (k : Nat) :=
  Full w.oldSlots w.L w.b w.g w.low (Cell.range w.s w.cell)
    (w.A.guard w.formula.gate) z.src z.cell (w.T k)

def member (z : Binary w.data) (k : Nat) (x y : w.X) :=
  Binary.member w.oldSlots w.L w.b w.g (Cell.range w.s w.cell)
    (w.A.guard w.formula.gate).pos z x y (w.T k)

def negative (z : Binary w.data) (k : Nat) (x y : w.X) :=
  Binary.negative w.oldSlots w.L w.b w.g (Cell.range w.s w.cell)
    (w.A.guard w.formula.gate).neg z x y (w.T k)

def available (k : Nat) (x : w.X) :=
  w.L.ok (w.T k 0) x ∧ w.low x (w.T k) ∧ (w.cell x).eligible w.s (w.T k)

def inside (x y : w.X) := (w.cell x).AtMost w.d ∧ (w.cell y).Below (.pos w.m w.a)

def args (k : Nat) (x y : w.X) :=
  (w.oldSlots.push 0 (w.T (k+1) 0) w.tuple,
   w.L.push w.P (w.T (k+1) 0) x, w.L.push 0 (w.T (k+1) 0) y)

theorem height : 6 ≤ w.H ∧ 2 ≤ w.b ∧ w.r+3 < w.H := by
  have := w.formula.height
  have := w.formula.bound
  have := w.formula.rank
  omega

theorem paramOk : w.oldSlots.ok (w.T 0 0) w.tuple := by
  have hs := (w.sync.usable 0 (Nat.zero_le _)).dst.lt (Nat.zero_le _)
  exact ⟨w.param,⟨hs,w.domain.small⟩,⟨hs,w.domain.large⟩⟩

theorem front : Front w.s (w.B w.H+1) 5 (Cell.column w.a) :=
  w.domain.large.front (Nat.le_of_lt ((w.sync.usable 0 (Nat.zero_le _)).dst.lt (Nat.zero_le _)))

theorem cut : w.a 0 < w.T 0 0 :=
  Nat.lt_of_le_of_lt (w.front.mono (Nat.zero_le _) (Nat.le_refl _)) w.domain.large.2.2.2

theorem valid : Source.Valid w.oldSlots w.b w.source := by
  have h := w.fit
  unfold qualifiedIndex lastIndex at h
  exact syncOrigin w.sync w.paramOk w.cut (Nat.le_of_lt w.formula.height) (by omega)

theorem range (x y : w.X) : Cell.range w.s w.cell w.source x y ↔ w.inside x y :=
  Cell.range_iff w.valid rfl rfl w.domain.below w.domain.after

theorem qualify {k : Nat} (start : qualifiedIndex 2 w.g ≤ k) (stop : k ≤ w.len) :
    w.full w.record k :=
  sync_full w.sync w.paramOk w.formula.rules w.old Cell.rangeBack (Cell.rangeSafe w.cell)
    w.height.2.1 w.height.1 w.front w.domain.large.2.2.2 w.domain.witness start stop

/-- Only numerical bounds and two current assignments are added to the
old history. No response and no formula truth are required. -/
structure Query (w : History) where
  k : Nat
  start : qualifiedIndex 2 w.g ≤ k
  stop : lastIndex k w.g ≤ w.len
  x : w.X
  y : w.X
  left : w.available k x
  right : w.available k y

namespace Query
variable {w} (q : w.Query)

theorem limit : q.k < w.len := by
  have h := q.stop
  unfold lastIndex at h
  omega

theorem horizon :
    Horizon w.oldSlots w.b w.g w.source (w.T q.k) (fun i => w.T (q.k+1+i))
      (w.T (q.k+1+distance w.g+1)) (w.T (q.k+1+distance w.g+2))
      (fun i => w.T (q.k+1+distance w.g+3+i)) := by
  have h := q.start
  unfold qualifiedIndex lastIndex at h
  exact syncHorizon w.sync w.paramOk w.cut w.height.2.1 w.formula.height (by omega) q.stop

def inspect : Transfer.Inspection where
  D := w.data
  X := w.X
  s := w.s
  H := w.H
  b := w.b
  r := w.r
  e := w.e
  g := w.g
  k := w.n
  B := w.B
  M := w.oldSlots
  L := w.L
  d := w.source
  x := q.x
  y := q.y
  U := w.T q.k
  T i := w.T (q.k+1+i)
  F := w.T (q.k+1+distance w.g+1)
  V := w.T (q.k+1+distance w.g+2)
  Z i := w.T (q.k+1+distance w.g+3+i)
  segment := q.horizon
  low := w.low
  cut x := (w.cell x).top
  pre := w.pre
  elig := w.elig
  full := cellGate w.s w.cell
  cell := w.formula.gate
  form := w.A
  rules := w.formula.rules
  height := w.height.2.2
  eval := w.formula.eval
  budget := by unfold g guardCost; omega
  old := w.old
  range := Cell.range w.s w.cell
  inputs := by
    intro a
    obtain ⟨i,j,m⟩ := Cell.rangeSafe (L := w.L) w.cell w.valid q.horizon.part.gap₀
      (q.horizon.part.step.src.lt (Nat.zero_le _)) q.left.1 q.right.1 a
    exact ⟨q.left.1,q.right.1,q.left.2.1,q.right.2.1,i,j,m⟩
  cells := fun _ => w.formula.gateNext q.horizon.part (w.sync.move q.k q.limit)
    q.left.1 q.right.1 q.left.2.2 q.right.2.2

theorem inside_iff : q.inspect.inside ↔ w.inside q.x q.y := w.range _ _

theorem response {i : Bool} (read : if i then w.member w.record q.k q.x q.y
    else w.negative w.record q.k q.x q.y) : q.inspect.response i := by
  cases i
  · change ¬ q.inspect.inside ∨ q.inspect.reading false at read
    by_cases h : q.inspect.inside
    · exact Or.inl ⟨h,read.resolve_left (fun no => no h)⟩
    · exact Or.inr ⟨h,rfl⟩
  · exact Or.inl read

theorem agree {i j : Bool} (d : w.inside q.x q.y)
    (read : if i then w.member w.record q.k q.x q.y else w.negative w.record q.k q.x q.y)
    (body : (if j then w.A.pos else w.A.neg) (w.args q.k q.x q.y) (w.T (q.k+1))) : i = j := by
  have h := q.inside_iff.mpr d
  have r := (q.response read).resolve_right (fun a => a.1 h)
  cases j
  · exact q.inspect.agree (c := false) h r.2 body
  · exact q.inspect.agree (c := true) h r.2 body

end Query

/-- At the input column, either observed sign excludes the opposite
formula sign. This statement is uniform over all subsequently chosen
indices and both assignments, even for undecided finite tests. -/
theorem qualification :
    ∃ z : Binary w.data, z.cell = Cell.column w.a ∧ z.src = w.source ∧
      (∀ k, qualifiedIndex 2 w.g ≤ k → k ≤ w.len → w.full z k) ∧
      ∀ k, qualifiedIndex 2 w.g ≤ k → lastIndex k w.g ≤ w.len →
      ∀ x y, w.available k x → w.available k y →
        (w.member z k x y → w.inside x y ∧ ¬ w.A.neg (w.args k x y) (w.T (k+1))) ∧
        (w.negative z k x y → w.inside x y → ¬ w.A.pos (w.args k x y) (w.T (k+1))) := by
  refine ⟨w.record,rfl,rfl,fun _ => w.qualify,?_⟩
  intro k hk kl x y hx hy
  let q : w.Query := ⟨k,hk,kl,x,y,hx,hy⟩
  constructor
  · intro read
    have ok := (w.range _ _).mp read.1
    exact ⟨ok,fun bad => by cases q.agree (i := true) (j := false) ok read bad⟩
  · intro read ok bad
    cases q.agree (i := false) (j := true) ok read bad

end History
end LTF.E
