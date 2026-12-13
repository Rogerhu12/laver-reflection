import LTF.Integration.Readback
import LTF.Integration.Compare
import LTF.I.Integration
import LTF.E.Make
import LTF.G.UnitRaw
import LTF.G.UnitCells

/-! Fixed object-language formulas. The ambient order at the active
line is m,t,z,r,i,d,a,b. The trial has length i+1 throughout. -/
namespace LTF.Endpoint
open Laver.Arith
open LTF.F.Internal
open LTF.F.Joint.Decode (groups linked reading graphs)
open LaverReflection (T F slot N plus both eitherF no arr eqn iffF each someF less)
open G.UnitPA.Coded (cellBelow orbit index start tests)

def q : I.Query 8 := E.Coded.restriction

/-- The two inputs are the cell code zero. No record has been chosen. -/
def permitted : Form 9 :=
  .and (.neg (.lt (.var 0) start.lift))
    ((q.scope.inst (.num 0)).inst (.num 0))

def available : Form 8 := .ex permitted

/-- The read is at the answer time of the very same query. -/
def found : Form 9 :=
  .ex (.and (skip permitted) ((q.read.inst (.num 0)).inst (.num 0)))

/-- Read s, M, P and the left cell from descriptor slots 0, 2, 7 and 8.
The path starts at the marker of that cell and runs for m+2 steps. -/
def route : Form 10 :=
  let path : Form 14 :=
    orbit (.var 4) (.var 3) (.var 2) (index (.var 6)) (.var 0) (.var 5)
  D.Internal.Supply.hide 10 5 (tests [
    I.Trial.read (.var 6) (.num 0) (.var 4),
    I.Trial.read (.var 6) (.num 2) (.var 3),
    I.Trial.read (.var 6) (.num 7) (.var 2),
    I.Trial.read (.var 6) (.num 8) (.var 1),
    I.Trial.read (.var 1) (.num 0) (.var 0),
    path.sub (Laver.Arith.Sub.shift 8).up.up.up.up.up.up])

def cut : Form 10 :=
  .ex (.and (skip (G.UnitPA.first route))
    (((cellBelow (.var 0) (.var 1)).sub G.UnitPA.Data.swap).sub (Laver.Arith.Sub.shift 8).up.up))

def source := G.UnitPA.Coded.data E.Coded.fullAt E.Coded.readAt
def outside : Form 10 := source.edge

/-- The copy graph is unrestricted. An empty query window cannot
remove an element from its range. -/
def edge : Form 10 :=
  .and (.imp q.record.lift (.and cut found.lift))
    (.imp (.neg q.record.lift) outside)

def oldEdge : Form 10 := .and (skip source.old) (.and source.old.lift edge)

namespace Raw
def one (k : Nat) (p : Form 9) (x : Fin (8+k)) : Form (8+k) :=
  p.sub (Fin.cases (.var x) (fun i => .var (A.Model.param k i)))

def two (k : Nat) (p : Form 10) (x y : Fin (8+k)) : Form (8+k) :=
  p.sub (Fin.cases (.var x) (Fin.cases (.var y) (fun i => .var (A.Model.param k i))))

/-- G.W, with the falling row itself quantified in PA. -/
def well (s : Form 10) : Form 9 :=
  .neg (.ex (.and (two 2 s 1 0) (.all (.imp (two 3 s 0 1)
    (.ex (.and (two 4 s 0 2) (two 4 s 0 1)))))))

def double (s : Form 10) (k : Nat) (x y z : Fin (8+k)) : Form (8+k) :=
  .all (.iff (two (k+1) s 0 z.succ)
    (.imp (.neg (.eq (.var 0) (.var x.succ))) (.eq (.var 0) (.var y.succ))))

def reads (s : Form 10) (k : Nat) (z x y : Fin (8+k)) : Form (8+k) :=
  let i := x.succ.succ.succ
  let j := y.succ.succ.succ
  .ex (.and (two (k+1) s 0 z.succ) (.ex (.ex
    (.and (double s (k+3) i i 1)
      (.and (double s (k+3) i j 0) (double s (k+3) 1 0 2))))))

/-- A row of Kuratowski pairs witnesses both halves of G.MatchRow. -/
def bis (s : Form 10) : Form 11 :=
  .all (.all (.imp (reads s 5 2 1 0) (.and
    (.all (.imp (two 6 s 0 2) (.ex (.and (two 7 s 0 2) (reads s 7 4 1 0)))))
    (.all (.imp (two 6 s 0 1) (.ex (.and (two 7 s 0 3) (reads s 7 4 0 1))))))))

def sim (s : Form 10) : Form 10 := .ex (.and (bis s) (reads s 3 0 1 2))
end Raw

def a : I.Levels where
  lower := Raw.well oldEdge
  upper := Raw.well edge
  copy := source.copy
  edge := edge
  sim := Raw.sim edge

namespace Signs
local infixr:55 " ⋏ₛ " => both
local infixr:50 " ⋎ₛ " => eitherF
local infixr:45 " ⇒ₛ " => arr
local infix:40 " ⇔ₛ " => iffF

def get (v j x : T) : F := fun n => I.Trial.read (v n) (j n) (x n)
def hit (p c e : T) : F := fun n => Cells.bit graphs (p n) (c n) (e n)
def code (tag : Nat) (xs : List T) : T := fun n =>
  B.Internal.nodeT tag (xs.map fun x => x n)

/-- Finite-support valuations, extended by the name beta(0). -/
def value (e j x : T) : F :=
  get e j x ⋎ₛ (no (someF (get e j)) ⋏ₛ eqn x (N 1))

def update (e i x v : T) : F :=
  value v i x ⋏ₛ (each fun j => no (eqn j i) ⇒ₛ
    each fun y => value e j y ⇒ₛ value v j y)

structure World where
  dom : T → F
  same : T → T → F
  mem : T → T → F

/-- t,z,r,i,d,a,b and the active m stay fixed under the sign binders. -/
abbrev Frame := Fin 8 → T

def unary (f : Frame) (p : Form 9) (x : T) : F := fun n =>
  p.sub (Fin.cases (x n) (fun i => f i n))

def binary (f : Frame) (p : Form 10) (x y : T) : F := fun n =>
  p.sub (Fin.cases (x n) (Fin.cases (y n) (fun i => f i n)))

def quotient (f : Frame) (s : Form 10) : World where
  dom := unary f (Raw.well s)
  same := binary f (Raw.sim s)
  mem := fun x y => someF fun v =>
    binary f s v y ⋏ₛ unary f (Raw.well s) v ⋏ₛ binary f (Raw.sim s) v x

def assignment (w : World) (e : T) : F :=
  each fun j => each fun x => value e j x ⇒ₛ w.dom x

def atomic (w : World) (s c e : T) : F :=
  each fun i => each fun j => each fun x => each fun y =>
    value e i x ⇒ₛ value e j y ⇒ₛ
    (eqn c (code 0 [i,j]) ⇒ₛ (hit s c e ⇔ₛ w.same x y)) ⋏ₛ
    (eqn c (code 1 [i,j]) ⇒ₛ (hit s c e ⇔ₛ w.mem x y))

def propositional (p s c e : T) : F :=
  each fun x =>
    (eqn c (code 2 [x]) ⇒ₛ hit p x e ⋏ₛ (hit s c e ⇔ₛ no (hit s x e))) ⋏ₛ
    (each fun y => eqn c (code 3 [x,y]) ⇒ₛ
      hit p x e ⋏ₛ hit p y e ⋏ₛ (hit s c e ⇔ₛ (hit s x e ⇒ₛ hit s y e)))

/-- Positive universals answer every name in the challenge. A negative
universal supplies an actual counterexample, even outside the challenge. -/
def binder (w : World) (b p s c e : T) : F :=
  each fun i => each fun y => eqn c (code 4 [i,y]) ⇒ₛ
    (hit s c e ⇒ₛ each fun x => less x b ⇒ₛ w.dom x ⇒ₛ
      someF fun v => update e i x v ⋏ₛ hit p y v ⋏ₛ hit s y v) ⋏ₛ
    (no (hit s c e) ⇒ₛ someF fun x => w.dom x ⋏ₛ
      someF fun v => update e i x v ⋏ₛ hit p y v ⋏ₛ no (hit s y v))

/-- Internal sparse diagrams for B's five constructors. These equations
define a candidate interpretation. Its line rules remain proof obligations. -/
def positive (w : World) (q e : T) : F :=
  each fun b => someF fun p => someF fun s =>
    hit p q e ⋏ₛ hit s q e ⋏ₛ
      (each fun c => each fun v => hit p c v ⇒ₛ
        atomic w s c v ⋏ₛ propositional p s c v ⋏ₛ binder w b p s c v)

def holds (w : World) (c : T) : F :=
  each fun e => assignment w e ⇒ₛ positive w c e

/-- At interior levels use the indicated iterate of the left marker.
Both endpoints of an edge must lie below it. -/
def below (u h x : T) : F :=
  someF fun s => someF fun t => someF fun p => someF fun l =>
  someF fun y => someF fun z =>
    get u (N 0) s ⋏ₛ get u (N 2) t ⋏ₛ get u (N 4) p ⋏ₛ
    get u (N 6) l ⋏ₛ get l (N 0) y ⋏ₛ
    (fun n => orbit (s n) (t n) (p n) (h n) (y n) (z n)) ⋏ₛ
    (fun n => cellBelow (x n) (z n))

/-- At interior levels the slot unused by the raw edge (the suffix)
carries the orbit index. The suffix is retained in the line test. -/
def interior : Form 10 :=
  let f : Frame := fun j => slot (7 - j.val)
  (below (slot 4) (slot 6) (slot 9) ⋏ₛ below (slot 4) (slot 6) (slot 8) ⋏ₛ
    binary f edge (slot 9) (slot 8)) 10

def ambient : Frame := fun j => slot (7 - j.val)

/-- Neither raw incidence nor the orbit reads the list z. The block
formulas omit it, so use a fixed dummy there. -/
def frameAt (u i h m : T) : Frame := fun j =>
  match j.val with
  | 0 => m
  | 1 => h
  | 2 => N 0
  | 3 => u
  | 4 => i
  | _ => slot (7 - j.val)

def bottom (u i : T) := quotient (frameAt u i (N 0) (N 0)) interior

/-- The last two levels are exactly the relations used in a. -/
def higher (h c : T) : F :=
  let m := slot 7
  let top := plus m (N 3)
  let low := plus m (N 2)
  (eqn h top ⋏ₛ holds (quotient ambient edge) c) ⋎ₛ
  (eqn h low ⋏ₛ holds (quotient ambient oldEdge) c) ⋎ₛ
  (less h low ⋏ₛ holds (quotient (frameAt (slot 4) (slot 3) h m) interior) c)

def truth : Form 7 := holds (bottom (slot 4) (slot 3)) (slot 6) 7

/-- h,m,t,z,r,i,d,a,b. At zero use the actual validity predicate
of this suffix. At positive levels read each of its checked conclusions. -/
def above : Form 9 :=
  .imp I.Lines.suffix.lift.lift
    (.all (.imp (B.prfAt (.var 3) (.var 0)) (higher (slot 8) (slot 9) 10)))

def level : Form 9 :=
  .and (.imp (.eq (.var 0) (.num 0)) (I.Lines.valid truth).lift.lift)
    (.imp (.neg (.eq (.var 0) (.num 0))) above)

/-- Block.fields hides z, the trial and its index. The name sign is
uniform over bottom interpretations at the prescribed prefix length.
This uniformity is a separate obligation at the beginning of the block. -/
def onNames (p : World → F) : F :=
  let i := LaverReflection.inc (plus (slot 0) (slot 1))
  each fun u =>
    (fun n => I.datum.trial.sub (Fin.cases (u n) (Fin.cases (i n)
      (fun j => slot (2 - j.val) n)))) ⇒ₛ p (bottom u i)

/-- e lists the most recently opened name first. The fresh set
variables for an arithmetic block start at 3. -/
def binds (e d v : T) : F :=
  (fun n => A.Outer.suffix (e n) (d n) (.num 0)) ⋏ₛ
  (each fun j => each fun l => eqn d (plus j (LaverReflection.inc l)) ⇒ₛ
    each fun x => get e j x ⇒ₛ value v (plus l (N 3)) x)

def residual (e k t : T) (matrix : Bool) : F :=
  someF fun b => someF fun c => someF fun d => someF fun p =>
    (fun n => A.Outer.instanceGraph (slot 0 n) (slot 1 n) (b n)) ⋏ₛ
    (fun n => Form.eq (b n) (B.Internal.pairT (t n) (c n))) ⋏ₛ
    eqn t (plus k d) ⋏ₛ
    (fun n => B.Internal.Horn.prov I.Translate.program
      (if matrix then B.Internal.nodeT 4 [c n,d n,p n]
       else B.Internal.nodeT 5 [k n,c n,d n,p n])) ⋏ₛ
    onNames (fun w => someF fun v =>
      binds e d v ⋏ₛ assignment w v ⋏ₛ positive w p v)

/-- The free variable of the arithmetic natural-number template is 0. -/
def number (x : T) : F :=
  onNames fun w => w.dom x ⋏ₛ someF fun v =>
    value v (N 0) x ⋏ₛ assignment w v ⋏ₛ
      positive w (N (B.ArithGraph.natural (m := 1) 0).body.code) v

end Signs

/-- u has the fields cutoff, visited mask, positive mask, binder path.
The path is indexed by the number of unopened binders. -/
def block : Block.Data where
  continuation := Signs.residual (slot 6) (slot 5) (slot 3) false 7
  number := Signs.number (slot 8) 9
  selected := Signs.residual (slot 5) (N 0) (slot 3) true 6
  path := (someF fun v => both (Signs.get (slot 6) (N 3) v)
    (Signs.get v (slot 9) (slot 10))) 11

/-- The selected group uses the same entry of the original list z.
Require the name in the path to represent the corresponding numeral. -/
def extra : Form 8 :=
  let j := slot 7
  let z := slot 6
  let u := slot 5
  let w := Signs.bottom (slot 4) (slot 3)
  (each fun t => each fun m =>
    arr (fun n => Form.eq (slot 0 n) (B.Internal.pairT (t n) (m n)))
      (arr (less j t) (each fun p => arr (Signs.get u (N 3) p)
        (each fun e => arr (Signs.get p (N 0) e)
          (each fun x => arr (Signs.get e j x)
            (each fun v => arr (Signs.get z j v)
              (w.same x (fun n => G.UnitPA.beta (v n))))))))) 8

def test : Form 8 := linked extra block
def candidate : Form 5 :=
  .and (.and I.datum.trial (.neg I.datum.hit)) (Valuation.allNames (groups test))

def r : I.Lines.Reading := reading candidate test Signs.truth Signs.level

end LTF.Endpoint
