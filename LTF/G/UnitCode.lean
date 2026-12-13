import LTF.I.Trial

/-! Arithmetic presentation of the true-test row. Cell codes are exactly
the seven-entry lists used by the trial checker. A label is a pair of
its cell code (zero for a number) and a payload. -/
namespace LTF.G.UnitPA.Coded
open Laver.Arith
open Laver.Arith.Term (var num add)
open LTF.D.Internal (readF actionF below hitF fixesF two)
open LTF.D.Internal.Supply (hide radix adjacent column)
open LTF.I
open LTF.D.Internal (consT)
variable {n : Nat}

def tests (xs : List (Form n)) : Form n :=
  xs.foldr Form.and (.eq (num 0) (num 0))

/-- The upper level used by Reading.height is m+3. -/
def index (m : Term n) : Term n := add m (num 2)

def start : Term 8 := add (index (var 0)) (num 162)

def parameters (r s H M B P X : Term n) : Form n :=
  tests [Trial.read r (num 0) s, Trial.read r (num 1) H,
    Trial.read r (num 2) M, Trial.read r (num 3) B,
    Trial.read r (num 4) P, Trial.read r (num 5) X]

/-- A digit path for a single coordinate, including the zeroth digit. -/
def orbit (s M P j x y : Term n) : Form n :=
  .ex (tests [
    readF s.lift (var 0) (num 0) x.lift,
    readF s.lift (var 0) j.lift y.lift,
    below j.lift (adjacent s.lift.lift (var 1) (var 0)
      (actionF s.lift.lift.lift.lift M.lift.lift.lift.lift P.lift.lift.lift.lift
        (var 1) (var 0)))])

def coord (s M P j c e i : Term n) : Form n :=
  .ex (.ex (tests [Trial.read c.lift.lift i.lift.lift (var 1),
    Trial.read e.lift.lift i.lift.lift (var 0),
    orbit s.lift.lift M.lift.lift P.lift.lift j.lift.lift (var 1) (var 0)]))

/-- Slots x,c,P,M,s,p,m,t,z,r,i,d,a,b. Compute the old marker
independently of the record, using field 6 of this trial. -/
def path : Form 9 :=
  hide 9 5 (tests [
    Trial.read (var 9) (num 0) (var 4),
    Trial.read (var 9) (num 2) (var 3),
    Trial.read (var 9) (num 4) (var 2),
    Trial.read (var 9) (num 6) (var 1),
    Trial.read (var 1) (num 0) (var 0),
    orbit (var 4) (var 3) (var 2) (index (var 6)) (var 0) (var 5)])

/-- On eligible labels the test below a positive cell reads just
the bottom tag or the last of the six coordinates. -/
def cellBelow (y p : Term n) : Form n :=
  .ex (.ex (.and (.eq y.lift.lift (consT (var 1) (var 0)))
    (.imp (.neg (.eq (var 1) (num 0)))
      (.ex (.and (Trial.read (var 2) (num 6) (var 0))
        (.lt (var 0) p.lift.lift.lift))))))

/-- Z consists of a cell and a tagged history with the same r and
the two source columns. Tag zero selects the constant test. -/
def code (cell r O PO P : Term n) : Term n :=
  consT cell (consT (num 0) (consT r (consT O (consT PO P))))

/-- Slots c',c,PO,O,X,P,B,M,H,s,Z,m,t,z,r,i,d,a,b. All seven
coordinates of the output cell are moved along the same orbit. -/
def history : Form 9 :=
  hide 9 10 (tests [
    parameters (var 14) (var 9) (var 8) (var 7) (var 6) (var 5) (var 4),
    Trial.read (var 14) (num 6) (var 1),
    readF (radix (var 9) (var 8)) (var 4) (index (var 11)) (var 3),
    readF (radix (var 9) (var 8)) (var 4) (Laver.Arith.next (index (var 11))) (var 2),
    below (num 7) (coord (var 10) (var 8) (var 6) (index (var 12))
      (var 2) (var 1) (var 0)),
    .neg (.ex (Trial.read (var 1) (num 7) (var 0))),
    (.neg (.lt (Laver.Arith.next (var 15)) (add (index (var 11)) (num 320)))),
    .eq (var 10) (code (var 0) (var 14) (var 3) (var 2) (var 5))])

def edgeF (s H M U V : Term n) : Form n :=
  tests [column H s U, column H s V, D.Internal.Supply.edge H s M U V]

def samePrefix (s U V : Term n) : Form n :=
  below (num 2) (.ex (.and (readF s.lift.lift U.lift.lift (var 1) (var 0))
    (readF s.lift.lift V.lift.lift (var 1) (var 0))))

def movedPrefix (s M w U V : Term n) : Form n :=
  below (num 6) (hitF s.lift M.lift w.lift U.lift V.lift (var 0))

/-- The visit has 144 edges after the gap. Its path S has its own
code, distinct from the synchronized trial path X. -/
def walk (s H M S C T : Term n) : Form n :=
  let D := radix s H
  tests [
    .ex (.and (readF D.lift S.lift (num 0) (var 0))
      (edgeF s.lift H.lift M.lift C.lift (var 0))),
    below (num 144) (adjacent D.lift S.lift (var 0)
      (edgeF s.lift.lift.lift H.lift.lift.lift M.lift.lift.lift (var 1) (var 0))),
    .ex (.ex (.ex (tests [
      readF D.lift.lift.lift S.lift.lift.lift (num 144) (var 2),
      readF s.lift.lift.lift (var 2) H.lift.lift.lift (var 1),
      readF s.lift.lift.lift T.lift.lift.lift (num 2) (var 0),
      .lt (var 1) (var 0)])))]

def visitTest (s H M B O PO cut T w A C S : Term n) : Form n :=
  tests [
    .lt w (two s),
    .ex (.and (readF s.lift B.lift H.lift (var 0))
      (fixesF s.lift M.lift w.lift (Laver.Arith.next (var 0)))),
    fixesF s M w cut,
    edgeF s H M B A,
    edgeF s H M A C,
    walk s H M S C T,
    movedPrefix s M w O A,
    movedPrefix s M w PO C,
    samePrefix s A T]

/-- Slots S,C,A,w,cut,cell,T,PO,O,X,P,B,M,H,s,time,y,x,k,Z,m,t,z,r,i,d,a,b.
The first coordinate after the marker is the cut fixed by w. -/
def visit : Form 13 :=
  hide 13 15 (tests [
    parameters (var 23) (var 14) (var 13) (var 12) (var 11) (var 10) (var 9),
    .eq (var 19) (code (var 5) (var 23) (var 8) (var 7) (var 10)),
    Trial.read (var 5) (num 1) (var 4),
    readF (radix (var 14) (var 13)) (var 9) (var 15) (var 6),
    visitTest (var 14) (var 13) (var 12) (var 11) (var 8) (var 7)
      (var 4) (var 6) (var 3) (var 2) (var 1) (var 0)])

/-- The membership symbol is shared. Reserve one tag for truth and
leave other readers free to implement their own tests. -/
def truthTag : Form 9 :=
  .ex (.ex (.eq (var 2) (consT (var 1) (consT (num 0) (var 0)))))

def reading (other : Form 13) : Form 13 :=
  .and (.imp truthTag.lift.lift.lift.lift visit)
    (.imp (.neg truthTag.lift.lift.lift.lift) other)

end LTF.G.UnitPA.Coded
