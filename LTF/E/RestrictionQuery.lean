import LTF.E.RecordFields
import LTF.E.VisitCode
import LTF.E.CellCode
import LTF.I.Record

/-! Equality of the transported first input with the untransported
second input. The read at the later time instead searches for a row
and an entire path and uses the table product of the row with P. -/
namespace LTF.E.Coded
open Laver Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal (consT readF two)
open LTF.D.Internal.Supply (radix)
open LTF.I

variable {n : Nat}

def Data.up (d : Data (Term n)) := d.map Term.lift

def colAt (d : Data (Term n)) (t : Term n) (p : Form (n+1)) : Form n :=
  .ex (.and (readF (radix d.s.lift d.H.lift) d.X.lift t.lift (var 0)) p)

def coord (s U i : Term n) (p : Form (n+1)) : Form n :=
  .ex (.and (readF s.lift U.lift i.lift (var 0)) p)

def headAt (d : Data (Term n)) (t : Term n) (p : Form (n+1)) : Form n :=
  .ex (.and (colAt d.up t.lift (readF d.s.lift.lift (var 0) (num 0) (var 1))) p)

def first (x t : Term n) : Form n := .ex (.eq x.lift (consT t.lift (var 0)))

/-- Reconstruct the two marker bounds from the left cell and path.
The first input may equal the lower endpoint. -/
def rangeF (d : Data (Term n)) (x y : Term n) : Form n :=
  headAt d (num 1) (.ex (.and (first d.left.lift.lift (var 0))
    (.and (.imp (.neg (.eq x.lift.lift d.left.lift.lift)) (belowF x.lift.lift (var 0)))
      (belowF y.lift.lift (var 1)))))

def legal (d : Data (Term n)) (k x y : Term n) : Form n :=
  coord d.s d.B d.H (headAt d.up k.lift
    (.and (validF' (Laver.Arith.next (var 1)) (var 0) x.lift.lift)
          (validF' (Laver.Arith.next (var 1)) (var 0) y.lift.lift)))

/-- Look up the row product in the very table certificate of the trial. -/
def projected (s M P w x y : Term n) : Form n :=
  .ex (.and (cellF (two s.lift) M.lift w.lift P.lift (var 0)).toForm
    (movesF s.lift M.lift (var 0) x.lift y.lift))

def seen (s H M B O PO c U P x y : Term n) : Form n :=
  .ex (.and (visitF s.lift H.lift M.lift B.lift O.lift PO.lift c.lift U.lift (var 0))
    (projected s.lift M.lift P.lift (var 0) x.lift y.lift))

def membership (d : Data (Term n)) (t x y : Term n) : Form n :=
  let f := d.up.up.up.up
  .and (rangeF d x y)
    (colAt d (num 3) (colAt d.up (num 4) (headAt d.up.up (num 2)
      (colAt d.up.up.up t.lift.lift.lift
        (seen f.s f.H f.M f.B (var 3) (var 2) (var 1) (var 0) f.P
          x.lift.lift.lift.lift y.lift.lift.lift.lift)))))

def length : Term 8 := Laver.Arith.next (var 4)

def window : Form 11 :=
  .and (.neg (.lt (var 2) (num 165)))
    (.neg (.lt length.lift.lift.lift (Query.lastIndex (var 2) (num 8))))

def queryScope : Form 11 :=
  let d := fields 11
  .and window (lookup (var 6) (.and (legal d (var 10) (var 9) (var 8))
    (rangeF d (var 9) (var 8))))

def usingZ (p : Form 21) : Form 13 :=
  lookup (var 8) (.and (.eq (var 12) (fields 13).recordTerm) p)

def domain : Form 12 :=
  let d := fields 12
  lookup (var 7) (.and (.eq (var 11) d.recordTerm) (rangeF d (var 9) (var 8)))

/-- Legality of the extensions at the indicated time. The atom itself
is decided and has no further input test. -/
def gate : Form 13 :=
  usingZ (legal (fields 13) (var 8) (var 10) (var 9))

def compareAt : Form 13 :=
  let d := fields 13
  usingZ (movesF d.s d.M d.P (var 10) (var 9))

def readAt : Form 13 :=
  usingZ (membership (fields 13) (var 8) (var 10) (var 9))

/-- A sufficient qualification certificate for the anchored record.
The trial and the time interval entail the two bits and eligibility by
trialGraph. This certificate does not assert any answer. -/
def fullAt : Form 10 :=
  .and record.lift (.and (.neg (.lt (var 0) (num 165)))
    (.neg (.lt length.lift.lift (var 0))))

def restriction : Query 8 where
  depth := num 8
  len := length
  record := record
  scope := queryScope
  low := lookup (var 6) (legal (fields 11) (var 10) (var 9) (var 8))
  fullAt := fullAt
  inRange := domain
  gateAt := gate
  guardAt := .and gate compareAt
  oppositeAt := .and gate (.neg compareAt)
  readAt := readAt

theorem decision (Γ : Context 8) : restriction.Decision Γ := by
  have h : Proof (restriction.ready Γ) (gate.inst (Laver.Arith.next (var 2))) :=
    (Proof.here restriction.inputs _).snd.snd
  apply Proof.intro
  refine Proof.pair (h.more _) ?_
  apply Proof.negI (q := restriction.guard)
  · exact Proof.pair ((h.more _).more _) (.here _ _)
  · exact (Proof.here (.neg restriction.guard) _).more _

end LTF.E.Coded
