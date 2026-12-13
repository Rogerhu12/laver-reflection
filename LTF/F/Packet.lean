import LTF.F.Cells

/-! A finite arithmetic reading of a trial. Only the lookup and
transition graphs of individual cells are tested. In particular the
candidate suffix c is independent of the given parameter list a. -/
namespace LTF.F.Internal.Packet
open Laver.Arith
open Laver.Arith.Term (var num)
open Triple.Component

/-- In the last four slots added on the left, h,v,x,j stand for
a history, a terminal reading, a parameter and its index. -/
def ends (g : Form 3) : Form 10 :=
  .all (.all (.imp (Paths.get g (var 10) (var 1) (var 0))
    (.ex (.ex (.and (Paths.get g (var 5) (var 3) (var 1))
      (.and (Paths.path g (var 0) (var 2)) (Paths.get g (var 0) (var 2) (var 1))))))))

/-- The ten slots are l,c,m,t,z,r,i,d,a,b. Check the two list
terminators independently, without identifying the two lists. -/
def histories (g d : Form 3) : Form 6 :=
  .all (.all (.imp blockEq
    (.ex (.ex (.and (Paths.get d (var 4) (var 3) (var 1))
      (.and (Paths.get d (var 8) (var 0) (num 0))
        (.and (Paths.get d (var 1) (var 0) (num 0)) (ends g))))))))

/-- No existential entry or level bound is assumed in this test. -/
def labels (g : Form 3) (qual : Form 12) : Form 6 :=
  .all (.all (.all (.all
    (.imp (.eq (var 5) (cons (var 3) (var 2)))
      (.imp (.eq (var 9) (cons (var 1) (var 0)))
        (.all (.all (.imp (.lt (var 1) (var 3))
          (.imp (Paths.get g (var 6) (var 1) (var 0)) qual)))))))))

def reads (G : Cells.Graphs) (g d : Form 3) (qual : Form 12) : Form 6 :=
  .and (Cells.evidence G) (.and (histories g d) (labels g qual))

/-- A PA statement about a single open trial. The prefix of universal
quantifiers binds b,a,d,i,r. The reading chooses its own z. -/
def result (D : Triple) (p : Form 6) : Form 0 :=
  .all (.all (.all (.all (.all (.imp D.trial (.imp (.ex p) D.hit))))))

theorem close (D : Triple) (p : Form 6)
    (localRead : Proof [p,D.trial.lift] (.and D.bound (skip (skip D.payload)))) :
    PA (result D p) := by
  apply Proof.gen
  apply Proof.gen
  apply Proof.gen
  apply Proof.gen
  apply Proof.gen
  apply Proof.intro
  exact Payload.mapEx (.gen (.intro localRead))

#check histories
#check close
#print axioms close
end LTF.F.Internal.Packet
