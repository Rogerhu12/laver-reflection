import LTF.F.Packet

/-! Per-position arithmetic tests for a common numeric list z. The
header uses two terminators, one for the given parameters, one for
the candidate suffix. The suffix value itself remains to be proved. -/
namespace LTF.F.Internal.Group
open Laver.Arith
open Laver.Arith.Term (var num)
open Triple.Component

/-- j,z,u,r,i,d,a,b. Two extra binders below read m,t. -/
def tagged : Form 10 := .eq (var 9) (cons (var 1) (var 0))

/-- Under l,c,m,t,j,z,u,r,i,d,a,b. -/
def layout (d : Form 3) : Form 10 :=
  .ex (.ex (.and (Paths.get d (var 5) (var 3) (var 1))
    (.and (Paths.get d (var 10) (var 0) (num 0))
      (Paths.get d (var 1) (var 0) (num 0)))))

/-- With c,x bound, x is the input parameter at j.
In the conclusion the first six slots are h,v,x,c,m,t. -/
def parameter (g d : Form 3) : Form 10 :=
  .all (.imp (Paths.get d (var 4) (var 2) (var 0))
    (.all (.imp (Paths.get g (var 10) (var 4) (var 0))
      (.ex (.ex (.and (Paths.get g (var 3) (var 6) (var 1))
        (.and (Paths.path g (var 0) (var 2))
          (Paths.get g (var 0) (var 2) (var 1)))))))))

/-- Specialize the twelve-slot qualification test to v,j,m,t,
two unused fields, z,r,i,d,a,b. Input slots v,m,t,j,z,u,r,i,d,a,b. -/
def permute : Sub 12 11 := fun i =>
  match i.val with
  | 0 => var 0
  | 1 => var 3
  | 2 => var 1
  | 3 => var 2
  | 4 | 5 => num 0
  | 6 => var 4
  | 7 => var 6
  | 8 => var 7
  | 9 => var 8
  | 10 => var 9
  | _ => var 10

def witness (g : Form 3) (qual : Form 12) : Form 10 :=
  .imp (.lt (var 2) (var 1)) (.all
    (.imp (Paths.get g (var 4) (var 3) (var 0)) (qual.sub permute)))

/-- Group zero includes the layout. Each group, including zero, may
read at most one parameter position and one leading witness position.
The last argument is the independent auxiliary test at this index. -/
def test (g d : Form 3) (qual : Form 12) (extra : Form 8) : Form 8 :=
  .and extra (.all (.all (.imp tagged
    (.and (.imp (.eq (var 2) (num 0)) (layout d))
      (.and (parameter g d) (witness g qual))))))

/-- At group zero reserve the first three fields of the auxiliary
list for a cutoff and two masks. Check the root is visited. No
positive answer at the root is imposed by this test. Slots inside
are m,t,rest,q,p,B,j,z,u,r,i,d,a,b. -/
def masks (G : Cells.Graphs) : Form 8 :=
  .imp (.eq (var 0) (num 0))
    (.ex (.ex (.ex (.ex (.ex (.ex
      (.and (.eq (var 8) (cons (var 5) (cons (var 4) (cons (var 3) (var 2)))))
        (.and (.eq (var 13) (cons (var 1) (var 0)))
          (.and (.lt (var 0) (var 5)) (.and (.lt (var 7) (var 5))
            (.and (Cells.bit G (var 4) (var 0) (var 7))
              (Paths.get (Cells.table G) (var 5) (var 4) (var 3)))))))))))))

#check masks
#check test
#print axioms test
end LTF.F.Internal.Group
