import LTF.F.Stages

/-! One task j has one opportunity in each round l, at the code
of the pair (l,j). The ready predicate and the completed predicate
need only be preserved for a single successor stage. -/
namespace LTF.F.Internal.Fair
open Laver.Arith
open Laver.Arith.Term (num var)
open Triple.Component

/-- Input j,k,i,d,a,b is read at the slots k,j,i,d,a,b. -/
def flip : Sub 6 6 := Valuation.exchange 4
def advance : Sub 6 6 := fun i =>
  if i.val = 1 then Laver.Arith.next (var 0) else flip i

/-- At slots l,j,i,d,a,b evaluate the test at j and the stage
corresponding to the visit in this round. -/
def encounter (later : Bool) : Sub 6 6 := fun i =>
  let k := cons (var 0) (var 1) (n := 6)
  if i.val = 1 then (if later then Laver.Arith.next k else k) else flip i

def atEach (p : Form 5) : Form 3 := .all (.all (.imp Stages.guard p))

def eventual (p : Form 6) : Form 3 := atEach (.ex (p.sub flip))
def persists (p : Form 6) : Form 3 :=
  atEach (.all (.imp (p.sub flip) (p.sub advance)))

def serve (ready doneAt : Form 6) : Form 3 :=
  atEach (.all (.imp (ready.sub (encounter false)) (doneAt.sub (encounter true))))

def verifies (doneAt : Form 6) (run test : Form 8) : Form 3 :=
  atEach (.all (.imp (doneAt.sub flip) ((Stages.check run test).sub flip)))

#check eventual
#check persists
#check serve
#check verifies
#print axioms encounter
end LTF.F.Internal.Fair
