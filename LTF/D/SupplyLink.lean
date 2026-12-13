import LTF.D.SupplyProof
import LTF.D.Consumer
import LTF.Integration.Readback
import LTF.I.Integration

/-! D2 at the consumers. The one closed data derivation supplies the
original triple, with the three independent slots of the fixed backend.
The finite interpretation and its other inputs remain separate. -/
namespace LTF.D

open Laver.Arith
open LTF.F.Joint.Decode (groupPlan groups groupNames groupHistories tail initial reading)

theorem coordinateSupply : LTF.I.Coordinates := Internal.Supply.dataProof

theorem trials : PA LTF.I.datum.supply := LTF.I.trials coordinateSupply

/-- Apply the same closed derivation to the plan used in the lower direction. -/
theorem planLower (p : LTF.I.Plan)
    (extend : p.Extend) (zero : p.Zero) (move : p.Move) (tail : p.Tail)
    (matrix : p.Matrix) (names : p.Names) (initial : p.Initial) :
    PA (.imp ltSentence LTF.I.reflection) :=
  p.lower coordinateSupply extend zero move tail matrix names initial

/-- In the grouped interpretation the stage cover and the matrix
are the two remaining arguments of the plan after trial supply. -/
theorem groupedLower (item : Form 5) (test : Form 8)
    (cover : Proof LTF.I.Schedule.bad (.all (.ex (groupPlan item test).schedule.batch.cover)))
    (matrix : (groupPlan item test).Matrix) :
    PA (.imp ltSentence LTF.I.reflection) :=
  planLower (groupPlan item test)
    (LTF.F.Internal.Stages.merge (groupPlan item test).schedule.batch cover)
    (LTF.F.Joint.zero item (groups test)) (LTF.F.Joint.move item (groups test))
    (tail item (groups test) (groupHistories item test)) matrix
    (groupNames item test) (initial item (groups test))

example (item : Form 5) (test : Form 8) (truth : Form 7) (level : Form 9)
    (cover : Proof LTF.I.Schedule.bad
      (.all (.ex (reading item test truth level).plan.schedule.batch.cover)))
    (matrix : (reading item test truth level).plan.Matrix) :
    PA (.imp ltSentence LTF.I.reflection) :=
  groupedLower item test cover matrix

theorem useLength (h : PA (LTF.F.Internal.Finite.statement LTF.I.datum)) :
    PA (.imp ltSentence (LTF.A.Outer.RFN LTF.I.fixedBackend)) :=
  LTF.F.Joint.Decode.useLength coordinateSupply h

#check (Internal.Supply.dataProof : PA Internal.Supply.dataSentence)
#check (Internal.Supply.packTriple.mp coordinateSupply : PA LTF.I.datum.supply)
#check (fun (item : Form 5) (test : Form 8) =>
  LTF.F.Joint.Decode.finish item test coordinateSupply)

#check (fun r q a c => LTF.I.assembleAll r q a c coordinateSupply)

#print axioms coordinateSupply
#print axioms trials
#print axioms planLower
#print axioms groupedLower
#print axioms useLength

end LTF.D
