import LTF.LA7.Matrix
import LTF.L1.Fixed

/-! The fixed Remaining field and its two consumers. The A07 proof
does not take a Remaining record, a sign, or a translation hypothesis. -/
namespace LTF.LA7.Audit
open Laver.Arith
open LTF.F.Internal
open LTF.F.Joint.Decode (semanticCtx readBlock)
open LTF.Endpoint
open LTF.I.Direct (Recode independent implementation)

set_option maxRecDepth 4096

#check (Remaining.endAt : Remaining → Proof (semanticCtx Signs.truth) (Block.matrix block))
#check (LA7.endAt : Proof (semanticCtx Signs.truth) (Block.matrix block))

theorem read (beginning : Proof (semanticCtx Signs.truth) (Block.beginBlock block))
    (one : Proof (semanticCtx Signs.truth) (Block.openBinder block)) : r.Read :=
  readBlock candidate extra block Signs.truth Signs.level beginning one LA7.endAt

theorem grouped (p : L1.Leaves r q a) (logic : r.Logical) (base : r.Base)
    (mp : r.Apply) (gen : r.Generalize)
    (beginning : Proof (semanticCtx Signs.truth) (Block.beginBlock block))
    (one : Proof (semanticCtx Signs.truth) (Block.openBinder block)) : r.plan.Matrix :=
  L1.grouped candidate extra block Signs.truth Signs.level a p logic base mp gen
    beginning one LA7.endAt

/-- Install A07 in H5 via the upstream L1 constructor. The remaining
inputs are exactly those taken by that constructor outside A07. -/
def remaining (o : L1.Fixed.Obligations) (c : B.UpperInput) (d : I.Coordinates)
    (cover : Proof I.Schedule.bad (.all (.ex r.plan.schedule.batch.cover)))
    (beginning : Proof (semanticCtx Signs.truth) (Block.beginBlock block))
    (one : Proof (semanticCtx Signs.truth) (Block.openBinder block))
    (logic : r.Logical) (mp : r.Apply) (gen : r.Generalize)
    (hc : Recode independent implementation) (ic : Recode implementation independent) :
    Remaining :=
  L1.Fixed.fill o c d cover beginning one LA7.endAt logic mp gen hc ic

#check LA7.zeroBlock
#check LA7.matrix
#check read
#check grouped
#check remaining
#print axioms LA7.requiredLeft
#print axioms LA7.zeroBlock
#print axioms LA7.Transport.tailAt
#print axioms LA7.matrix
#print axioms LA7.endAt
#print axioms read
#print axioms grouped
#print axioms remaining

end LTF.LA7.Audit
