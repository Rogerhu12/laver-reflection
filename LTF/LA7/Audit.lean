import LTF.LA7.Matrix
import LTF.Endpoint.Remaining
import LTF.L1.Assembly

/-! The fixed Remaining field and its two consumers. The A07 proof
does not take a Remaining record, a sign, or a translation hypothesis. -/
namespace LTF.LA7.Audit
open Laver.Arith
open LTF.F.Internal
open LTF.F.Joint.Decode (semanticCtx readBlock)
open LTF.Endpoint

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

#check LA7.zeroBlock
#check LA7.matrix
#check read
#check grouped
#print axioms LA7.requiredLeft
#print axioms LA7.zeroBlock
#print axioms LA7.Transport.tailAt
#print axioms LA7.endAt
#print axioms read
#print axioms grouped

end LTF.LA7.Audit
