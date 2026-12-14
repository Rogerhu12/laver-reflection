import LTF.LA6.Step
import LTF.Endpoint.Remaining

namespace LTF.LA6
open Laver.Arith LTF.Endpoint LTF.F.Internal
open LTF.F.Joint.Decode (semanticCtx readBlock)

set_option maxRecDepth 8192

#check (Remaining.one : Remaining → Proof (semanticCtx Signs.truth) (Block.openBinder block))
#check (one : Proof (semanticCtx Signs.truth) (Block.openBinder block))

/-- The two adjacent clauses are the only inputs to this use of readBlock. -/
theorem read (beginning : Proof (semanticCtx Signs.truth) (Block.beginBlock block))
    (endAt : Proof (semanticCtx Signs.truth) (Block.matrix block)) : r.Read :=
  readBlock candidate extra block Signs.truth Signs.level beginning one endAt

example (h : Remaining) : r.Read := read h.beginning h.endAt
example (h : Remaining) : Remaining := { h with one := LA6.one }
example : q = E.Coded.restriction := rfl
example : a.edge = LTF.Endpoint.edge := rfl

#print axioms invert
#print axioms noSim
#print axioms noPositive
#print axioms excludesTrial
#print axioms step
#print axioms noStart
#print axioms one
#print axioms read

end LTF.LA6
