import LTF.I.ReadSplit
import LTF.LA7.Matrix

namespace LTF.I.EndUse
open Laver.Arith (Term Form Proof)
open LTF.F.Internal
open LTF.F.Joint.Decode (semanticCtx)
open B.Internal (pairT nodeT)
open Endpoint
open LaverReflection (slot)

def remain (s : Form 11) : Form 7 :=
  let g : Form 11 := B.Internal.Horn.prov Translate.program
    (nodeT 5 [.var 5,.var 2,.var 1,.var 0])
  let p : Form 11 := .and (A.Outer.instanceGraph (.var 10) (.var 9) (.var 3))
    (.and (.eq (.var 3) (pairT (.var 7) (.var 2)))
      (.and (.eq (.var 7) (.add (.var 5) (.var 1))) (.and g s)))
  .ex (.ex (.ex (.ex p)))

def pendingSign := LA7.Transport.nameTail (slot 6) (slot 9) (slot 10) 11

theorem pendingEq : Endpoint.block.continuation = remain pendingSign := rfl

theorem read (beginning : Proof (semanticCtx Signs.truth) (Block.beginBlock Endpoint.block))
    (one : Proof (semanticCtx Signs.truth) (Block.openBinder Endpoint.block)) :
    Endpoint.r.Read :=
  F.Joint.Decode.readBlock candidate extra Endpoint.block Signs.truth Signs.level beginning one LA7.endAt

#check LA7.endAt
#print axioms LA7.endAt
#check read
#print axioms read

end LTF.I.EndUse
