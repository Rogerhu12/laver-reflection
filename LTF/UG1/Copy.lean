import LTF.UG1.CopyData

namespace LTF.UG1
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Copying

def guards := [succAt 30 31, StrictTail.natural 30, succAt 31 0] ++ OpenB.context
def outer := all 31 (imp (succAt 31 0) (all 30
  (imp (StrictTail.natural 30) (imp (succAt 30 31) body))))

def collect : Seq OpenB.context outer := by
  have s : Seq guards StrictTail.result :=
    FixedMotion.collect.second.first.second.weak.weak.weak
  have d : Seq guards StrictTail.witnesses :=
    ((s.spec.spec.mp Seq.top.weak).mp Seq.top).mp Seq.top.weak.weak
  have a : Seq guards body :=
    (Height.unpack [33,34,36] assemble (by decide +kernel)).intro.mp d
  have f : Fresh 30 (succAt 31 0 :: OpenB.context) :=
    (OpenB.bound10 30 (by decide)).cons (by decide)
  have b := Seq.gen 30 a.intro.intro f
  exact Seq.gen 31 b.intro (OpenB.bound10 31 (by decide))

/-- Change the two outer binders only after hiding the original
endpoints. The inner 0 is now the threshold, the outer 0 still m. -/
def rebind : Rule outer copyGoal :=
  Alpha.sound 9 outer copyGoal (by decide +kernel)

end Copying

def copy : Copy :=
  ((Seq.mp.liftTree Copying.rebind).mp Copying.collect).weak.weak.weak

#check copy
#print axioms copy

end LTF.UG1
