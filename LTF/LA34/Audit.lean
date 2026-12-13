import LTF.LA34.Suffix
import LTF.LA34.SegmentAssembly
import LTF.Endpoint.Remaining

/-! I4 supplies the reference proofs. The segment rules have no
hypotheses. Their assembly uses the three non-inference sequents
on segments. A04 already holds in the original suffix context. -/
namespace LTF.LA34
open Laver.Arith LTF.Endpoint
open LTF.I.Lines (valid table)

set_option maxRecDepth 4096
set_option maxHeartbeats 500000

theorem mp (orig : Segments.Origins) : r.Apply :=
  Segments.mpFromSegments orig

example : r = F.Joint.Decode.reading candidate test Signs.truth Signs.level := rfl
example : q = E.Coded.restriction := rfl
example : a.sim = Raw.sim edge := rfl

#check (Remaining.mp : Remaining → Proof r.context
  (.imp (table r.truth).mp (valid r.truth)))
#check (Remaining.gen : Remaining → Proof r.context
  (.imp (table r.truth).gen (valid r.truth)))
#check (mp : Segments.Origins → Proof r.context
  (.imp (table r.truth).mp (valid r.truth)))
#check (mpOfReferences : I.References.MP → Proof r.context
  (.imp (table r.truth).mp (valid r.truth)))
#check (gen : Proof r.context (.imp (table r.truth).gen (valid r.truth)))

example (orig : Segments.Origins) (logic : r.Logical) (zf : r.ZF)
    (top : Proof r.selected (r.level.inst I.Lines.Reading.height))
    (down : r.Back) (base : r.Base) (rd : r.Read) : r.plan.Matrix :=
  r.readMatrix B.classify logic zf top down base (mp orig) gen rd

#print axioms mp
#print axioms gen
end LTF.LA34
