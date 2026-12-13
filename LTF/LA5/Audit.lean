import LTF.LA5.Beginning
import LTF.Endpoint.Remaining

namespace LTF.LA5
open Laver.Arith LTF.Endpoint
open LTF.F.Internal
open LTF.F.Joint.Decode (semanticCtx readBlock)

set_option maxRecDepth 8192

#check (Remaining.beginning : Remaining → Proof (semanticCtx Signs.truth) (Block.beginBlock block))
#check (beginning : Proof (semanticCtx Signs.truth) (Block.beginBlock block))

example : r = F.Joint.Decode.reading candidate (F.Joint.Decode.linked extra block)
    Signs.truth Signs.level := rfl
example : q = E.Coded.restriction := rfl
example : a.edge = Endpoint.edge := rfl
example : a.sim = Raw.sim Endpoint.edge := rfl

/-- The only remaining arguments of the grouped read are A06 and A07. -/
theorem read (one : Proof (semanticCtx Signs.truth) (Block.openBinder block))
    (endAt : Proof (semanticCtx Signs.truth) (Block.matrix block)) : r.Read :=
  readBlock candidate extra block Signs.truth Signs.level beginning one endAt

/-- A constructor test with exactly the other fields as arguments. -/
def fill (c : B.UpperInput) (d : I.Coordinates)
    (cover : Proof I.Schedule.bad (.all (.ex r.plan.schedule.batch.cover)))
    (one : Proof (semanticCtx Signs.truth) (Block.openBinder block))
    (endAt : Proof (semanticCtx Signs.truth) (Block.matrix block))
    (logic : r.Logical) (zf : r.ZF) (domain : q.Domain r.selected)
    (forward : q.Forward r.selected) (reverse : q.Reverse r.selected)
    (window : Proof r.selected available) (trim : a.Trim (r.qualified q))
    (inc : a.Inclusion (r.qualified q)) (inv : a.Invariant (r.qualified q))
    (top : r.Top q a) (down : r.Back) (mp : r.Apply) (gen : r.Generalize)
    (hc : I.Direct.Recode I.Direct.independent I.Direct.implementation)
    (ic : I.Direct.Recode I.Direct.implementation I.Direct.independent) : Remaining :=
  ⟨c,d,cover,beginning,one,endAt,logic,zf,domain,forward,reverse,window,trim,
    inc,inv,top,down,mp,gen,hc,ic⟩

#check read
#check fill
#print axioms rooted
#print axioms emptyRoot
#print axioms well
#print axioms noSim
#print axioms atResidual
#print axioms peel
#print axioms exclude
#print axioms beginning
#print axioms read
#print axioms fill
end LTF.LA5
