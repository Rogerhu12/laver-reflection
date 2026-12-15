import LTF.CHOICE.TapeTerminal
import LTF.CHOICE.CollapseValidRounds
import LTF.CHOICE.OrbitRead
import LTF.CHOICE.CollapseOmega

namespace LTF.CHOICE.Syntax.Build
open G A.Model DESCENT Lift
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {S t o : X} {m : M}
  {U : Build w.mem S t} {B : Base w.mem} {G : U.L.Cond → Prop}

theorem Valid.finish (v : U.Valid B) (dt : w.mem t U.D.direct)
    (J : U.L.Context G) (tr : Definable (Lift.Trace w G))
    (inf : ∃ a, InductiveSet w.mem a)
    (num : ∀ x, w.mem x o ↔ Arithmetic.Natural w.mem x) (big : w.mem o t)
    (u : w.NumberOps) (h : Scheme.Below J.mem (J.check B t) (J.check B (u.number m))) :
    Realized w m := by
  have result := (v.rounds dt J).stabilizes
  have lim := J.checkLimit B _ result.lim
  obtain ⟨a,ind⟩ := inf
  have old := (Collapse.checkedReady J B ind num).1
  exact J.realize (w := w) (k := u) tr B ⟨a,ind⟩ lim ((J.base B).stageAt lim.1)
    ⟨_,old,((J.initial B).edge _ _).mp big⟩ result.strongAt result.well h

#print axioms Valid.finish
end LTF.CHOICE.Syntax.Build
