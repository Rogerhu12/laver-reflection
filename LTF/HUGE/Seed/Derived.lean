import LTF.HUGE.Seed.Indices
import LTF.HUGE.Seed.Trace
import LTF.HUGE.Seed.Diagonal

/-! All adjacent comparisons hold simultaneously on one large set. The natural index is fixed and the two consecutive critical points are read from the very same graph. -/
namespace LTF.HUGE.Standard.Seed
open G CHOICE TOP3.Separator
open B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop} {V W e : X}
variable {a b c d f g i j k l m n p q s t u v w x y z : X}
variable {E : Shift r V W e} {Γ Δ : Type}

variable {E : Shift r V W e} {I U K D o : X}
variable {B : X} {a' b' c' : X}
namespace Orbit
variable (H : Orbit E w l n D K o k)
include H

theorem traces (last : Reads r K n t) (C : Carrier E t I s U)
    (F : Reads r e K f) : AllTraces r f n s := by
  intro i m
  obtain ⟨j,x,y,succ,rx,ry,ex⟩ := H.step i m
  have fi := E.fixedNat (H.natAt (Collapse.inDomain H.seq rx))
  have fj := E.fixedNat (H.natAt (Collapse.inDomain H.seq ry))
  obtain ⟨z,ey⟩ := E.total (H.low ry)
  exact ⟨j,y,z,succ,(E.reads F fi ex).mp rx,(E.reads F fj ey).mp ry,
    C.trace (H.subLast last ry) ey⟩

theorem concentrates (last : Reads r K n t) (C : Carrier E t I s U) :
    Concentrates r I U K n := by
  obtain ⟨f,u⟩ := E.total (H.seqLow last)
  exact C.select (P := AllTraces r K n) (Q := AllTraces r f n)
    (Define.allTraces K n) (.allTraces (.param u) (.param (E.fixedNat H.nat)) .top)
    (H.traces last C u)

theorem derived (nonzero : ¬ EmptyAt r n) : HasMeasure r n := by
  obtain ⟨t,last,_⟩ := H.seq.2.1 n ((H.dom n).mpr (.inr rfl))
  obtain ⟨I,s,U,C⟩ := E.carrier (H.low last)
  exact ⟨H.nat,nonzero,w,K,k,t,I,U,H.num,H.indices last,C.power,C.ultra,
    C.complete H.first.fixed H.first.ord,C.fine,C.normal,H.concentrates last C⟩

#print axioms derived
end Orbit

end LTF.HUGE.Standard.Seed
