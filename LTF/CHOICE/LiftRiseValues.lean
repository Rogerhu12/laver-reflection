import LTF.CHOICE.LiftRiseCode
import LTF.CHOICE.LiftRise

/-! Correctness of the canonical names. The low-name theorem at
the chosen inaccessible supplies the only bound needed for entries. -/
namespace LTF.CHOICE.Syntax
open G
variable {X : Type} {r : X → X → Prop} {F Q R T : Predicate} {P : Poset r}
  {d ν k l pool b g x n : X} {H : P.Cond → Prop}

namespace RiseCode
variable (A : RiseCode) (S : Base r) (C : P.Context H)

theorem product (h : Roster A.keys r P.base P.graph d (P.checkName S ν) (S.stage ν) k)
    (lim : Limit C.mem (C.check S ν)) (md : C.mem (C.eval d) (C.check S ν))
    (low : ∀ z, C.mem z ((C.base S).stage (C.check S ν)) → C.Inside (S.stage ν) z) :
    Collapse.Product C.mem (C.eval d) (C.check S ν) (C.eval k) := by
  intro z
  apply (h.eval A.key C z).trans
  refine ⟨And.right,fun e => ⟨?_,e⟩⟩
  obtain ⟨i,j,mi,mj,o⟩ := e
  exact low z (Collapse.pairLow (C.base S) lim
    (Collapse.ordinalLow (C.base S) lim.1 (lim.1.1 _ md _ mi))
    (Collapse.ordinalLow (C.base S) lim.1 mj) o)

theorem values (h : Roster A.columns r P.base P.graph d (P.checkName S ν) (S.stage ν) l)
    (lim : Limit C.mem (C.check S ν)) (md : C.mem (C.eval d) (C.check S ν))
    (low : ∀ z, C.mem z ((C.base S).stage (C.check S ν)) → C.Inside (S.stage ν) z) :
    Columns C.mem (C.eval d) (C.check S ν) (C.eval l) := by
  intro j mj i p mi o y
  constructor
  · rintro ⟨z,m,w⟩
    obtain ⟨_,a,b,u,v,_,_,op,t,k⟩ := (h.eval A.column C z).mp m
    obtain ⟨rfl,rfl⟩ := op_unique t w
    obtain ⟨rfl,rfl⟩ := op_unique op o
    exact k
  intro v
  obtain ⟨z,w⟩ := (C.base S).rows.op p y
  have mp := Collapse.pairLow (C.base S) lim
    (Collapse.ordinalLow (C.base S) lim.1 (lim.1.1 _ md _ mi))
    (Collapse.ordinalLow (C.base S) lim.1 mj) o
  have my := Collapse.valueLow (C.base S) lim.1 mj
    ((valueIff (C.base S) (lim.1.down mj) y).mp v)
  have mz := low z (Collapse.pairLow (C.base S) lim mp my w)
  exact ⟨z,(h.eval A.column C z).mpr ⟨mz,i,j,p,y,mi,mj,o,w,v⟩,w⟩

end RiseCode
#print axioms RiseCode.values
end LTF.CHOICE.Syntax
