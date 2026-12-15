import LTF.CHOICE.LiftRiseValues
import LTF.CHOICE.LiftRiseEnd
import LTF.CHOICE.LiftRecursive

/-! The names specified by a single ground code supply all the
hypotheses for the concrete successor calculation. -/
namespace LTF.CHOICE.Syntax
open G
variable {X : Type} {r : X → X → Prop} {F Q R T : Predicate} {P : Poset r}
  {d ν k l pool b g x n : X} {H : P.Cond → Prop}

namespace RiseCode
variable (A : RiseCode)

theorem rise (S : Base r) (P : Poset r) (h : A.Names r P.base P.graph d ν k l pool)
    (u : Universal regularCode R) (v : Universal (jumpCode R) T)
    (safe : Safe T r P.base P.graph d x ν) : Lift.Rise P S ν d k l pool := by
  obtain ⟨o,n,c,a,b⟩ := h
  have eq := S.stageEq safe.1.1.1 o
  have en := (checkIff P S ν n).mp c
  subst pool n
  obtain ⟨V,w,t⟩ := safe.1.2
  rw [S.stageEq safe.1.1.1 w] at t
  have low {H : P.Cond → Prop} (C : P.Context H) (z : C.Universe)
      (mz : C.mem z ((C.base S).stage (C.check S ν))) : C.Inside (S.stage ν) z :=
    ((C.smallForcing S safe.1.1 (safe.lower S).1 t).1 z).mp mz
  refine ⟨⟨R,T,x,u,v,safe⟩,fun _ m => m,?_,?_⟩
  · intro H C
    exact A.product S C a (C.checkLimit S ν safe.1.1) (safe.jump S v C).2.1 (low C)
  intro H C
  exact A.values S C b (C.checkLimit S ν safe.1.1) (safe.jump S v C).2.1 (low C)

theorem move {Y : Type} {s : Y → Y → Prop} {j : X → Y}
    (E : Collapse.TVMap r s j) : A.Names r b g d ν k l pool ↔
      A.Names s (j b) (j g) (j d) (j ν) (j k) (j l) (j pool) := by
  let a := push (push (push (four ν k l pool) d) g) b
  exact (A.coded (i := 0) (j := 1) (m := 2) (n := 3) (k := 4) (l := 5) (t := 6)).move E a

end RiseCode
#print axioms RiseCode.rise
#print axioms RiseCode.move
end LTF.CHOICE.Syntax
