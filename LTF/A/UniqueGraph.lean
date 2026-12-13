import LTF.A.Henkin
import LTF.A.SubInterpret
import LTF.A.SubUnique

/-! Functionality of the closed-instance graph, even with a variable input code. -/
namespace LTF.A.Outer
open Laver.Arith (Form PA)

def FunctionalInstances : Form 0 :=
  .all (.all (.all (.all (.imp (instanceGraph (.var 3) (.var 2) (.var 1))
    (.imp (instanceGraph (.var 3) (.var 2) (.var 0)) (.eq (.var 1) (.var 0)))))))

theorem instance_functional : PA FunctionalInstances := by
  apply Model.completeness
  intro M _ _
  rw [FunctionalInstances, Model.sat]
  intro b
  rw [Model.sat]
  intro a
  rw [Model.sat]
  intro q
  rw [Model.sat]
  intro r
  rw [Model.sat,Model.sat_instanceGraph,Model.sat,Model.sat_instanceGraph,Model.sat]
  intro h g
  obtain ⟨_,_,_,d,x,y,e,f,hc⟩ := h
  obtain ⟨_,_,_,j,u,v,e',f',gc⟩ := g
  obtain ⟨rfl,rfl⟩ := Model.pair_inj (e.symm.trans e')
  exact f.trans ((congrArg (Model.pair d) (Model.Inst.cert_unique hc gc)).trans f'.symm)

end LTF.A.Outer
