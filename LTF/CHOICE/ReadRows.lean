import LTF.CHOICE.AlignRows
import LTF.CHOICE.CollapseValid
import LTF.CHOICE.LiftMasterData

namespace LTF.CHOICE.Syntax.Build
open G Lift Lift.Iteration
variable {X : Type} {r : X → X → Prop} {S t γ d ν K L W b g : X} {A : Recipe}
  (U : Build r S t) (B : Base r) (rich : Rich r) (h : A.Log r S t)

include B rich h in
theorem sideEq (i : Sites r U.D.tail) (a : Fields r S i.val γ d ν K L W b g) :
    b = (U.F.side i).base ∧ g = (U.F.side i).graph :=
  (U.F.reports i).same (U.testAt B rich h _ (U.site i) _ _ _ _ _ _ _ _ a)

include B rich h in
theorem valid : U.Valid B := by
  refine ⟨h.growth B,?_⟩
  intro i γ d ν K L W b g a
  obtain ⟨rfl,rfl⟩ := U.sideEq B rich h i a
  obtain ⟨o,_,_,_,q,p,v⟩ := h.line (U.site i) a
  exact ⟨o,q,A.rise.rise B (U.F.side i) v A.ready A.jump p.1⟩

include B rich h in
theorem smallGraph {δ : X} (m : r δ U.D.direct)
    (i : Sites r U.D.tail) (l : r i.val δ) : r (U.F.side i).graph (B.stage δ) := by
  obtain ⟨γ,d,ν,k,w,u,b,g,a⟩ := U.total _ (U.site i)
  have e : Coordinate r S i.val γ ν := ⟨d,k,w,u,b,g,a⟩
  have lt := (U.valid B rich h).boundTarget m l e
  obtain ⟨rfl,rfl⟩ := U.sideEq B rich h i a
  obtain ⟨_,_,_,_,_,p,_⟩ := h.line (U.site i) a
  exact B.stageMono (U.limits δ m).1 lt _ (p.1.lower B).2.1

theorem Valid.masterData {U : Build r S t} {B : Base r} (v : U.Valid B) :
    U.F.MasterData B := by
  refine ⟨by rw [U.tail]; exact U.F.ord,fun _ m => (U.certificate m).1,?_⟩
  intro i
  obtain ⟨γ,d,ν,k,w,u,b,g,a⟩ := U.total _ (U.site i)
  obtain ⟨o,q,rise⟩ := v.rows i _ _ _ _ _ _ _ _ a
  have e : Coordinate r S i.val γ ν := ⟨d,k,w,u,b,g,a⟩
  refine ⟨ν,d,k,w,u,U.row i _ _ _ _ _ _ _ _ a,rise,?_,fun _ m l => v.boundTarget m l e,?_⟩
  · intro H C x l
    exact q.lower B C (cutGrowth v i) o (v.growth.index B U.F.ord (U.site i) e x l)
  intro j n
  obtain ⟨γ',d',ν',k',w',u',b',g',a'⟩ := U.total _ (U.site j)
  obtain ⟨o',q',r'⟩ := v.rows j _ _ _ _ _ _ _ _ a'
  have one := fun z (m : r z j.val) => U.one z (U.F.ord.1 _ (U.site j) z m)
  have y := o'.last B (cutGrowth v j) one n e
  have eq := q'.fixed B (fun h => nextNotLimit B n h.1)
  rw [y] at eq
  subst d'
  exact ⟨ν',k',w',u',U.row j _ _ _ _ _ _ _ _ a',r'⟩

#print axioms Valid.masterData
end LTF.CHOICE.Syntax.Build
