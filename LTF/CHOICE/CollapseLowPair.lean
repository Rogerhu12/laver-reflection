import LTF.CHOICE.CollapseResident

/-! Finite pairing stays below a limit stage, irrespective of
the ordinals at which the two factors first occur. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {δ v x y p : X} (B : Base r)

theorem ordinalLow (ord : Ordinal r δ) (m : r v δ) : r v (B.stage δ) := by
  apply (B.memStage ord v).mpr
  rwa [B.rankOrdinal (ord.down m)]

theorem doubleLow (lim : Limit r δ) (mx : r x (B.stage δ)) (my : r y (B.stage δ))
    (op : Double r x y p) : r p (B.stage δ) := by
  obtain ⟨a,ma,h⟩ := (B.finalStage lim x).mp mx
  obtain ⟨b,mb,k⟩ := (B.finalStage lim y).mp my
  obtain ⟨c,mc,l,t⟩ := commonAbove lim ma mb
  apply subStage B mc
  intro z mz
  rcases (op z).mp mz with rfl|rfl
  · exact B.stageMono (lim.1.down mc) l _ h
  exact B.stageMono (lim.1.down mc) t _ k

theorem pairLow (lim : Limit r δ) (mx : r x (B.stage δ)) (my : r y (B.stage δ))
    (op : OP r x y p) : r p (B.stage δ) := by
  obtain ⟨u,v,a,b,c⟩ := op
  exact doubleLow B lim (doubleLow B lim mx mx a) (doubleLow B lim mx my b) c

theorem valueLow (ord : Ordinal r δ) (m : r v δ)
    (e : r y (B.stage (B.succ v))) : r y (B.stage δ) :=
  subStage B m ((B.powerStage (ord.down m) y).mp e)

#print axioms pairLow
end LTF.CHOICE.Collapse
