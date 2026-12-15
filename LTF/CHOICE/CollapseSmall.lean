import LTF.CHOICE.CollapseBoxes

/-! The regularity bound for check sets and all sets represented
by low names. These conclusions do not require closure of P. -/
namespace LTF.CHOICE.Poset.Context
open LTF.G LTF.CHOICE.Collapse
variable {X : Type} {r : X → X → Prop} {P : LTF.CHOICE.Poset r} {H : P.Cond → Prop}
  (C : P.Context H) (B : Base r) {d V F U : X}

theorem preserveCheckOn (lim : Limit r d) (rp : RegularOn r P.base d)
    (ru : RegularOn r U d) : RegularOn C.mem (C.check B U) (C.check B d) := by
  intro f m
  obtain ⟨D,e,_,h⟩ := observed C (N := P.checkName B) (P.checkDef B) f
  let R := fun i p x => D x p i
  have dr : Relation r R := by
    intro Γ instScope i p x hi hp hx
    exact e hx hp hi
  obtain ⟨b,mb,k⟩ := solveBound B.toSets lim rp ru dr
  refine ⟨C.check B b,((C.initial B).edge _ _).mp mb,?_⟩
  intro x y hit
  obtain ⟨a,ma,rfl⟩ := (C.checkTrace B _ _).mp (inDomain m hit)
  obtain ⟨i,mi,rfl⟩ := (C.checkTrace B _ _).mp (m.2.2 _ _ hit)
  obtain ⟨p,hp,q⟩ := (h a i).mp hit
  apply ((C.initial B).edge _ _).mp
  refine k a ma p.val p.property i ⟨mi,q,?_⟩
  intro z _ t
  exact C.checkInject B z i (single m ((h a z).mpr ⟨p,hp,t⟩) hit)

theorem smallRegular (h : Levels r d V F) (lim : Limit r d)
    (small : r P.base V) (reg : ∀ x, r x V → RegularOn r x d) :
    Regular C.mem (C.check B d) := by
  refine ⟨C.checkLimit B d lim,?_⟩
  intro y my
  obtain ⟨a,ma,rfl⟩ := (C.checkTrace B _ _).mp my
  exact C.preserveCheckOn B lim (reg _ small) (reg _ (h.ordinalMem B.toSets lim.1 ma))

theorem insideRegular (h : Levels r d V F) (lim : Limit r d)
    (small : r P.base V) (reg : ∀ x, r x V → RegularOn r x d)
    {y : C.Universe} (m : C.Inside V y) : RegularOn C.mem y (C.check B d) := by
  obtain ⟨x,mx,rfl⟩ := m
  obtain ⟨i,A,mi,e,u⟩ := h.earlier lim mx
  apply C.preserveOn B lim (reg _ small) (reg _ (h.lower mi e))
  intro z l
  exact C.insideDown (h.closed (lim.1.down mi) e) ⟨x,u,rfl⟩ l

#print axioms smallRegular
#print axioms insideRegular
end LTF.CHOICE.Poset.Context
