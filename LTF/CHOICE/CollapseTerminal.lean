import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseStability

/-! Consequences of rank stability. Each low set has an internal
well-order and every image of it in the cut ordinal is bounded. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {B : Base s}
  {δ A a f : Y} {M : Y → Y → Prop}

theorem SizeBelow.restrict (h : SizeBelow s A δ) (S : Sets s) (cl : Closed s A)
    (m : s a A) : SizeBelow s a δ := by
  obtain ⟨u,f,mu,inj⟩ := h
  obtain ⟨g,e⟩ := S.history f a
  refine ⟨u,g,mu,e.maps S.rows inj.1 cl m,?_⟩
  intro x y z p q
  exact inj.2 x y z ((e.read S.rows).mp p).2 ((e.read S.rows).mp q).2

theorem SizeBelow.ordered (h : SizeBelow s A δ) (S : Sets s) (ord : Ordinal s δ) :
    ∃ W, WellOrdered s A W := by
  obtain ⟨u,_,mu,inj⟩ := h
  exact inj.ordered S (ord.down mu)

theorem SizeBelow.regularOn (h : SizeBelow s A δ) (S : Sets s) (reg : Regular s δ) :
    RegularOn s A δ := by
  obtain ⟨a,g,ma,inj⟩ := h
  intro f m
  let R := fun i z => ∃ x, Reads s g x i ∧ Reads s f x z
  have dp : Formula s R := by
    intro Γ instScope i z hi hz
    unfold R
    apply TypedPure.ex
    exact .both (TypedPure.reads (.param g) .top (.wk hi)) (TypedPure.reads (.param f) .top (.wk hz))
  have point (i) (_ : s i a) : ∃ c, s c δ ∧ Bounds s R i c := by
    by_cases hit : ∃ z, R i z
    · obtain ⟨z,x,u,k⟩ := hit
      obtain ⟨c,mc,l⟩ := reg.limit.2.2 _ (m.2.2 x z k)
      refine ⟨c,mc,?_⟩
      rintro y ⟨w,q,e⟩
      rw [inj.2 w x i q u] at e
      exact single m k e ▸ l
    exact ⟨a,ma,fun z q => (hit ⟨z,q⟩).elim⟩
  obtain ⟨c,mc,q⟩ := (reg.bound _ ma).sections S reg.limit.1 dp point
  refine ⟨c,mc,?_⟩
  intro x z e
  obtain ⟨i,k,_⟩ := inj.1.2.1 x (inDomain m e)
  exact q i (inj.1.2.2 x i k) z ⟨x,k,e⟩

namespace Stages
variable (u : Stages B δ M) (reg : Regular s δ)
include u reg

theorem sizeOfMember (x : Y) (m : s x (B.stage δ)) : SizeBelow s x δ := by
  obtain ⟨a,ma,mx⟩ := (B.finalStage reg.limit x).mp m
  exact (u.small reg a ma).restrict B.toSets (B.stageClosed (reg.limit.1.down ma)) mx

theorem strong (x : Y) (m : s x (B.stage δ)) : RegularOn s x δ :=
  (u.sizeOfMember reg x m).regularOn B.toSets reg

theorem wellOrder (x : Y) (m : s x (B.stage δ)) : ∃ W, WellOrdered s x W :=
  (u.sizeOfMember reg x m).ordered B.toSets reg.limit.1

theorem terminal {i : X → Y} (A : Base r) (I : Initial r s i)
    {d : X} (ord : Ordinal r d) (eq : i d = δ)
    (entered : ∀ b, s b δ → ∀ z, s z (B.stage δ) → M b z → ∃ x, i x = z) :
    i (A.stage d) = B.stage δ := by
  subst δ
  apply stageStable I A B ord
  intro z mz
  obtain ⟨b,mb,h⟩ := u.exhaustive reg mz
  exact entered b mb z mz h

end Stages
#print axioms Stages.strong
#print axioms Stages.terminal
end LTF.CHOICE.Collapse
