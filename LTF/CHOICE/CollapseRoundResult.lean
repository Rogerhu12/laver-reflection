import LTF.CHOICE.CollapseRounds

/-! It suffices to have later collapses with cofinally large targets.
In particular the site of the next useful collapse can depend on
the rank and the name of the old set. -/
namespace LTF.CHOICE.Lift.Iteration.Segment.Frame
open LTF.G LTF.CHOICE.Collapse
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s d : X}
  {B : Segment D A levels f t L} {N : Network P} {G : L.Cond → Prop}
  (F : B.Frame N s) (limits : ∀ c, r c D.direct → Limit r c)
  (S : Base r) (J : L.Context G)

structure Rounds (F : B.Frame N s) (limits : ∀ c, r c D.direct → Limit r c)
    (S : Base r) (J : L.Context G) (d : X) : Prop where
  lim : Limit r d
  strong : ∀ x, r x (S.stage d) → RegularOn r x d
  small : ∀ a : Sites r D.tail, r a.val d → r (F.side a).base (S.stage d)
  steps : ∀ a, r a d → ∃ b c : Sites r D.tail,
    r a b.val ∧ r b.val d ∧ r c.val d ∧ ∃ v k u,
      r a k ∧ r k d ∧ r a u ∧ r u d ∧ r v u ∧
      F.ShortAt limits S J c u ∧ F.CoversStage limits S J b c v k

namespace Rounds
variable {F limits S J} (h : F.Rounds limits S J d)
include h

theorem captured (a : Sites r D.tail) (ma : r a.val d)
    (V : (F.atContext limits S J a).Universe)
    (m : (F.atContext limits S J a).mem V
      (((F.atContext limits S J a).base S).stage ((F.atContext limits S J a).check S d))) :
    F.Captured limits S J a V d := by
  let T := J.base S
  let C := F.atContext limits S J a
  have lo := (stageEntry (F.atIncSpec limits S J a).initial (C.base S) T
    (C.checkOrdinal S _ h.lim.1) V).mp m
  rw [(F.atIncSpec limits S J a).check] at lo
  have low := (T.memStage (J.checkOrdinal S d h.lim.1) _).mp lo
  obtain ⟨w,mw,e⟩ := (J.checkTrace S _ _).mp low
  obtain ⟨z,mz,l,t⟩ := commonAbove h.lim ma mw
  obtain ⟨b,c,lt,mb,mc,v,k,u,mk,kd,_,mu,vu,q,cover⟩ := h.steps z mz
  have ab := h.lim.1.2.1 b.val mb z lt _ l
  obtain ⟨j,_,_,same⟩ := F.atNested limits S J (a := a) (b := b) ab
  have wk := h.lim.1.2.1 k kd z mk _ t
  let E := F.atContext limits S J b
  have hit : E.mem (j V) ((E.base S).stage (E.check S k)) := by
    apply (stageEntry (F.atIncSpec limits S J b).initial (E.base S) T
      (E.checkOrdinal S k (h.lim.1.down kd)) _).mpr
    rw [same,(F.atIncSpec limits S J b).check]
    apply (T.memStage (J.checkOrdinal S k (h.lim.1.down kd)) _).mpr
    rw [← e]
    exact ((J.initial S).edge _ _).mp wk
  obtain ⟨W,g,o,inj⟩ := cover _ hit
  exact ⟨c,mc,u,v,mu,vu,q,W,g,o.trans (same V),inj⟩

theorem stabilizes : F.Stabilizes limits S J d := by
  refine ⟨h.lim,h.strong,h.small,?_,?_,h.captured⟩
  · intro a ma
    obtain ⟨b,_,l,m,_⟩ := h.steps a ma
    exact ⟨b,m,l⟩
  intro a ma
  obtain ⟨_,c,_,_,mc,_,_,u,_,_,au,mu,_,short,_⟩ := h.steps a ma
  exact ⟨c,mc,u,mu,au,short⟩

end Rounds
#print axioms Rounds.stabilizes
end LTF.CHOICE.Lift.Iteration.Segment.Frame
