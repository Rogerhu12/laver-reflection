import LTF.CHOICE.CollapsePrefixFrame

/-! Inputs to stabilization. Short-sequence recovery is used only at
cofinally many sites and at the sites following a collapse. -/
namespace LTF.CHOICE.Lift.Iteration.Segment.Frame
open LTF.G LTF.CHOICE.Collapse
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s d : X}
  {B : Segment D A levels f t L} {N : Network P} {G : L.Cond → Prop}
  (F : B.Frame N s) (limits : ∀ c, r c D.direct → Limit r c)
  (S : Base r) (J : L.Context G)

def ShortAt (a : Sites r D.tail) (u : X) :=
  Recovers (F.atContext limits S J a).mem J.mem (F.atInc limits S J a)
    ((F.atContext limits S J a).check S u)

def Captured (b : Sites r D.tail) (V : (F.atContext limits S J b).Universe) (d : X) :=
  ∃ c : Sites r D.tail, r c.val d ∧ ∃ u v, r u d ∧ r v u ∧
    F.ShortAt limits S J c u ∧ ∃ W g,
      F.atInc limits S J c W = F.atInc limits S J b V ∧
      Injects (F.atContext limits S J c).mem g W ((F.atContext limits S J c).check S v)

structure Stabilizes (F : B.Frame N s) (limits : ∀ c, r c D.direct → Limit r c)
    (S : Base r) (J : L.Context G) (d : X) : Prop where
  lim : Limit r d
  strong : ∀ x, r x (S.stage d) → RegularOn r x d
  small : ∀ a : Sites r D.tail, r a.val d → r (F.side a).base (S.stage d)
  cofinal : ∀ a, r a d → ∃ b : Sites r D.tail, r b.val d ∧ r a b.val
  broad : ∀ a, r a d → ∃ b : Sites r D.tail, r b.val d ∧ ∃ u, r u d ∧ r a u ∧
    F.ShortAt limits S J b u
  collapse : ∀ b : Sites r D.tail, r b.val d → ∀ V, (F.atContext limits S J b).mem V
      (((F.atContext limits S J b).base S).stage ((F.atContext limits S J b).check S d)) →
    F.Captured limits S J b V d

variable {F limits S J}

noncomputable def Stabilizes.model (h : F.Stabilizes limits S J d) (a : Sites r D.tail)
    (ma : r a.val d) : StageModel J.mem (J.check S d) :=
  (F.atIncSpec limits S J a).model h.lim (h.small a ma) h.strong

theorem Stabilizes.hit (h : F.Stabilizes limits S J d) (b : Sites r D.tail) (mb : r b.val d)
    (V : (F.atContext limits S J b).Universe)
    (m : J.mem (F.atInc limits S J b V) ((J.base S).stage (J.check S d))) :
    ∃ c : Sites r D.tail, ∃ mc : r c.val d,
      (h.model c mc).Captures (F.atInc limits S J b V) := by
  have old := F.atIncSpec limits S J b
  have low : (F.atContext limits S J b).mem V
      (((F.atContext limits S J b).base S).stage ((F.atContext limits S J b).check S d)) := by
    apply (stageEntry old.initial ((F.atContext limits S J b).base S) (J.base S) ((F.atContext limits S J b).checkOrdinal
      S d h.lim.1) V).mpr
    rwa [old.check]
  obtain ⟨c,mc,u,v,mu,mv,q,W,g,e,i⟩ := h.collapse b mb V low
  let C := F.atContext limits S J c
  refine ⟨c,mc,C.check S u,?_,q,W,C.check S v,g,e,?_,i⟩
  · change C.mem (C.check S u) (C.check S d)
    exact ((C.initial S).edge u d).mp mu
  change C.mem (C.check S v) (C.check S u)
  exact ((C.initial S).edge v u).mp mv

#print axioms Stabilizes.hit
end LTF.CHOICE.Lift.Iteration.Segment.Frame
