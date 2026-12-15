import LTF.CHOICE.LiftRiseEnd
import LTF.CHOICE.CollapseRankUp

/-! Hypotheses read from the actual iteration. A successor coordinate
has the check name of the previous target as its size name. -/
namespace LTF.CHOICE.Lift.Iteration.Segment.Frame
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s u v ν d k l pool : X}
  {B : Segment D A levels f t L} {N : Network P} {S : Base r}
  {a b c i j : Sites r D.tail}
  (F : B.Frame N s) (limits : ∀ θ, r θ D.direct → Limit r θ)

structure MasterData (F : B.Frame N s) (S : Base r) : Prop where
  tail : Ordinal r D.tail
  regular : ∀ θ, r θ D.direct → Syntax.RankRegular r θ
  row : ∀ i : Sites r D.tail, ∃ ν d k l pool,
    F.RowAt i d k l pool ∧ Rise (F.side i) S ν d k l pool ∧
    (∀ {H : (F.side i).Cond → Prop} (C : (F.side i).Context H) x, r x i.val →
      C.mem (C.check S x) (C.eval d)) ∧
    (∀ θ, r θ D.direct → r i.val θ → r ν θ) ∧
    ∀ j : Sites r D.tail, Next r i.val j.val →
      ∃ ν' k' l' pool', F.RowAt j ((F.side j).checkName S ν) k' l' pool' ∧
        Rise (F.side j) S ν' ((F.side j).checkName S ν) k' l' pool'

namespace MasterData
variable {F} (h : F.MasterData S)
include h

theorem smallOn {θ : X} (reg : r θ D.direct) (m : r i.val θ) :
    Collapse.RegularOn r (F.side i).base θ := by
  obtain ⟨ν,d,k,l,pool,_,a,_,low,_⟩ := h.row i
  obtain ⟨ord,V,t,v⟩ := h.regular θ reg
  rw [S.stageEq ord.1 t] at v
  exact v _ (S.stageMono ord.1 (low θ reg m) _ a.safeData.2)

theorem stepBelow (db : r b.val D.direct) (l : r i.val b.val) :
    ∃ j : Sites r D.tail, Next r i.val j.val ∧ r j.val b.val := by
  have lim := (h.regular b.val db).1
  have sub : Sub r (S.succ i.val) b.val := by
    intro z m
    rcases (S.next _ _).mp m with e|rfl
    · exact lim.1.1 _ l _ e
    exact l
  have low : r (S.succ i.val) b.val := by
    obtain ⟨z,m,n⟩ := lim.2.2 _ l
    rcases S.compareOrd (S.succOrd (lim.1.down l)) lim.1 with e|a|a
    · rw [← e] at m
      rcases (S.next _ _).mp m with k|k
      · exact (S.asymm k n).elim
      rw [k] at n
      exact (S.ir _ n).elim
    · exact a
    exact (S.ir _ (sub _ a)).elim
  exact ⟨⟨_,h.tail.1 _ b.property _ low⟩,S.next _,low⟩

end MasterData
#print axioms MasterData.stepBelow
end LTF.CHOICE.Lift.Iteration.Segment.Frame
