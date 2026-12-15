import LTF.CHOICE.LiftSingleCut
import LTF.CHOICE.CollapseRounds

/-! Semantic successor outputs on the actual prefix models. -/
namespace LTF.CHOICE.Lift.Iteration.Segment
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s u μ : X}
  {B : Segment D A levels f t L} {N : Network P} {S : Base r}
  {a b : Sites r D.tail}
namespace Frame
variable (F : B.Frame N s) (limits : ∀ c, r c D.direct → Limit r c)
  {d k l pool ν : X}

variable {F} (v : F.RowAt a d k l pool) (h : Rise (F.side a) S ν d k l pool)
include v h limits

theorem readyLast (next : Next r a.val t) {G : L.Cond → Prop} (J : L.Context G) :
    Syntax.Ready J.mem (J.check S ν) := by
  obtain ⟨c,e⟩ := F.atStored limits a
  let C : (F.side a).Context ((F.atCut limits a).project G) :=
    ⟨S.rows,S.sep,groundProject J.gen S.sep e⟩
  exact h.next (v.atEnd limits next) e C J rfl

theorem readyNext (next : Next r a.val b.val) {G : (F.side b).Cond → Prop}
    (J : (F.side b).Context G) : Syntax.Ready J.mem (J.check S ν) := by
  have ab := (next a.val).mpr (.inr rfl)
  obtain ⟨c,e⟩ := F.betweenStored limits (a := a) (b := b) ab
  let C : (F.side a).Context ((F.between limits ab).project G) :=
    ⟨S.rows,S.sep,groundProject J.gen S.sep e⟩
  exact h.next (v.before limits next ab) e C J rfl

theorem coversNext (next : Next r a.val b.val) {G : L.Cond → Prop} (J : L.Context G)
    {u : X} (eq : d = (F.side a).checkName S u) :
    F.CoversStage limits S J a b u ν := by
  have ab := (next a.val).mpr (.inr rfl)
  obtain ⟨c,e⟩ := F.betweenStored limits (a := a) (b := b) ab
  let C := F.atContext limits S J a
  let E := F.atContext limits S J b
  obtain ⟨i,I,check,comm⟩ := F.atNested limits S J (a := a) (b := b) ab
  obtain ⟨Q,p,U,T,j,m,_,w⟩ := h.model (v.before limits next ab) e C E
    (F.betweenProject limits ab G) I check
  have ord := h.safeData.1.1.1
  have keys := h.keys C
  have reg := (h.ready C).1.1
  have cols := (Syntax.columnsIff (C.base S) (C.checkOrdinal S ν ord)).mp (h.columns C)
  have old : C.eval d = C.check S u := congrArg C.eval eq
  rw [old] at reg keys cols
  have p' : Collapse.Presents C.mem (C.check S u) (C.eval k) (C.eval l) Q := by rwa [← old]
  refine F.coversStage limits S J T m ?_ ord reg p' keys cols
  intro x
  exact (congrArg (F.atInc limits S J b) (w x)).trans (comm x)

end Frame
#print axioms Frame.readyLast
#print axioms Frame.readyNext
#print axioms Frame.coversNext
end LTF.CHOICE.Lift.Iteration.Segment
