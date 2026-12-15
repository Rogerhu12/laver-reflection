import LTF.CHOICE.LiftLine

/-! The insertion lemma for the computed poset, including equality of
the cut at which the new mark was written. -/
namespace LTF.CHOICE.Lift.Iteration.Segment
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s d k l e j b pool β : X}
  {B : Segment D A levels f t L} {N : Network P}
  {F : B.Frame N s} {i : Sites r D.tail} {S : Base r}

namespace Frame
variable (F : B.Frame N s)

theorem patchLe (i : Sites r D.tail) (p q : L.Cond) {m n : X}
    (empty : ∀ z, ¬ r z e)
    (h : Patch r i.val m p.val q.val) (old : Stock.Default r e p.val i.val n)
    (sub : ∀ {H : (F.side i).Cond → Prop} (C : (F.side i).Context H) z,
      C.mem z (C.eval n) → C.mem z (C.eval m)) : L.order.le q p := by
  apply (F.orderRead q p).mpr
  constructor
  · have eq := B.headEq q (B.head p) (h.extra (B.extra p) i.property (B.geo.apart (B.head p)))
    rw [F.head,F.head,eq]
    exact P.order.refl _
  intro j
  by_cases l : j.val = i.val
  · have a : j = i := Subtype.ext l
    subst j
    intro H C _ v k z b
    exact ⟨m,h.hit B.sets,sub C z ((old.member C empty ((B.extra p).2.2 _ i.property) z).mpr
      ⟨v,k,b⟩)⟩
  intro H C _ v k z b
  exact ⟨v,(h.other l).mpr k,b⟩

variable (limits : ∀ c, r c D.direct → Limit r c)

noncomputable def atCut (i : Sites r D.tail) : Projection (F.side i).order L.order :=
  (F.initial (fun c h => (limits c h).1)).upper i L.graph F.orderRead

theorem atStored (i : Sites r D.tail) : ∃ c, Stored (F.atCut limits i) c := by
  obtain ⟨c,h⟩ := Stock.Family.stores B.sets L.base i.val
  refine ⟨c,?_⟩
  intro x y
  apply (h x.val y x.property).trans
  exact ⟨fun k => (F.toFamily.trimmed i x).unique B.sets k,
    fun l => l ▸ F.toFamily.trimmed i x⟩

theorem writes (a : Line F i S d k l pool)
    (lim : ∀ {H : (F.side i).Cond → Prop} (C : (F.side i).Context H),
      Collapse.Regular C.mem (C.check S d))
    (empty : ∀ z, ¬ r z e) : Writes S (F.atCut limits i) i.val e d k l pool := by
  let H := F.initial (fun c h => (limits c h).1)
  refine ⟨⟨fun p => (B.extra p).2.2 _ i.property,?_,?_⟩,a.old lim empty,?_,?_⟩
  · intro G C p n h
    exact ((a.usable.mp ((B.good p).2.2 _ _ i.property h).2).2 C).one
  · exact fun q p h => ((F.orderRead q p).mp h).2 i
  · intro p q _ n h
    have same := (H.swapped i p q).2 _ i.property (B.sets.irrefl _)
    rcases h with b|⟨k,d⟩
    · exact .inl ((same _).mpr b)
    exact .inr ⟨k,fun v m => d v ((same v).mp m)⟩
  intro p n m h u sub
  obtain ⟨y,b⟩ := patch B.sets i.val m p.val
  let q : L.Cond := ⟨y,(B.last.1 _).mpr (a.patchGood limits p u b)⟩
  refine ⟨q,F.patchLe i p q empty b h sub,?_,b.hit B.sets⟩
  exact Subtype.ext ((F.toFamily.trimmed i q).unique B.sets (b.trim B.sets (F.toFamily.trimmed i p)))

end Frame
#print axioms Frame.writes
end LTF.CHOICE.Lift.Iteration.Segment
