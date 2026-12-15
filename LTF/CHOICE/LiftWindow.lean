import LTF.CHOICE.LiftBetween
import LTF.CHOICE.LiftIntervalClosure

/-! Reuse all recorded stage posets on an interval starting at any
chosen prefix. The interval includes that prefix's next coordinate. -/
namespace LTF.CHOICE.Lift.Iteration.Segment
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s u μ : X}
  {B : Segment D A levels f t L} {N : Network P} {S : Base r}
  {a b : Sites r D.tail}

def Window (a : Sites r D.tail) (u : X) :=
  ∀ i, r i u ↔ r i D.tail ∧ ¬ r i a.val

theorem window (a : Sites r D.tail) (S : Base r) : ∃ u, Window a u :=
  S.sep (fun i => ¬ r i a.val) (.neg (.mem .root (.param a.val))) D.tail

def Window.site (w : Window a u) (i : Sites r u) : Sites r D.tail :=
  ⟨i.val,((w _).mp i.property).1⟩

namespace Frame
variable (F : B.Frame N s) (limits : ∀ c, r c D.direct → Limit r c)
  {M : Network (F.side a)} (w : Window a u)

include F w in
theorem startAt (i : Sites r u) : a.val = i.val ∨ r a.val i.val := by
  obtain ⟨l,m⟩ := (w i.val).mp i.property
  rcases F.ord.2.2 _ _ (F.all _ a.property) (F.all _ l) with e|e|e
  · exact .inl e
  · exact .inr e
  exact (m e).elim

include F in
theorem subAt (i : Sites r u) : ∀ z, r z a.val → r z (w.site i).val := by
  rcases F.startAt w i with e|e
  · intro z h
    change r z i.val
    rwa [← e]
  exact F.ord.2.1 _ (F.all _ (w.site i).property) _ e

noncomputable def previous (i : Sites r u) :
    Projection (F.side a).order (F.side (w.site i)).order :=
  F.betweenSub limits (a := a) (b := w.site i) (F.subAt w i)

theorem previousChain (i : Sites r u) (x : L.Cond) :
    (F.previous limits w i).down ((F.atCut limits (w.site i)).down x) =
      (F.atCut limits a).down x :=
  F.trimSub limits (a := a) (b := w.site i) (F.subAt w i) x

theorem previousRoute (image : X) :
    ∃ M : Network (F.side a), M.image = image ∧ ∀ i : Sites r u,
      Route M i.val (F.previous limits w i) := by
  obtain ⟨c,k⟩ := F.atStored limits a
  obtain ⟨z,d⟩ := B.sets.rows.two c c
  have p : Collapse.Formula r (fun _ x => x = c) := by
    intro Γ instScope i x _ hx
    exact .eq hx (.param c)
  obtain ⟨cuts,_,v⟩ := B.sets.pack (P := fun _ x => x = c) p u z
  let M : Network (F.side a) := ⟨image,N.bases,N.orders,cuts,N.gate⟩
  refine ⟨M,rfl,?_⟩
  intro i
  refine ⟨F.base (w.site i),F.order (w.site i),?_⟩
  intro q x
  apply Iff.trans _ (k (F.padAt limits (w.site i) q) x)
  constructor
  · rintro ⟨y,m,n⟩
    rwa [((v _ _).mp m).2.2] at n
  intro h
  exact ⟨c,(v _ _).mpr ⟨i.property,(d c).mpr (.inl rfl),rfl⟩,h⟩

end Frame
#print axioms Frame.previousRoute
end LTF.CHOICE.Lift.Iteration.Segment
