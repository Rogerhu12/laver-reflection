import LTF.CHOICE.Scope
import LTF.CHOICE.LiftSegmentLink

/-! Extracting the two tables of earlier forcing data from the single
recursion history. Collection gives simultaneous ground bounds. -/
namespace LTF.CHOICE.Lift.Iteration
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {P : Poset r}
  {i k p a t b c v f u x y z g n : X}

variable {D : Policy P} {A : Parameters X} {levels tail direct : X}
  {L Q : Poset r}

namespace Segment
variable (B : Segment D A levels f t L)

include B in
theorem columns (S : Base r) : ∃ bases orders, ∀ (i : Sites r D.tail) (Q : Poset r),
    Reports r f i.val Q →
    (∀ x, Reads r bases i.val x ↔ x = Q.base) ∧
    (∀ y, Reads r orders i.val y ↔ y = Q.graph) := by
  have db : Formula r (fun i x => ∃ y, Previous r f i x y) := by
    intro Δ instScope i x hi hx
    apply TypedPure.ex
    exact previousFormula r (.param f) (.wk hi) (.wk hx) .top
  have dg : Formula r (fun i y => ∃ x, Previous r f i x y) := by
    intro Δ instScope i y hi hy
    apply TypedPure.ex
    exact previousFormula r (.param f) (.wk hi) .top (.wk hy)
  obtain ⟨tb,mb⟩ := S.collect (fun i x => ∃ y, Previous r f i x y) db D.tail
  obtain ⟨tg,mg⟩ := S.collect (fun i y => ∃ x, Previous r f i x y) dg D.tail
  obtain ⟨bases,_,u⟩ := S.toSets.pack (P := fun i x => ∃ y, Previous r f i x y) db D.tail tb
  obtain ⟨orders,_,v⟩ := S.toSets.pack (P := fun i y => ∃ x, Previous r f i x y) dg D.tail tg
  refine ⟨bases,orders,?_⟩
  intro j Q e
  have hit := e.get B.sets
  obtain ⟨x,mx,y,h⟩ := mb j.val j.property ⟨_,_,hit⟩
  obtain ⟨a,ma,b,k⟩ := mg j.val j.property ⟨_,_,hit⟩
  constructor
  · intro c
    rw [u]
    constructor
    · rintro ⟨_,_,z,p⟩
      exact (e.same p).1
    intro l
    rw [l,← (e.same h).1]
    exact ⟨j.property,mx,y,h⟩
  intro c
  rw [v]
  constructor
  · rintro ⟨_,_,z,p⟩
    exact (e.same p).2
  intro l
  rw [l,← (e.same k).2]
  exact ⟨j.property,ma,b,k⟩

theorem heads :
    ∃ c, Stored B.link c ∧
      ∀ i, r i t → ∀ (Q : Poset r) (b : Segment D A levels f i Q),
        Stored b.link c := by
  have dp : Formula r (fun x y => Ladder.Extra r y D.tail x) := by
    intro Δ instScope x y hx hy
    exact Stock.extraFormula r D.tail hy hx
  obtain ⟨c,_,u⟩ := B.sets.pack (P := fun x y => Ladder.Extra r y D.tail x) dp L.base P.base
  have read {j : X} {Q : Poset r} (b : Segment D A levels f j Q)
      (l : ∀ x, r x j → r x t) : Stored b.link c := by
    intro p y
    have m : r p.val L.base := by
      have h := b.good p
      refine (B.last.1 _).mpr ⟨h.1,h.2.1,?_⟩
      intro i n k e
      obtain ⟨x,v⟩ := h.2.2 i n k e
      exact ⟨l i x,v⟩
    rw [u,and_iff_right m]
    constructor
    · rintro ⟨e,k⟩
      exact congrArg Subtype.val (b.headEq p ⟨y,e⟩ k)
    intro e
    rw [← e]
    exact ⟨(b.head p).property,b.extra p⟩
  exact ⟨c,read B (fun _ h => h),fun i h _ b => read b (B.closed i h)⟩

include B in
theorem pool : ∃ s, ∀ i n, r i D.tail → (Reads r s i n ↔ D.names f i n) := by
  obtain ⟨u,h⟩ := D.bound f
  have d : Formula r (D.names f) := by
    intro Δ instScope i n hi hn
    exact D.pureNames (.param f) hi hn
  obtain ⟨s,_,e⟩ := B.sets.pack d D.tail u
  refine ⟨s,?_⟩
  intro j n m
  exact (e j n).trans ⟨fun k => k.2.2,fun k => ⟨m,h j n m k,k⟩⟩

end Segment
#print axioms Segment.heads
end LTF.CHOICE.Lift.Iteration
