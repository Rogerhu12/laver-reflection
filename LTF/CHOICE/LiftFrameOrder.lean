import LTF.CHOICE.LiftFrame

/-! Recover the exact order rule at all intermediate cuts. On a
double restriction both conditions read the same earlier names and
the first condition has the same earlier prefix. -/
namespace LTF.CHOICE.Lift.Iteration
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {P : Poset r}
  {i k p a t b c v f u x y z g n : X}

variable {D : Policy P} {A : Parameters X} {levels tail direct : X}
  {L Q : Poset r}

namespace Segment
variable (B : Segment D A levels f t L)

variable {B} {N : Network P} {s : X}

namespace Frame
variable (F : B.Frame N s)

theorem localTrim (x y : L.Cond) (i k : Sites r D.tail) (l : r k.val i.val) :
    D.compare f k.val (F.toFamily.cut i x).val (F.toFamily.cut i y).val ↔
      F.toFamily.Local k x y := by
  have cx := F.toFamily.trimmed i x
  have cy := F.toFamily.trimmed i y
  have lo := F.ord.2.1 i.val (F.all _ i.property) k.val l
  have c : Stock.Trim r k.val (F.toFamily.cut i x).val (F.toFamily.cut k x).val := by
    obtain ⟨z,e⟩ := Stock.trim B.sets k.val (F.toFamily.cut i x).val
    rw [← (cx.comp e lo).unique B.sets (F.toFamily.trimmed k x)]
    exact e
  apply ((F.rest i).localOrder (F.toFamily.cut i x) (F.toFamily.cut i y) k.property
    (F.reports k) (z := F.toFamily.cut k x) c).trans
  constructor
  · intro h H C m n e z a
    obtain ⟨v,b,d⟩ := h C m n (cy.read.mpr ⟨l,e⟩) z a
    exact ⟨v,(cx.read.mp b).2,d⟩
  intro h H C m n e z a
  obtain ⟨v,b,d⟩ := h C m n (cy.read.mp e).2 z a
  exact ⟨v,cx.read.mpr ⟨l,b⟩,d⟩

theorem prefixOrder (i : Sites r D.tail) (x y : L.Cond) :
    (F.side i).order.le (F.toFamily.cut i x) (F.toFamily.cut i y) ↔
      P.order.le (F.toFamily.head x) (F.toFamily.head y) ∧
      ∀ k : Sites r D.tail, r k.val i.val → F.toFamily.Local k x y := by
  constructor
  · intro h
    have l := (F.rest i).headLe h
    rw [F.chain,F.chain] at l
    refine ⟨l,?_⟩
    intro k m
    exact (F.localTrim x y i k m).mp
      ((((F.rest i).le _ _).mp h).2 _ k.property m)
  rintro ⟨b,e⟩
  refine (F.rest i).makeLe _ _ ?_ ?_
  · rwa [F.chain,F.chain]
  intro k h l
  exact (F.localTrim x y i ⟨k,h⟩ l).mpr (e _ l)

noncomputable def initial (ord : ∀ b, r b D.direct → Ordinal r b) : F.toFamily.Initial where
  onto i := (F.rest i).link
  route i := F.view.route i _ (F.rest i) (F.all _ i.property) (F.reports i)
  chain := F.chain
  limits := ord
  graph i := (F.rest i).self i.property
  extra i := (F.rest i).extra
  support i p b l _ := ((F.rest i).good p).2.1 b l
  labels i p j n m l := (F.view.pool _ _ m).mpr (((F.rest i).good p).2.2 _ _ m l).2
  compare := F.prefixOrder

end Frame
end Segment
#print axioms Segment.Frame.initial
end LTF.CHOICE.Lift.Iteration
