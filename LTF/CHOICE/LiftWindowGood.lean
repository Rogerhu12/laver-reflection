import LTF.CHOICE.LiftWindowRules

/-! Reattach a prefix to a legal tail and check every direct cut.
Cuts at or below the splice use the old support bound alone. -/
namespace LTF.CHOICE.Lift.Iteration.Segment
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s u μ : X}
  {B : Segment D A levels f t L} {N : Network P} {S : Base r}
  {a b : Sites r D.tail}
namespace Frame
variable (F : B.Frame N s) (limits : ∀ c, r c D.direct → Limit r c)
  {M : Network (F.side a)} (w : Window a u)

variable {p : (F.side a).Cond} {z : X}

include w in
theorem trimWindow (e : Ladder.Extra r p.val u z) : Stock.Trim r a.val z p.val := by
  intro x
  constructor
  · intro m
    exact ⟨e.1 x m,((((F.rest a).self a.property p) x).mp m).2⟩
  rintro ⟨m,i,n,l,o⟩
  rcases e.2.1 x m with h|⟨j,k,d,b⟩
  · exact h
  exact (((w j).mp d).2 ((op_unique o b).1 ▸ l)).elim

include w in
theorem lowerExtra (e : Ladder.Extra r p.val u z) :
    Ladder.Extra r ((F.rest a).head p).val D.tail z := by
  have h := (F.rest a).extra p
  have c := F.trimWindow w (p := p) e
  refine ⟨fun x m => e.1 _ (h.1 x m),?_,?_⟩
  · intro x m
    rcases e.2.1 x m with l|⟨j,n,d,o⟩
    · exact h.2.1 x l
    exact .inr ⟨j,n,((w j).mp d).1,o⟩
  intro i l n m b d
  by_cases k : r i a.val
  · exact h.2.2 i l n m (c.read.mpr ⟨k,b⟩) (c.read.mpr ⟨k,d⟩)
  exact e.2.2 i ((w i).mpr ⟨l,k⟩) n m b d

include F w in
theorem directAbove (b : X) (ord : Ordinal r b) (i : Sites r u) (l : r i.val b) :
    r a.val b := by
  rcases F.startAt w i with e|e
  · rwa [e]
  exact ord.1 i.val l a.val e

include w limits in
theorem wholeBound (e : Ladder.Extra r p.val u z)
    (bounds : ∀ b, r b D.direct ∧ r a.val b → Ladder.Bounded r u z b)
    (b : X) (m : r b D.direct) : Ladder.Bounded r D.tail z b := by
  have ord := (limits b m).1
  have c := F.trimWindow w (p := p) e
  obtain ⟨v,h,k⟩ := ((F.rest a).good p).2.1 b m
  by_cases lo : r a.val b
  · obtain ⟨u',m',k'⟩ := bounds b ⟨m,lo⟩
    have cap : ∃ j, r j b ∧ ∀ i, r i u' ∨ r i v → r i j := by
      rcases ord.2.2 _ _ m' h with a'|a'|a'
      · subst u'
        exact ⟨v,h,fun _ a => a.elim id id⟩
      · exact ⟨v,h,fun i l => l.elim (ord.2.1 v h u' a' i) id⟩
      exact ⟨u',m',fun i l => l.elim id (ord.2.1 u' m' v a' i)⟩
    obtain ⟨j,mj,d⟩ := cap
    refine ⟨j,mj,?_⟩
    intro i l t n x
    by_cases y : r i a.val
    · exact d i (.inr (k i l t n (c.read.mpr ⟨y,x⟩)))
    exact d i (.inl (k' i l ((w i).mpr ⟨t,y⟩) n x))
  refine ⟨v,h,?_⟩
  intro i l t n x
  by_cases y : r i a.val
  · exact k i l t n (c.read.mpr ⟨y,x⟩)
  exact (lo (F.directAbove w b ord ⟨i,(w i).mpr ⟨t,y⟩⟩ l)).elim

end Frame
#print axioms Frame.wholeBound
end LTF.CHOICE.Lift.Iteration.Segment
