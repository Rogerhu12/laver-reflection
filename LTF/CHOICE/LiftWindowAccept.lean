import LTF.CHOICE.LiftWindowGood

/-! Membership and comparison of the merged condition, using the
legality rule that defined the actual iteration. -/
namespace LTF.CHOICE.Lift.Iteration.Segment
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s u μ : X}
  {B : Segment D A levels f t L} {N : Network P} {S : Base r}
  {a b : Sites r D.tail}
namespace Frame
variable (F : B.Frame N s) (limits : ∀ c, r c D.direct → Limit r c)
  {M : Network (F.side a)} (w : Window a u)
variable (route : ∀ i : Sites r u, Route M i.val (F.previous limits w i))

variable (g : ∀ i, (F.interval limits w route S).Slot S A μ i)
  (lv : ∀ (i : Sites r u) y, Reads r levels i.val y ↔ y = (g i).level)

include lv in
theorem allowedAt (x : L.Cond) : (F.interval limits w route S).Allowed g x.val := by
  intro i n m
  exact (B.recipe.label (F.reports (w.site i)) (g i).params (lv i)).mp
    (((B.good x).2.2 _ _ (w.site i).property m).2)

include lv in
theorem acceptAt (p : (F.side a).Cond) (z : X) (e : Ladder.Extra r p.val u z)
    (bounds : ∀ b, r b D.direct ∧ r a.val b → Ladder.Bounded r u z b)
    (good : (F.interval limits w route S).Allowed g z) :
    ∃ q : L.Cond, q.val = z ∧ (F.atCut limits a).down q = p := by
  have c := F.trimWindow w (p := p) e
  have m : D.Good t f z := by
    refine ⟨⟨_,((F.rest a).head p).property,F.lowerExtra w (p := p) e⟩,
      F.wholeBound limits w (p := p) e bounds,?_⟩
    intro i n mi h
    refine ⟨F.all _ mi,?_⟩
    by_cases k : r i a.val
    · exact (((F.rest a).good p).2.2 i n mi (c.read.mpr ⟨k,h⟩)).2
    let j : Sites r u := ⟨i,(w i).mpr ⟨mi,k⟩⟩
    exact (B.recipe.label (F.reports (w.site j)) (g j).params (lv j)).mpr (good j n h)
  let q : L.Cond := ⟨z,(B.last.1 _).mpr m⟩
  exact ⟨q,rfl,Subtype.ext ((F.toFamily.trimmed a q).unique B.sets c)⟩

include lv in
theorem admitWindow (reg : ∀ b, r b D.direct → r a.val b →
      Collapse.RegularOn r (F.side a).base b ∧ Collapse.RegularOn r μ b) :
    (F.interval limits w route S).Admission g (fun b => r b D.direct ∧ r a.val b) := by
  refine ⟨?_,fun b l => ⟨limits b l.1,reg b l.1 l.2⟩,?_,
    F.allowedAt limits w route g lv,F.acceptAt limits w route g lv⟩
  · intro p i m n e
    exact ((w i).mp m).2 ((((F.rest a).self a.property p).read.mp e).1)
  intro b l x
  obtain ⟨z,k,h⟩ := (B.good x).2.1 b l.1
  exact ⟨z,k,fun i mi v n e => h i mi ((w i).mp v).1 n e⟩

end Frame
#print axioms Frame.admitWindow
end LTF.CHOICE.Lift.Iteration.Segment
