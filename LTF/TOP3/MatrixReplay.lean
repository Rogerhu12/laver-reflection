import LTF.TOP3.MatrixGate

/-! Any challenge admitted by the last gate lifts to a move at
the starting age with all but one of the original steps left.
The same assertion holds through any number of later guards. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d w K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}


theorem lowerLink {g : M} (l : Link (S i) j x (pair a g)) : Link i j x a := by
  have t : Link i (S i) (pair a g) a :=
    Stack.linkNext.mpr (.inr (Stack.fixed.mpr rfl))
  exact t.join l

theorem gateSelf (a : Live K (S i) x) (l : Link i (S i) x y) :
    Gate K i x y := by
  obtain ⟨v,g,r,rfl,p,q,d⟩ := Stack.liveStep.mp a
  have b : Link i (S i) (pair v g) v :=
    Stack.linkNext.mpr (.inr (Stack.fixed.mpr rfl))
  rw [l.unique (Stack.livePair.mpr ⟨p,r,q,d⟩) b]
  exact gatePair.mpr ⟨p,((Stack.laws K i).2.2.2.1 _ _ _ p p
    ((Stack.laws K i).1 _ p)).1,r,q,d⟩

theorem gateReplay (f : Live K (S i) x) (g : Live K (S i) y)
    (e : Walk (S i) (S n) x y) (t : Gate K i y z) :
    ∃ a b, Live K (S i) a ∧ Live K (S i) b ∧ Stack.Push (S i) x a ∧
      Walk (S i) n a b ∧ Link i (S i) a z := by
  obtain ⟨v,k,_,rfl,u,_⟩ := Stack.liveStep.mp f
  obtain ⟨w,d,_,rfl,o,_⟩ := Stack.liveStep.mp g
  obtain ⟨rfl,aux⟩ := Stack.walkStep.mp e
  obtain ⟨p,q,a,b,c⟩ := gatePair.mp t
  have l := Stack.laws K i
  have m := l.2.2.1 _ _ _ u o p (l.2.2.2.1 _ _ _ u o aux).1 q
  have room := Stack.cut l p b c (enough n k)
  obtain ⟨live,endAge,live',r⟩ := (Stack.roomNext p).mp room
  exact ⟨pair z k,endAge,live,live',Stack.pushStep.mpr ⟨m,le_refl _⟩,r,
    Stack.linkNext.mpr (.inr (Stack.fixed.mpr rfl))⟩

theorem gateRecover (q : le (S i) j) (f : Live K j x) (g : Live K j y)
    (e : Walk j (S n) x y) (l : Link (S i) j y v) (t : Gate K i v z) :
    ∃ a b, Live K j a ∧ Live K j b ∧ Stack.Push j x a ∧ Walk j n a b ∧ Link i j a z := by
  obtain ⟨u,c⟩ := Stack.link q f
  have lu := c.live f
  have lv := l.live g
  obtain ⟨k,rfl,d⟩ := l
  obtain ⟨m,a,r⟩ := c
  have eq : k = m := add_left_cancel a
  subst m
  obtain ⟨m,walk,restore⟩ := Stack.projects K (S i) k x y u v n f g r d e
  obtain ⟨s,t,l₁,l₂,move,path,b⟩ := gateReplay lu lv walk t
  obtain ⟨a,h,la,lh,ma,wa,ll⟩ := restore s t l₁ l₂ move path
  exact ⟨a,h,la,lh,ma,wa,b.join ⟨_,rfl,ll⟩⟩

#print axioms gateRecover
end LTF.TOP3.Command.Age.Matrix
