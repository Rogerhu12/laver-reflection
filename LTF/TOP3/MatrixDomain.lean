import LTF.TOP3.StackLink
import LTF.TOP3.OrbitCopy

/-! The column rank at auxiliary level i is R+i. The two
covariance conditions concern movement of the age and movement of
the assignment on the original trial. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d w K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

def Keeps (L : Series T h H l) (P : Slots T h M) (K R i : M) (U : M → M → Prop) :=
  ∀ x y, Live K i x → Live K i y → Stack.Push i x y →
    ∀ a b, Reach L P (add R i) a b → U x a → U y b

theorem Keeps.closed (q : Keeps L P K R i U) (p : Live K i x) :
    Closed L P (add R i) (U x) :=
  q x x p p (((Stack.laws K i).2.2.2.1 _ _ _ p p ((Stack.laws K i).1 _ p)).1)

theorem Reach.reduce (q : Reach L P j a b) (g : le j H) (l : le i j) :
    Reach L P i a b := by
  obtain ⟨v,r,x,t,u,y,rfl,rfl,f,k,p,hp,m,e,z⟩ := q
  refine ⟨v,r,x,t,u,y,rfl,rfl,f.cut g l,k.cut g l,p,hp,m,
    fun n hn => e _ (lt_of_lt_of_le hn l),?_⟩
  rcases l with h|rfl
  · exact .inr (e _ h)
  exact z

theorem self (q : Admits L P i x) (g : le i H) : Reach L P i x x := by
  obtain ⟨a,b,z,rfl,h⟩ := q
  exact ⟨a,b,z,a,b,z,rfl,rfl,h,h,Span.refl (h.front g) h.2.2.2⟩

def Earlier (i j : M) (U : M → M → Prop) (x z : M) :=
  ∃ y, Link i j x y ∧ U y z

theorem earlier (a : Live K j x) (t : Link i j x y) :
    Earlier i j U x z ↔ U y z := by
  constructor
  · rintro ⟨u,h,p⟩
    rwa [t.unique a h]
  exact fun p => ⟨y,t,p⟩

theorem Keeps.earlier (p : Keeps L P K R i U) (q : le i j) (g : le (add R j) H) :
    Keeps L P K R j (Earlier i j U) := by
  rintro x y f k w a b e ⟨u,t,z⟩
  obtain ⟨v,d⟩ := Stack.link q k
  exact ⟨v,d,p u v (t.live f) (d.live k) (t.push d f k w) a b
    (Reach.reduce e g (add_le_add_left q R)) z⟩

theorem Keeps.both (p : Keeps L P K R i U) (q : Keeps L P K R i V) :
    Keeps L P K R i (fun x z => U x z ∧ V x z) :=
  fun x y f k w a b e t => ⟨p x y f k w a b e t.1,q x y f k w a b e t.2⟩

theorem Keeps.either (p : Keeps L P K R i U) (q : Keeps L P K R i V) :
    Keeps L P K R i (fun x z => U x z ∨ V x z) :=
  fun x y f k w a b e t => Or.imp (p x y f k w a b e) (q x y f k w a b e) t

#print axioms Keeps.earlier
end LTF.TOP3.Command.Age.Matrix
