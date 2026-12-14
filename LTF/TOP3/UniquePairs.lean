import LTF.TOP3.UniqueChange

/-! Two assignments at one column may differ only at the output
name. Their outputs must give opposite answers to membership in
one object. The two tests need not agree on their assignments. -/
namespace LTF.TOP3.Command.Heredity.Unique
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale Look Relation Trace)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k x y z n m r l H d a : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {p : Env.Finite P b} {raw : M → M → M → Prop}
  {R : Rows P raw} {K : Look P raw} {J : Scale L R K m}
  {w u v o : Point L (Env.slots p d)}
  {A B D : Test (Point.frame L (Env.slots p d))}
  {f : M → Sign (Point.frame L (Env.slots p d))}

def swap (E : Relation P r) : Relation P r where
  holds a := E.holds (a.2,a.1)
  move := fun {C a j} h k q o => E.move (x := (a.2,a.1)) h ⟨k.2,k.1⟩ q o
  raise := fun {C D a} h l k q o => E.raise (x := (a.2,a.1)) h l ⟨k.2,k.1⟩ q o

abbrev oppositeAt (E : Relation P r) := Relative.differs (swap E)

structure Paired (E : Relation P r)
    (A B : Test (Point.frame L (Env.slots p d))) (w u : Point L (Env.slots p d))
    (x y : M) : Prop where
  same : Alt (num 1) w u
  left : A w
  right : B u
  outL : Env.At d b w.arg (num 1) x
  outR : Env.At d b u.arg (num 1) y
  split : (oppositeAt E).holds (x,y) w.col

variable {E : Relation P r}

theorem Paired.second (a : Paired E A B w u x y) : P.ok (w.col (num 0)) y := by
  rw [a.same.2.1]
  exact Env.Good.ok u.valid a.outR

theorem Paired.flip (a : Paired E A B w u x y) : Paired E B A u w y x := by
  refine ⟨reverse a.same,a.right,a.left,a.outR,a.outL,?_⟩
  rw [← a.same.2.1]
  exact Or.elim a.split Or.inr Or.inl

theorem Paired.stable (a : Paired E A B w u x y) (hi : le (S r) H)
    (e : Point.Step n w v) : ∃ o, Paired E A B v o x y := by
  obtain ⟨o,t,g⟩ := ((Env.edit p d).changes L (num 1)).lift e trivial a.same
  change Point.Step n u o at t
  refine ⟨o,g,A.stable e a.left,B.stable t a.right,?_,?_,?_⟩
  · rw [e.2.1]
    exact a.outL
  · rw [t.2.1]
    exact a.outR
  exact (Trace.ofStep e).carry (w := (x,y)) (oppositeAt E) hi
    ⟨Env.Good.ok w.valid a.outL,a.second⟩ a.split

theorem Paired.shift (a : Paired E A B w u x y) (hi : le (S r) H)
    (e : Point.Move w v) : ∃ o x y, Paired E A B v o x y := by
  obtain ⟨j,row,col,arg⟩ := e
  obtain ⟨o,l,g,t⟩ := act a.same row col arg
  have small : lt (T.action j (w.col H)) s := by
    change lt (image T j w.col H) s
    rw [← col]
    exact v.front.top
  have k := w.front.map small
  have low := k.bound (zero_le _)
  refine ⟨o,P.push j x,P.push j y,l,A.cov ⟨j,row,col,arg⟩ a.left,
    B.cov g a.right,?_,?_,?_⟩
  · rw [arg]
    exact Env.moved p w.valid row low a.outL
  · rw [t]
    have u0 : lt (T.action j (u.col (num 0))) s := by
      rw [← a.same.2.1]
      exact low
    exact Env.moved p u.valid row u0 a.outR
  rw [col]
  exact (oppositeAt E).move (x := (x,y)) (w.front.cut hi)
    ⟨Env.Good.ok w.valid a.outL,a.second⟩ row (k.bound hi) a.split

def joint (E : Relation P r) (hi : le (S r) H)
    (A B : Test (Point.frame L (Env.slots p d))) : Test (Point.frame L (Env.slots p d)) where
  holds w := ∃ u x y, Paired E A B w u x y
  stable := by
    rintro n w v e ⟨u,x,y,g⟩
    obtain ⟨o,k⟩ := g.stable hi e
    exact ⟨o,x,y,k⟩
  cov := by
    rintro w v e ⟨u,x,y,g⟩
    exact g.shift hi e

#print axioms joint
end LTF.TOP3.Command.Heredity.Unique
