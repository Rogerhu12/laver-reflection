import LTF.TOP3.MatrixFurther
import LTF.TOP3.MatrixSigns
import LTF.TOP3.RelativeNumerals

/-! A number is read through the actual comparison at the age of
the assignment. The assigned label may belong to any stratum. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

variable {B : M} {atom : M → M → M → Prop}
open Relative.Assembly (cell)


open Relative (Relation Scale Look spanSize spanLe Trace)
open Relative.Assembly (Reads Member)
open Env (At)
open Heredity (Rows)
variable {raw : M → M → M → Prop} {E : Rows P raw} {A : Look P raw}
  {J : Scale L E A (S K)} {p : Env.Finite P b}
  {w z : StateAt L (Env.slots p d) K j}
  {C D : M → M} {Q : Relation P r} {t₀ : M}

open Names (beta Ok Depth)
open Heredity (Original)
variable {rank : M → M}

def Digit (J : Scale L E A (S K)) (w : StateAt L (Env.slots p d) K j) (i n : M) :=
  Ok s (w.1.col (num 0)) (beta n) ∧
    ∃ k x, Index w k ∧ At d b w.1.arg i x ∧
      (J.level (S k)).holds (x,beta n) w.1.col

theorem viewAt (w : StateAt L P K j) (h : le r H) : Relative.Seen L r w.1.col := by
  obtain ⟨a,t,q⟩ := w.1.src
  exact ⟨_,a,w.1.bound,t,q,w.1.front.bound h⟩

theorem Digit.read (a : Digit J w i n) (q : Index w k) :
    ∃ x, At d b w.1.arg i x ∧ (J.level (S k)).holds (x,beta n) w.1.col := by
  obtain ⟨_,u,x,t,v,f⟩ := a
  rw [q.unique w.2.property t]
  exact ⟨x,v,f⟩

theorem literalDigit (J : Scale L E A (S K)) (o : Original P raw rank)
    (a : Ok s (w.1.col (num 0)) (beta n))
    (v : At d b w.1.arg i (beta n)) : Digit J w i n := by
  obtain ⟨k,t⟩ := Stack.link (zero_le _) w.2.property
  have l := Scale.incLe (Stack.liveZero.mp (t.live w.2.property))
  exact ⟨a,k,_,t,v,J.refl l (viewAt w (J.low l)) (o.first.mpr a).1⟩

theorem Digit.stay (a : Digit J w i n) (g : Update (Env.edit p d) r w z) (q : i ≠ r) :
    Digit J z i n := by
  obtain ⟨h,k,x,f,b₁,m⟩ := a
  have col := g.1.2.1
  refine ⟨?_,k,x,?_,?_,?_⟩
  · rwa [← col]
  · unfold Index
    rw [← g.2]
    exact f
  · exact (g.1.2.2 i q x).mp b₁
  rwa [← col]

def digitTest (J : Scale L E A (S K)) (o : Original P raw rank)
    (pos : lt (num 0) h) (p : Env.Finite P b) (d i n k : M) :
    Prefix (Env.slots p d) (spanSize (S k)) where
  holds z C := Ok s (C (num 0)) (beta n) ∧
    ∃ x, At d b z i x ∧ (J.level (S k)).holds (x,beta n) C
  move := by
    rintro C z u f ok row lim ⟨hn,x,v,t⟩
    change Env.Good P d b (C (num 0)) z at ok
    have sm := (f.map lim).bound (zero_le _)
    have inc := T.act_ge (le_of_lt hn.1) u
    have e : (J.level (S k)).holds (P.push u x,P.push u (beta n)) (image T u C) :=
      (J.level (S k)).move (x := (x,beta n)) f ⟨ok.ok v,(o.first.mpr hn).1⟩ row lim t
    rw [o.step hn row sm,Names.betaPush pos (lt_of_le_of_lt f.start hn.1) row] at e
    exact ⟨⟨sm,hn.2.mono inc inc⟩,_,Env.moved p ok row sm v,e⟩
  raise := by
    rintro C D z f g ok same lo ⟨hn,x,v,t⟩
    change Env.Good P d b (C (num 0)) z at ok
    have a := same (num 0) (zero_lt_succ _)
    exact ⟨by rwa [← a],x,v,(J.level (S k)).raise (x := (x,beta n))
      f g ⟨ok.ok v,(o.first.mpr hn).1⟩ same lo t⟩

theorem Digit.pass (o : Original P raw rank) (pos : lt (num 0) h)
    (a : Digit J w i n) (f : Further (spanSize (S K)) w z) :
    Digit J z i n := by
  obtain ⟨ok,k,x,v,atX,t⟩ := a
  obtain ⟨m,r⟩ := Stack.link (zero_le _) z.2.property
  have h := Scale.incLe (indexBound (w := w) v)
  have l := le_trans (spanLe h) (le_add_right (spanSize (S K)) j)
  obtain ⟨bn,y,atY,u⟩ := f.2 ((digitTest J o pos p d i n k).weaken l) ⟨ok,x,atX,t⟩
  have zy : Env.Good P d b (z.1.col (num 0)) z.1.arg := z.1.valid
  have lower := Stack.pushZero.mp (v.push r w.2.property z.2.property f.1)
  exact ⟨bn,m,y,r,atY,J.restrict h (Scale.incLe lower) (viewAt z (J.low h))
    (zy.ok atY) (o.first.mpr bn).1 u⟩

#print axioms literalDigit
#print axioms Digit.pass
end LTF.TOP3.Command.Age.Matrix
