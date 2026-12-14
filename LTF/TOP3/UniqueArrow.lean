import LTF.TOP3.UniquePairs

/-! An affirmative universal implication is used twice, once
at each of the two proposed solutions. Each instantiation costs
two steps, regardless of the formula used as the antecedent. -/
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

variable {E : Relation P r} {hi : le (S r) H}

theorem turn (cl : Closes n ((project (num 1) D).both (joint E hi A B))) :
    Closes n ((project (num 1) D).both (joint E hi B A)) := by
  rintro w v step ⟨t,u,x,y,h⟩
  obtain ⟨o,e,_⟩ := ((Env.edit p d).changes L (num 1)).lift step trivial h.same
  exact cl e ⟨transfer h.same t,w,y,x,h.flip⟩

def forallTest (f : M → Sign (Point.frame L (Env.slots p d))) (a i : M) :=
  project (num 1) (f (quant (num 1) (arrow a (equal (num 1) i)))).pos

theorem requireOne (g : Logic d (Test.top _) f (Env.edit p d).under)
    (low : lt (quant (num 1) (arrow a (equal (num 1) i))) d)
    (cl : Closes n ((forallTest f a i).both
      (joint E hi ((f a).pos.both (f (equal (num 1) i)).pos) B))) :
    Closes (S (S n)) ((forallTest f a i).both (joint E hi (f a).pos B)) := by
  let C := (forallTest f a i).both (joint E hi (f a).pos B)
  have block : Closes n (C.both (f (equal (num 1) i)).pos) := by
    rintro w v e ⟨⟨q,u,x,y,h⟩,yes⟩
    exact cl e ⟨q,u,x,y,h.same,⟨h.left,yes⟩,h.right,h.outL,h.outR,h.split⟩
  intro w v step test
  obtain ⟨u,e,k⟩ := Frame.last step
  have no := (f (equal (num 1) i)).reject.abstracted block e test
  obtain ⟨⟨o,alt,all⟩,z,x,y,h⟩ := C.stable e test
  have bad := (g.imp (subLow low)).block k h.left no
  obtain ⟨u',step',hit⟩ := ((Env.edit p d).changes L (num 1)).lift k trivial alt
  exact g.allClash low (reverse hit) ((f _).pos.stable step' all) bad

theorem requireBoth (g : Logic d (Test.top _) f (Env.edit p d).under)
    (low : lt (quant (num 1) (arrow a (equal (num 1) i))) d)
    (cl : Closes n ((forallTest f a i).both
      (joint E hi ((f a).pos.both (f (equal (num 1) i)).pos)
        ((f a).pos.both (f (equal (num 1) i)).pos)))) :
    Closes (S (S (S (S n)))) ((forallTest f a i).both (joint E hi (f a).pos (f a).pos)) := by
  intro w v e t
  exact requireOne g low (turn (requireOne g low cl)) e t

#print axioms requireBoth
end LTF.TOP3.Command.Heredity.Unique
