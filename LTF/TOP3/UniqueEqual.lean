import LTF.TOP3.UniqueArrow

/-! The same equality parameters are used for both outputs. Two
steps compose their equations and two more preclude opposite signs
of membership in a common set. -/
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

def Reads (J : Scale L R K m) (n : M)
    (f : M → Sign (Point.frame L (Env.slots p d))) (i : M) :=
  ∀ (w : Point L (Env.slots p d)) (x z : M), Env.At d b w.arg (num 1) x →
    Env.At d b w.arg i z → (f (equal (num 1) i)).pos w → (J.level n).holds (x,z) w.col

private theorem noSplit {C D F : M → M}
    (lo : le n m) (e : Trace L (S (S (num 0))) C D)
    (q : Trace L (S (S (num 0))) D F)
    (ox : P.ok (C (num 0)) x) (oy : P.ok (C (num 0)) y) (oz : P.ok (C (num 0)) z)
    (ex : (J.level n).holds (x,z) C) (ey : (J.level n).holds (y,z) C)
    (a : Relative.miss (swap (J.mem n)) C x y) : False := by
  obtain ⟨u,o,t,v⟩ := a
  have yes := J.after lo e oy oz ox ey (J.symm lo (e.starts (J.low lo)) ox oz ex)
  exact J.leftArg lo q (e.keep oy) (e.keep ox) (e.keep o) yes
    (e.retain (A := J.mem n) (J.low lo) ox o t)
    (e.retain (A := (J.mem n).deny) (J.forbid lo) oy o v)

theorem sameValue (lo : le n m) (read : Reads J n f i)
    (small : lt i d) (ne : i ≠ num 1)
    (e : Point.Step (num 4) w v)
    (pair : Paired (J.mem n) (A.both (f (equal (num 1) i)).pos)
      (B.both (f (equal (num 1) i)).pos) w u x y) : False := by
  obtain ⟨o,r,q⟩ := Frame.parts (F := Point.frame L (Env.slots p d)) (w := w) (v := v) (i := 2) (j := 2) e
  rw [numeral 1,numeral 0] at r q
  obtain ⟨z,wz⟩ := Env.Good.get w.valid small
  have ex := read w x z pair.outL wz pair.left.2
  have ey := read u y z pair.outR ((pair.same.2.2 i ne z).mp wz) pair.right.2
  rw [← pair.same.2.1] at ey
  have ox := Env.Good.ok w.valid pair.outL
  have oy := pair.second
  have oz := Env.Good.ok w.valid wz
  have e₁ := Trace.ofStep r
  have e₂ := Trace.ofStep q
  exact Or.elim pair.split
    (noSplit (J := J) lo e₁ e₂ ox oy oz ex ey)
    (noSplit (J := J) lo e₁ e₂ oy ox oz ey ex)

theorem bothOutputs (lo : le n m) (read : Reads J n f i)
    (small : lt i d) (ne : i ≠ num 1)
    (g : Logic d (Test.top _) f (Env.edit p d).under)
    (low : lt (quant (num 1) (arrow a (equal (num 1) i))) d) :
    Closes (num 8) ((forallTest f a i).both
      (joint (J.mem n) (J.forbid lo) (f a).pos (f a).pos)) := by
  rw [numeral 7,numeral 6,numeral 5,numeral 4]
  apply requireBoth g low
  rintro w v e ⟨_,u,x,y,h⟩
  exact sameValue lo read small ne e h

#print axioms sameValue
#print axioms bothOutputs
end LTF.TOP3.Command.Heredity.Unique
