import LTF.TOPJOIN.Schedule
import LTF.TOPJOIN.Transport

/-! Reading a slot commutes with a move, with a time step and
with an edit of a different slot. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z e c : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {p : Env.Finite P b}
variable {B C : Test (fieldFrame L p d)} {w o last : Site L p d}
  {hd : lt d H} {atom : M → M → Prop}
variable {w' : Site L p d}

def SlotAt (w : Site L p d) (i x : M) := Env.At d b w.point.arg i x

theorem readSlot (w : Site L p d) (hi : lt i d) : ∃ x, SlotAt w i x :=
  Env.Good.get w.point.valid hi

namespace SlotAt

theorem ok (m : SlotAt w i x) : P.ok (w.point.col (num 0)) x :=
  Env.Good.ok w.point.valid m

theorem unique (m : SlotAt w i x) (o : SlotAt w i y) : x = y :=
  Env.Good.unique w.point.valid m o

theorem later (m : SlotAt w i x) (s : Pinned.Step n w o) : SlotAt o i x := by
  unfold SlotAt
  rw [s.2.1]
  exact m

theorem other (m : SlotAt w i x) (e : Pinned.alter (Env.edit p d) j w o)
    (ne : i ≠ j) : SlotAt o i x :=
  (e.2.2.2 _ ne _).mp m

end SlotAt

structure Motion (w o : Site L p d) (j : M) : Prop where
  row : Row T h j
  acts : Compose T j w.src o.src
  time : o.point.time = w.point.time
  arg : o.point.arg = (Env.slots p d).push j w.point.arg

theorem motion (h : Pinned.Move w o) : ∃ j, Motion w o j := by
  obtain ⟨j,m,t,c,a⟩ := h
  exact ⟨j,m,t,c,a⟩

namespace Motion

variable (e : Motion w o j)
include e

theorem move : Pinned.Move w o := ⟨j,e.row,e.acts,e.time,e.arg⟩

theorem col : o.point.col = image T j w.point.col := by
  rw [o.col,e.time,e.acts.image_eq,w.col]

theorem head : o.point.col (num 0) = T.action j (w.point.col (num 0)) :=
  congrFun e.col _

theorem lim : lt (T.action j (w.point.col (num 0))) s :=
  by rw [← e.head]; exact o.point.front.bound (zero_le _)

theorem carry (m : SlotAt w i x) : SlotAt o i (P.push j x) := by
  unfold SlotAt
  rw [e.arg]
  exact Env.moved p w.point.valid e.row e.lim m

end Motion

theorem putSlot (w : Site L p d) (hi : lt i d) (ok : P.ok (w.point.col (num 0)) x) :
    ∃ o, Pinned.alter (Env.edit p d) i w o ∧ SlotAt o i x := by
  obtain ⟨a,u,q,t⟩ := Env.install p w.point.valid hi ok
  exact ⟨Pinned.install w a u,⟨rfl,rfl,rfl,q⟩,t⟩

theorem putLater (e : Pinned.alter (Env.edit p d) i w o)
    (a : Pinned.Step n w last) : ∃ z, Pinned.Step n o z := by
  obtain ⟨z,path,_⟩ := (Pinned.changes (L := L) (Env.edit p d) i).lift a trivial e
  exact ⟨z,path⟩

theorem afterStep (s : Pinned.Step n w o) :
    le (w.point.col (num 0)) (o.point.col (num 0)) := by
  rcases zero_le n with h|e
  · exact le_of_lt ((Point.forward s.forget h).before (zero_le _) (zero_le _))
  rw [← e] at s
  exact Or.inr (congrFun (Point.same s.forget) _)

#print axioms putSlot
#print axioms Motion.carry
end LTF.TOPJOIN
