import LTF.TOPJOIN.Neighbor

/-! The images of the two original segments are again segments at
the shifted times. This also supplies each early event with its
precise cut without requiring any information about later events. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {w o last : Site L (finite g p) d}
  {hi : lt d H} {R : Apparatus L g p D f}

theorem scopeLt (w : Site L (finite g p) d) (a : lt i w.point.time) :
    lt (w.atTime i (num 0)) (w.point.col (num 0)) :=
  (w.earlier a).before (zero_le _) (zero_le _)

theorem scopeLe (w : Site L (finite g p) d) (a : le i w.point.time) :
    le (w.atTime i (num 0)) (w.point.col (num 0)) := by
  rcases a with r|rfl
  · exact le_of_lt (scopeLt w r)
  rw [w.col]
  exact le_refl _

theorem scopeLive (w : Site L (finite g p) d) (a : le i w.point.time) :
    lt (T.action w.src (height L i)) s :=
  lt_of_le_of_lt (scopeLe w a) (w.point.front.bound (zero_le _))

theorem timeShift (w : Site L (finite g p) d) (drive : Drive L (num 3) f)
    (a : le (add i (num 3)) l) :
    T.action (w.advance f) (w.atTime i (num 0)) = w.atTime (add i (num 3)) (num 0) := by
  unfold Pinned.advance Pinned.atTime image
  rw [T.act_intertwine,drive.track _ a _ (zero_le _)]

theorem Seed.firstCut (a : Seed R w) : Earlier w (num 0) first := by
  have t := lt_of_lt_of_le R.above a.1
  refine ⟨by rw [zero_add]; exact t,_,a.2.2.1,?_⟩
  rw [zero_add]
  exact R.source.move w.row (scopeLive w (le_of_lt t))

theorem Seed.lowerCut (a : Seed R w) : Earlier w (stage D 4) lower := by
  have t := lt_of_lt_of_le (stageLt D (by decide : 7 < 20)) a.1
  refine ⟨by rw [stageStep]; exact t,_,a.2.2.2.1,?_⟩
  rw [stageStep]
  exact R.domain.move w.row (scopeLive w (le_of_lt t))

theorem shiftCut (drive : Drive L (num 3) f) (a : Earlier w i x)
    (t : lt (add (add i (num 3)) (num 3)) w.point.time) (m : Mates f x w) :
    Earlier w (add i (num 3)) (shift x) := by
  obtain ⟨u,o,q⟩ := a.stored
  have m₁ := timeShift w drive (le_trans (le_of_lt a.old) w.point.bound)
  have m₂ := timeShift w drive (le_trans (le_of_lt t) w.point.bound)
  have live : lt (T.action (w.advance f) (w.atTime (add i (num 3)) (num 0))) s := by
    rw [m₂]
    exact scopeLive w (le_of_lt t)
  refine ⟨t,_,m.read o,?_⟩
  have moved := q.move (Pinned.rowAt drive w) live
  rw [m₁,m₂] at moved
  exact moved

theorem Seed.cuts (a : Seed R w) (paid : Matched f k w) : HasCuts w k := by
  rintro z (rfl|rfl|rfl) l
  · exact ⟨_,a.firstCut⟩
  · exact ⟨_,a.lowerCut⟩
  refine ⟨_,shiftCut R.drive a.lowerCut ?_ (paid _ l)⟩
  rw [stageStep,stageStep]
  exact lt_of_lt_of_le (stageLt D (by decide)) a.1

theorem Earlier.inside (a : Earlier w i z)
    (l : SlotAt w z y) :
    presentIn p raw (w.point.col (num 0)) u y ↔
      ∃ v, (slots g p).ok (w.atTime i (num 0)) v ∧ Full p raw (w.point.col (num 0)) u v := by
  obtain ⟨v,h,t⟩ := a.stored
  rw [l.unique h]
  exact t.read w.point.front.base (scopeLe w (le_of_lt a.old)) (w.point.front.bound (zero_le _))

#print axioms shiftCut
#print axioms Seed.cuts
end LTF.TOPJOIN
