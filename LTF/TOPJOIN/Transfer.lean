import LTF.TOPJOIN.MapRead

/-! Agreement of the source and image on every PA-coded question.
The two signs are transported on one table and one pinned row. -/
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
variable {w o y₀ last : Site c.series (finite g p) d}
  {hi : lt d H} {R : Apparatus c.series g p D f} {e' : M}

theorem addressLeft {tag : Nat} : lt x (address tag x y) :=
  lt_trans (fst_lt_pair ..) (snd_lt_pair ..)

theorem addressRight {tag : Nat} : lt y (address tag x y) :=
  lt_trans (fst_lt_pair ..) (lt_trans (snd_lt_pair ..) (snd_lt_pair ..))

theorem mapsAt (sc : Scored c g p v hi k n u w.point o.point last.point)
    (a : Seed R o) (m : Matched f k o) (step : Pinned.Step (num 3) o y₀) :
    MapsAt k (bit u) := by
  constructor
  · intro lo
    have t := (m _ (lt_trans addressLeft lo)).read a.2.1
    have eq : (slots g p).push (o.advance f) bottom = bottom :=
      (slots g p).fixed R.bottomOk (Pinned.rowAt R.drive o)
    rw [eq] at t
    exact (eqRead sc lo t a.2.1).mpr (fullSelf g p (oldOk g a.2.1.ok))
  intro q e f' map left right
  have balance := Pinned.agreement R.drive (advanceOver e step) v hi (lowCode left sc.room)
  have same := movedAssignment a m sc.room map left right step
  dsimp only at balance
  rw [same] at balance
  let Y := tests c.series (Env.slots (finite g p) d) v hi q
  constructor
  · intro yes
    apply Classical.byContradiction
    intro no
    exact balance.1 ((sc.pos left).mp yes)
      (Y.neg.stable (atStep f' step.forget) ((sc.neg right).mp no))
  intro yes
  apply Classical.byContradiction
  intro no
  exact balance.2 ((sc.neg left).mp no)
    (Y.pos.stable (atStep f' step.forget) ((sc.pos right).mp yes))

#print axioms mapsAt
end LTF.TOPJOIN
