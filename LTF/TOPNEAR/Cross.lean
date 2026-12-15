import LTF.TOPNEAR.Reply

/-! A cut name is read exactly at its support. A crossing raises the
support above every current object while fixing any representative
already in the old cut. -/
namespace LTF.TOPJOIN.Near
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
open LTF.H6.Diagonal (Lookup existsLookup)
open LTF.H6.Assignment (Change)
open LTF.LA2.Checker (quant)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {w o y₀ last : Site c.series (finite g p) d}
  {hi : lt d H} {e' : M}

theorem before (old : Earlier w m z) : lt m w.point.time :=
  lt_of_le_of_lt (le_add_right _ _) old.old

theorem read (old : Earlier w m z) (s : SlotAt w z y) :
    presentIn p raw (w.point.col (num 0)) x y ↔
    ∃ r, (slots g p).ok (w.atTime m (num 0)) r ∧ Full p raw (w.point.col (num 0)) x r := by
  obtain ⟨a,t,cut⟩ := old.stored
  rw [s.unique t]
  exact cut.read w.point.front.base
    (le_of_lt ((w.earlier old.old).before (zero_le _) (zero_le _)))
    (w.point.front.bound (zero_le _))

theorem later (old : Earlier w m z) (step : Pinned.Step n w o) : Earlier o m z := by
  obtain ⟨y,t,cut⟩ := old.stored
  refine ⟨step.past old.old,y,t.later step,?_⟩
  rw [step.atTime,step.atTime]
  exact cut

theorem inMotion (cr : Pinned.Cross w o m r j) : Motion w o j :=
  ⟨cr.row,cr.acts,cr.move.time,cr.arg⟩

theorem carried (old : Earlier w m z) (cr : Pinned.Cross w o m r j) : Earlier o m z := by
  have old' : lt (add m (num 3)) o.point.time := by rw [cr.move.time]; exact old.old
  obtain ⟨y,t,cut⟩ := old.stored
  refine ⟨old',_,(inMotion cr).carry t,?_⟩
  have coord (i : M) : o.atTime i (num 0) = T.action j (w.atTime i (num 0)) :=
    congrFun (cr.acts.image_eq (c.series.col i)) _
  have low := (o.earlier old').src.bound (zero_le _)
  rw [coord] at low
  rw [coord,coord]
  exact cut.move cr.row low

theorem rise (cr : Pinned.Cross w o m r j) :
    lt (w.point.col (num 0)) (o.point.col (num 0)) :=
  lt_trans cr.high ((o.earlier (i := m) (by rw [cr.move.time]; exact cr.before)).before
    (zero_le _) (zero_le _))

theorem crosses (cr : Pinned.Cross w o m r j) (old : Earlier w m z)
    (slot : SlotAt o z y) (ok : (slots g p).ok (w.point.col (num 0)) x) :
    presentIn p raw (o.point.col (num 0)) x y := by
  have former : lt m o.point.time := by rw [cr.move.time]; exact cr.before
  exact (read (carried old cr) slot).mpr
    ⟨x,(slots g p).extend ok (le_of_lt cr.high) ((o.earlier former).src.bound (zero_le _)),
      fullSelf g p (P.extend (oldOk g ok) (le_of_lt (rise cr)) (o.point.front.bound (zero_le _)))⟩

theorem representative (cr : Pinned.Cross w o m r j) (old : Earlier w m z)
    (slot : SlotAt w z y) (hit : presentIn p raw (w.point.col (num 0)) x y) :
    Full p raw (o.point.col (num 0)) x (P.push j x) := by
  obtain ⟨t,ok,f⟩ := (read old slot).mp hit
  have e := Full.act g f cr.row (inMotion cr).lim
  rw [← (inMotion cr).head,P.fixed (oldOk g ok) cr.fixes] at e
  exact Full.chain g (Full.raise g f (le_of_lt (rise cr)) (o.point.front.bound (zero_le _)))
    (Full.rev g e)

#print axioms crosses
#print axioms representative
end LTF.TOPJOIN.Near
