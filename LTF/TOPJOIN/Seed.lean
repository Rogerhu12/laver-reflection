import LTF.TOPJOIN.Apparatus
import LTF.TOPJOIN.Binding
import LTF.TOP3.LookExpiry

/-! The default name and the three stored names in the pinned row. -/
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

def bottom : M := H6.Names.ord (num 0) (num 0)

def Seed (R : Apparatus L g p D f) (w : Site L (finite g p) d) :=
  le (stage D 20) w.point.time ∧ SlotAt w (num 1) bottom ∧
  SlotAt w first (P.push w.src R.start) ∧ SlotAt w lower (P.push w.src R.left) ∧
  SlotAt w graph (P.push w.src R.record)

theorem releaseAt (w : Site L (finite g p) d) (l : le (stage D 20) w.point.time) :
    le (T.action w.src (floorAt L D 20)) (w.point.col (num 0)) := by
  have high := w.point.front.top
  rw [w.col] at high ⊢
  exact L.atMost l w.point.bound high

theorem Apparatus.bottomOk (R : Apparatus L g p D f) :
    (slots g p).ok h bottom := by
  have pos := lt_trans zero_lt_one R.pos
  have lim := lt_of_le_of_lt R.margin.base R.margin.live
  exact oldPresent g p ⟨lim,Names.ordDepth _ pos pos⟩

theorem composeAt (m : Motion w o j) (l : le (stage D 20) w.point.time)
    (ok : (slots g p).ok (floorAt L D 20) x) (read : SlotAt w i (P.push w.src x)) :
    SlotAt o i (P.push o.src x) := by
  have lim := lt_of_le_of_lt (releaseAt o (D := D) (by rw [m.time]; exact l))
    (o.point.front.bound (zero_le _))
  have q := m.carry read
  change SlotAt o i (P.push j (P.push w.src x)) at q
  rw [P.mul (oldOk g ok) m.row w.row m.acts lim] at q
  exact q

theorem Seed.later (a : Seed R w) (e : Pinned.Step n w o) : Seed R o := by
  refine ⟨by rw [e.1]; exact le_trans a.1 (le_add_right ..),a.2.1.later e,?_,?_,?_⟩
  · rw [e.2.2]
    exact a.2.2.1.later e
  · rw [e.2.2]
    exact a.2.2.2.1.later e
  rw [e.2.2]
  exact a.2.2.2.2.later e

theorem Seed.move (a : Seed R w) (e : Pinned.Move w o) : Seed R o := by
  obtain ⟨j,m⟩ := motion e
  refine ⟨by rw [m.time]; exact a.1,?_,
    composeAt m a.1 R.sourceOld a.2.2.1,
    composeAt m a.1 R.domainOld a.2.2.2.1,
    composeAt m a.1 R.recordOld a.2.2.2.2⟩
  have q := m.carry a.2.1
  rw [(slots g p).fixed R.bottomOk m.row] at q
  exact q

def startup (R : Apparatus L g p D f) (d : M) :
    Test (fieldFrame L (finite g p) d) where
  holds := Seed R
  stable e a := a.later e
  cov e a := a.move e

theorem Seed.keep (a : Seed R w)
    (e : Pinned.alter (Env.edit (finite g p) d) i w o)
    (no : num 1 ≠ i) (nf : first ≠ i) (nl : lower ≠ i) (ng : graph ≠ i) : Seed R o := by
  refine ⟨by rw [← e.2.1]; exact a.1,a.2.1.other e no,?_,?_,?_⟩
  · rw [← e.1]
    exact a.2.2.1.other e nf
  · rw [← e.1]
    exact a.2.2.2.1.other e nl
  rw [← e.1]
  exact a.2.2.2.2.other e ng

#print axioms Seed.move
end LTF.TOPJOIN
