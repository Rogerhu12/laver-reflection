import LTF.TOPJOIN.Mates
import LTF.TOPJOIN.Projection
import LTF.TOPJOIN.Seed

/-! Simultaneous transport of an arbitrary internal assignment,
including its implicit tail. No induction on a standard formula
or on a standard number of parameters is used. -/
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
open LTF.H6.Diagonal (Lookup existsLookup)

theorem slotEq (r : SlotAt w i x) : label w.point i = x :=
  Env.Good.unique w.point.valid (labelAt w.point r.1) r

theorem eqRead (sc : Scored c g p v hi k n u w.point o.point last.point)
    (l : lt (address 0 i j) k) (r : SlotAt o i x) (t : SlotAt o j y) :
    E (bit u) i j ↔ Full p raw (o.point.col (num 0)) x y := by
  rw [eqAddress sc l,slotEq r,slotEq t]

theorem memRead (sc : Scored c g p v hi k n u w.point o.point last.point)
    (l : lt (address 1 i j) k) (r : SlotAt o i x) (t : SlotAt o j y) :
    LTF.DESCENT.Trial.R (bit u) i j ↔ presentIn p raw (o.point.col (num 0)) x y := by
  rw [memAddress sc l,slotEq r,slotEq t]

def Matched (f k : M) (w : Site L (finite g p) d) :=
  ∀ x, lt (shift x) k → Mates f x w

theorem movedName (seed : Seed R w) (paid : Matched f k w)
    (mapped : Mapped e e') (lo : lt (pair q e') k) (fit : Fits e' d)
    (a : lt i d) (l : Lookup e i x) (r : SlotAt w x y) :
    Env.At d b (atEnv e' w.point).arg i (P.push (w.advance f) y) := by
  rcases mapped i x l with m|⟨rfl,m⟩
  · have bound : lt (shift x) k := by
      rcases smallName m with l|eq
      · exact lt_trans l (lt_trans (snd_lt_pair ..) lo)
      have t : lt (num 1) (shift x) := fst_lt_pair ..
      rw [eq] at t
      exact (lt_irrefl _ t).elim
    exact (readsAt w.point a fit m).mpr ((paid x bound).read r)
  have eq : y = bottom := r.unique seed.2.1
  rw [eq,P.fixed (oldOk g R.bottomOk) (Pinned.rowAt R.drive w)]
  exact (readsAt w.point a fit m).mpr seed.2.1

theorem movedAssignment (seed : Seed R w) (paid : Matched f k w)
    (room : le (fresh k) d) (mapped : Mapped e e')
    (lo : lt (pair q e) k) (lo' : lt (pair q e') k)
    (step : Pinned.Step (num 3) w o) :
    (Pinned.transported R.drive (advanceOver e step)).point = atEnv e' o.point := by
  let src := Pinned.transported R.drive (advanceOver e step)
  have fit := fitHere lo room
  have fit' := fitHere lo' room
  apply samePoint (w := src.point) (z := atEnv e' o.point) rfl rfl
  apply Env.Good.agree src.point.valid (atEnv e' o.point).valid
  intro i a read
  obtain ⟨x,gx⟩ := existsLookup e i
  obtain ⟨z,atz⟩ := readSlot w (fit _ _ gx)
  have old := (readsAt w.point read.1 fit gx).mpr atz
  have m : Env.At d b src.point.arg i (P.push (w.advance f) z) :=
    Env.moved (finite g p) (atEnv e w.point).valid (Pinned.rowAt R.drive w)
      (Pinned.roomAt R.drive step _ (zero_le _)) old
  rw [Env.Good.unique src.point.valid read m]
  have r := movedName seed paid mapped lo' fit' read.1 gx atz
  change Env.At d b (project d b e' o.point.arg) i _
  rw [step.2.1]
  exact r

#print axioms movedAssignment
end LTF.TOPJOIN
