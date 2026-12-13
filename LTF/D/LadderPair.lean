import LTF.D.LadderMove

/-! An adjacent pair carries its two accessibility proofs.
The induction will quantify over both codes. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Supply (tableOK column edge)
open LTF.D.Internal.Coordinates (transport shiftColumn edgeSub)
open LTF.D.Internal.Path (walk)

variable {n m : Nat} {Γ : Context n} {K H s M B J U V W j a : Term n}

structure LadderData (Γ : Context n) (K H s M B J : Term n) : Prop where
  levels : Proof Γ (allLevels n)
  table : Proof Γ (tableOK s M)
  col : Proof Γ (column K s B)
  run : Proof Γ (walk s B s M K)
  bound : Proof Γ (room K H)
  row : Proof Γ (.lt J (two s))
  move : Proof Γ (shifts K s M B H (stride H H) J)

theorem LadderData.up (d : LadderData Γ K H s M B J) :
    LadderData (raiseCtx Γ) K.lift H.lift s.lift M.lift B.lift J.lift :=
  ⟨raiseLevels d.levels, Path.raiseOK d.table, shiftColumn d.col, raiseRun d.run,
    raiseRoom d.bound, shiftLess d.row, raiseShifts d.move⟩

theorem LadderData.more (d : LadderData Γ K H s M B J) (p : Form n) :
    LadderData (p :: Γ) K H s M B J :=
  ⟨d.levels.more p, d.table.more p, d.col.more p, d.run.more p, d.bound.more p,
    d.row.more p, d.move.more p⟩

theorem LadderData.base (d : LadderData Γ K H s M B J) : Proof Γ (column H s B) :=
  columnPrefix d.col (ltTrans (roomBase d.bound) (selfNext K))

def accessible (H s M B V : Term n) : Form n := .and (column H s V) (edge H s M B V)

def linked (H s M B U V : Term n) : Form n :=
  .and (accessible H s M B U) (.and (accessible H s M B V) (edge H s M U V))

theorem accessibleSub (H s M B V : Term n) (σ : Laver.Arith.Sub n m) :
    (accessible H s M B V).sub σ =
    accessible (H.sub σ) (s.sub σ) (M.sub σ) (B.sub σ) (V.sub σ) := by
  simp only [accessible, Form.and, Form.sub, columnSub, edgeSub]

theorem linkedSub (H s M B U V : Term n) (σ : Laver.Arith.Sub n m) :
    (linked H s M B U V).sub σ =
    linked (H.sub σ) (s.sub σ) (M.sub σ) (B.sub σ) (U.sub σ) (V.sub σ) := by
  simp only [linked, Form.and, Form.sub, accessibleSub, edgeSub]

theorem linkedLift (H s M B U V : Term n) :
    (linked H s M B U V).lift = linked H.lift s.lift M.lift B.lift U.lift V.lift := by
  simp only [Form.lift, linkedSub, shiftEq]

theorem LadderData.link (d : LadderData Γ K H s M B J)
    (u : Proof Γ (accessible H s M B U)) (v : Proof Γ (column H s V))
    (e : Proof Γ (edge H s M U V)) : Proof Γ (linked H s M B U V) :=
  .pair u (.pair (.pair v (chainEdge d.levels d.table d.base u.fst v u.snd e)) e)

theorem LadderData.first (d : LadderData Γ K H s M B J)
    (h : Proof Γ (covered K H (Laver.Arith.next (num 0))))
    (u : Proof Γ (rung H s B (num 0) U))
    (v : Proof Γ (rung H s B (Laver.Arith.next (num 0)) V)) :
    Proof Γ (linked H s M B U V) := by
  have f : JumpData Γ K H s M B U :=
    ⟨d.levels, d.table, d.col, d.run, d.bound, rungStart u⟩
  let p := jumpRow K.lift H.lift s.lift M.lift B.lift U.lift H.lift (var 0)
  apply Proof.exE (p := p) (f.reach (selfNext H))
  rw [linkedLift]
  have g := d.up.more p
  have z := f.up.more p
  have k := Proof.here p (raiseCtx Γ)
  have r := nextTransport k.snd.fst ((raiseCovered h).more p)
    ((raiseRung u).more p) ((raiseRung v).more p)
  exact g.link (.pair z.target z.edge) (mapColumn g.levels g.table k.fst z.target r)
    (mapEdge g.levels g.table k.fst z.edge k.snd.snd r)

theorem LadderData.liftPair (d : LadderData Γ K H s M B J)
    (h : Proof Γ (covered K H (Laver.Arith.next (Laver.Arith.next j))))
    (u : Proof Γ (rung H s B j U)) (v : Proof Γ (rung H s B (Laver.Arith.next j) V))
    (w : Proof Γ (rung H s B (Laver.Arith.next (Laver.Arith.next j)) W))
    (l : Proof Γ (linked H s M B U V)) : Proof Γ (linked H s M B V W) := by
  have left := nextTransport d.move (coveredPrev h) u v
  have right := nextTransport d.move h v w
  have z := mapColumn d.levels d.table d.row l.snd.fst.fst right
  exact d.link l.snd.fst z (mapEdge d.levels d.table d.row l.snd.snd left right)

end LTF.D.Internal.Exact
