import LTF.L1.Back
import LTF.L1.Top
import LTF.L1.ZF
import LTF.Integration.Readback

/-! Local consumers of the L1 sequents. No endpoint data are chosen here. -/
namespace LTF.L1
open Laver.Arith
open LTF.I (Levels Query)
open LTF.I.Lines (Reading)
open LTF.E.Coded (restriction)
open LTF.F
open LTF.F.Internal
open LTF.F.Joint.Decode (reading linked semanticCtx readBlock)

structure Leaves (r : Reading) (q : Query 8) (a : Levels) : Prop where
  zfCases : ZFStep.Leaves r
  baseTime : Proof r.selected (Clock.fit (.num 165))
  lateTime : Proof r.selected (Clock.fit G.UnitPA.Coded.start)
  inputs : Proof (Clock.clock :: raiseCtx r.selected) (Clock.bot Clock.cells)
  domain : q.Domain r.selected
  forward : q.Forward r.selected
  reverse : q.Reverse r.selected
  row : q.Domain r.selected → Proof r.selected Clock.visit → a.Unit (r.qualified q)
  trim : a.Trim (r.qualified q)
  upper : Proof (r.qualified q) (Rows.high a)
  lower : Proof (r.qualified q) (Rows.low a)
  cover : Proof (r.qualified q) (Rows.cover a)
  cut : Proof (r.qualified q) (Rows.cut a)
  closed : Proof (r.qualified q) (Rows.closed a)
  mirror : Proof (r.qualified q) (Rows.mirror a)
  compose : Proof (r.qualified q) (Rows.compose a)
  matchEdge : Proof (r.qualified q) (Rows.matchEdge a)
  construct : Top.Construction a (a.represented :: r.qualified q)
  decode : Proof r.selected (.imp (.and Clock.visit (D.Internal.Supply.hide 8 6 (Top.body a)))
    (r.level.inst Reading.height))
  directCode : Proof (Back.direct :: Back.current r) Back.equation
  fixedCode : Back.HornCases r
  transfer : Back.Steps r
  outer : Proof (.neg Back.inside :: raiseCtx r.selected) (.imp (Back.nextLevel r) r.level)

variable {r : Reading} {q : Query 8} {a : Levels}

theorem visit (p : Leaves r q a) : Proof r.selected Clock.visit :=
  Clock.permitted p.baseTime p.lateTime p.inputs

theorem wf (p : Leaves r q a) : a.WellFounded (r.qualified q) :=
  Rows.wf a p.upper

theorem inc (p : Leaves r q a) : a.Inclusion (r.qualified q) :=
  Rows.inc a p.upper p.lower p.cover p.cut

theorem inv (p : Leaves r q a) : a.Invariant (r.qualified q) :=
  Rows.inv a p.closed p.mirror p.compose p.matchEdge

theorem zf (p : Leaves r q a) : r.ZF := ZFStep.zf r p.zfCases

theorem top (p : Leaves r q a) : r.Top q a :=
  Top.top a r q p.construct (visit p) p.decode

theorem down (p : Leaves r q a) : r.Back :=
  Back.down r (Back.align r p.directCode (Back.fromTicket r p.fixedCode)) p.transfer p.outer

/-- All uses of the record refer to E's query, including the calls
to make, time and decision. Neither a law nor a representation escapes. -/
theorem selected (same : q = restriction) (p : Leaves r q a) :
    Proof r.selected (r.level.inst Reading.height) := by
  subst q
  exact r.topOfRecord restriction a (E.Coded.make r) (E.Coded.time _) p.domain
    (E.Coded.decision _) p.forward p.reverse (p.row p.domain (visit p)) p.trim
    (wf p) (inc p) (inv p) (top p)

theorem atZero (same : q = restriction) (p : Leaves r q a) :
    Proof r.selected (r.level.inst (.num 0)) :=
  G.Derivation.descend r.level Reading.height (down p) (selected same p)

theorem instanceLine (same : q = restriction) (p : Leaves r q a) (base : r.Base) :
    Proof r.context (.imp (I.Lines.table r.truth).instanceE (I.Lines.valid r.truth)) :=
  r.instanceE (selected same p) (down p) base

theorem matrix (same : q = restriction) (p : Leaves r q a)
    (logic : r.Logical) (base : r.Base) (mp : r.Apply) (gen : r.Generalize)
    (read : r.Read) : r.plan.Matrix :=
  r.readMatrix B.classify logic (zf p) (selected same p) (down p) base mp gen read

/-- Type test at F's linked reading. All external parameters occur
literally in the hypotheses and the single local conclusion. -/
theorem grouped (item : Form 5) (test : Form 8) (D : Block.Data)
    (satF : Form 7) (levelF : Form 9) (levels : Levels)
    (p : Leaves (reading item (linked test D) satF levelF) restriction levels)
    (logic : (reading item (linked test D) satF levelF).Logical)
    (base : (reading item (linked test D) satF levelF).Base)
    (mp : (reading item (linked test D) satF levelF).Apply)
    (gen : (reading item (linked test D) satF levelF).Generalize)
    (beginning : Proof (semanticCtx satF) (Block.beginBlock D))
    (one : Proof (semanticCtx satF) (Block.openBinder D))
    (endAt : Proof (semanticCtx satF) (Block.matrix D)) :
    (reading item (linked test D) satF levelF).plan.Matrix :=
  matrix rfl p logic base mp gen (readBlock item test D satF levelF beginning one endAt)

end LTF.L1
