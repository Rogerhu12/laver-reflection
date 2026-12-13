import LTF.LT1.Reach
import LTF.LT2.Audit

/-! Consume the actual LT2 truth tables and LT3 critical run
on a single six-label cut. No T01–T29 hypotheses remain. -/
namespace LTF.LT1
open Laver.Arith LTF.L1
open LTF.Endpoint (r q a)
open LTF.I.Lines (Reading)

set_option maxRecDepth 4096

theorem window (late : W02) : Proof r.selected Endpoint.available :=
  Clock.permitted LW.baseTime late LW.cells

theorem ranks (late : W02) (cover : R03) : LT2.Ranks Δ where
  labels := t02
  boundary := t03
  history := t04
  natural := t05
  left := t06 late cover
  right := t07 late cover
  omegaBelow := t08 late cover
  order := t09 late cover
  source := t10 late cover
  target := t11 late cover
  maps := t12

theorem construction (late : W02) (cover : R03) :
    Top.Construction a R := LT3.construction (P := P) t01 (LT2.earlier (ranks late cover))

theorem top (late : W02) (cover : R03) :
    r.Top q a := Top.top a r q (construction late cover) (window late) LT3.t29

theorem atHeight (late : W02) (cover : R03)
    (domain : q.Domain r.selected) (forward : q.Forward r.selected)
    (reverse : q.Reverse r.selected)
    (trim : a.Trim (r.qualified q)) (inc : a.Inclusion (r.qualified q))
    (inv : a.Invariant (r.qualified q)) :
    Proof r.selected (r.level.inst Reading.height) :=
  LT2.atHeight (P := P) t01 (ranks late cover) (window late) domain forward reverse trim inc inv

example (late : W02) (cover : R03) :
    Proof (a.represented :: r.qualified q) (r.level.inst Reading.height) :=
  top late cover

#check ranks
#check construction
#check top
#check atHeight
#print axioms ranks
#print axioms construction
#print axioms top
#print axioms atHeight

end LTF.LT1