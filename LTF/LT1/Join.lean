import LTF.LT1.Audit
import LTF.LT2.Audit

/-! Discharge the truth-table parameter in Audit with the LT2
implementation. There are no remaining T01–T29 inputs. -/
namespace LTF.LT1
open Laver.Arith LTF.L1
open LTF.Endpoint (r q a)
open LTF.I.Lines (Reading)

set_option maxRecDepth 4096

theorem ranksAt (g : Geometry) (late : W02) (cover : R03) : LT2.Ranks Δ where
  labels := t02
  boundary := t03
  history := t04
  natural := t05
  left := t06 g late cover
  right := t07 g late cover
  omegaBelow := t08 g late cover
  order := t09 g late cover
  source := t10 g late cover
  target := t11 g late cover
  maps := t12

theorem constructionAt (g : Geometry) (late : W02) (cover : R03) :
    Top.Construction a R := LT3.construction (P := P) t01 (LT2.earlier (ranksAt g late cover))

theorem assembled (g : Geometry) (late : W02) (cover : R03) :
    r.Top q a := Top.top a r q (constructionAt g late cover) (window late) LT3.t29

theorem atHeightWithTables (g : Geometry) (late : W02) (cover : R03)
    (domain : q.Domain r.selected) (forward : q.Forward r.selected)
    (reverse : q.Reverse r.selected)
    (trim : a.Trim (r.qualified q)) (inc : a.Inclusion (r.qualified q))
    (inv : a.Invariant (r.qualified q)) :
    Proof r.selected (r.level.inst Reading.height) :=
  LT2.atHeight (P := P) t01 (ranksAt g late cover) (window late) domain forward reverse trim inc inv

example (g : Geometry) (late : W02) (cover : R03) :
    Proof (a.represented :: r.qualified q) (r.level.inst Reading.height) :=
  assembled g late cover

#check ranksAt
#check constructionAt
#check assembled
#check atHeightWithTables
#print axioms ranksAt
#print axioms constructionAt
#print axioms assembled
#print axioms atHeightWithTables

end LTF.LT1