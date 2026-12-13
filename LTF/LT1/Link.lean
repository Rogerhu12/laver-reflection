import LTF.LT1.Join

/-! H5 obstruction checks. These deductions exhibit no ordered rank
stages in a model of the represented context. In particular neither
a W02 proof consuming T09 nor an R03 proof consuming T09 can be fed
back into the construction. -/
namespace LTF.LT1
open Laver.Arith LTF.L1
open LTF.Endpoint (r q a)

set_option maxRecDepth 4096

theorem selectedConflict (law : Proof r.selected q.law) (late : W02) (cover : R03) :
    Proof r.selected (.neg (.eq (.num 0) (.num 0))) :=
  (Proof.intro (conflict late cover)).mp law

/-- This tests every common existential choice, even a cut different
from P. It is independent of the timing bound. -/
theorem qualifiedCriterion (cover : R03) :
    LW.OrderData ↔ Proof (r.qualified q) (.neg (.eq (.num 0) (.num 0))) := by
  constructor
  · rintro ⟨c,choose,ord⟩
    have bad := necessary choose LT3.noOrder ord
    exact (Proof.intro bad).mp (representedOfCover cover)
  · intro h
    exact ⟨P,t01,orderIff.mpr (h.more a.represented)⟩

theorem orderCriterion (law : Proof r.selected q.law) (cover : R03) :
    LW.OrderData ↔ Proof r.selected (.neg (.eq (.num 0) (.num 0))) :=
  (qualifiedCriterion cover).trans
    ⟨fun h => (Proof.intro h).mp law,fun h => h.more q.law⟩

/-- The shorter orbit-length inequality already precludes R03 at Q.
This alternative needs no answer-time allowance or qualification
theorem. The full assembly through T01–T29 is LT1.top. -/
theorem topOfReach (bound : Proof r.selected reach) (cover : R03) : r.Top q a := by
  have yes : Proof R reach := (bound.more q.law).more a.represented
  have no : Proof R (.neg reach) := (noReach cover).more a.represented
  exact Proof.reductio (q := reach) (yes.more _) (no.more _)

end LTF.LT1