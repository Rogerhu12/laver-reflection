import LTF.DESCENT.Quotient

/-! Complete the other five axioms on the identical interpretation.
The boundary is inductive by closure under one-point insertion in
the quotient. Its existence is reflected using the literal sentence. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.RULES.RawTree
open LTF.LA2.Checker (WF)
open LTF.DESCENT.Code
open LTF.B.Raw.ZACode (fixed scheme sepA replA)
variable {M α β : Type} [Ops M] [IsPA M] {r : α → α → Prop} {s : β → β → Prop}
  {D : G.Level r} {F : G.Level s} {j : α → β} {A : G.Adj D F j}
  {L : World M D.World} {U : World M F.World}

namespace Slices
variable (a : Slices A L U)
include a

theorem emptyRow : ∃ x, G.EmptyAt D.mem x := by
  let n : M := num 0
  let p := Choice.negCode (equal n n)
  have wf : WF p := wfNegIntro (wfEqIntro n n)
  obtain ⟨t,h⟩ := a.cuts.high _ (.unary p n wf) (a.levels.inc (L.read n))
  obtain ⟨b,k⟩ := a.cuts.low t (L.read n)
  refine ⟨b,fun y hy => ?_⟩
  rw [← a.lower] at hy
  have test := ((h _).mp ((k y).mp hy).2).2
  have bad := (U.negAt _ _).mp test
  exact bad ((U.eqAt _ _ _).mpr rfl)

theorem inductiveRow : ∃ t, G.InductiveSet F.mem t := by
  obtain ⟨t,same,_⟩ := A.boundary
  obtain ⟨b,empty⟩ := a.emptyRow
  refine ⟨t,⟨A.inc b,(same _).mpr ⟨b,rfl⟩,(A.empty_iff b).mpr empty⟩,?_⟩
  intro x m
  obtain ⟨y,rfl⟩ := (same x).mp m
  obtain ⟨v,hv⟩ := D.insertOne y y
  exact ⟨A.inc v,(same _).mpr ⟨v,rfl⟩,(A.next_iff y v).mpr hv⟩

theorem extensional : L.Valid (num B.ZAx.ext.form.code) := by
  intro e
  apply (L.standard _ e).mpr
  rw [a.lower]
  simp [B.ZAx.form,B.Fm.Holds,B.holds_iffF,B.Fm.setAt]
  exact fun x y h => D.extensional h

theorem empty : L.Valid (num B.ZAx.empty.form.code) := by
  intro e
  apply (L.standard _ e).mpr
  rw [a.lower]
  simp [B.ZAx.form,B.holds_exF,B.holds_emptyAt,B.Fm.setAt]
  exact a.emptyRow

theorem pairing : L.Valid (num B.ZAx.pair.form.code) := by
  intro e
  apply (L.standard _ e).mpr
  rw [a.lower]
  simp [B.ZAx.form,B.Fm.Holds,B.holds_exF,B.holds_iffF,B.holds_orF,B.Fm.setAt]
  exact D.pairing

theorem foundation : L.Valid (num B.ZAx.foundation.form.code) := by
  intro e
  apply (L.standard _ e).mpr
  simp [B.ZAx.form,B.Fm.Holds,B.holds_exF,B.holds_emptyAt,B.holds_andF,B.Fm.setAt]
  exact fun d x h => a.foundationRow d ⟨x,h⟩

theorem infinity : L.Valid (num B.ZAx.infinity.form.code) := by
  intro e
  obtain ⟨f,rel⟩ := a.lift.assignments e
  apply (a.lift.transfer (wfNumeral _) rel).mpr
  apply (U.standard _ f).mpr
  rw [a.upper]
  simp [B.ZAx.form,B.Fm.Holds,B.holds_exF,B.holds_andF,B.holds_emptyAt,
    B.holds_succAt,B.Fm.setAt]
  obtain ⟨t,⟨z,hz,emp⟩,sc⟩ := a.inductiveRow
  exact ⟨t,⟨z,emp,hz⟩,fun x hx => by
    obtain ⟨y,hy,suc⟩ := sc x hx
    exact ⟨y,suc,hy⟩⟩

end Slices
end LTF.DESCENT
