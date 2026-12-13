import LTF.LT3.Signs
import LTF.L1.Back

/-! Bind the actual H5 level to the checked conclusion. The D02
hypothesis belongs to the descent package. It is used only for this
independent negative test, never in T20–T29. -/
namespace LTF.LT3
open Laver.Arith LTF.A.Model
open LTF.Endpoint (r q a)
open LTF.I.Lines (Reading)
open LTF.L1
open LTF.F.Internal (skip)
open LaverReflection (slot)

set_option maxRecDepth 4096

/-- A checked instance at these ten slots has no upper sign diagram,
regardless of the complexity of its numeral. -/
theorem rejectReading : Proof [Back.equation] (.neg (Endpoint.Signs.holds Mask.world (slot 9) 10)) := by
  apply I.consequence
  intro M _ _ σ ctx
  have he : sat σ Back.equation := ctx _ (.head _)
  rw [Back.equation,B.HeadCheck.satGraph] at he
  obtain ⟨d,hd⟩ := Mask.fromCode he
  exact Mask.noHolds σ d hd

/-- Use D02 only at the first interior level. The result carries
the same suffix, conclusion code and nonstandard numeral component. -/
theorem selectCode (align : Proof (Back.current r) Back.equation)
    {M : Type} [Ops M] [IsPA M] (ρ : Fin 8 → M) (ctx : SatCtx ρ r.selected)
    (pos : lt (num 0) (add (ρ 0) (num 3))) :
    ∃ c d, c = Mask.packed d ∧
      sat (ext (ρ 1) (ext c Fin.elim0)) B.prfTE := by
  have active : sat ρ I.Lines.active.lift := ctx _ (.tail _ (.head _))
  rw [Form.lift, sat_sub, I.Lines.active, sat_and] at active
  obtain ⟨c,hc⟩ := (sat_ex ..).mp active.2
  let σ := ext (num 0) ρ
  have inside : sat σ Back.inside := by
    rw [Back.inside, sat]
    unfold σ
    rw [val_lift]
    exact pos
  have inn : SatCtx σ (Back.inner r) := ((raise_iff (num 0)).mpr ctx).cons inside
  rw [I.Lines.prf] at hc
  have ck : sat (ext c σ) Back.checked := by
    rw [Back.checked,skip,sat_sub,skip,sat_sub,I.Lines.prf]
    exact hc
  have equation := soundCtx align (ext c σ) (((raise_iff c).mpr inn).cons ck)
  rw [Back.equation,B.HeadCheck.satGraph] at equation
  obtain ⟨d,hd⟩ := Mask.fromCode equation
  exact ⟨c,d,hd,hc⟩

end LTF.LT3
