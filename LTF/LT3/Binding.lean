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

/-- Open the active suffix just once. D02 at j=0 identifies the
output c, and the same c is subsequently read at j=m+3. -/
theorem noHigh (align : Proof (Back.current r) Back.equation) :
    Proof r.selected (.neg (r.level.inst Reading.height)) := by
  apply I.consequence
  intro N ops pa ρ ctx step
  let H := add (ρ 0) (num 3)
  have gap : lt (add (ρ 0) (num 2)) H := by
    unfold H
    rw [numeral 2, add_succ]
    exact lt_succ_self _
  have pos := lt_of_le_of_lt (zero_le _) gap
  have ne {x y : N} (h : lt x y) : y ≠ x := by
    rintro rfl
    exact lt_irrefl _ h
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
  let τ := ext H ρ
  have lvl : sat τ Endpoint.Signs.level := (sat_inst ..).mp step
  rw [Endpoint.Signs.level,sat_and] at lvl
  have above : sat τ Endpoint.Signs.above := lvl.2 (ne pos)
  have suffix : sat τ I.Lines.suffix.lift.lift := by
    rw [Form.lift,sat_sub,Form.lift,sat_sub]
    exact active.1
  have checked : sat (ext c τ) (B.prfAt (.var 3) (.var 0)) := by
    rw [I.Lines.prf]
    exact hc
  have hi : sat (ext c τ) (Endpoint.Signs.higher (slot 8) (slot 9) 10) :=
    above suffix c checked
  simp only [Endpoint.Signs.higher,LaverReflection.eitherF,LaverReflection.arr,
    LaverReflection.no,LaverReflection.both,sat,sat_and] at hi
  have no := Mask.noHolds (ext c τ) d hd
  exact lt_asymm gap (hi (fun h => no h.2) (fun h => ne gap h.1)).1

/-- A different T29 proof cannot repair the consumer if D02 is
available and the represented context has a model. -/
theorem topIff (align : Proof (Back.current r) Back.equation) :
    r.Top q a ↔ Proof (a.represented :: r.qualified q) (.neg (.eq (.num 0) (.num 0))) := by
  have deny := ((noHigh align).more q.law).more a.represented
  constructor
  · intro t
    exact Proof.negI (q := r.level.inst Reading.height)
      ((show Proof (a.represented :: r.qualified q) (r.level.inst Reading.height) from t).more _) (deny.more _)
  · intro h
    exact Proof.reductio (q := .eq (.num 0) (.num 0)) (.refl _) (h.more _)

end LTF.LT3
