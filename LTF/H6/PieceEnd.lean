import LTF.H6.PieceTime
import LTF.H6.PieceZF

/-! Use exactly the checked-argument body of the fixed level. A segment
may have a shorter tail than a suffix. Its check is kept with the actual
segment instead of treating the segment as a checked full suffix. -/
namespace LTF.H6.Pieces
open Laver.Arith
open LTF.A.Model hiding slot
open LTF.I.References (inTape segmentValid satSegment)
open LTF.I.Lines (Reading)
open LTF.I.Direct (independent implementation Recode)
open LTF.B.Raw.ZACode (fixed scheme sepA replA)
open LaverReflection (slot)

def atHeight : Form 9 :=
  .all (.imp (B.prfAt (.var 3) (.var 0)) (Free.holds (slot 8) Tower.selector (slot 9) 10))

theorem same : r.level = .imp I.Lines.suffix.lift.lift atHeight := rfl

theorem back {Γ : Context 8} : Proof Γ (G.Derivation.backward atHeight) := by
  apply I.consequence
  intro A ops pa ρ _
  apply (Descent.backwardAt _ ρ).mpr
  intro h high c checked
  apply (Free.holdsAt _ (slot 8) Tower.selector (slot 9)).mpr
  apply Free.lower (h := h) (q := c) (w := Tower.budget)
  exact (Free.holdsAt (ext c (ext (S h) ρ)) (slot 8) Tower.selector (slot 9)).mp
    (high c checked)

theorem zero {Γ : Context 8} :
    Proof Γ (.imp (atHeight.inst (.num 0)) (segmentValid truth).lift) := by
  apply I.consequence
  intro A ops pa ρ _ high
  let σ : Fin 6 → A := fun i => ρ i.succ.succ
  have split : ρ = ext (ρ 0) (ext (ρ 1) σ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  rw [split,sat_inst] at high
  rw [split,sat_lift,satSegment]
  intro _ c ok
  apply (read _ _).mpr
  have check := (I.Lines.prf
    (ext c (ext (num 0) (ext (ρ 0) (ext (ρ 1) σ)))) (.var 3) (.var 0)).mpr ok
  exact (Free.holdsAt (ext c (ext (num 0) (ext (ρ 0) (ext (ρ 1) σ))))
    (slot 8) Tower.selector (slot 9)).mp (high c check)

theorem instanceLine (hi : Proof selected (atHeight.inst Reading.height)) :
    Origin (I.Instruction.scheme (.var 0)) := by
  have bottom : Proof selected (segmentValid truth).lift :=
    zero.mp (G.Derivation.descend atHeight Reading.height back hi)
  unfold Origin
  apply I.consequence
  intro N _ _ σ g tag
  obtain ⟨ρ,t,rfl⟩ := I.References.splitEnv σ
  apply (satSegment ρ t truth).mpr
  intro seg c ok
  have act : sat (ext t ρ) active :=
    (sat_and ..).mpr ⟨(I.References.satInTape ρ t).mpr seg,
      (sat_ex ..).mpr ⟨c,(I.Lines.prf (ext c (ext t ρ)) (.var 1) (.var 0)).mpr ok⟩⟩
  obtain ⟨m,inst⟩ := (sat_ex ..).mp tag
  have sel : SatCtx (ext m (ext t ρ)) selected :=
    ((raise_iff m).mpr (g.cons act)).cons inst
  exact (satSegment ρ t truth).mp ((sat_lift ..).mp (soundCtx bottom _ sel)) seg c ok

/-- The remaining inputs are at their respective origins. In particular
there is no obligation to recheck any extended Horn tape. -/
theorem lower
    (d : I.Coordinates)
    (cover : Proof I.Schedule.bad (.all (.ex r.plan.schedule.batch.cover)))
    (logic : Origin (I.Instruction.logical (.var 0)))
    (unions : ZF.Case (fixed .union)) (powers : ZF.Case (fixed .power))
    (sep : ZF.Case (scheme 7 sepA)) (repl : ZF.Case (scheme 8 replA))
    (domain : q.Domain selected) (forward : q.Forward selected) (reverse : q.Reverse selected)
    (high : Proof (Route.Observed :: qualified) (atHeight.inst Reading.height)) :
    PA (.imp ltSentence I.reflection) := by
  have hi : Proof selected (atHeight.inst Reading.height) :=
    (Proof.intro ((Proof.intro high).mp observed)).mp (qualify domain forward reverse)
  exact Bypass.lower Route.special d cover (interpret
    (dispatch logic (ZF.line unions powers sep repl) (instanceLine hi)))

example (c : B.UpperInput) (hc : Recode independent implementation) (tape : A.Period.Tape c)
    (d : I.Coordinates)
    (cover : Proof I.Schedule.bad (.all (.ex r.plan.schedule.batch.cover)))
    (logic : Origin (I.Instruction.logical (.var 0)))
    (unions : ZF.Case (fixed .union)) (powers : ZF.Case (fixed .power))
    (sep : ZF.Case (scheme 7 sepA)) (repl : ZF.Case (scheme 8 replA))
    (domain : q.Domain selected) (forward : q.Forward selected) (reverse : q.Reverse selected)
    (high : Proof (Route.Observed :: qualified) (atHeight.inst Reading.height)) :
    PA (.iff LaverReflection.LT LaverReflection.RFN) :=
  .pair (A.Period.lower (lower d cover logic unions powers sep repl
    domain forward reverse high) hc) (A.Period.upper c tape)

#print axioms back
#print axioms zero
#print axioms instanceLine
#print axioms lower
end LTF.H6.Pieces
