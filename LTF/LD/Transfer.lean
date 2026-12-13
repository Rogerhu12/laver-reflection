import LTF.LD.Identify
import LTF.LD.Observations
import LTF.L1.Fixed

/-! D03–D06 for the particular H5 signs. A local failure is an
assignment at which the selected instance has no positive diagram.
Its assignment, conclusion, proof suffix, scheme tag and trial stay
fixed, including at the transition out of level zero. -/
namespace LTF.LD
open Laver.Arith
open LTF.A.Model
open LTF.Endpoint (r)
open LTF.Endpoint.Signs
open LTF.L1.Back
open LaverReflection (slot)
open LTF.B.HeadCheck (satGraph)

set_option maxRecDepth 4096

private def middleFrame := frameAt (slot 4) (slot 3) (slot 8) (slot 7)
private def localWorld := quotient middleFrame interior

/-- The aligned code and an actual failing assignment. The interior
interpretation agrees with both exceptional levels by observations. -/
def bad : Form 11 :=
  .and equation.lift (.and (assignment localWorld (slot 10) 11)
    (.neg (positive localWorld (slot 9) (slot 10) 11)))

section
variable {M : Type} [Ops M] [IsPA M]

private theorem failed (η : Fin 11 → M) :
    sat η bad ↔
      B.HeadCheck.Runs (B.Raw.instanceCode B.embedding) (η 3) (η 1) ∧
      ¬ observed (η 1) (η 0) := by
  rw [bad,sat_and,Form.lift,sat_sub,equation,satGraph,sat_and,sat]
  have spec : WorldSpec localWorld := interiorSpec middleFrame
  exact and_congr Iff.rfl
    ⟨fun h pos => h.2 ((positiveAt spec η).mpr pos),
      fun h => ⟨assigned spec η (slot 10),fun pos => h ((positiveAt spec η).mp pos)⟩⟩

private theorem fromObservation (ρ : Fin 9 → M) (small : sat ρ inside)
    (ok : ∀ d, sat (ext d ρ) checked → ∀ w, observed d w) :
    sat ρ level := by
  rw [level,sat_and]
  constructor
  · intro _
    rw [Form.lift,sat_sub,Form.lift,sat_sub,I.Lines.valid,sat]
    intro _
    rw [sat]
    intro d
    rw [sat]
    intro hp
    rw [F.Internal.skip,sat_sub]
    apply (truthAt _).mpr
    apply ok d
    rw [checked,F.Internal.skip,sat_sub,F.Internal.skip,sat_sub,I.Lines.prf]
    rw [I.Lines.prf] at hp
    exact hp
  · intro _
    intro _ d hp
    have hc : sat (ext d ρ) checked := by
      rw [checked,F.Internal.skip,sat_sub,F.Internal.skip,sat_sub,I.Lines.prf]
      rw [I.Lines.prf] at hp
      exact hp
    change lt (ρ 0) (add (ρ 1) (num 3)) at small
    rw [numeral 2,add_succ] at small
    apply higherOf (ext d ρ) (lt_succ.mp small)
    exact ok d hc

private theorem nextObservation (ρ : Fin 10 → M) (ctx : SatCtx ρ (aligned r))
    (step : sat ρ (nextLevel r).lift) : ∀ w, observed (ρ 0) w := by
  have act : sat ρ I.Lines.active.lift.lift.lift :=
    ctx _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  rw [Form.lift,sat_sub,Form.lift,sat_sub,Form.lift,sat_sub,I.Lines.active,sat_and] at act
  let σ : Fin 9 → M := fun i => val (tailEnv ρ) (succSub 8 i)
  rw [Form.lift,sat_sub,nextLevel,sat_sub] at step
  change sat σ level at step
  rw [level,sat_and] at step
  have hi : sat σ above := step.2 (succ_ne_zero (ρ 1))
  have suffix : sat σ I.Lines.suffix.lift.lift := by
    rw [Form.lift,sat_sub,Form.lift,sat_sub]
    exact act.1
  have hc : sat ρ checked := ctx _ (.tail _ (.head _))
  have hp : sat (ext (ρ 0) σ) (B.prfAt (.var 3) (.var 0)) := by
    rw [checked,F.Internal.skip,sat_sub,F.Internal.skip,sat_sub,I.Lines.prf] at hc
    rw [I.Lines.prf]
    exact hc
  exact ofHigher (ext (ρ 0) σ) (hi suffix (ρ 0) hp)

end

theorem extract : Proof (aligned r) (.imp (.neg r.level.lift) (.ex bad)) := by
  apply I.consequence
  intro M _ _ ρ ctx no
  have eq : sat ρ equation := ctx _ (.head _)
  rw [equation,satGraph] at eq
  have small : sat ρ inside.lift := ctx _ (.tail _ (.tail _ (.head _)))
  rw [Form.lift,sat_sub] at small
  rw [sat_ex]
  apply Classical.byContradiction
  intro none
  apply no
  rw [Form.lift,sat_sub]
  apply fromObservation (tailEnv ρ) small
  intro d hd w
  rw [uniqueAt ctx d hd]
  exact Classical.byContradiction fun h => none ⟨w,(failed (ext w ρ)).mpr ⟨eq,h⟩⟩

theorem shift : Proof (bad :: raiseCtx (aligned r)) (Form.ex (advance bad)).lift := by
  apply I.consequence
  intro M _ _ η ctx
  have h := (failed η).mp (ctx _ (.head _))
  rw [Form.lift,sat_sub,sat_ex]
  refine ⟨η 0,?_⟩
  rw [advance,sat_sub,failed]
  exact h

theorem deny : Proof (aligned r) (.imp (.ex (advance bad)) (.neg (nextLevel r).lift)) := by
  apply I.consequence
  intro M _ _ ρ ctx h step
  obtain ⟨w,hw⟩ := (sat_ex ..).mp h
  rw [advance,sat_sub,failed] at hw
  exact hw.2 (nextObservation ρ ctx step w)

theorem transfer : Steps r := ⟨bad,extract,shift,deny⟩

theorem exterior : Proof (.neg inside :: raiseCtx r.selected) (.imp (nextLevel r) r.level) :=
  L1.Fixed.exterior

theorem down : r.Back := L1.Back.down r (alignCode r) transfer exterior

end LTF.LD
