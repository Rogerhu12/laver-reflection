import LTF.TOP3.ZeroTest

/-! T3-R. Transfer from the original schedule. A failure at every
internal length pays for the recomputed request of any extended tape.
No external numeral bound or second supply hypothesis is used. -/
namespace LTF.TOP3.High
open Laver.Arith LTF.A.Model LTF.I.References LTF.TOP3.Retape
open LTF.F.Joint.Decode (coordinate emptyEq)
open LTF.D.Internal.Supply (pad trial trial3 trial4 trial5)
variable {M : Type} [Ops M] [IsPA M] {b a d w q : M}

/-- Only the two innermost slots occur in the checked trial. -/
theorem trialInputs (ρ : Fin 3 → M) (z i : M) :
    sat (ext z (ext i ρ)) I.datum.trial ↔ sat (ext z (ext i Fin.elim0)) trial := by
  change sat (ext z (ext i ρ)) trial5 ↔ _
  rw [trial5,sat_sub,trial4,sat_sub,trial3,pad,sat_sub]
  have e : (fun k => val (fun j => val (fun h => val (ext z (ext i ρ))
      ((Sub.shift 0).up.up.up.up h)) ((Sub.shift 0).up.up.up j))
        ((Sub.shift 0).up.up k)) = ext z (ext i Fin.elim0) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [e]

def AvailableTrials (M : Type) [Ops M] : Prop :=
  ∀ i : M, ∃ z, sat (ext z (ext i Fin.elim0)) trial

theorem failures (ρ : Fin 3 → M) :
    sat ρ I.datum.fails ↔ AvailableTrials M ∧ ¬ sat ρ I.datum.truth := by
  constructor
  · intro fail
    refine ⟨?_,SUPPLY.Numeric.noPayload ρ fail⟩
    intro i
    obtain ⟨z,h⟩ := SUPPLY.Numeric.failureAt ρ fail i
    exact ⟨z,(trialInputs ..).mp ((sat_and ..).mp h).1⟩
  · rintro ⟨tr,bad⟩
    rw [F.Internal.Triple.fails,sat]
    intro i
    obtain ⟨z,h⟩ := tr i
    apply (sat_ex ..).mpr
    refine ⟨z,(sat_and ..).mpr ⟨(trialInputs ..).mpr h,?_⟩⟩
    intro hit
    have yes := sound (I.datum.forget (Δ := [])) ρ i z hit
    rw [sat_lift,sat_lift] at yes
    exact bad yes

theorem payAt (ρ : Fin 3 → M) (h : AvailableTrials M) : Test ρ := by
  obtain ⟨z,hz⟩ := h (val ρ H6.Time.count)
  exact ⟨z,(trialInputs ..).mpr hz⟩

theorem recheck {p : M} (fail : sat (args b a d) I.datum.fails)
    (src : Source b a q) (ok : Checked p q) : SatCtx (args b a p) I.Schedule.bad := by
  obtain ⟨tr,no⟩ := (failures _).mp fail
  have bad : ¬ sat (args b a p) I.datum.truth :=
    fun h => no ((truth_iff ..).mpr ((truth_iff ..).mp h))
  have emp : SatCtx (args b a p) [] := fun _ h => (List.not_mem_nil h).elim
  exact (emp.cons ((accepted_iff ..).mpr ⟨q,src,ok⟩)).cons ((failures _).mpr ⟨tr,bad⟩)

/-- In the original schedule's failure context the test term drops
out. Both contexts retain the *same* arithmetic source and output.
The right side tests only original rows, without the added origin. -/
theorem failureAtZero (fail : sat (args b a d) I.datum.fails)
    (src : Source b a q) (h : Direct d q) (width : Tight d w) :
    SatCtx (args b a (extendTape d w)) I.Schedule.bad ∧
      (selectedZero (args b a (extendTape d w)) ↔ ¬ Smaller d (zrow M)) := by
  obtain ⟨tr,no⟩ := (failures _).mp fail
  refine ⟨recheck fail src (withZero h width).1,?_⟩
  rw [zeroQuery src h width no]
  exact ⟨And.right,fun g => ⟨payAt _ tr,g⟩⟩

theorem failureOrigin (hi : FixedHigh) (fail : sat (args b a d) I.datum.fails)
    (src : Source b a q) (h : Direct d q) : Smaller d (zrow M) := by
  obtain ⟨w,width⟩ := widthExists h
  exact Classical.byContradiction fun no =>
    counterexampleAtZero ((failureAtZero fail src h width).2.mpr no) hi

#print axioms failures
#print axioms failureAtZero
#print axioms failureOrigin
end LTF.TOP3.High
