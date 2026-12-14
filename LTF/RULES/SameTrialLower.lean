import LTF.RULES.SameTrialBlock

/-! The implementation-side PA conclusion for one coherent reading.
Every semantic obligation is explicit. This module does not construct
the reading's line rules or an inhabitant of the old Pieces.Origin. -/
namespace LTF.RULES.SameTrial
open Laver.Arith
open LTF.A.Model
open LTF.H6
open LTF.F.Internal
open LTF.I.Lines (interpreted table valid Reading)

variable {M : Type} [Ops M] [IsPA M]

/-- Selection retains the original tape-dependent count. -/
theorem selected (R : Reader)
    (cover : Proof I.Schedule.bad
      (.all (.ex R.reading.plan.schedule.batch.cover)))
    (ρ : Fin 3 → M) (bad : SatCtx ρ I.Schedule.bad) :
    ∃ i u z, SatCtx (ext z (ext u (ext i ρ))) (Time.localCtx R.reading.plan) := by
  let i := val ρ Time.count
  obtain ⟨u,c⟩ := (sat_ex ..).mp (soundCtx cover ρ bad i)
  have finalTrial : sat (ext u (ext i ρ))
      (I.datum.finalAt (Time.diagram R.reading.plan)) := by
    rw [Triple.finalAt,sat_and,sat_lift]
    exact ⟨rfl,c⟩
  obtain ⟨z,values⟩ := (sat_ex ..).mp
    (soundCtx (Time.readList R.reading.plan) ρ bad i u finalTrial)
  refine ⟨i,u,z,?_⟩
  apply SatCtx.cons
  · apply SatCtx.cons
    · apply SatCtx.cons
      · exact fun _ h => (List.not_mem_nil h).elim
      · rw [sat_lift,sat_lift,sat_lift]
        exact bad _ (.tail _ (.head _))
    · rw [sat_lift]
      exact finalTrial
  · exact values

theorem ordinaryClash (R : Reader) (rules : BlockRules R)
    (ρ : Fin 3 → M) (i u z : M)
    (ctx : SatCtx (ext z (ext u (ext i ρ))) (ordinary R)) : False := by
  have data := soundCtx (decodeTrial R rules) _ ctx
  have finalTrial := soundCtx (Time.finalAt R.reading.plan) _
    (F.Joint.Decode.pop (F.Joint.Decode.pop ctx))
  rw [sat_lift,Triple.finalAt,sat_and,Triple.batch,sat_and,sat_and] at finalTrial
  have miss : ¬ sat (ext u (ext i ρ)) I.datum.hit := finalTrial.2.1.2
  rw [Triple.hit,sat_ex] at miss
  exact miss ⟨z,data⟩

/-- The ordinary and recognized branches return the same original
arithmetic truth at b,a. They do not assert truth of an earlier row
under the old Free interpretation. -/
theorem recover (R : Reader) (rules : BlockRules R)
    (interp : Proof (Time.localCtx R.reading.plan) (interpreted R.predicate))
    (ltH : sat (Fin.elim0 : Fin 0 → M) ltSentence)
    (ρ : Fin 3 → M) (i u z : M)
    (ctx : SatCtx (ext z (ext u (ext i ρ))) (Time.localCtx R.reading.plan)) :
    sat ρ I.datum.truth := by
  let σ := ext z (ext u (ext i ρ))
  by_cases sp : sat σ (special R.predicate)
  · exact (H.implementation_truth ρ).mpr (specialPayload R.predicate σ ltH sp)
  · have no : sat σ (.neg (special R.predicate)) := sp
    exact (ordinaryClash R rules ρ i u z
      ((ctx.cons (soundCtx interp σ ctx)).cons no)).elim

/-- The original independent implementation-side lower implication.
The checker, datum, count and distinction between the two translation
branches are unchanged. -/
theorem lower (R : Reader) (rules : BlockRules R) (coordinates : I.Coordinates)
    (cover : Proof I.Schedule.bad
      (.all (.ex R.reading.plan.schedule.batch.cover)))
    (interp : Proof (Time.localCtx R.reading.plan) (interpreted R.predicate)) :
    PA (.imp ltSentence I.reflection) := by
  rw [← I.sameSentence]
  apply I.consequence
  intro N _ _ σ _
  have empty : σ = Fin.elim0 := F.Joint.Decode.emptyEq
  rw [empty]
  intro ltH b a d accepted
  let ρ := ext d (ext a (ext b Fin.elim0))
  apply Classical.byContradiction
  intro miss
  have assumptions : SatCtx ρ (.neg I.datum.truth :: I.datum.context) := by
    apply SatCtx.cons
    · apply SatCtx.cons
      · apply SatCtx.cons
        · exact fun _ h => (List.not_mem_nil h).elim
        · unfold ρ
          rw [sat_lift,sat_lift,sat_lift]
          exact ltH
      · exact accepted
    · exact miss
  have failures := soundCtx (I.datum.buildFailures (I.trials coordinates)) ρ assumptions
  have bad : SatCtx ρ I.Schedule.bad := by
    apply SatCtx.cons
    · exact SatCtx.cons (fun _ h => (List.not_mem_nil h).elim) accepted
    · exact failures
  obtain ⟨i,u,z,ctx⟩ := selected R cover ρ bad
  exact miss (recover R rules interp ltH ρ i u z ctx)

/-- All seven line obligations belong to the same Reader. The three
block fields remain visible in BlockRules; no old Origin is silently
replaced by validity in another table. -/
theorem lowerFromLines (R : Reader) (rules : BlockRules R)
    (coordinates : I.Coordinates)
    (cover : Proof I.Schedule.bad
      (.all (.ex R.reading.plan.schedule.batch.cover)))
    (logic : Proof (Time.context R.reading)
      (.imp (table R.predicate).logic (valid R.predicate)))
    (zf : Proof (Time.context R.reading)
      (.imp (table R.predicate).zf (valid R.predicate)))
    (top : Proof (Time.selected R.reading) (R.level.inst Reading.height))
    (down : Proof (Time.selected R.reading) (G.Derivation.backward R.level))
    (bottom : Proof (Time.selected R.reading)
      (.imp (R.level.inst (.num 0)) (valid R.predicate).lift))
    (mp : Proof (Time.context R.reading)
      (.imp (table R.predicate).mp (valid R.predicate)))
    (gen : Proof (Time.context R.reading)
      (.imp (table R.predicate).gen (valid R.predicate))) :
    PA (.imp ltSentence I.reflection) :=
  lower R rules coordinates cover
    (Time.interpret R.reading logic zf top down bottom mp gen)

#print axioms selected
#print axioms recover
#print axioms lower
#print axioms lowerFromLines
end LTF.RULES.SameTrial
