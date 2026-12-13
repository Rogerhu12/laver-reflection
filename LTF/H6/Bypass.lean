import LTF.H6.Ordinary
import LTF.H.WriteTruth

/-! Use LT only where it is available. At an ordinary instance the
same selected trial yields an actual positive arithmetic witness. At
the distinguished translation one can return the arithmetic payload
directly. This avoids demanding LT in the block's semantic context. -/
namespace LTF.H6.Bypass
open Laver.Arith
open LTF.A.Model
open LTF.F.Internal
open LTF.I.Lines (interpreted)

set_option maxRecDepth 4096

def SpecialCase : Prop :=
  ∀ {M : Type} [Ops M] [IsPA M] (ρ : Fin 6 → M),
    sat (Fin.elim0 : Fin 0 → M) ltSentence →
    sat ρ Binders.special → H.Payload (ρ 5) (ρ 4)

variable {M : Type} [Ops M] [IsPA M]

theorem selected (cover : Proof I.Schedule.bad (.all (.ex r.plan.schedule.batch.cover)))
    (ρ : Fin 3 → M) (bad : SatCtx ρ I.Schedule.bad) :
    ∃ i u z, SatCtx (ext z (ext u (ext i ρ))) (Time.localCtx r.plan) := by
  let i := val ρ Time.count
  obtain ⟨u,c⟩ := (sat_ex ..).mp (soundCtx cover ρ bad i)
  have final : sat (ext u (ext i ρ)) (I.datum.finalAt (Time.diagram r.plan)) := by
    rw [Triple.finalAt,sat_and,sat_lift]
    exact ⟨rfl,c⟩
  obtain ⟨z,d⟩ := (sat_ex ..).mp (soundCtx (Time.readList r.plan) ρ bad i u final)
  refine ⟨i,u,z,?_⟩
  apply SatCtx.cons
  · apply SatCtx.cons
    · apply SatCtx.cons
      · exact fun _ h => (List.not_mem_nil h).elim
      · rw [sat_lift,sat_lift,sat_lift]
        exact bad _ (.tail _ (.head _))
    · rw [sat_lift]
      exact final
  · exact d

theorem ordinaryClash (ρ : Fin 3 → M) (i u z : M)
    (h : SatCtx (ext z (ext u (ext i ρ))) ordinary) : False := by
  have data := soundCtx decodeTrial _ h
  have final := soundCtx (Time.finalAt r.plan) _ (F.Joint.Decode.pop (F.Joint.Decode.pop h))
  rw [sat_lift,Triple.finalAt,sat_and,Triple.batch,sat_and,sat_and] at final
  have miss : ¬ sat (ext u (ext i ρ)) I.datum.hit := final.2.1.2
  rw [Triple.hit,sat_ex] at miss
  exact miss ⟨z,data⟩

theorem recover (specialCase : SpecialCase)
    (interp : Proof (Time.localCtx r.plan) (interpreted truth))
    (ltH : sat (Fin.elim0 : Fin 0 → M) ltSentence) (ρ : Fin 3 → M) (i u z : M)
    (ctx : SatCtx (ext z (ext u (ext i ρ))) (Time.localCtx r.plan)) :
    sat ρ I.datum.truth := by
  let σ := ext z (ext u (ext i ρ))
  by_cases sp : sat σ Binders.special
  · exact (H.implementation_truth ρ).mpr (specialCase σ ltH sp)
  · have neg : sat σ (.neg Binders.special) := sp
    exact (ordinaryClash ρ i u z ((ctx.cons (soundCtx interp σ ctx)).cons neg)).elim

theorem lower (specialCase : SpecialCase) (d : I.Coordinates)
    (cover : Proof I.Schedule.bad (.all (.ex r.plan.schedule.batch.cover)))
    (interp : Proof (Time.localCtx r.plan) (interpreted truth)) :
    PA (.imp ltSentence I.reflection) := by
  rw [← I.sameSentence]
  apply I.consequence
  intro A ops pa σ _
  have emp : σ = Fin.elim0 := F.Joint.Decode.emptyEq
  rw [emp]
  intro ltH b a t accepted
  let ρ := ext t (ext a (ext b Fin.elim0))
  apply Classical.byContradiction
  intro miss
  have assumptionCtx : SatCtx ρ (.neg I.datum.truth :: I.datum.context) := by
    apply SatCtx.cons
    · apply SatCtx.cons
      · apply SatCtx.cons
        · exact fun _ h => (List.not_mem_nil h).elim
        · unfold ρ
          rw [sat_lift,sat_lift,sat_lift]
          exact ltH
      · exact accepted
    · exact miss
  have failures := soundCtx (I.datum.buildFailures (I.trials d)) ρ assumptionCtx
  have bad : SatCtx ρ I.Schedule.bad := by
    apply SatCtx.cons
    · exact SatCtx.cons (fun _ h => (List.not_mem_nil h).elim) accepted
    · exact failures
  obtain ⟨i,u,z,ctx⟩ := selected cover ρ bad
  exact miss (recover specialCase interp ltH ρ i u z ctx)

#print axioms selected
#print axioms ordinaryClash
#print axioms recover
#print axioms lower
end LTF.H6.Bypass