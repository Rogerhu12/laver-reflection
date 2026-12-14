import LTF.TOP2.BranchCover
import LTF.SUPPLY.OutputClosed

/-!
# Prefix selection on the failed trials of the original schedule

Use exactly the proof, assignment and block in the last three slots.
Only the fresh trial and its count replace slots 3 and 4 in the
record query. The count is chosen after the observation bound.
The antecedent here is Schedule.bad, which retains all failures.
The selected context alone makes no such assertion.
-/
namespace LTF.TOP2.Branch.Trial
open Laver.Arith LTF.A.Model
open LTF.E.Coded.PAQuery (domainOfTrial forwardOfTrial reverseOfTrial)
open LTF.E.Coded (restriction)
variable {M : Type} [Ops M] (ρ : Fin 8 → M)

def cover : Form 5 := H6.r.plan.schedule.batch.cover

def scene (k r : M) : Fin 8 → M :=
  ext (ρ 0) (ext (ρ 1) (ext (ρ 2) (ext r (ext k (base ρ)))))

private theorem law :
    Proof [I.Trial.atTriple.lift.lift.lift] restriction.law := by
  have tr := Proof.here I.Trial.atTriple.lift.lift.lift []
  exact restriction.qualify (E.Coded.makeTrial tr) (E.Coded.time _) (domainOfTrial tr)
    (E.Coded.decision _) (forwardOfTrial tr) (reverseOfTrial tr)

variable [IsPA M]

theorem record {k r : M} (h : Good cover ρ k r) :
    sat (scene ρ k r) restriction.law := by
  have trial : sat (ext r (ext k (base ρ))) I.Trial.atTriple :=
    ((sat_and ..).mp ((sat_and ..).mp h).1).1
  refine soundCtx law _ (SatCtx.cons (fun _ j => (List.not_mem_nil j).elim) ?_)
  rw [scene,sat_lift,sat_lift,sat_lift]
  exact trial

theorem allCovers (bad : SatCtx (base ρ) I.Schedule.bad) (k : M) :
    ∃ r, Good cover ρ k r :=
  (sat_ex ..).mp (soundCtx SUPPLY.Output.closedCover (base ρ) bad k)

/-- One common realization of all requested positive and negative
observations below n. The trial still passes every group at k. -/
theorem late (bad : SatCtx (base ρ) I.Schedule.bad) (f : Form 11) (n b : M) :
    ∃ k r, lt b k ∧ lt n k ∧
      sat (ext r (ext k (base ρ))) I.datum.trial ∧
      ¬ sat (ext r (ext k (base ρ))) I.datum.hit ∧
      sat (ext r (ext k (base ρ))) H6.r.plan.schedule.tests ∧
      sat (scene ρ k r) restriction.law ∧
      ∀ i, lt i n → (sat (ext i ρ) (answer cover f) ↔ Test f ρ k r i) := by
  obtain ⟨k,r,hb,hn,ok,bits⟩ := realize cover f ρ (allCovers ρ bad) n b
  obtain ⟨both,tests⟩ := (sat_and ..).mp ok
  obtain ⟨trial,fail⟩ := (sat_and ..).mp both
  exact ⟨k,r,hb,hn,trial,fail,tests,record ρ ok,bits⟩

theorem atLocal (σ : Fin 3 → M) (bad : SatCtx σ I.Schedule.bad) :
    ∃ i u z, SatCtx (ext z (ext u (ext i σ))) (H6.Time.localCtx H6.r.plan) ∧
      ∀ m t (f : Form 11), Late (check (certificate cover f)
        (ext m (ext t (ext z (ext u (ext i σ)))))) := by
  obtain ⟨i,u,z,ctx⟩ := H6.Bypass.selected SUPPLY.Output.closedCover σ bad
  refine ⟨i,u,z,ctx,?_⟩
  intro m t f
  let τ := ext m (ext t (ext z (ext u (ext i σ))))
  exact lateCover cover f τ (allCovers τ bad)

#print axioms record
#print axioms late
#print axioms atLocal
end LTF.TOP2.Branch.Trial
