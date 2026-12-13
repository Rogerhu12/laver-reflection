import LTF.F.StageLog

/-! The condition is a list of scheduled group indices. The length of
the requested trial only filters which of these groups are active.
All active tests use one assignment, one numeric list and one trial. -/
namespace LTF.F.Live
open Laver.Arith LTF.A.Model LTF.F.Internal LTF.F.Joint LTF.F.Joint.Decode
open Triple.Component (cons)

variable {M : Type} [Ops M] [IsPA M]

/-- At v,c,k,d,a,b the visit k = pair l j proposes v = pair j c. -/
def legal : Form 6 :=
  .ex (.ex (.and (.eq (.var 4) (cons (.var 1) (.var 0)))
    (.eq (.var 2) (cons (.var 0) (.var 3)))))

/-- From j,n,z,u,r,i,c,d,a,b discard the position n and condition c. -/
def groupSlots : Sub 8 10 := fun i =>
  .var ⟨if i.val = 0 then 0 else if i.val < 5 then i.val + 1 else i.val + 2, by
    split <;> try split
    all_goals omega⟩

/-- Slots z,u,r,i,c,d,a,b. Every index on the list below i is checked. -/
def realize (test : Form 8) : Form 8 :=
  .all (.all (.imp (Paths.get digit (.var 6) (.var 1) (.var 0))
    (.imp (.lt (.var 0) (.var 5)) ((groups test).sub groupSlots))))

def feasible (test : Form 8) := Sweep.instances I.datum (realize test)
def proposal (test : Form 8) := Sweep.candidate (feasible test) legal
def chosen (test : Form 8) := logAt (proposal test)
def raw (test : Form 8) := runs (chosen test) (realize test)
def failed : Form 5 := .and I.datum.trial (.neg I.datum.hit)

/-- Check the trial even when run is used alone as the premise of Stages.check.
Slots z,u,r,k,i,d,a,b coincide with Stages.source. -/
def run (test : Form 8) : Form 8 := .and (failed.sub Stages.oldSlots) (raw test)

theorem stages (test : Form 8) :
    Proof I.Schedule.bad (.all (.ex (stage (chosen test) (realize test)))) :=
  Sweep.allStages (chosen test) (feasible test) legal Joint.order
    (startHistory (chosen test) (realize test) (originLog (proposal test)))
    (advanceLog (feasible test) legal) (deferLog (feasible test) legal)

theorem rawLive (test : Form 8) :
    Proof I.Schedule.bad (Stages.live I.datum (raw test)) :=
  liveStages (chosen test) (realize test) legal (originLog (proposal test))
    (advanceLog (feasible test) legal) (deferLog (feasible test) legal)

/-- No extension, history, realization or success hypothesis. -/
theorem live (test : Form 8) :
    Proof I.Schedule.bad (Stages.live I.datum (run test)) := by
  apply completeCtx
  intro N o a ρ ctx
  have h := soundCtx (rawLive test) ρ ctx
  rw [Stages.live,sat] at h ⊢
  intro i
  have hi := h i
  rw [sat] at hi ⊢
  intro k
  obtain ⟨r,hr⟩ := (sat_ex ..).mp (hi k)
  obtain ⟨u,hu⟩ := (sat_ex ..).mp hr
  obtain ⟨z,hz⟩ := (sat_ex ..).mp hu
  exact (sat_ex ..).mpr ⟨r,(sat_ex ..).mpr ⟨u,(sat_ex ..).mpr
    ⟨z,(sat_and ..).mpr ⟨((sat_and ..).mp hz).1,hz⟩⟩⟩⟩

def Checked (test : Form 8) (ρ : Fin 3 → M) (i c r u z : M) : Prop :=
  ∀ n j, Gets c n j → lt j i →
    sat (ext j (ext z (ext u (ext r (ext i ρ))))) (groups test)

theorem realize_iff (test : Form 8) (ρ : Fin 3 → M) (i c r u z : M) :
    sat (ext z (ext u (ext r (ext i (ext c ρ))))) (realize test) ↔
      Checked test ρ i c r u z := by
  have readAt (n j : M) :
      sat (ext j (ext n (ext z (ext u (ext r (ext i (ext c ρ)))))))
          ((groups test).sub groupSlots) ↔
        sat (ext j (ext z (ext u (ext r (ext i ρ))))) (groups test) := by
    rw [sat_sub]
    have e : (fun t => val (ext j (ext n (ext z (ext u (ext r (ext i (ext c ρ)))))))
        (groupSlots t)) = ext j (ext z (ext u (ext r (ext i ρ)))) := by
      repeat' first | apply coordinate | rfl | exact emptyEq
    rw [e]
  simp only [realize, Checked, sat, getAt, readAt, val] <;> rfl

theorem demands_iff (test : Form 8) (ρ : Fin 3 → M) (i c r u z : M) :
    sat (ext z (ext u (ext r (ext i (ext c ρ))))) (Sweep.demands (realize test)) ↔
      Checked test ρ i c r u z := by
  rw [Sweep.demands,sat,sat,sat,realize_iff]
  constructor
  · intro h n j g hj
    have ne : c ≠ num 0 := by
      intro eq
      obtain ⟨y,ltc,_⟩ := g
      rw [eq] at ltc
      exact not_lt_zero y ltc
    exact h ne n j g hj
  · exact fun h _ => h

theorem feasible_iff (test : Form 8) (ρ : Fin 3 → M) (i c : M) :
    sat (ext i (ext c ρ)) (feasible test) ↔
      ∃ r u z, sat (ext r (ext i ρ)) failed ∧ Checked test ρ i c r u z := by
  rw [feasible,Sweep.instances,sat_ex]
  apply exists_congr
  intro r
  rw [sat_ex]
  apply exists_congr
  intro u
  rw [sat_ex]
  apply exists_congr
  intro z
  have e : (fun t => val (ext z (ext u (ext r (ext i (ext c ρ)))))
      (Sweep.coordinates t)) = ext r (ext i ρ) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [sat_and,sat_sub,e,demands_iff,failed]

theorem run_iff (test : Form 8) (ρ : Fin 3 → M) (i k r u z : M) :
    sat (ext z (ext u (ext r (ext k (ext i ρ))))) (run test) ↔
      sat (ext r (ext i ρ)) failed ∧
        ∃ c, sat (ext c (ext k ρ)) (stage (chosen test) (realize test)) ∧
          Checked test ρ i c r u z := by
  let env := ext z (ext u (ext r (ext k (ext i ρ))))
  have old : (fun t => val env (Stages.oldSlots t)) = ext r (ext i ρ) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  change sat env (run test) ↔ _
  rw [run,sat_and,sat_sub,old,raw,runs,Sweep.run,sat_ex]
  refine and_congr Iff.rfl ?_
  apply exists_congr
  intro c
  have e : (fun t => val (ext c env) (Sweep.state t)) = ext c (ext k ρ) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  have f : (fun t => val (ext c env) (Sweep.onTrial t)) = ext z (ext u (ext r (ext i (ext c ρ)))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [sat_and,sat_sub,sat_sub,e,f,demands_iff]

/-- At j,k,i,d,a,b the group j belongs to the chosen condition at k.
Membership is required for every code certified at that stage. -/
def atStage : Sub 5 7 := fun i =>
  .var ⟨if i.val = 0 then 0 else if i.val = 1 then 2 else i.val + 2, by
    split <;> try split
    all_goals omega⟩

def doneAt (test : Form 8) : Form 6 :=
  .all (.imp ((chosen test).sub atStage)
    (.ex (Paths.get digit (.var 1) (.var 0) (.var 2))))

theorem done_iff (test : Form 8) (ρ : Fin 3 → M) (i j k : M) :
    sat (ext j (ext k (ext i ρ))) (doneAt test) ↔
      ∀ c, Recorded (proposal test) ρ c k → ∃ n, Gets c n j := by
  rw [doneAt,sat]
  apply forall_congr'
  intro c
  have e : (fun t => val (ext c (ext j (ext k (ext i ρ)))) (atStage t)) = ext c (ext k ρ) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [sat,sat_sub,e,chosen,log_iff,sat_ex]
  simp only [getAt,val] <;> rfl

theorem checks (test : Form 8) :
    Proof I.Schedule.bad (Fair.verifies (doneAt test) (run test) (groups test)) := by
  apply completeCtx
  intro N o a ρ _
  rw [Fair.verifies,Fair.atEach,sat]
  intro i
  rw [sat]
  intro j
  rw [sat]
  intro hj
  rw [sat]
  intro k
  rw [sat,flipAt,flipAt,done_iff]
  intro has
  rw [Stages.check,sat]
  intro r
  rw [sat]
  intro u
  rw [sat]
  intro z
  let env := ext z (ext u (ext r (ext j (ext k (ext i ρ)))))
  have src : (fun t => val env (Stages.source t)) = ext z (ext u (ext r (ext k (ext i ρ)))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  have tgt : (fun t => val env (Stages.target t)) = ext j (ext z (ext u (ext r (ext i ρ)))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  change sat env (.imp ((run test).sub Stages.source) ((groups test).sub Stages.target))
  rw [sat,sat_sub,sat_sub,src,tgt,run_iff]
  rintro ⟨_,c,hc,read⟩
  have recC := (log_iff (proposal test) ρ c k).mp ((sat_and ..).mp hc).1
  obtain ⟨n,g⟩ := has c recC
  exact read n j g hj

/-- The closed choice of extra test projects j,z,u,r,i,d,a,b to r,i,d,a,b.
The masks, history and qualification checks remain in Decode.groups. -/
def trialGroup : Form 8 :=
  failed.sub (fun i => .var ⟨i.val + 3, by omega⟩)

def fixedRun : Form 8 := run trialGroup

theorem fixedLive : Proof I.Schedule.bad (Stages.live I.datum fixedRun) :=
  live trialGroup

theorem fixedChecks :
    Proof I.Schedule.bad (Fair.verifies (doneAt trialGroup) fixedRun (groups trialGroup)) :=
  checks trialGroup

end LTF.F.Live
