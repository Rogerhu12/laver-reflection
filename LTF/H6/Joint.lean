import LTF.H6.Critical
import LTF.H6.Shift
import LTF.H6.Fixed
import LTF.H6.Rules
import LTF.H6.AgreementAtoms
import LTF.H6.LiftUniversal

/-! One tuple for the order, the map, the critical sequence, and
the transported assignments at every width. The latter compare
both original atomic values on the two assignments. -/
namespace LTF.H6.Joint
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.D.Internal.Supply (hide)

theorem runSeed {Γ : Context 14} (p : Proof Γ Batch.seed) :
    Proof Γ Run.seed := by
  apply I.consequence
  intro M _ _ σ c
  have d := (Batch.seedAt σ).mp (soundCtx p σ c)
  rw [Run.seed,sat_and,sat_and]
  refine ⟨Batch.labels d,d.numEq,?_⟩
  change σ 4 = Names.ord (S (S (S (σ 6)))) (num 0)
  rw [d.left,Batch.norm]

def fields : Form 14 :=
  .and Batch.fields (.and (Top.functionGraph a)
    (.and (hide 14 4 (Top.run a)) (.and Atomic.assignments
      (Free.Universal.atHeight (Laver.Arith.next (.var 6))))))

theorem project {Γ : Context 14} (s : Proof Γ Shift.tuple) : Proof Γ fields := by
  have d : Proof Γ Batch.seed := s.fst
  have e : Proof Γ Shift.graphName := s.snd
  have first : Proof Γ Batch.fields := by
    apply I.consequence
    intro M _ _ σ c
    apply soundCtx Batch.project σ
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact soundCtx d σ c
  exact .pair first (.pair (Shift.functionGraph d e)
    (.pair (Run.criticalPA (runSeed d) e) (.pair (Atomic.assignmentPA s)
      ((Free.Universal.atHeightPA _).weak (by intro p hp; cases hp)))))

theorem joint : Proof [] (hide 8 6 fields) :=
  Top.mapHidden 6 Shift.choose (project (.here _ _))

theorem selected : Proof (Time.qualified r q)
    (.and (.ex (.and q.record (.and Endpoint.replies Endpoint.found)))
      (.and a.represented (hide 8 6 fields))) :=
  .pair ready.fst (.pair ready.snd (joint.weak (by intro p hp; cases hp)))

theorem useMP (refs : Proof [] Rules.mpRefs) :
    Proof (Time.context r) (.imp (I.Lines.table r.truth).mp (I.Lines.valid r.truth)) :=
  Rules.mp r rfl refs

theorem useGen (refs : Proof [] Rules.genRefs) :
    Proof (Time.context r) (.imp (I.Lines.table r.truth).gen (I.Lines.valid r.truth)) :=
  Rules.gen r rfl refs

#print axioms joint
#print axioms selected
#print axioms useMP
#print axioms useGen
end LTF.H6.Joint
