import LTF.H6.Segments
import LTF.H6.Route

/-! The same record and budget for subproofs that were certified
before appending a tail. Bound the actual cut by its host suffix. -/
namespace LTF.H6.Pieces
open Laver.Arith LTF.A.Model
open LTF.I.References (inTape Segment satInTape splitEnv segmentValid)
open LTF.I.Lines (Reading)
open LTF.L1
open LTF.F.Internal (Code)
open LTF.B.HeadCheck (row one)

def active : Form 7 := .and inTape (.ex (B.prfAt (.var 1) (.var 0)))
def selected : Context 8 :=
  I.Instruction.schemeAt (.var 1) (.var 0) :: raiseCtx (active :: ctx)
def qualified : Context 8 := q.law :: selected

theorem trial : Proof selected I.Trial.atTriple.lift.lift.lift := by
  have t : Proof (Time.localCtx r.plan) I.Trial.atTriple.lift :=
    (Time.finalAt r.plan).snd.fst.fst
  have u : Proof (Time.context r) I.Trial.atTriple.lift.lift := (A.Outer.wk t).more _
  exact (A.Outer.wk ((u.more _).more active)).more _

theorem count : Proof selected (.eq (.var 4) (.add (.add (.var 5) (.num 323))
    (.add (.var 7) (.var 6)))) := by
  have t : Proof (Time.localCtx r.plan) Time.enough.lift.lift := (Time.finalAt r.plan).fst
  have u : Proof (Time.context r) Time.enough.lift.lift.lift := (A.Outer.wk t).more _
  exact (A.Outer.wk ((u.more _).more active)).more _

theorem height : Proof selected (.lt Reading.height (.var 1)) := by
  apply I.consequence
  intro M _ _ ρ g
  have tag : sat ρ (I.Instruction.schemeAt (.var 1) (.var 0)) := g _ (.head _)
  simp only [I.Instruction.schemeAt,I.Instruction.starts,sat_ex,sat] at tag
  obtain ⟨u,p,h⟩ := tag
  change ρ 1 = row u (one 0 (one 8 (ρ 0))) p at h
  change lt (add (ρ 0) (num 3)) (ρ 1)
  rw [h]
  exact Time.rowHeight _ _ _

theorem bounded : Proof selected (.neg (.lt (.var 5) (.var 1))) := by
  have e : Proof (active :: ctx) (.neg (.lt (.var 4) (.var 0))) := by
    apply I.consequence
    intro M _ _ σ g
    obtain ⟨ρ,t,rfl⟩ := splitEnv σ
    have h : sat (ext t ρ) active := g _ (.head _)
    obtain ⟨i,u,d,w,p,_,eq⟩ := (satInTape ρ t).mp ((sat_and ..).mp h).1
    have small : le t u := by rw [eq]; exact le_add_right _ _
    exact not_lt_of_le (le_trans small (lt_succ.mp d.2.1))
  exact (A.Outer.wk e).more _

theorem budget : Proof selected Clock.budget := Time.budgetFrom count height bounded
theorem window : Proof selected Endpoint.available :=
  Clock.permitted budget.fst budget.snd (Time.inputsFrom trial)

theorem qualify (domain : q.Domain selected) (forward : q.Forward selected)
    (reverse : q.Reverse selected) : Proof selected q.law :=
  E.Coded.restriction.qualify (E.Coded.makeTrial trial) (E.Coded.time _) domain
    (E.Coded.decision _) forward reverse

theorem observed : Proof qualified Route.Observed := by
  refine Proof.pair ?_ (Adjacent.represented stage _)
  apply I.consequence
  intro N _ _ ρ g
  have sel : SatCtx ρ selected := F.Joint.Decode.pop g
  have law : sat ρ (.ex (.and q.record Endpoint.replies)) := g _ (.head _)
  obtain ⟨z,hz⟩ := (sat_ex ..).mp law
  obtain ⟨recEq,ans⟩ := (sat_and ..).mp hz
  exact (sat_ex ..).mpr ⟨z,(sat_and ..).mpr ⟨recEq,(sat_and ..).mpr
    ⟨ans,soundCtx (Time.answerFrom trial window) ρ sel z recEq ans⟩⟩⟩

#print axioms budget
#print axioms window
#print axioms observed
end LTF.H6.Pieces
