import LTF.RULES.LongTrialPath
import LTF.TOP3.MatrixOrdinary
import LTF.TOP3.Schedule
import LTF.TOP2.LanguageTrial

/-! Work under the original failed-supply contradiction. No extra
logical origin is needed. The actual translation and tape remain
fixed as the trial length ranges over the whole PA model. Every
scale fitting one trial uses its single written table. -/
namespace LTF.RULES.LongTrial
open Laver.Arith LTF.A.Model LTF.TOP3 LTF.TOP3.Command
open LTF.I.References LTF.F.Internal
open LTF.D.Internal.Supply (slots trial)
variable {M : Type} [Ops M] [IsPA M] {b a d q k u : M}

def Attempt (d q k u : M) :=
  ∃ η : Fin 33 → M, ∃ ok : sat η slots.checked,
    η 31 = u ∧ η 32 = k ∧ lt k (η 27) ∧
    ∃ c : Synced (actual η ok) (S (η 21)) (η 27) (S k) (η 29) (η 20),
      lt (num 1) (S (η 21)) ∧ Scenario c.toChain d q

theorem attempt (proof : Checked d q) (outer : MatrixSourceOuter.Outer q)
    (len : le d k) (tr : sat (ext u (ext k Fin.elim0)) trial) : Attempt d q k u := by
  rw [trial] at tr
  obtain ⟨η,ok,e⟩ := F.Joint.Decode.unpack 2 31 slots.checked _ tr
  have count : η 32 = k := e 1
  have verified := Command.checked η ok
  rw [count] at verified
  have pos := baseHigh _ ok
  exact ⟨η,ok,e 0,count,verified.1,verified.2,pos,
    scenario verified.2.toChain pos (lt_of_le_of_lt len verified.1) proof outer⟩

def Covered (b a d k u : M) :=
  sat (ext u (ext k (High.args b a d))) H6.r.plan.schedule.batch.cover

theorem cover {b a d : M} (bad : SatCtx (High.args b a d) I.Schedule.bad) (k : M) :
    ∃ u, Covered b a d k u :=
  (sat_ex ..).mp (soundCtx SUPPLY.Output.closedCover _ bad k)

theorem covered (h : Covered b a d k u) :
    sat (ext u (ext k Fin.elim0)) trial ∧
      ¬ sat (ext u (ext k (High.args b a d))) I.datum.hit := by
  have pair := (sat_and ..).mp ((sat_and ..).mp h).1
  exact ⟨(High.trialInputs ..).mp pair.1,pair.2⟩

/-- A concrete family of counter-readings, with the original endpoint,
its failed ordinary prefix, and arbitrarily much time after the point
at which the proof or one of its nonlogical rows is read. -/
def Counter (b a d q : M) :=
  High.Source b a q ∧ Checked d q ∧ Age.Matrix.Rejected q ∧
  (∀ k, le d k → ∃ u, Covered b a d k u ∧
    ¬ sat (ext u (ext k (High.args b a d))) I.datum.hit ∧ Attempt d q k u) ∧
  (∀ k u, le d k → sat (ext u (ext k Fin.elim0)) trial → Attempt d q k u)

theorem counter (bad : SatCtx (High.args b a d) I.Schedule.bad) :
    ∃ q, Counter b a d q := by
  have host : High.Host (High.args b a d) :=
    ⟨bad _ (.tail _ (.head _)),cover bad _⟩
  obtain ⟨q,src,proof⟩ := (High.accepted_iff ..).mp host.1
  have outer := MatrixSourceOuter.source src
  refine ⟨q,src,proof,Age.Matrix.fromSource host src,?_,
    fun _ _ len tr => attempt proof outer len tr⟩
  intro k len
  obtain ⟨u,h⟩ := cover bad k
  obtain ⟨tr,miss⟩ := covered h
  exact ⟨u,h,miss,attempt proof outer len tr⟩

/-- This reduction targets the unchanged PA formula of the lower
implication. The bad model supplies all failed trials simultaneously.
There is no claim that the selected context alone supplies them. -/
theorem implementationLower
    (close : ∀ {M : Type} [Ops M] [IsPA M] (b a d q : M),
      sat (Fin.elim0 : Fin 0 → M) ltSentence →
      sat (High.args b a d) I.datum.fails → Counter b a d q → False) :
    PA (.imp ltSentence I.reflection) := by
  rw [← I.sameSentence]
  apply I.datum.lower H6.Pieces.supplied
  apply I.consequence
  intro N _ _ ρ ctx fail
  have same : ρ = High.args (ρ 2) (ρ 1) (ρ 0) := by
    funext i
    match i with
    | 0 | 1 | 2 => rfl
  have accepted : sat ρ I.datum.accepted := ctx _ (.head _)
  have ltH : sat ρ ltSentence.lift.lift.lift := ctx _ (.tail _ (.head _))
  rw [same] at accepted ltH fail
  unfold High.args at ltH
  rw [sat_lift,sat_lift,sat_lift] at ltH
  have nil : SatCtx (High.args (ρ 2) (ρ 1) (ρ 0)) [] := fun _ j => (List.not_mem_nil j).elim
  obtain ⟨q,c⟩ := counter ((nil.cons accepted).cons fail)
  exact close _ _ _ q ltH fail c

#check counter
#check implementationLower
#print axioms attempt
#print axioms counter
#print axioms implementationLower
end LTF.RULES.LongTrial
