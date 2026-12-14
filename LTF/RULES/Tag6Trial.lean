import LTF.RULES.Tag6Accepted
import LTF.A.GroundRFN

/-! The accepted padded example is not an Origin countermodel.
Its arithmetic conclusion has an empty witness prefix, so every real
trial already hits.  This proof uses no Free reading and no Origin. -/
namespace LTF.RULES.Tag6Trial
open Laver.Arith
open LTF.A.Model LTF.H6
open LTF.F.Internal
variable {M : Type} [Ops M] [IsPA M]

/-- This matrix does not use its ambient variables. Keeping the
scope explicit avoids reducing the coded list length by conversion. -/
private def sourceAt (n : Nat) : A.Block n :=
  ⟨0,.imp .bot (.imp .bot .bot)⟩

private theorem sourceAtCode (n : Nat) :
    (sourceAt n).code = Tag6Accepted.source.code := by
  simp only [sourceAt,Tag6Accepted.source,A.Block.code,A.Bd.code]

/-- Apply ground completeness while all numerical arguments remain
symbolic; the concrete formula code is never evaluated. -/
private theorem fromWitness (b a z : Nat) (witness : A.Outer.Witness b a z) :
    PA (A.Outer.payload (.num b) (.num a) (.num z)) :=
  (A.Outer.payload_ground_iff (.num b) (.num a) (.num z)).mpr witness

theorem payloadZero :
    PA (A.Outer.payload (.num Tag6Accepted.source.code) (.num 0) (.num 0)) := by
  have witness : A.Outer.Witness Tag6Accepted.source.code 0 0 := by
    refine ⟨sourceAt (A.Code.length 0),sourceAtCode _,Fin.elim0,?_,?_⟩
    · exact A.code_readEnv 0
    · change False → False → False
      exact fun first _ => first
  exact fromWitness Tag6Accepted.source.code 0 0 witness

theorem payloadAt {n : Nat} (ρ : Fin n → M) (b a z : Term n)
    (form : val ρ b = num Tag6Accepted.source.code)
    (arguments : val ρ a = num 0) (empty : val ρ z = num 0) :
    sat ρ (A.Outer.payload b a z) := by
  rw [A.Outer.payload,I.Lines.ternary,form,arguments,empty]
  have actual := sound payloadZero (M := M) Fin.elim0
  rw [A.Outer.payload,I.Lines.ternary] at actual
  exact actual

/-- No acceptance, selected values, or checker premise is used.
The actual trial only supplies its real head for witnessBound. -/
theorem hit {ρ : Fin 5 → M}
    (form : ρ 4 = num Tag6Accepted.source.code) (arguments : ρ 3 = num 0)
    (trial : sat ρ I.datum.trial) : sat ρ I.datum.hit := by
  have level := sound I.Trial.hasLevel ρ trial
  simp only [I.Trial.header,I.Trial.level,sat_ex,sat_and] at level
  obtain ⟨s,⟨tail,shape⟩,_⟩ := level
  change ρ 0 = pair s tail at shape
  rw [Triple.hit,sat_ex]
  refine ⟨num 0,(sat_and ..).mpr ⟨?_,?_⟩⟩
  · change sat (ext (num 0) ρ) I.witnessBound
    simp only [I.witnessBound,sat_ex,sat_and]
    refine ⟨s,tail,num 0,num Tag6Accepted.source.body.code,?_,?_,?_⟩
    · exact shape
    · exact form.trans (num_pair 0 Tag6Accepted.source.body.code)
    · intro j less
      exact (not_lt_zero j less).elim
  · rw [I.slots,I.payload_slots]
    exact payloadAt (ext (num 0) ρ) (.var 5) (.var 4) (.var 0)
      form arguments rfl

/-- The remaining finalAt assumption of Tag6Accepted.countercontext
is itself impossible at these exact arithmetic input coordinates. -/
theorem noFinal {ρ : Fin 5 → M}
    (form : ρ 4 = num Tag6Accepted.source.code) (arguments : ρ 3 = num 0) :
    ¬ sat ρ (I.datum.finalAt (Time.diagram r.plan)) := by
  intro finalTrial
  have project : Proof [I.datum.finalAt (Time.diagram r.plan)]
      (.and I.datum.trial (.neg I.datum.hit)) :=
    (Proof.here (I.datum.finalAt (Time.diagram r.plan)) []).snd.fst
  have actual := sound (Proof.intro project) ρ finalTrial
  have tested := (sat_and ..).mp actual
  exact tested.2 (hit form arguments tested.1)

theorem noLocal {ρ : Fin 6 → M}
    (form : ρ 5 = num Tag6Accepted.source.code) (arguments : ρ 4 = num 0) :
    ¬ SatCtx ρ (Time.localCtx r.plan) := by
  intro ctx
  have finalTrial := soundCtx (Time.finalAt r.plan) ρ ctx
  rw [Form.lift,sat_sub] at finalTrial
  let old : Fin 5 → M := fun i => ρ i.succ
  exact noFinal (ρ := old) form arguments finalTrial

#print axioms payloadZero
#print axioms hit
#print axioms noFinal
#print axioms noLocal
end LTF.RULES.Tag6Trial
