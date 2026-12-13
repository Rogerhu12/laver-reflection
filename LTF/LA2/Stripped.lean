import LTF.LA2.Suffix

namespace LTF.LA2
open Laver.Arith
open LTF.A.Model
open LTF.B.HeadCheck (Head row one numCons nonzero checkedHead)
open LTF.Endpoint
open LTF.I.Lines (suffix valid active)

set_option maxRecDepth 4096

private theorem selfAt (f : Form 7) (test : Proof [] (.imp endsInRefl (f.inst (.num tape)))) :
    Proof [] (.imp (.eq (.var 3) (.num tape) : Form 6) (.ex f)) := by
  apply I.consequence
  intro N o a σ _
  rw [sat,sat,sat_ex]
  intro h
  have last : sat σ endsInRefl := by
    rw [endsInRefl,sat_inst,suffixAt]
    exact ⟨num 0,drops_zero.mpr h.symm⟩
  exact ⟨num tape,(sat_inst ..).mp (sound test σ last)⟩

/-- The stripped sequent with just the prior is refuted in PA. -/
private theorem someAt (f : Form 7)
    (test : Proof [] (.imp (.eq (.var 3) (.num tape) : Form 6) (.ex f))) :
    Proof [] (.ex (.ex (.ex (.ex (.ex (.ex (.ex f))))))) := by
  apply I.consequence
  intro N o a σ _
  let z : N := num 0
  simp only [sat_ex]
  let η := ext z (ext z (ext z (ext (num tape) (ext z (ext z σ)))))
  obtain ⟨t,ht⟩ := (sat_ex ..).mp (sound test η rfl)
  exact ⟨z,z,num tape,z,z,z,t,ht⟩

theorem sameTape : Proof [] (.imp (.eq (.var 3) (.num tape) : Form 6) (.ex failure)) :=
  selfAt failure terminalFailure

theorem existsFailure :
    Proof [] (.ex (.ex (.ex (.ex (.ex (.ex (.ex failure))))))) :=
  someAt failure sameTape

#print axioms existsFailure
end LTF.LA2
