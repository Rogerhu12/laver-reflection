import LTF.TOPBACK.Levels
import LTF.DESCENT.Initial
import LTF.DESCENT.Peak
import LTF.DESCENT.Soundness
import LTF.RULES.LongTrialFull

/-! Only one pair of adjacent levels and one prefix through the largest
requested index are needed. An instance is reflected with its original
internal formula, before the external soundness argument on the tape. -/
namespace LTF.TOPBACK
open LTF.A.Model
open LTF.B.ArithGraph (Entry Pair InOmega)
open LTF.TOP3
variable {M X : Type} [Ops M]
open LTF.DESCENT (World Elementary)
open LTF.B.HeadCheck (Runs)
variable [IsPA M] {d m n q u : M} {w : World M X}

open LTF.I.References (Checked)
open LTF.DESCENT (Ambient Peak Uses)

def Ready (w : World M X) (m : M) :=
  ∃ l t V W e a band, Levels w l t V W e ∧ Orbit (present w) m l e a band

namespace Ready

theorem valid (h : Ready w m) (upper : Ambient w) (low : le n m)
    (issued : Runs (B.Raw.instanceCode B.embedding) n q) : w.Valid q := by
  obtain ⟨_,_,_,_,_,_,_,levels,orbit⟩ := h
  exact levels.valid upper.insert upper.emptyRow orbit low issued

variable {Y : Type} {U : World M Y} {inc : X → Y}

theorem reflect (h : Ready U m) (upper : Ambient U) (lift : Elementary w U inc)
    (low : le n m) (issued : Runs (B.Raw.instanceCode B.embedding) n q) : w.Valid q :=
  lift.back (DESCENT.Dial.formed issued) (h.valid upper low issued)

theorem instances (h : Ready U d) (upper : Ambient U) (lift : Elementary w U inc) :
    w.Instances d := by
  intro n q i v row ok
  have use : Uses d n := ⟨q,i,v,row,ok⟩
  exact h.reflect upper lift (le_of_lt (DESCENT.usesBound use)) (DESCENT.extraProgram ok)

theorem atPeak (upper : Ambient U) (lift : Elementary w U inc)
    (supply : ∀ m, Peak d m → Ready U m) : w.Instances d := by
  rcases DESCENT.lastIndex d with none | ⟨m,h⟩
  · intro n q i v row ok
    exact (none n ⟨q,i,v,row,ok⟩).elim
  intro n q i v row ok
  exact (supply m h).reflect upper lift (h.2 n ⟨q,i,v,row,ok⟩) (DESCENT.extraProgram ok)

theorem conclusion (h : Ready U d) (upper : Ambient U) (lift : Elementary w U inc)
    (zf : w.ZF) (check : Checked d q) : w.Valid q :=
  w.sound zf (h.instances upper lift) check

end Ready

#print axioms Ready.reflect
#print axioms Ready.instances
#print axioms Ready.atPeak
#print axioms Ready.conclusion
end LTF.TOPBACK
