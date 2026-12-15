import LTF.DESCENT.TrialPay
import LTF.DESCENT.TrialClauses

/-! The finite diagram on arbitrary internal formula and assignment
codes. No well-formedness or term translation occurs in the four
Tarski clauses. At an unbounded sequence of cutoffs, the designated
negative instance has a fixed address independent of the trial. -/
namespace LTF.DESCENT.Trial
open LTF.A.Model LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Diagonal (Lookup existsLookup unique)
open LTF.H6.Assignment (Change dpLookup)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l d b e a f i j u v x y r n k q c m : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Env.Finite P b}
variable {w z : Scene L p d}
open LTF.LA2.Checker (quant)
open LTF.TOP2
variable {A : M → Sign (frame L p d)}
variable {atom : M → M → Prop}

open LTF.LA2.Checker (opposite arrow equal)
variable {endPt : Scene L p d} {hd : lt d H}
    (Sg : Score atom v hd k n u w z endPt)

namespace Score
include Sg

theorem flip : Flip k (bit u) := by
  intro q e parent body
  rw [Sg.pos parent,Sg.neg body,Sg.good.flip hd (lowCode parent Sg.room)]

theorem implication : Imp k (bit u) := by
  intro q c e parent first second
  let A := tests L (Env.slots p d) v hd
  have h := Sg.good.implication hd (lowCode parent Sg.room)
  constructor
  · intro hp ha
    apply Classical.byContradiction
    intro hb
    exact Reject.clash h ⟨(Sg.pos first).mp ha,(Sg.neg second).mp hb⟩ ((Sg.pos parent).mp hp)
  intro rule
  apply (Sg.pos parent).mpr
  by_cases hit : bit u (pair q e)
  · exact Reject.now (P := (A c).pos) h
      (fun {_} pos bad => (A c).reject.clash pos bad.2)
      (atStep e Sg.step) ((Sg.beforePos second).mp (rule hit))
  exact Reject.now (P := (A q).neg) h
    (fun {_} neg bad => (A q).reject.clash bad.1 neg)
    (atStep e Sg.step) ((Sg.beforeNeg first).mp hit)

theorem every : Every k (bit u) := by
  intro i q e f x parent body edit hit
  apply Classical.byContradiction
  intro bad
  have l := fitHere body Sg.room i x edit.1
  have same := changed z (fitHere parent Sg.room) l edit
  obtain ⟨_,r⟩ := Sg.good.universal (x := i) (a := q) hd (lowCode parent Sg.room)
  exact r.rejects.clash ((r.read trivial).mpr ⟨_,same,trivial,(Sg.neg body).mp bad⟩)
    ((Sg.pos parent).mp hit)

theorem witness : Witness k (bit u) := by
  intro i q e f parent body edit miss
  obtain ⟨y,r,bad⟩ := askBinder.mp ((Sg.signs.installed _ parent).mp miss)
  have l := lt_of_lt_of_le (freshIncreases parent) Sg.room
  rw [sameChange z (fitHere parent Sg.room) l r edit] at bad
  exact (Sg.neg body).mpr bad

theorem logical : Logical k (bit u) :=
  ⟨Sg.flip,Sg.implication,Sg.every,Sg.witness⟩

end Score

#print axioms Score.logical
end LTF.DESCENT.Trial
