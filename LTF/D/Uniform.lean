import LTF.D.Action
import LTF.D.Instance

/-! All first-row actions below a prescribed cut in one table.
The slot ordering places the table and level outside the universal index. -/
namespace LTF.D.Internal

open Laver.Arith
open Laver.Arith.Term (var num add)
open LTF.D.Internal.Supply (instantiate tableOK)

variable {n : Nat} {Γ : Context n}

theorem powGap (a b : Term n) : Proof [] (.imp (.lt a b)
    (.neg (.lt (two b) (two (Laver.Arith.next a))))) := by
  apply Proof.intro
  refine Proof.exE (Proof.mp (Proof.fst (Proof.base (.ldef a b))) (.here _ _)) ?_
  simp only [Form.lift, Form.sub, shiftEq, two, Laver.Arith.next, Term.lift]
  have e := Proof.here (.eq b.lift (add a.lift (Laver.Arith.next (var 0))))
    (raiseCtx [.lt a b])
  have h := twoEq (tr e (tr (.base (.addS a.lift (var 0))) (sym (succAdd a.lift (var 0)))))
  exact .negI (leftLt (sym (h.more _)) (.here _ _)) (powNotLt _ _)

theorem shorten (x y : Term n) (R : Form (n+1)) :
    Proof [] (.imp (.neg (.lt y x)) (.imp (below y R) (below x R))) := by
  let h := Form.neg (.lt y x)
  apply Proof.intro
  apply Proof.intro
  apply Proof.gen
  apply Proof.intro
  have le : Proof (raiseCtx [below y R,h]) h.lift :=
    .hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [h, Form.lift, Form.sub, shiftEq] at le
  have k := (Proof.here (below y R) [h]).fresh
  exact .mp (k.more _) (ltOfNotGt (.here _ _) (le.more _))

/-- An entry of an already chosen table at the smaller threshold. -/
def lowerCert (i k s M : Term n) : Form n :=
  .imp (certF k s M).toForm (.imp (.lt i k) (atNext i s M))

theorem narrowCert (i k s M : Term n) : Proof [] (lowerCert i k s M) := by
  let c := (certF k s M).toForm
  let a := Form.lt i k
  let cut := two (Laver.Arith.next i)
  let d := two s
  let R : Form (n+1) := .imp (.lt (num 0) (var 0))
    (.neg (cellF d.lift M.lift (num 1) (var 0) (num 0)).toForm)
  have h := (Proof.here c []).more a
  have le : Proof [a,c] (.neg (.lt (two k) cut)) :=
    (powGap i k).closed.mp (.here _ _)
  have dim : Proof [a,c] (.neg (.lt d cut)) := by
    apply Proof.negI (q := .lt d (two k))
    · exact ltOfNotGt (.here _ _) (le.more _)
    · exact h.snd.snd.snd.fst.more _
  have tests : Proof [a,c] (below cut R) :=
    ((shorten cut (two k) R).closed.mp le).mp h.snd.snd.snd.snd
  exact .intro (.intro (.pair h.fst (.pair h.snd.fst
    (.pair h.snd.snd.fst (.pair dim tests)))))

theorem actNext : Proof [] (.imp (atNext (var 2) (var 1) (var 0) : Form 3)
    (actsAt (var 2) (var 1) (var 0))) :=
  (powerTest.chain entryStep).chain realizeEntry

def rearrange : Laver.Arith.Sub 3 4 := fun i =>
  if i.val = 2 then var 0 else if i.val = 1 then var 2 else var 1

theorem selected : Proof [] (.imp (atNext (var 0) (var 2) (var 1) : Form 4)
    (actsAt (var 0) (var 2) (var 1))) :=
  instantiate actNext rearrange

def rowSegment (k s M : Term n) : Form n :=
  .and (tableOK s M) (below k
    (.ex (actionF s.lift.lift M.lift.lift (num 1) (var 1) (var 0))))

/-- Require a positive index bound so the segment contains index zero.
The certificate threshold here is k+1. -/
theorem segmentStep : Proof [] (.imp (atNext (var 2) (var 1) (var 0) : Form 3)
    (rowSegment (Laver.Arith.next (var 2)) (var 1) (var 0))) := by
  let c : Form 3 := atNext (var 2) (var 1) (var 0)
  have h := Proof.here c []
  have ok := (actNext.closed.mp h).fst
  apply Proof.intro
  refine .pair ok ?_
  apply Proof.gen
  apply Proof.intro
  have k : Proof (raiseCtx [c])
      (certF (Laver.Arith.next (var 3)) (var 2) (var 1)).toForm := .here _ _
  have m := narrowCert (n:=4) (var 0) (Laver.Arith.next (var 3)) (var 2) (var 1)
  have a := m.closed.mp k
  exact (selected.closed.mp ((a.more _).mp (.here _ _))).snd

def segmentSentence : Form 0 :=
  .imp ltSentence (.all (.ex (.ex (rowSegment (Laver.Arith.next (var 2)) (var 1) (var 0)))))

theorem ltSegment : PA segmentSentence := by
  apply Proof.intro
  apply Proof.gen
  have h : Proof [ltSentence.lift] (.all (.ex (.ex
      (certF (var 2) (var 1) (var 0)).toForm))) := .here _ _
  exact (mapEx (mapEx segmentStep)).closed.mp (h.spec (Laver.Arith.next (var 0)))

end LTF.D.Internal
