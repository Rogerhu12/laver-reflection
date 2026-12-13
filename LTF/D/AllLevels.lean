import LTF.D.LowerTable

/-! Every positive level occurs under the internal unbounded-period
hypothesis. The distance from the supplied level is a PA variable. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var num add)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Projection (extension extensionProof)
open LTF.D.Internal.Step (positiveSucc lowerLevel)
variable {n : Nat} {Γ : Context n} {s x y M : Term n}

theorem levelChange (f : Proof Γ (level x)) (e : Proof Γ (.eq x y)) : Proof Γ (level y) := by
  have u := Proof.replace (level (var 0)) e
  simp only [Form.inst, levelSub, Term.sub] at u
  exact u f

def aboveLevel (x : Term n) : Form (n+1) :=
  .imp (level (Laver.Arith.next (add x.lift (var 0)))) (level (Laver.Arith.next x.lift))

theorem downDistance (x : Term n) : Proof Γ (.all (aboveLevel x)) := by
  let r := aboveLevel x
  refine .mp (.mp (.base (.induction r)) ?_) (.gen (.intro ?_))
  · simp only [r, aboveLevel, Form.inst, Form.sub, levelSub, Laver.Arith.next, Term.sub, unplug]
    exact .intro (levelChange (.here _ _) (addR (num 1) (.base (.add0 x))))
  · let t := add x.lift (var 0)
    let p := level (Laver.Arith.next (add x.lift (Laver.Arith.next (var 0))))
    have u := Proof.here p (r :: raiseCtx Γ)
    have v := levelChange u (addR (num 1) (.base (.addS x.lift (var 0))))
    have k := lowerLevel v (positiveSucc t)
    simp only [r, aboveLevel, Form.sub, levelSub, Laver.Arith.next, Term.sub, skeep]
    exact .intro (((Proof.here r (raiseCtx Γ)).more p).mp k)

theorem downTo (b : Proof Γ (.lt x s)) (f : Proof Γ (level s)) :
    Proof Γ (level (Laver.Arith.next x)) := by
  let p := Form.eq s.lift (add x.lift (Laver.Arith.next (var 0)))
  apply Proof.exE (p := p) ((Proof.base (.ldef x s)).fst.mp b)
  rw [levelLift]
  have e := tr (Proof.here p (raiseCtx Γ)) (.base (.addS x.lift (var 0)))
  have u := shiftProof f
  rw [levelLift] at u
  have k := (downDistance (Γ := p :: raiseCtx Γ) x.lift).spec (var 0)
  simp only [aboveLevel, Form.inst, Form.sub, levelSub, Term.sub, Laver.Arith.next, unplug] at k
  exact k.mp (levelChange (u.more p) e)

theorem levelFromExtension :
    Proof [] (.imp (.ex (.ex extension)) (level (Laver.Arith.next (var 0)) : Form 1)) := by
  apply Proof.intro
  apply Proof.exE (p := .ex extension) (.here _ _)
  rw [levelLift]
  apply Proof.exE (p := extension) (.here _ _)
  rw [levelLift]
  have e := Proof.here extension (raiseCtx [.ex extension, (Form.ex (.ex extension)).lift])
  have k : Proof _ (tableOK (var 1) (var 0)) := e.fst.fst
  exact downTo (x := var 2) e.snd.fst (levelIntro k)

theorem levelsProof : PA (.imp ltSentence (allLevels 0)) := by
  apply Proof.intro
  apply Proof.gen
  exact levelFromExtension.closed.mp (((extensionProof.more ltSentence).mp (.here _ _)).fresh)

end LTF.D.Internal.Exact
