import LTF.D.BaseOrbit

/-! Choose a height uniformly in PA. The last two readings and the
transition between them are recovered from the very same orbit code. -/
namespace LTF.D.Internal.Path

open Laver.Arith
open Laver.Arith.Term (num var add)
open LTF.D.Internal.Block
open LTF.D.Internal.Supply (tableOK orbit radix)

variable {n : Nat} {Γ : Context n} {k s M B i H : Term n}

def penultimate (k : Term n) := add k (num 5)
def height (k : Term n) := Laver.Arith.next (penultimate k)

def bounds (k : Term n) :=
  Form.and (.lt (num 5) (height k)) (.and (.lt k (height k))
    (.eq (Laver.Arith.next (penultimate k)) (height k)))

theorem heightBounds (k : Term n) : Proof Γ (bounds k) := by
  have l := underSum (Γ := Γ) k (selfNext (num 5))
  have t := underSum (Γ := Γ) (num 5) (selfNext k)
  have r := rightLt t (addR (num 1) (addSwap (num 5) k))
  exact .pair l (.pair r (.refl _))

theorem transitionAt (r : Proof Γ (walk s B s M H)) (b : Proof Γ (.lt i H)) :
    Proof Γ (hop s B s M i) := by
  have v := specializeBelow r.snd b
  simp only [Form.inst, hopSub, Term.sub, unplug] at v
  exact v

def baseData (k s M B : Term n) : Form n :=
  .and (bounds k) (.and (.lt B (radix s (height k)))
    (.and (orbit (height k) s M B) (hop s B s M (penultimate k))))

theorem fromLast {x : Term n}
    (r : Proof Γ (route s s M (height k) B x)) :
    Proof Γ (baseData k s M B) :=
  .pair (heightBounds k) (.pair r.fst (.pair r.snd.fst
    (transitionAt r.snd.fst (selfNext (penultimate k)))))

theorem dataLift (k s M B : Term n) :
    (baseData k s M B).lift = baseData k.lift s.lift M.lift B.lift := by
  unfold baseData
  rw [← orbitEq, ← orbitEq]
  simp only [bounds, height, penultimate, radix, Form.lift, Form.and, Form.sub, walkSub,
    hopSub, Term.sub, shiftEq, Laver.Arith.next] <;> rfl

theorem fromEnds (h : Proof Γ (ends s s M (height k) B)) : Proof Γ (baseData k s M B) := by
  apply Proof.exE h
  rw [dataLift]
  exact fromLast (x := var 0) (.here _ _)

def startData (k s M : Term n) : Form n :=
  .and (tableOK s M) (.ex (baseData k.lift s.lift M.lift (var 0)))

theorem chooseBase (k s M : Term n) :
    Proof [] (.imp (stage (height k) s M) (startData k s M)) := by
  have h := Proof.here (stage (height k) s M) []
  have a := specializeStage h (noSelf s)
  have b : Proof [] (.imp (ends s.lift s.lift M.lift (height k.lift) (var 0))
      (baseData k.lift s.lift M.lift (var 0))) :=
    .intro (fromEnds (.here _ _))
  exact .intro (.pair h.fst ((mapEx b).closed.mp a))

def coordinateSentence : Form 0 :=
  .imp ltSentence (.all (.ex (.ex (startData (var 2) (var 1) (var 0)))))

theorem coordinateProof : PA coordinateSentence := by
  apply Proof.intro
  apply Proof.gen
  have step : Proof (raiseCtx [ltSentence]) (reachable (height (var 0))) := by
    let a := height (var 0 : Term 1)
    have f := (shiftProof ((proof.more ltSentence).mp (.here _ _))).spec a
    change Proof (raiseCtx [ltSentence]) (((reachable (var 0 : Term 1)).sub
      (Sub.shift 0).up).inst a) at f
    rw [Form.inst, Supply.composed, reachableSub] at f
    exact f
  exact (mapEx (mapEx (chooseBase (var 2) (var 1) (var 0) (n := 3)))).closed.mp step

end LTF.D.Internal.Path
