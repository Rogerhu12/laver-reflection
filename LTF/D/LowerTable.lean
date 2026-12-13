import LTF.D.GraphCode
import LTF.D.GraphFirst
import LTF.D.GraphDistrib
import LTF.D.StrictOrbit

/-! From a certificate at level s+1 construct a bounded certificate at
level s, provided s is positive. This uses the row-major base h+1 code. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (var num add mul pow)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Exact (level levelLift levelIntro)
open LTF.D.Internal.Coordinates (withWitness)
variable {n : Nat} {Γ : Context n} {h M N s t : Term n}

theorem graphSmall (g : Proof Γ (graph h M N)) : Proof Γ (smallF h N).toForm := by
  let a := Form.lt (var 0) h.lift
  let b := Form.lt (var 0) h.lift.lift
  let p := selected h.lift.lift.lift M.lift.lift.lift N.lift.lift.lift (var 2) (var 1) (var 0)
  have u := (shiftGraph ((shiftGraph g).more a)).more b
  have r := (shiftLess (Proof.here a (raiseCtx Γ))).more b
  have v := graphAt u r (Proof.here b _)
  have k := Proof.here p (raiseCtx (b :: raiseCtx (a :: raiseCtx Γ)))
  exact .gen (.intro (.gen (.intro (withWitness v (.pair k.fst k.snd.snd)))))

theorem graphValid (g : Proof Γ (graph h M N)) (f : Proof Γ (valid (add h h) M))
    (hh : Proof Γ (.lt (num 1) h)) (mid : Proof Γ (.eq (add h h) (two t))) :
    Proof Γ (valid h N) :=
  .pair (graphSmall g) (.pair (graphFirst g f hh mid) (graphDistrib g f hh))

theorem validAtSum (f : Proof Γ (tableOK (Laver.Arith.next s) M)) :
    Proof Γ (valid (add (two s) (two s)) M) := by
  have k := Proof.replace (valid (var 0) M.lift) (sym (twicePow s (Γ := Γ)))
  simp only [Form.inst, validSub, Term.sub, unplug] at k
  exact k f.snd.snd.snd

theorem lowerTable (f : Proof Γ (tableOK (Laver.Arith.next s) M))
    (hs : Proof Γ (.lt (num 0) s)) : Proof Γ (level s) := by
  have hh : Proof Γ (.lt (num 1) (two s)) :=
    leftLt (sym (.base (.pow0 (num 2)))) (Projection.powerLt hs)
  have u := validAtSum f
  let h := two s.lift
  let p := Form.and (.lt (var 0) (pow (Laver.Arith.next h) (mul h h)))
    (graph h M.lift (var 0))
  apply withWitness (p := p) (graphCode u hh)
  have k := Proof.here p (raiseCtx Γ)
  have r := (shiftLess hh).more p
  have z := graphValid k.snd ((validLift u).more p) r (twicePow s.lift)
  exact .pair ((shiftLess hs).more p) (.pair r (.pair k.fst z))

theorem lowerLevel (f : Proof Γ (level (Laver.Arith.next s)))
    (hs : Proof Γ (.lt (num 0) s)) : Proof Γ (level s) := by
  let p := tableOK (Laver.Arith.next s.lift) (var 0)
  apply Proof.exE (p := p) f
  rw [levelLift]
  exact lowerTable (Proof.here p (raiseCtx Γ)) ((shiftLess hs).more p)

def lowerSentence : Form 0 :=
  .all (.imp (.lt (num 0) (var 0)) (.imp (level (Laver.Arith.next (var 0))) (level (var 0))))

theorem lowerProof : PA lowerSentence :=
  .gen (.intro (.intro (lowerLevel (Proof.here _ _) ((Proof.here _ _).more _))))

end LTF.D.Internal.Step
