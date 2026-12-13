import LTF.H6.ToFree
import LTF.H6.FreeInterpretation

/-!
# The promotion proof in PA

A single pair of assertion masks works simultaneously at all visits
of the input diagram. The old mask may make either decision at a
quantifier and may omit every formula outside its support.
-/
namespace LTF.H6.Free
open Laver.Arith LTF.A.Model
open Choice (bitF sat_bitF negativeT val_negative)
variable {n : Nat}

def agreesF (p s yes no c e : Term n) : Form n :=
  .imp (bitF p c e)
    (.and (.imp (bitF s c e) (forcesF yes no c e true))
      (.imp (.neg (bitF s c e)) (forcesF yes no c e false)))

def promotedF (w : Form 4) (h b p s : Term n) : Form n :=
  .ex (.ex (.and (maskF w h.lift.lift b.lift.lift (.var 1) (.var 0))
    (.all (.all (agreesF p.lift.lift.lift.lift s.lift.lift.lift.lift
      (.var 3) (.var 2) (.var 1) (.var 0))))))

theorem promotePA (w : Form 4) (h b p s : Term n) :
    Proof [] (.imp (Choice.maskF w h b p s) (promotedF w h b p s)) := by
  apply I.consequence
  intro N _ _ ρ _
  rw [sat,Choice.sat_mask]
  intro old
  obtain ⟨yes,no,tr⟩ := trimLeaves (val ρ p) (val ρ s)
  simp only [promotedF,agreesF,sat_ex,sat_and,sat_mask,sat,sat_bitF,
    sat_forcesTrue,sat_forcesFalse,val_lift,val]
  exact ⟨yes,no,promote old tr,fun _ _ seen =>
    ⟨forcedTrue old tr seen,forcedFalse old tr seen⟩⟩

theorem ofChoicePA (w : Form 4) (h c e : Term n) :
    Proof [] (.imp (Choice.positiveF w h c e) (positiveF w h c e)) := by
  apply I.consequence
  intro N _ _ ρ _
  rw [sat,Choice.sat_positive,sat_positive]
  exact ofChoice

theorem ofNegativePA (w : Form 4) (h c e : Term n) :
    Proof [] (.imp (Choice.positiveF w h (negativeT c) e) (negF w h c e)) := by
  apply I.consequence
  intro N _ _ ρ _
  rw [sat,Choice.sat_positive,sat_neg,val_negative]
  exact fun g => ofNegative (Choice.negIff.mp g)

theorem ofValidPA (w : Form 4) (h c : Term n) :
    Proof [] (.imp (Choice.validF w h c) (validF w h c)) := by
  apply I.consequence
  intro N _ _ ρ _
  rw [sat,Choice.sat_valid,sat_valid]
  exact ofValid

theorem ofHoldsPA (w : Form 4) (h c : LaverReflection.T) (n : Nat) :
    Proof [] (.imp (Choice.holds h w c n) (holds h w c n)) :=
  ofValidPA w (h n) (c n)

#print axioms promotePA
#print axioms ofChoicePA
#print axioms ofNegativePA
#print axioms ofValidPA
end LTF.H6.Free
