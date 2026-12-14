import LTF.RULES.MatrixAliases

/-! The fixed pairing line and the exact short Boolean ranks used
to choose its inner universal.  The cost is below the depth of the
existing existential code, hence below the unchanged profile budget. -/
namespace LTF.RULES.MatrixPairSyntax
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
variable {M : Type} [Ops M] [IsPA M] {i j k r d p a b c : M}

def either (a b : M) := arrow (opposite a) b
def both (a b : M) := opposite (arrow a (opposite b))
def member (r k : M) := LTF.H.pack 1 [r,k]
def body (i j k r : M) :=
  both (arrow (member r k) (either (equal r i) (equal r j)))
    (arrow (either (equal r i) (equal r j)) (member r k))
def inner (i j k r : M) := quant r (body i j k r)
def witness (i j k r : M) := opposite (quant k (opposite (inner i j k r)))
def formula (i j k r : M) := quant i (quant j (witness i j k r))
noncomputable def cost (i j k r : M) := add (num 1) (add (depth (inner i j k r)) (num 1))

private theorem flipBound (h : Small p a) : Small p (opposite a) := by
  have e := Rank.oppositeAt a
  exact ⟨by rw [e.1]; exact h.2,by rw [e.2]; exact h.1⟩

private theorem arrowBound (h : Small p a) (g : Small p b) : Small p (arrow a b) :=
  ⟨(Rank.arrowAt a b).1.high h.2 g.1,(Rank.arrowAt a b).2.high h.1 g.2⟩

theorem bodyBound : Small (num 1) (body i j k r) := by
  have one : le (S (num 0 : M)) (num 1) := by rw [numeral 0]; exact le_refl _
  have a : Small (num 1) (member r k) :=
    MatrixNumeralRead.leafSmall one (notNode (by decide : 1 < 2) r k)
  have b := MatrixNumeralRead.leafSmall one (notNode (by decide : 0 < 2) r i)
  have c := MatrixNumeralRead.leafSmall one (notNode (by decide : 0 < 2) r j)
  have e : Small (num 1) (either (equal r i) (equal r j)) := arrowBound (flipBound b) c
  exact flipBound (arrowBound (arrowBound a e) (flipBound (arrowBound e a)))

theorem innerSpare (three : le (num 3) p) : Spare p (inner i j k r) := by
  have small := (bodyBound (i := i) (j := j) (k := k) (r := r)).2
  have twoSteps : le (S (S (Rank.no (body i j k r)))) p := by
    have bound := Wire.succMono (Wire.succMono small)
    have three' : le (S (S (num 1))) p := by
      rw [← numeral 1,← numeral 2]
      exact three
    exact le_trans bound three'
  have oneStep := le_trans (le_of_lt (lt_succ_self _)) twoSteps
  exact ⟨by rw [inner,(Rank.universalAt ..).1]; exact twoSteps,
    by rw [inner,(Rank.universalAt ..).2]; exact oneStep⟩

theorem costFits (low : lt (witness i j k r) d) : le (cost i j k r) (stages d) := by
  apply le_trans (y := depth (witness i j k r)) ?_ (depthFits low)
  rw [witness,depthNeg,depthAll,depthNeg,cost,numeral 0,succ_add,zero_add,add_succ,add_zero]
  exact le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))

theorem literal : (num LTF.B.ZAx.pair.form.code : M) =
    formula (num 0) (num 1) (num 2) (num 3) :=
  H6.Literal.pairLabelCode

#print axioms innerSpare
#print axioms costFits
#print axioms literal
end LTF.RULES.MatrixPairSyntax
