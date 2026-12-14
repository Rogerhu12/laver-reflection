import LTF.C.Complete
import LTF.PERIOD.Audit

/-! Exercise the original upper consumer with the closed geometric tape
and the closed arithmetic readout supplied on main. -/
namespace LTF.C.Hilbert.C2.Closed

def upper : B.UpperInput :=
  Direct.withTail segment LTF.PERIOD.readout

theorem checkedUpper :
    B.check .zf upper.tape (B.X.upper B.embedding B.sigmaHat) = true :=
  upper.correct

theorem pureUpper : B.uses upper.tape = [] :=
  B.pure_uses (B.check_iff.mp checkedUpper).1

theorem upperConsumer :
    upper = Direct.withTail segment LTF.PERIOD.readout := rfl

theorem consume :
    Laver.Arith.PA (.imp I.reflection Laver.Arith.ltSentence) :=
  I.upperFromZF (show I.FixedProof from ⟨upper⟩)

#check upper
#check consume
#print axioms upper
#print axioms checkedUpper
#print axioms pureUpper
#print axioms consume
end LTF.C.Hilbert.C2.Closed
