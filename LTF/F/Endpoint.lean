import LTF.F.Three

/-! The three operators below are instantiated by the shape test,
the checked translation for the fixed backend, and the truth payload.
No dependency on a sibling branch is needed to check the slot order. -/
namespace LTF.F.Endpoint
open Laver.Arith
open LTF.F.Internal

variable (shape : Term 3 → Term 3 → Form 3)
  (checked : Term 3 → Term 3 → Term 3 → Form 3)
  (payload : Term 4 → Term 4 → Term 4 → Form 4)
  (trial : Form 5) (bound : Form 6)

def data : Triple where
  shape := shape (.var 2) (.var 1)
  checked := checked (.var 2) (.var 1) (.var 0)
  payload := payload (.var 3) (.var 2) (.var 0)
  trial := trial
  bound := bound

def clause (b a d : Term 3) : Form 3 :=
  .imp (.and (shape b a) (checked b a d)) (.ex (payload b.lift a.lift (.var 0)))

theorem slots :
    (data shape checked payload trial bound).rfn =
      .all (.all (.all (clause shape checked payload (.var 2) (.var 1) (.var 0)))) :=
  rfl

theorem reflect (X : Triple.Diagram)
    (rules : (data shape checked payload trial bound).Rules X)
    (supply : PA (.imp ltSentence (.all (.all (.all (.all (.ex trial))))))) :
    PA (.imp ltSentence
      (.all (.all (.all (clause shape checked payload (.var 2) (.var 1) (.var 0)))))) :=
  (data shape checked payload trial bound).uniform X rules supply

#check reflect
#print axioms slots
#print axioms reflect
end LTF.F.Endpoint
