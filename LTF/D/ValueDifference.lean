import LTF.D.ExactValue
import LTF.D.ZeroArithmetic

/-! The exact valuation of the positive difference of two powers. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (add num)
variable {n : Nat} {Γ : Context n} {x w s p : Term n}

private theorem selfDivides (t : Term n) : Proof Γ (dividesF t t) :=
  divIntro (num 1) (sym (mulOneRight t))

theorem powerDifference (h : Proof Γ (.lt x w)) (b : Proof Γ (.lt w s))
    (e : Proof Γ (.eq (add p (two x)) (two w))) : Proof Γ (valueF s x p) := by
  have lo := splitDivisor (tr (addSwap (two x) p) e)
    (selfDivides (two x)) (Projection.powerDvd h)
  let d := two (Laver.Arith.next x)
  let k := dividesF d p
  have big : Proof Γ (dividesF d (two w)) :=
    Exact.lowerPower (x := w) (selfDivides (two w)) (noReverseSucc h)
  have bad := splitDivisor (e.more k) (Proof.here k Γ) (big.more k)
  have no : Proof Γ (.neg (dividesF d (two x))) :=
    ((excludeDivisor d (two x)).closed.mp (powGrowth x (powPos _))).mp (positiveNe (powPos x))
  exact .pair (ltTrans h b) (.pair lo (.negI bad (no.more k)))

end LTF.D.Internal.Step
