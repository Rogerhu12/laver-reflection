import LTF.TOPQUOT.Digits
import LTF.RULES.TrialDigitAsk
import LTF.TOP2.BranchPrefix

namespace LTF.DESCENT.Readout
open LTF.A.Model LTF.TOPQUOT LTF.RULES.LongTrial.Number
variable {M : Type} [Ops M] [IsPA M] {D : Table M}

def J (u i n : M) := bit u (pair i n)

/-- Only finitely many names are compared at once.  Values in a certificate
may change when the cutoff grows. -/
structure Laws {D : Table M} (A : D.Arithmetic) where
  U : M → M → Prop
  F : M → M → Prop
  uDef : Definable₂ U
  fDef : Definable₂ F
  late : TOP2.Branch.Late U
  total : ∀ k u, U k u → ∀ i, lt i k → D.R i A.block → ∃ n, J u i n
  unique : ∀ k u, U k u → ∀ i, lt i k → D.R i A.block → ∀ n m, J u i n → J u i m → n = m
  zero : ∀ k u, U k u → lt A.zero k → J u A.zero (num 0)
  succ : ∀ k u, U k u → ∀ i, lt i k → lt (A.succ i) k → D.R i A.block →
    ∀ n, J u i n → J u (A.succ i) (S n)
  plus : ∀ k u, U k u → ∀ i j, lt i k → lt j k → lt (A.add i j) k →
    D.R i A.block → D.R j A.block → ∀ n m, J u i n → J u j m → J u (A.add i j) (add n m)
  times : ∀ k u, U k u → ∀ i j, lt i k → lt j k → lt (A.mul i j) k →
    D.R i A.block → D.R j A.block → ∀ n m, J u i n → J u j m → J u (A.mul i j) (mul n m)
  power : ∀ k u, U k u → ∀ i j, lt i k → lt j k → lt (A.pow i j) k →
    D.R i A.block → D.R j A.block → ∀ n m, J u i n → J u j m → J u (A.pow i j) (pow n m)
  compare : ∀ k u, U k u → ∀ i j, lt i k → lt j k → D.R i A.block → D.R j A.block →
    ∀ n m, J u i n → J u j m → (D.E i j ↔ n = m) ∧ (D.R i j ↔ lt n m)
  truth : ∀ k u, U k u → ∀ c e, lt c k → lt e k → ∀ a, Tuple (J u) e a →
    (∃ d, Drops e d (num 0) ∧ ∀ i, lt i d → ∀ x, Gets e i x → D.R x A.block) → (F c e ↔ Holds c a)
  find : ∀ k u, U k u → ∀ t x c e, (t = num 3 ∨ t = num 4) →
    lt x k → lt c k → lt e k → lt (witness (seek t x c e)) k → D.R x A.block →
    ∀ a v, Tuple (J u) e a → J u x v → (∃ i, lt i v ∧ Mode t c (pair i a)) →
    D.R (witness (seek t x c e)) x ∧
      ∃ j, lt j v ∧ J u (witness (seek t x c e)) j ∧ Mode t c (pair j a)

end LTF.DESCENT.Readout
