import LTF.DESCENT.ReadLaws

/-! One finite certificate for number names and for the truth
values of internal arithmetic questions on those names. -/
namespace LTF.DESCENT.Readout
open LTF.A.Model
open LTF.RULES.LongTrial
open LTF.RULES.LongTrial.Number
variable {M : Type} [Ops M] [IsPA M]

structure Sample (k : M) (E R F : M → M → Prop) (u : M) : Prop where
  block : ∀ i, lt i k → (R i Number.block ↔ ∃ n, J u i n)
  unique : ∀ i, lt i k → ∀ n m, J u i n → J u i m → n = m
  zero : lt origin k → J u origin (num 0)
  succ : ∀ i, lt i k → lt (nextSlot i) k → ∀ n, J u i n → J u (nextSlot i) (S n)
  act : ∀ t i j, lt i k → lt j k → lt (witness (op t i j)) k →
    ∀ n m z, J u i n → J u j m → Act t n m z → J u (witness (op t i j)) z
  eq : ∀ i j, lt i k → lt j k → ∀ n m, J u i n → J u j m → (E i j ↔ n = m)
  below : ∀ i j, lt i k → lt j k → ∀ m, J u j m → (R i j ↔ ∃ n, J u i n ∧ lt n m)
  truth : ∀ c e, lt c k → lt e k → ∀ a, Tuple (J u) e a → (F c e ↔ Holds c a)
  find : ∀ t x c e, (t = num 3 ∨ t = num 4) →
    lt x k → lt c k → lt e k → lt (witness (seek t x c e)) k →
    ∀ a v, Tuple (J u) e a → J u x v → (∃ i, lt i v ∧ Mode t c (pair i a)) →
    R (witness (seek t x c e)) x ∧
      ∃ j, lt j v ∧ J u (witness (seek t x c e)) j ∧ Mode t c (pair j a)

end LTF.DESCENT.Readout
