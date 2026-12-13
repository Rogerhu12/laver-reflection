import LTF.B.Embedding
import LTF.B.Numeric
import LT.Reflection

namespace LTF.B
open Laver.Arith

def TE := Theory.te embedding
def Prf_TE (p q : Nat) := Prf TE p q
def sigmaCode (k : Nat) := (translatePlug sigma k).code
abbrev UpperInput := CInput embedding sigmaHat

theorem sigmaCode_pr : BasicPR sigmaCode :=
  (instanceAt_pr sigmaHat).standard

/-- The uniform theorem at native arithmetic types. The proof checker
is for all codes. Only the generator singles out this one formula. -/
theorem concrete_numeric (c : UpperInput) :
    BasicPR (d c) ∧ ∀ k, Prf_TE (d c k) (sigmaCode k) = true ∧
      uses (generate c k) = [k+2] :=
  uniform_numeric c

/-- Use a singleton assignment in the argument position of a three-field list. -/
def witnessCode (b : Nat) (c : UpperInput) (k : Nat) :=
  cons b (cons (cons k 0) (cons (d c k) 0))

theorem witnessCode_pr (b : Nat) (c : UpperInput) : BasicPR (witnessCode b c) :=
  ((PR.const b).pair ((PR.id.pair (.const 0)).pair ((d_pr c).pair (.const 0)))).standard

theorem witnessCode_read (b : Nat) (c : UpperInput) (k : Nat) :
    hd (witnessCode b c k) = b ∧ hd (tl (witnessCode b c k)) = cons k 0 ∧
    hd (tl (tl (witnessCode b c k))) = d c k ∧ tl (tl (tl (witnessCode b c k))) = 0 := by
  simp only [witnessCode, hd_cons, tl_cons, and_self]

end LTF.B
