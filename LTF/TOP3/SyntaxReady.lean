import LTF.TOP3.SyntaxReserve
import LTF.TOP3.StackTower

/-! Instantiate the countdown with the same proof d. The three inputs
are a bound for the terminal refutation, a bound on all checked origins
of the proof, and the cost of one inference. -/
namespace LTF.TOP3.Command.Syntax
open LTF.A.Model
open Wire (plusMono succMono)
variable {M : Type} [Ops M] [IsPA M] {x y z n o k r m d q : M}

theorem stackReady (h : le (num 9) (peak d)) (e : m = add (peak d) (peak d))
    (a : le n (count m)) (b : le o (count m)) (c : le k (count m)) :
    Age.Stack.Ready (limit d) (S (peak d)) (add n (payment o k (count m))) := by
  obtain ⟨t,r,low⟩ := room h e a b c
  apply Age.Stack.available (t := t) low
  rw [r,e]
  exact le_refl _

#print axioms stackReady
end LTF.TOP3.Command.Syntax
