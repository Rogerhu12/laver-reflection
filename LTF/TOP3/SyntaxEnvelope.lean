import LTF.TOP3.SyntaxCapacity

/-! The allowance covers the terminal test, one common origin cost,
and both applications in every new profile. Each of the three unit
bounds is explicit. -/
namespace LTF.TOP3.Command.Syntax
open LTF.A.Model
open Wire (plusMono succMono)
variable {M : Type} [Ops M] [IsPA M] {x y z n o k r m d q : M}

theorem payEnvelope (t : M) (a : le n (pow (num 2) t)) (b : le o (pow (num 2) t))
    (c : le k (pow (num 2) t)) :
    le (S (S (S (add n (payment o k (pow (num 2) t))))))
      (pow (num 2) (pad (add t t))) := by
  let p := pow (num 2) t
  let w := mul (add p p) p
  have e : le w (pow (num 2) (S (add t t))) := by
    rw [two_pow_succ,pow_add]
    exact .inr (add_mul p p p)
  have f : le (add n (payment o k p)) (add w w) := by
    rw [payment,← add_assoc]
    exact plusMono (le_trans (plusMono a b) (le_mul_of_pos_right _ (two_pow_pos t)))
      (mul_le_mul_left c _)
  refine le_trans ?_ (padDouble e)
  exact le_trans (succMono (succMono (succMono f))) (le_of_lt (lt_succ_self _))

theorem envelope (t : M) (e : m = add (add (num 9) t) (add (num 9) t))
    (a : le n (count m)) (b : le o (count m)) (c : le k (count m)) :
    le (S (S (S (add n (payment o k (count m)))))) (tower (add (num 8) t)) := by
  subst m
  rw [numeral 7,succ_add,rise]
  exact le_trans (payEnvelope _ a b c) (pow_le_pow_two (indexAt t))

theorem peakSplit (h : le (num 9) (peak d)) :
    ∃ n, peak d = add (num 9) n := by
  rcases h with h|h
  · obtain ⟨n,e⟩ := lt_iff_add.mp h
    exact ⟨S n,e⟩
  exact ⟨num 0,by rw [add_zero,h]⟩

theorem room (h : le (num 9) (peak d)) (e : m = add (peak d) (peak d))
    (a : le n (count m)) (b : le o (count m)) (c : le k (count m)) :
    ∃ t, add t (S (peak d)) = m ∧
      le (S (S (S (add n (payment o k (count m)))))) (tower t) := by
  obtain ⟨t,j⟩ := peakSplit h
  rw [j] at e
  refine ⟨add (num 8) t,?_,envelope t e a b c⟩
  rw [e,j,add_succ,← succ_add]
  exact congrArg (fun v => add v (add (num 9) t))
    (show S (add (num 8) t) = add (num 9) t by rw [numeral 8,succ_add])

#print axioms payEnvelope
#print axioms room
end LTF.TOP3.Command.Syntax
