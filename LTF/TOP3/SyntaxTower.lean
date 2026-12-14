import LTF.TOP3.RunEval
import LTF.TOP3.CommandHeight

/-! Iterated powers on internal indices. The evaluator runs the
successor program on every PA element, including nonstandard inputs. -/
namespace LTF.TOP3.Command.Syntax
open LTF.A.Model LTF.B LTF.LA2.Checker
open LTF.TOP3.Run (iter iterDef iterZero iterNext atPair atTl atId tlPair atLit)
open LTF.TOP3.Wire (succMono plusMono)
variable {M : Type} [Ops M] [IsPA M] {a b i n q : M}

private def grow := Raw.A.pair Raw.A.id.tl.tl (.lit 0)

noncomputable def tower (n : M) := iter grow (num 0) (num 0) n

theorem towerDef : Definable₂ (fun n y : M => tower n = y) :=
  iterDef grow (num 0) (num 0)

theorem start : tower (num 0 : M) = num 0 :=
  iterZero grow _ _

theorem rise (n : M) : tower (S n) = pow (num 2) (tower n) := by
  unfold tower
  rw [iterNext,grow,atPair,atTl,atTl,atId,tlPair,tlPair,atLit,pair,
    mul_zero,← numeral 0,mul_one]

theorem towerLow (n : M) : le n (tower n) := by
  let A := fun x : M => ∀ y, tower x = y → le x y
  have f := towerDef (M := M)
  have d : Definable A := by
    unfold Definable A le
    exact dp_all (dp_imp (app₂ (R := fun n y : M => tower n = y) f (dt_var 1) (dt_var 0))
      (dp_or (dp_lt (dt_var 1) (dt_var 0)) (dp_eq (dt_var 1) (dt_var 0))))
  suffices A n from this _ rfl
  apply induction_on n d
  · exact fun _ _ => zero_le _
  intro x h y e
  rw [← e,rise]
  exact succ_le_of_lt (lt_of_le_of_lt (h _ rfl) (lt_two_pow_self _))

theorem cut (d : M) : ∃ n, le (tower n) d ∧ lt d (tower (S n)) := by
  let done := ∃ n, le (tower n) d ∧ lt d (tower (S n))
  let A := fun i : M => (∃ y, tower i = y ∧ le y d) ∨ done
  have f := towerDef (M := M)
  have eq : done = (∃ n x y, tower n = x ∧ tower (S n) = y ∧ le x d ∧ lt d y) := by
    exact propext ⟨fun ⟨i,h,k⟩ => ⟨i,_,_,rfl,rfl,h,k⟩, fun ⟨i,_,_,rfl,rfl,h,k⟩ => ⟨i,h,k⟩⟩
  have p : Definable A := by
    unfold Definable A
    rw [eq]
    unfold S le
    repeat' first
      | apply app₂ f
      | apply dp_or
      | apply dp_ex
      | apply dp_and
      | apply dp_lt
      | apply dp_eq
      | apply dt_add
      | apply dt_var
      | apply dt_const
  suffices A (S d) by
    rcases this with ⟨_,rfl,k⟩|h
    · exact (not_lt_of_le (le_trans (towerLow _) k) (lt_succ_self _)).elim
    exact h
  apply induction_on _ p
  · exact .inl ⟨_,start,zero_le _⟩
  intro i h
  rcases h with ⟨_,rfl,k⟩|t
  · by_cases b : lt d (tower (S i))
    · exact .inr ⟨i,k,b⟩
    exact .inl ⟨_,rfl,le_of_not_lt b⟩
  exact .inr t

theorem powPair (x y : M) : le (pow (num 2) x) (pair x y) :=
  le_mul_of_pos_right _ (zero_lt_succ _)

theorem below (h : le (pow (num 2) a) b) (q : lt b (tower (S n))) :
    lt a (tower n) := by
  rw [rise] at q
  by_cases t : lt a (tower n)
  · exact t
  exact (not_lt_of_le (le_trans (pow_le_pow_two (le_of_not_lt t)) h) q).elim

theorem smallerNeg (u : lt (opposite a) (tower (S n))) : lt a (tower n) :=
  below (le_trans (powPair ..) (le_of_lt (snd_lt_pair ..))) u

theorem smallerArrow (u : lt (arrow a b) (tower (S n))) :
    lt a (tower n) ∧ lt b (tower n) :=
  ⟨below (le_trans (powPair ..) (le_of_lt (snd_lt_pair ..))) u,
   below (le_trans (powPair ..) (le_of_lt (lt_trans (snd_lt_pair ..) (snd_lt_pair ..)))) u⟩

theorem smallerAll (u : lt (quant i a) (tower (S n))) : lt a (tower n) :=
  below (le_trans (powPair ..) (le_of_lt (lt_trans (snd_lt_pair ..) (snd_lt_pair ..)))) u

#print axioms towerLow
#print axioms cut
#print axioms smallerArrow
end LTF.TOP3.Command.Syntax
