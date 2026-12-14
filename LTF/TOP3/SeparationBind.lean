import LTF.TOP3.RunScheme
import LTF.TOP3.WireRoom

/-! Closure of the actual matrix by all its internal parameters.
The code of each intermediate result bounds the cost accumulated
through that result, even when many candidate binders are skipped. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.LA2.Checker
open LTF.B.Raw.ZACode LTF.TOP3.Run
variable {M W : Type} [Ops M] [IsPA M] {F : Frame M W} {D : Test F}
  {s : M → Sign F} {R : M → W → W → Prop} {d a b c : M}

theorem quantPrice (i a : M) : le (num 10) (quant i a) := by
  have z : le (num 10 : M) (pow (num 2) (num 4)) := by
    rw [← num_pow]
    exact le_of_lt (num_lt.mpr (by decide))
  exact le_trans z (le_mul_of_pos_right _ (zero_lt_succ _))

theorem Logic.passCover (g : Logic d D s R) (i : M) (l : lt (quant i a) d)
    (ok : Valid D s a a) : Valid D s (quant i a) (quant i a) := by
  obtain ⟨u,r⟩ := g.all l
  have h : Valid D s (S a) (quant i a) := by
    intro w v e bad
    exact (r.binder (g.change (varLow l))).generalize ok e bad
  intro w v e p
  exact Closes.weaken h (succ_le_of_lt (Height.sub ..)) e p

theorem Logic.closeCover (g : Logic d D s R) (a : M) (l : lt (eval closeA a) d)
    (ok : lt a d → Valid D s a a) :
    Valid D s (eval closeA a) (eval closeA a) := by
  let Q (k : M) := ∀ x, iter bindStep a a k = x → lt x d → Valid D s x x
  have dp : Definable Q := by
    unfold Definable Q
    apply dp_all
    apply dp_imp
    · exact app₂ (R := fun k x : M => iter bindStep a a k = x) (iterDef bindStep a a)
        (dt_var 1) (dt_var 0)
    apply dp_imp
    · exact dp_lt (dt_var 0) (dt_const d)
    exact app₂ (R := Valid D s) g.expressed (dt_var 0) (dt_var 0)
  suffices proved : Q (width a) by
    intro w v e bad
    exact proved _ (closeEval a).symm l e bad
  apply induction_on _ dp
  · intro x e
    rw [iterZero] at e
    subst x
    intro lo w v e bad
    exact ok lo e bad
  intro i ih x e low
  rw [iterNext] at e
  subst x
  rcases coverStep a i (iter bindStep a a i) with eq|eq
  · rw [eq] at low ⊢
    intro w v p bad
    exact ih _ rfl low p bad
  rw [eq] at low ⊢
  intro w v p bad
  exact g.passCover i low (fun {w v} t u => ih _ rfl (subLow low) t u) p bad

#print axioms Logic.closeCover
end LTF.TOP3.Command
