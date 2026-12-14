import LTF.TOP3.RunSpan
import LTF.TOP3.CommandForms

/-! Invert the actual certificate program and retain every binder
created by its primitive recursion. -/
namespace LTF.TOP3.Run
open LTF.A.Model LTF.B.HeadCheck LTF.I.References
open LTF.B LTF.B.Raw.ZACode LTF.LA2.Checker
variable {M : Type} [Ops M] [IsPA M] {x z q : M}

theorem schemeBody {tag : Nat} {f : Raw.A}
    (r : Runs (scheme tag f) (pair z q) (num 1)) :
    ∃ a, WF a ∧ q = eval closeA (eval f a) := by
  have t := value r
  unfold scheme at t
  simp only [atIf,atComp,atPair,atId,atLit] at t
  split at t
  · rename_i g
    split at t
    · rename_i eq
      simp only [atComp,atPair,atId,atLit] at g eq
      exact ⟨_,(result ..).mpr g,(pair_inj eq).2⟩
    exact (oneNe t.symm).elim
  exact (oneNe t.symm).elim

theorem allEval (a b : Raw.A) (x : M) :
    eval (allA a b) x = quant (eval a x) (eval b x) := by
  simp only [allA,Raw.A.tag,Raw.A.list,atPair,atLit] <;> rfl

theorem impEval (a b : Raw.A) (x : M) :
    eval (impA a b) x = arrow (eval a x) (eval b x) := by
  simp only [impA,Raw.A.tag,Raw.A.list,atPair,atLit] <;> rfl

theorem negEval (a : Raw.A) (x : M) :
    eval (negA a) x = opposite (eval a x) := by
  simp only [negA,Raw.A.tag,Raw.A.list,atPair,atLit] <;> rfl

theorem memEval (a b : Raw.A) (x : M) :
    eval (memA a b) x = H.pack 1 [eval a x,eval b x] := by
  simp only [memA,Raw.A.tag,Raw.A.list,atPair,atLit] <;> rfl

theorem closeEval (a : M) : eval closeA a = iter bindStep a a (width a) := by
  rw [closeA,atPrim,atId] <;> rfl

theorem coverStep (p i y : M) :
    eval bindStep (pair p (pair i y)) = y ∨
    eval bindStep (pair p (pair i y)) = quant i y := by
  simp only [bindStep,atIf,atComp,atHd,atTl,atPair,atId,atLit,allEval,hdPair,tlPair]
  split
  · exact .inr rfl
  exact .inl rfl

#print axioms schemeBody
#print axioms coverStep
end LTF.TOP3.Run
