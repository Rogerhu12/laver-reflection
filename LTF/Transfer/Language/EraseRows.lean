import LTF.Transfer.Language.EraseInput

/-! Keep only the input of each translation row. The invariant is
definable even when the translated formula and the slot are nonstandard. -/
namespace LTF.B.FromTape.Translate.Language
open LTF.A.Model
variable {M : Type} [Ops M]

def Erased (r : M) :=
  (∀ h t z f, r = H.pack 0 [h,t,z,f] → WellTerm t h) ∧
  (∀ h p f, r = H.pack 1 [h,p,f] → WellForm p h)

theorem erasedDef : Definable (Erased (M := M)) := by
  unfold Definable Erased
  apply dp_and
  · apply dp_all
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_imp
    · exact dp_eq (dt_var 4) (dt_pair (dt_const (num 0)) (dt_pair (dt_var 3)
        (dt_pair (dt_var 2) (dt_pair (dt_var 1) (dt_pair (dt_var 0) (dt_const (num 0)))))))
    exact app₂ wellTermDef (dt_var 2) (dt_var 3)
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_imp
  · exact dp_eq (dt_var 3) (dt_pair (dt_const (num 1))
      (dt_pair (dt_var 2) (dt_pair (dt_var 1) (dt_pair (dt_var 0) (dt_const (num 0))))))
  exact app₂ wellFormDef (dt_var 1) (dt_var 2)

variable [IsPA M] {P : M → Prop} {h t z f : M}

theorem eraseValue (a : ValRow (values P) h t z f) (ih : ∀ r, P r → Erased r) :
    WellTerm t h := by
  have T {u i g : M} (v : values P 0 [h,u,i,g]) := (ih _ v).1 h u i g rfl
  rcases a with ⟨i,j,rfl,e,_⟩ | ⟨rfl,_⟩ | ⟨u,g,rfl,v,_⟩ | ⟨u,v,g,l,b,c,d⟩
  · apply wellRules.var h i
    rw [← e]
    exact lt_succ.mpr (le_add_right i j)
  · exact wellRules.zero _
  · exact wellRules.succ _ _ (T v)
  rcases d with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact wellRules.add _ _ _ (T b) (T c)
  · exact wellRules.mul _ _ _ (T b) (T c)
  exact wellRules.pow _ _ _ (T b) (T c)

theorem eraseMatrix (a : MatRow (values P) h t f) (ih : ∀ r, P r → Erased r) :
    WellForm t h := by
  have T {u i g : M} (v : values P 0 [h,u,i,g]) := (ih _ v).1 h u i g rfl
  have F {j u g : M} (v : values P 1 [j,u,g]) := (ih _ v).2 j u g rfl
  rcases a with ⟨rfl,_⟩ | ⟨u,v,g,l,d⟩
  · exact wellRules.bot _
  rcases d with ⟨b,c,⟨rfl,_⟩|⟨rfl,_⟩⟩ | ⟨b,c,⟨rfl,_⟩|⟨rfl,_⟩⟩ |
    ⟨b,c,⟨rfl,_⟩|⟨rfl,_⟩⟩
  · exact wellRules.eq _ _ _ (T b) (T c)
  · exact wellRules.ltF _ _ _ (T b) (T c)
  · exact wellRules.imp _ _ _ (F b) (F c)
  · exact wellRules.conj _ _ _ (F b) (F c)
  · exact wellRules.all _ _ _ (T b) (F c)
  exact wellRules.ex _ _ _ (T b) (F c)

#print axioms eraseValue
#print axioms eraseMatrix
end LTF.B.FromTape.Translate.Language
