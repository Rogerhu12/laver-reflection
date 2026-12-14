import LTF.DESCENT.Span
import LTF.RULES.RawFreeCases

/-! Structural induction only for predicates definable in the PA model.
Freshness here is the *actual* output zero of the compiler's free test. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6 LTF.B.HeadCheck
open LTF.RULES LTF.RULES.RawTree
open LTF.LA2.Checker (WF Absent)
open LTF.H6.Diagonal (atom)
open LTF.H6.Choice (negCode)
variable {M : Type} [Ops M] [IsPA M] {c n i : M}

theorem onFormula (P : M → Prop) (d : Definable P)
    (eq : ∀ i j, P (atom 0 i j)) (mem : ∀ i j, P (atom 1 i j))
    (neg : ∀ i, WF i → P i → P (negCode i))
    (imp : ∀ i j, WF i → WF j → P i → P j → P (atom 3 i j))
    (all : ∀ i j, WF j → P j → P (atom 4 i j))
    (wc : WF c) : P c := by
  let Q := fun z => WF z → P z
  have dq : Definable Q := by
    unfold Definable Q WF
    apply dp_imp _ d
    apply app₂ (RawRec.runDef _) <;> definable
  suffices Q c from this wc
  apply strong_induction_on c dq
  intro z ih w
  obtain ⟨i,j,e | e | ⟨e,wi⟩ | ⟨e,wi,wj⟩ | ⟨e,wj⟩⟩ := wfCases w
  · exact e.symm ▸ eq i j
  · exact e.symm ▸ mem i j
  · subst z
    exact neg i wi (ih _ (RawFold.leftSmall (negNe i) (negLeft i)) wi)
  · subst z
    exact imp i j wi wj
      (ih _ (RawFold.leftSmall (atomNe 3 i j) (atomLeft 3 i j)) wi)
      (ih _ (RawFold.rightSmall (atomNe 3 i j) (atomRight 3 i j)) wj)
  · subst z
    exact all i j wj (ih _ (RawFold.rightSmall (atomNe 4 i j) (atomRight 4 i j)) wj)

namespace Span

private theorem off {a b : M} (h : lt a b) (k : le b i) : i ≠ a :=
  by
    intro e
    subst a
    exact lt_irrefl i (lt_of_lt_of_le h k)

theorem absent (w : WF c) (h : Bound c n) (k : le n i) : Absent i c := by
  let P := fun z => ∀ m, Bound z m → le m i → Absent i z
  have d : Definable P := by
    unfold Definable P Bound Absent le
    repeat' first
      | apply app₂ (RawRec.runDef _)
      | apply dt_pair
      | apply dt_const
      | apply dt_var
      | apply dp_imp
      | apply dp_all
      | apply dp_lt
      | apply dp_or
      | apply dp_eq
  suffices P c from this n h k
  apply onFormula P d _ _ _ _ _ w
  · intro a b m hm l
    have h := variables (.inl rfl) hm
    exact absentEqIntro (off h.1 l) (off h.2 l)
  · intro a b m hm l
    have h := variables (.inr rfl) hm
    exact absentMemIntro (off h.1 l) (off h.2 l)
  · intro a _ ih m hm l
    exact absentNegIntro (ih m (negative hm) l)
  · intro a b _ _ ih jh m hm l
    obtain ⟨u,v,hu,hv,lu,lv⟩ := implication hm
    exact absentImpIntro (ih u hu (le_trans lu l)) (jh v hv (le_trans lv l))
  · intro a b _ ih m hm l
    obtain ⟨_,u,hu,lu⟩ := binder hm
    exact absentAllIntro a (ih u hu (le_trans lu l))

end Span
end LTF.DESCENT
