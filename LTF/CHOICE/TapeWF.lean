import LTF.CHOICE.TapeDecode
import LTF.RULES.NormShape

namespace LTF.CHOICE.Tape
open LTF.A.Model LTF.B.FromTape LTF.RULES.RawTree
open LTF.LA2.Checker (WF)
open LTF.Transfer (prfPlus)
variable {M : Type} [Ops M] [IsPA M]
variable {A : M → Prop} {B c l j d q : M}

theorem Extended.formed (h : Extended A B c l) (small : le j l) :
    ∀ p t, H.Seen B c j 0 [p,t] → WF p := by
  let P := fun j => le j l → ∀ p t, H.Seen B c j 0 [p,t] → WF p
  have dp : Definable P := by
    unfold Definable P
    apply dp_imp
    · unfold le
      definable
    apply dp_all
    apply dp_all
    apply dp_imp
    · simp only [H.Seen,H.pack,List.foldr_cons,List.foldr_nil]
      apply dp_ex
      apply dp_and (dp_lt (dt_var 0) (dt_var 3))
      apply app₂ (H.digit_def B c)
      · apply dt_var
      repeat' first | apply dt_pair | apply dt_const | apply dt_var
    exact app₁ RULES.NormImages.wfDefined (dt_var 1)
  suffices P j from this small
  apply strong_induction_on j dp
  rintro n ih low p t ⟨i,hi,dig⟩
  have il := lt_of_lt_of_le hi low
  obtain ⟨r,dr,rule⟩ := h i il
  have eq := H.digit_unique dr dig
  subst r
  have old : Source.Step (H.Seen B c i) (H.pack 0 [p,t]) := by
    rcases rule with a | ⟨_,_,e,_,_⟩
    · exact a
    exact ((by decide : (0 : Nat) ≠ 5) (num_inj.mp (pair_inj e).1)).elim
  have prev := ih i hi (le_of_lt il)
  rcases old.wf with ⟨x,y,atom,_,_⟩ | ⟨a,rfl,u⟩ | ⟨a,b,rfl,u,v⟩ | ⟨x,a,rfl,_,u⟩
  · rcases atom with rfl | rfl
    · exact wfEqIntro x y
    exact wfMemIntro x y
  · exact wfNegIntro (prev a t u)
  · exact wfImpIntro (prev a t u) (prev b t v)
  exact wfAllIntro x (prev a t u)

theorem Proves.wf (pr : Proves A d q) : WF q := by
  obtain ⟨B,l,c,_,h,i,hi,dig⟩ := pr
  obtain ⟨r,dr,rule⟩ := h i hi
  have eq := H.digit_unique dr dig
  subst r
  rcases rule with old | ⟨p,t,e,_,seen⟩
  · obtain ⟨t,seen⟩ := old.proved.1
    exact h.formed (le_of_lt hi) q t seen
  have same : q = p := (pair_inj (pair_inj e).2).1
  subst p
  exact h.formed (le_of_lt hi) q t seen

theorem wfPlus (ρ : Fin 2 → M) (d : M) (pr : ProofAt prfPlus ρ d) : WF (ρ 0) :=
  (Source.Depth3.decodePlus (ext d ρ) pr).wf

#print axioms wfPlus
end LTF.CHOICE.Tape
