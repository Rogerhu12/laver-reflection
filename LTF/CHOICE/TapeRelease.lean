import LTF.CHOICE.TapeAlias
import LTF.RULES.KeyRelease

/-! Opening a protected name in a value key is the raw substitution
of the corresponding tagged free name. This also builds the required
logical certificate. -/
namespace LTF.CHOICE.Henkin
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical
open LTF.LA2.Checker (WF)
open LTF.RULES.RawTree
variable {M : Type} [Ops M] [IsPA M] {p q r x y i j a b c : M}

open LTF.H6
open LTF.H6.Aliases (Adds)
open LTF.RULES.Key (Graph Index freeKey boundKey)
open LTF.LA2.Checker (Subst)
variable {s u v z e f d : M}

theorem keyWF (w : WF p) (g : Graph u e p q) : WF q := by
  let P := fun a => ∀ u b, Graph u e a b → WF b
  have dp : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_all
    exact dp_imp (app₄ RULES.Key.defGraph (dt_var 1) (dt_const e) (dt_var 2) (dt_var 0))
      (app₁ RULES.NormImages.wfDefined (dt_var 0))
  suffices P p from this u q g
  apply DESCENT.onFormula P dp _ _ _ _ _ w
  · intro i j u b h
    obtain ⟨k,l,rfl,_,_⟩ := h.eq
    exact wfEqIntro k l
  · intro i j u b h
    obtain ⟨k,l,rfl,_,_⟩ := h.mem
    exact wfMemIntro k l
  · intro i _ ih u b h
    obtain ⟨k,rfl,t⟩ := h.neg
    exact wfNegIntro (ih u k t)
  · intro i j _ _ ih jh u b h
    obtain ⟨k,l,rfl,t,r⟩ := h.imp
    exact wfImpIntro (ih u k t) (jh u l r)
  intro i j _ jh u b h
  obtain ⟨v,l,rfl,_,t⟩ := h.all
  exact wfAllIntro (boundKey i) (jh v l t)

private theorem atName (visible : ¬ bit u x) (adds : Adds u x v)
    (step : Assignment.Change e x z f) (old : Index v e i a) (new : Index u f i b) :
    NameChange (boundKey x) (freeKey z) a b := by
  by_cases ix : i = x
  · subst i
    exact .inl ⟨old.bound ((adds x).mpr (.inr rfl)),new.value visible step.1⟩
  have ne : a ≠ boundKey x := by
    intro eq
    subst a
    exact ix old.boundName
  refine .inr ⟨ne,?_⟩
  rcases old.drop adds ix with ⟨hidden,rfl⟩ | ⟨off,r,h,rfl⟩
  · exact new.bound hidden
  exact new.value off (step.2 i ix r h)

private theorem uniqueName (g : NameChange x y i a) (h : NameChange x y i b) :
    a = b := by
  rcases g with ⟨e,u⟩ | ⟨e,u⟩ <;> rcases h with ⟨n,t⟩ | ⟨n,t⟩
  · exact u.trans t.symm
  · exact (n e).elim
  · exact (e n).elim
  exact u.trans t.symm

private theorem more {u' v' : M} (adds : Adds u x v) (l : Adds u i u')
    (r : Adds v i v') : Adds u' x v' := by
  intro j
  rw [r j,l j,adds j]
  constructor
  · rintro ((a|b)|c)
    · exact .inl (.inl a)
    · exact .inr b
    exact .inl (.inr c)
  rintro ((a|b)|c)
  · exact .inl (.inl a)
  · exact .inr b
  exact .inl (.inr c)

def Opens (x z e f p : M) :=
  ∀ u v a b d, ¬ bit u x → Adds u x v → Graph v e p a → Graph u f p b →
    Subst (boundKey x) (freeKey z) a d → d = b ∧ Replaced a (boundKey x) (freeKey z) b

private theorem opensDef (x z e f : M) : Definable (Opens x z e f) := by
  unfold Definable Opens
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_imp (dp_not (dp_bit (dt_var 4) (dt_const x)))
  apply dp_imp
  · unfold Adds
    apply dp_all
    apply dp_iff
    · apply dp_bit <;> apply dt_var
    exact dp_or (dp_bit (dt_var 5) (dt_var 0)) (dp_eq (dt_var 0) (dt_const x))
  apply dp_imp (app₄ RULES.Key.defGraph (dt_var 3) (dt_const e) (dt_var 5) (dt_var 2))
  apply dp_imp (app₄ RULES.Key.defGraph (dt_var 4) (dt_const f) (dt_var 5) (dt_var 1))
  apply dp_imp (app₄ substDef (dt_const (boundKey x)) (dt_const (freeKey z))
    (dt_var 2) (dt_var 0))
  exact dp_and (dp_eq (dt_var 0) (dt_var 1)) (app₄ replacedDef (dt_var 2)
    (dt_const (boundKey x)) (dt_const (freeKey z)) (dt_var 1))

theorem opens (w : WF p) (step : Assignment.Change e x z f) : Opens x z e f p := by
  apply DESCENT.onFormula _ (opensDef x z e f) _ _ _ _ _ w
  · intro i j u v a b d off adds g h sub
    obtain ⟨m,n,rfl,gm,gn⟩ := g.eq
    obtain ⟨r,t,rfl,hr,ht⟩ := h.eq
    obtain ⟨k,l,sk,sl,rfl⟩ := substEq sub
    have left := atName off adds step gm hr
    have right := atName off adds step gn ht
    exact ⟨by rw [uniqueName sk left,uniqueName sl right],Replaced.atom 0 (.inl rfl) left right⟩
  · intro i j u v a b d off adds g h sub
    obtain ⟨m,n,rfl,gm,gn⟩ := g.mem
    obtain ⟨r,t,rfl,hr,ht⟩ := h.mem
    obtain ⟨k,l,sk,sl,rfl⟩ := substMem sub
    have left := atName off adds step gm hr
    have right := atName off adds step gn ht
    exact ⟨by rw [uniqueName sk left,uniqueName sl right],Replaced.atom 1 (.inr rfl) left right⟩
  · intro i _ ih u v a b d off adds g h sub
    obtain ⟨m,rfl,gm⟩ := g.neg
    obtain ⟨r,rfl,hr⟩ := h.neg
    obtain ⟨k,sk,rfl⟩ := substNeg sub
    obtain ⟨eq,rep⟩ := ih u v m r k off adds gm hr sk
    exact ⟨by rw [eq],rep.not⟩
  · intro i j _ _ ih jh u v a b d off adds g h sub
    obtain ⟨m,n,rfl,gm,gn⟩ := g.imp
    obtain ⟨r,t,rfl,hr,ht⟩ := h.imp
    obtain ⟨k,l,sk,sl,rfl⟩ := substImp sub
    obtain ⟨ek,left⟩ := ih u v m r k off adds gm hr sk
    obtain ⟨el,right⟩ := jh u v n t l off adds gn ht sl
    exact ⟨by rw [ek,el],left.arrow right⟩
  intro i j _ ih u v a b d off adds g h sub
  obtain ⟨v',m,rfl,av,gm⟩ := g.all
  obtain ⟨u',r,rfl,au,hr⟩ := h.all
  have ext := more adds au av
  rcases substAll sub with ⟨same,rfl⟩ | ⟨ne,k,sk,rfl⟩
  · have eq := RULES.Key.bound_inj same
    subst i
    have hidden := (au x).mpr (.inr rfl)
    have scope : Norm.EqualScope v' u' := fun t =>
      (ext t).trans ⟨fun h => h.elim id (fun e => e.symm ▸ hidden),Or.inl⟩
    have mr := RULES.Key.uniform scope (RULES.Key.Outside.changed ((av x).mpr (.inr rfl)) step) gm hr
    subst r
    exact ⟨rfl,Replaced.absent (Absent.bound _ _) _⟩
  have low : ¬ bit u' x := fun h => ((au x).mp h).elim off
    (fun eq => ne (congrArg boundKey eq.symm))
  obtain ⟨eq,rep⟩ := ih u' v' m r k low ext gm hr sk
  exact ⟨by rw [eq],Replaced.all ne (RULES.Key.disjoint _ _) rep⟩

#print axioms opens
end LTF.CHOICE.Henkin
