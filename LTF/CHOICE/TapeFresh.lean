import LTF.EXPORT.SchemeLogic
import LTF.DESCENT.Fresh
import LTF.RULES.NormShape
import LTF.RULES.RawNameBound

/-! Transfer the formation and name conditions from the small raw
checker to certificates for the independent proof predicate. -/
namespace LTF.CHOICE.Henkin
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical
open LTF.LA2.Checker (WF)
open LTF.RULES.RawTree
variable {M : Type} [Ops M] [IsPA M] {p q r x y i j a b c : M}

theorem absentDef : Definable₂ (Absent (M := M)) := by
  unfold Definable₂ Absent absentRow A.Model.node
  apply app₁ certificateDefinable
  repeat' first | apply dt_pair | apply dt_const | apply dt_var

theorem replacedDef : Definable₄ (Replaced (M := M)) := by
  unfold Definable₄ Replaced replaceRow A.Model.node
  apply app₁ certificateDefinable
  repeat' first | apply dt_pair | apply dt_const | apply dt_var

theorem formed (w : WF p) : Formed p := by
  apply DESCENT.onFormula Formed formedDefinable _ _ _ _ _ w
  · exact Formed.equal
  · exact Formed.member
  · exact fun _ _ h => h.not
  · exact fun _ _ _ _ h k => h.arrow k
  exact fun i _ _ h => Formed.all i h

theorem self (w : WF p) : Self p := by
  apply DESCENT.onFormula Self selfDefinable _ _ _ _ _ w
  · exact Self.equal
  · exact Self.member
  · exact fun _ _ h => h.not
  · exact fun _ _ _ _ h k => h.arrow k
  exact fun i _ _ h => Self.all i h

theorem absent (w : WF p) (h : LA2.Checker.Absent x p) : Absent p x := by
  let P := fun r => LA2.Checker.Absent x r → Absent r x
  have dp : Definable P := by
    unfold Definable P LA2.Checker.Absent
    exact dp_imp (app₂ (RULES.RawRec.runDef B.Raw.free)
      (dt_pair (dt_const x) (dt_var 0)) (dt_const (num 0)))
      (app₂ absentDef (dt_var 0) (dt_const x))
  suffices P p from this h
  apply DESCENT.onFormula P dp _ _ _ _ _ w
  · intro i j m
    exact Absent.equal (Ne.symm (absentEq m).1) (Ne.symm (absentEq m).2)
  · intro i j m
    exact Absent.member (Ne.symm (absentMem m).1) (Ne.symm (absentMem m).2)
  · exact fun _ _ old m => (old (absentNeg m)).not
  · exact fun _ _ _ _ f g m => (f (absentImp m).1).arrow (g (absentImp m).2)
  intro i a _ old m
  by_cases eq : i = x
  · subst i
    exact Absent.bound _ _
  exact Absent.all i (old (absentAll eq m))

theorem fresh (w : WF p) (h : le p x) : Absent p x :=
  absent w (freshAbove w h)

/-- A fresh renaming admits certificates in both directions, even
through a shadowing binder. -/
def Rename (p x y q : M) :=
  WF q ∧ Absent q x ∧ Replaced p x y q ∧ Replaced q y x p

theorem renameDef : Definable₄ (Rename (M := M)) := by
  unfold Definable₄ Rename
  exact dp_and (app₁ RULES.NormImages.wfDefined (dt_var 3)) (dp_and
    (app₂ absentDef (dt_var 3) (dt_var 1)) (dp_and
      (app₄ replacedDef (dt_var 0) (dt_var 1) (dt_var 2) (dt_var 3))
      (app₄ replacedDef (dt_var 3) (dt_var 2) (dt_var 1) (dt_var 0))))

private theorem off {i y : M} (h : lt i y) : i ≠ y := by
  rintro rfl
  exact lt_irrefl _ h

private theorem changeBoth (ne : x ≠ y) (hi : lt i y) :
    ∃ u, u ≠ x ∧ NameChange x y i u ∧ NameChange y x u i := by
  by_cases e : i = x
  · subst i
    exact ⟨y,Ne.symm ne,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩
  exact ⟨i,e,.inr ⟨e,rfl⟩,.inr ⟨off hi,rfl⟩⟩

private theorem atomRename (t : Nat) (kind : t = 0 ∨ t = 1) (ne : x ≠ y)
    (high : le (atomCode t i j) y) : ∃ q, Rename (atomCode t i j) x y q := by
  obtain ⟨u,ux,iu,ui⟩ := changeBoth ne (lt_of_lt_of_le (left_lt t i j) high)
  obtain ⟨v,vx,jv,vj⟩ := changeBoth ne (lt_of_lt_of_le (right_lt t i j) high)
  refine ⟨atomCode t u v,?_,Absent.atom t kind ux vx,
    Replaced.atom t kind iu jv,Replaced.atom t kind ui vj⟩
  rcases kind with rfl | rfl
  · exact wfEqIntro u v
  exact wfMemIntro u v

theorem renameFresh (w : WF p) (ne : x ≠ y) (high : le p y) : ∃ q, Rename p x y q := by
  let P := fun a => le a y → ∃ b, Rename a x y b
  have dp : Definable P := by
    unfold Definable P
    apply dp_imp
    · unfold le
      definable
    apply dp_ex
    exact app₄ renameDef (dt_var 1) (dt_const x) (dt_const y) (dt_var 0)
  suffices P p from this high
  apply DESCENT.onFormula P dp _ _ _ _ _ w
  · exact fun i j => atomRename (i := i) (j := j) 0 (.inl rfl) ne
  · exact fun i j => atomRename (i := i) (j := j) 1 (.inr rfl) ne
  · intro a _ ih h
    obtain ⟨b,w,g,r,s⟩ := ih (le_trans (le_of_lt (child_lt a)) h)
    exact ⟨notCode b,wfNegIntro w,g.not,r.not,s.not⟩
  · intro a b _ _ ih jh h
    obtain ⟨c,w,g,r,s⟩ := ih (le_trans (le_of_lt (left_lt 3 a b)) h)
    obtain ⟨d,v,f,t,u⟩ := jh (le_trans (le_of_lt (right_lt 3 a b)) h)
    exact ⟨arrow c d,wfImpIntro w v,g.arrow f,r.arrow t,s.arrow u⟩
  intro i a wa ih h
  by_cases e : i = x
  · subst i
    have wf : WF (universal x a) := wfAllIntro x wa
    exact ⟨universal x a,wf,Absent.bound x a,
      Replaced.absent (Absent.bound x a) y,Replaced.absent (fresh wf h) x⟩
  have iy := off (lt_of_lt_of_le (left_lt 4 i a) h)
  obtain ⟨b,w,g,r,s⟩ := ih (le_trans (le_of_lt (right_lt 4 i a)) h)
  exact ⟨universal i b,wfAllIntro i w,Absent.all i g,
    Replaced.all e iy r,Replaced.all iy e s⟩

#print axioms renameFresh
end LTF.CHOICE.Henkin
