import LTF.EXPORT.LogicalZFCore

namespace LTF.EXPORT.Logical
open LTF.A.Model LTF.B.Recode
open LTF.B.FromTape
variable {M : Type} [Ops M] [IsPA M]

def allBelow (p : B.Fm) : Nat → B.Fm
  | 0 => p
  | n+1 => .all n (allBelow p n)

theorem closeCertificate (p : B.Fm) (n : Nat) :
    Certificate (closureRow (num p.code : M) (num n) (num (allBelow p n).code)) := by
  induction n with
  | zero => exact Certificate.start (readyClosureZero _)
  | succ n ih =>
    rw [allBelow,codeAll,numeral]
    exact ih.one (fun _ hp => readyClosureStep hp)

theorem openAllBelow (p : B.Fm) (n : Nat)
    (h : Built (num (allBelow p n).code : M)) : Built (num p.code : M) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [allBelow,codeAll] at h
    exact ih (builtMP
      (builtSelfInst (num n) (literalFormed (allBelow p n)) (literalSelf (allBelow p n))) h)

theorem bindBelowBuilt (p : B.Fm) (n : Nat) (h : Built (num p.code : M)) :
    Built (num (B.ZFHelpers.bindBelow p n).code : M) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [B.ZFHelpers.bindBelow]
    split
    · rw [codeAll]
      exact builtGen (num n) ih
    · exact ih

theorem closeBuilt (p : B.Fm) (h : Built (num p.code : M)) :
    Built (num (B.ZFHelpers.close p).code : M) :=
  bindBelowBuilt p (B.ZFHelpers.span p) h

theorem separationCode (p : B.Fm) :
    (num (B.ZFHelpers.separation p).code : M) =
      Source.separation (num (B.ZFHelpers.span p)) (num p.code) := by
  have ha : (num (B.ZFHelpers.span p+2) : M) =
      add (num (B.ZFHelpers.span p)) (num 2) := num_add _ 2
  have hb : (num (B.ZFHelpers.span p+2+1) : M) =
      S (add (num (B.ZFHelpers.span p)) (num 2)) := by rw [numeral,ha]
  simp only [B.ZFHelpers.separation,B.ZFHelpers.exF,B.ZFHelpers.iffF,B.ZFHelpers.andF,
    codeAll,codeNot,codeArrow,codeMember]
  rw [ha,hb] <;> rfl

theorem replacementCode (p : B.Fm) :
    (num (B.ZFHelpers.replacement p).code : M) =
      Source.replacement (num (B.ZFHelpers.span p)) (num p.code) := by
  have ha : (num (B.ZFHelpers.span p+2) : M) =
      add (num (B.ZFHelpers.span p)) (num 2) := num_add _ 2
  have hb : (num (B.ZFHelpers.span p+2+1) : M) =
      S (add (num (B.ZFHelpers.span p)) (num 2)) := by rw [numeral,ha]
  have ht : (num (B.ZFHelpers.span p+4) : M) =
      S (S (add (num (B.ZFHelpers.span p)) (num 2))) := by
    have n : B.ZFHelpers.span p+4 = (B.ZFHelpers.span p+2+1)+1 := by omega
    rw [n,numeral,hb]
  simp only [B.ZFHelpers.replacement,B.ZFHelpers.uniqueOutput,B.ZFHelpers.exF,
    B.ZFHelpers.iffF,B.ZFHelpers.andF,codeAll,codeNot,codeArrow,codeMember,codeEqual]
  rw [ha,hb,ht] <;> rfl

theorem separationBuilt (p : B.Fm) : Built (num (B.ZAx.sep p).form.code : M) := by
  let h := B.ZFHelpers.span p
  let a := B.ZFHelpers.separation p
  have matrix := literalBound (M := M) p h (Nat.le_refl _)
  have closure := closeCertificate (M := M) a h
  rw [separationCode] at closure
  have out : Built (num (allBelow a h).code : M) :=
    buildWithTwo (literalFormed (allBelow a h)) matrix closure
      (fun _ _ wf hp hc => readySeparation hp hc wf)
  exact closeBuilt a (openAllBelow a h out)

theorem replacementBuilt (p : B.Fm) : Built (num (B.ZAx.repl p).form.code : M) := by
  let h := B.ZFHelpers.span p
  let a := B.ZFHelpers.replacement p
  have matrix := literalBound (M := M) p h (Nat.le_refl _)
  have closure := closeCertificate (M := M) a h
  rw [replacementCode] at closure
  have out : Built (num (allBelow a h).code : M) :=
    buildWithTwo (literalFormed (allBelow a h)) matrix closure
      (fun _ _ wf hp hc => readyReplacement hp hc wf)
  exact closeBuilt a (openAllBelow a h out)

end LTF.EXPORT.Logical

#print axioms LTF.EXPORT.Logical.separationBuilt
#print axioms LTF.EXPORT.Logical.replacementBuilt
