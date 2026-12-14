import LTF.RULES.RawFormation
import LTF.RULES.RawFreeCases
import LTF.B.Circuit

/-! Raw formation and actual free-name tests for compiled templates.
The register premise is stated on internal codes. Template freshness
alone is never used as freshness of arbitrary register contents. -/
namespace LTF.RULES.RawTemplates
open Laver.Arith
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open LTF.B.Internal
open LTF.LA2.Checker (WF Absent)
open Diagonal (atom)
open Choice (negCode)
variable {M : Type} [Ops M] [IsPA M] {n : Nat}

theorem codeEq (i j : Nat) :
    (num (B.Fm.eq i j).code : M) = atom 0 (num i) (num j) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,numCons] <;> rfl

theorem codeMem (i j : Nat) :
    (num (B.Fm.mem i j).code : M) = atom 1 (num i) (num j) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,numCons] <;> rfl

theorem codeNeg (a : B.Fm) :
    (num (B.Fm.neg a).code : M) = negCode (num a.code) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,numCons] <;> rfl

theorem codeImp (a b : B.Fm) :
    (num (B.Fm.imp a b).code : M) = atom 3 (num a.code) (num b.code) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,numCons] <;> rfl

theorem codeAll (i : Nat) (a : B.Fm) :
    (num (B.Fm.all i a).code : M) = atom 4 (num i) (num a.code) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,numCons] <;> rfl

theorem literalWF (a : B.Fm) : WF (num a.code : M) := by
  induction a with
  | eq i j => rw [codeEq]; exact RawTree.wfEqIntro _ _
  | mem i j => rw [codeMem]; exact RawTree.wfMemIntro _ _
  | neg a ih => rw [codeNeg]; exact RawTree.wfNegIntro ih
  | imp a b ih jh => rw [codeImp]; exact RawTree.wfImpIntro ih jh
  | all i a ih => rw [codeAll]; exact RawTree.wfAllIntro _ ih

theorem literalAbsent (a : B.Fm) (x : M)
    (avoids : ∀ j : Nat, a.free j = true → x ≠ num j) : Absent x (num a.code) := by
  induction a with
  | eq i j =>
    rw [codeEq]
    exact RawTree.absentEqIntro (avoids i (by simp [B.Fm.free]))
      (avoids j (by simp [B.Fm.free]))
  | mem i j =>
    rw [codeMem]
    exact RawTree.absentMemIntro (avoids i (by simp [B.Fm.free]))
      (avoids j (by simp [B.Fm.free]))
  | neg a ih =>
    rw [codeNeg]
    exact RawTree.absentNegIntro (ih avoids)
  | imp a b ih jh =>
    rw [codeImp]
    exact RawTree.absentImpIntro
      (ih (fun j yes => avoids j (by simp [B.Fm.free,yes])))
      (jh (fun j yes => avoids j (by simp [B.Fm.free,yes])))
  | all i a ih =>
    rw [codeAll]
    by_cases same : (num i : M) = x
    · rw [same]
      exact RawTree.absentAllBound _ _
    · apply RawTree.absentAllIntro
      apply ih
      intro j yes
      by_cases equal : j = i
      · subst j
        exact Ne.symm same
      · exact avoids j (by simp [B.Fm.free,equal,yes])

def Named (v c : M) := WF c ∧ ∀ x, x ≠ v → Absent x c

theorem namedDefined (v : M) : Definable (Named v (M := M)) := by
  unfold Definable Named WF Absent
  repeat' first
    | apply app₂ (RawRec.runDef (M := M) B.Raw.wf)
    | apply app₂ (RawRec.runDef (M := M) B.Raw.free)
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_not
    | apply dp_and
    | apply dp_imp
    | apply dp_all

theorem literalNamed (a : B.Fm) (v : Nat)
    (away : ∀ j, j ≠ v → a.free j = false) : Named (num v) (num a.code : M) := by
  refine ⟨literalWF a,?_⟩
  intro x different
  apply literalAbsent
  intro j yes
  by_cases equal : j = v
  · subst j
    exact different
  · have clash : false = true := (away j equal).symm.trans yes
    cases clash

def packed (x a b : M) := negCode (atom 4 x (atom 3 a (negCode b)))

theorem valPack (ρ : Fin n → M) (x : Nat) (a b : Term n) :
    val ρ (packT x a b) = packed (num x) (val ρ a) (val ρ b) := rfl

theorem packNamed (x y : Nat) {a : M} (ha : Named (num y) a) :
    Named (num x) (packed (num y) a (num (B.succAt y x).code)) := by
  refine ⟨RawTree.wfNegIntro (RawTree.wfAllIntro _
    (RawTree.wfImpIntro ha.1 (RawTree.wfNegIntro (literalWF _)))),?_⟩
  intro v different
  apply RawTree.absentNegIntro
  by_cases same : (num y : M) = v
  · rw [same]
    exact RawTree.absentAllBound _ _
  · apply RawTree.absentAllIntro
    apply RawTree.absentImpIntro (ha.2 v (Ne.symm same))
    apply RawTree.absentNegIntro
    apply literalAbsent
    intro j yes
    by_cases atY : j = y
    · subst j
      exact Ne.symm same
    by_cases atX : j = x
    · subst j
      exact different
    have clash : false = true := (B.succAt_free atY atX).symm.trans yes
    cases clash

/-- Structural induction is on the fixed compiler template; all
register codes and the actual raw checks remain in the PA model. -/
theorem exprFacts (ρ : Fin n → M) (registers : Registers n)
    (numbers : ∀ v : Nat, Named (num v) (val ρ (registers.num v))) (a : B.X) :
    WF (val ρ (expr registers a)) ∧
    ∀ x : Nat, a.occurs x = false → Absent (num x) (val ρ (expr registers a)) := by
  induction a with
  | lit a =>
    refine ⟨literalWF a,?_⟩
    intro x absent
    apply literalAbsent
    intro j yes equal
    have same : x = j := num_inj.mp equal
    subst j
    have clash : false = true := absent.symm.trans yes
    cases clash
  | num v =>
    refine ⟨(numbers v).1,?_⟩
    intro x absent
    have different : x ≠ v := by simpa [B.X.occurs] using absent
    exact (numbers v).2 (num x) (fun equal => different (num_inj.mp equal))
  | neg a ih =>
    exact ⟨RawTree.wfNegIntro ih.1,fun x absent => RawTree.absentNegIntro (ih.2 x absent)⟩
  | imp a b ih jh =>
    refine ⟨RawTree.wfImpIntro ih.1 jh.1,?_⟩
    intro x absent
    rw [B.X.occurs,Bool.or_eq_false_iff] at absent
    exact RawTree.absentImpIntro (ih.2 x absent.1) (jh.2 x absent.2)
  | all v a ih =>
    refine ⟨RawTree.wfAllIntro _ ih.1,?_⟩
    intro x absent
    by_cases equal : x = v
    · subst x
      exact RawTree.absentAllBound _ _
    · apply RawTree.absentAllIntro
      exact ih.2 x (by simpa [B.X.occurs,equal] using absent)

#print axioms literalWF
#print axioms literalAbsent
#print axioms packNamed
#print axioms exprFacts
end LTF.RULES.RawTemplates
