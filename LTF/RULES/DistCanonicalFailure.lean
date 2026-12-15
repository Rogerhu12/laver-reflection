import LTF.RULES.NormRigid
import LTF.RULES.NormCanonical
import LTF.RULES.DistGeneral
import LTF.RULES.Undecided
import LTF.H6.FreeBoundary
import LTF.RULES.RawFormation

/-! The old-positive origin policy is too restrictive for distribution.
The counterexample keeps actual persistent support for the universally
closed identity. No claim is made against normal-form alignment or
the separate self/equality completion theorem. -/
namespace LTF.RULES.DistCanonicalFailure
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart negCode)
open Tower (names selector)
open LTF.LA2.Checker (WF)
open InstNorm (Protected)

variable {M : Type} [Ops M] [IsPA M]

private theorem wfCode (a : B.Fm) : WF (num a.code : M) := by
  induction a with
  | eq i j =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
    exact RawTree.wfEqIntro _ _
  | mem i j =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
    exact RawTree.wfMemIntro _ _
  | neg a ih =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
    exact RawTree.wfNegIntro ih
  | imp a b ih jh =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
    exact RawTree.wfImpIntro ih jh
  | all i a ih =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
    exact RawTree.wfAllIntro _ ih

theorem denialCode (n : Nat) :
    (num (KFailure.denial n).code : M) = Paths.denial n := by
  simp only [KFailure.denial,B.Fm.code,B.node,B.encList,id_eq,
    B.HeadCheck.numCons,KFailure.pathCode]
  <;> rfl

private theorem codeNeg (a : B.Fm) :
    (num (B.Fm.neg a).code : M) = negCode (num a.code) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

private theorem codeAll (i : Nat) (a : B.Fm) :
    (num (B.Fm.all i a).code : M) = atom 4 (num i) (num a.code) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

private theorem heldDenial (u : M) (n : Nat) : Protected u (KFailure.denial n) := by
  intro j free
  by_cases zero : j = 0
  · exact .inl zero
  · rw [InstNorm.denialFree n j zero] at free
    cases free

private theorem heldDummy (u : M) (n : Nat) :
    Protected u (.all 6 (.neg (KFailure.denial n))) := by
  intro j free
  by_cases zero : j = 0
  · exact .inl zero
  · have absent : (B.Fm.all 6 (.neg (KFailure.denial n))).free j = false := by
      simp [B.Fm.free,InstNorm.denialFree n j zero]
    rw [absent] at free
    cases free

theorem originPositive {h p s cut e t : M} (a : B.Fm)
    (isolated : NormRigid.Isolated e) (held : Protected (num 0 : M) a)
    (live : Stable.Live (names h) (chart selector) p s)
    (origins : NormCanonical.Origins p cut e t)
    (small : lt (num a.code) cut) (leaf : Free.Leaf (num a.code : M))
    (yes : bit t (num a.code)) :
    Free.Positive (names h) (chart selector) (num a.code) e := by
  obtain ⟨b,d,_,_,hit,root,source⟩ := origins _ small (wfCode a) leaf yes
  have output : d = num a.code := Norm.unique root (InstNorm.fixed e (num 0) a held)
  rw [output] at source
  have equal := NormRigid.preimage isolated a held source
  rw [equal] at hit
  exact live.positive (Free.byPositive hit)

def antecedent : M := negCode (Paths.denial 4)
def left : M := atom 4 (num 6) (atom 3 antecedent antecedent)
def right : M := atom 4 (num 6) antecedent
def formula : M := DistGeneral.code (num 6) antecedent antecedent
def cutoff : M := S formula

theorem fails {x p s t : M}
    (dx : Names.domain x (num 0)) (nonord : Chains.NonOrd x)
    (large : lt (KFailure.body 4) x) (different : x ≠ num 1)
    (live : Stable.Live (names (num 0)) (chart selector) p s)
    (compatible : Free.Compatible p s cutoff (pair x (num 0)) t)
    (origins : NormCanonical.Origins p cutoff (pair x (num 0)) t)
    (identity : bit t left) : ¬ bit t formula := by
  have isolated := NormRigid.single different
  have signs := Paths.noSigns4 dx nonord large
  have outer : lt formula (cutoff : M) := lt_succ_self _
  have smallInner : lt (atom 3 antecedent right) (cutoff : M) :=
    lt_trans (Choice.rightSmall 3 left (atom 3 antecedent right)) outer
  have smallA : lt (antecedent : M) cutoff :=
    lt_trans (Choice.leftSmall 3 antecedent right) smallInner
  have smallP : lt (Paths.denial 4 : M) cutoff :=
    lt_trans (Choice.negSmall (Paths.denial 4)) smallA
  have smallQ : lt (right : M) cutoff :=
    lt_trans (Choice.rightSmall 3 antecedent right) smallInner
  have falseP : ¬ bit t (Paths.denial 4) := by
    intro yes
    have small : lt (num (KFailure.denial 4).code : M) cutoff := by
      rw [denialCode]
      exact smallP
    have leaf : Free.Leaf (num (KFailure.denial 4).code : M) := by
      rw [denialCode]
      exact ⟨num 1,KFailure.body 4,.inr (.inr rfl)⟩
    have bitAt : bit t (num (KFailure.denial 4).code) := by
      rw [denialCode]
      exact yes
    have positive := originPositive (KFailure.denial 4) isolated
      (heldDenial (num 0) 4) live origins small leaf bitAt
    rw [denialCode] at positive
    exact signs.1 positive
  have falseQ : ¬ bit t (right : M) := by
    intro yes
    let q : B.Fm := .all 6 (.neg (KFailure.denial 4))
    have code : (num q.code : M) = right := by
      rw [codeAll,codeNeg,denialCode]
      rfl
    have small : lt (num q.code : M) cutoff := code.symm ▸ smallQ
    have leaf : Free.Leaf (num q.code : M) := by
      rw [code]
      exact ⟨num 6,antecedent,.inr (.inr rfl)⟩
    have bitAt : bit t (num q.code) := code.symm ▸ yes
    have positive := originPositive q isolated (heldDummy (num 0) 4)
      live origins small leaf bitAt
    rw [code] at positive
    have env := Paths.base dx
    obtain ⟨z,hz⟩ := Diagonal.existsLookup (pair x (num 0)) (num 6)
    have negP := Free.instantiate positive (env _ _ hz) ⟨hz,fun _ _ _ hit => hit⟩
    exact signs.2 (Free.negativeOfNeg negP)
  intro yes
  have implication := (compatible.imp outer).mp yes identity
  exact falseQ ((compatible.imp smallInner).mp implication
    ((compatible.neg smallA).mpr falseP))

/-- A real persistent source is exhibited, and its canonical completion
class is inhabited. Every table in that class rejects this distribution
instance while preserving the source identity. -/
theorem actual : ∃ x p s : M,
    Assignment.Admissible (names (num 0)) (pair x (num 0)) ∧
    Stable.Live (names (num 0)) (chart selector) p s ∧
    Free.Forces p s left (pair x (num 0)) True ∧
    (∃ t, Free.Compatible p s cutoff (pair x (num 0)) t ∧
      NormCanonical.Origins p cutoff (pair x (num 0)) t) ∧
    ∀ t, Free.Compatible p s cutoff (pair x (num 0)) t →
      NormCanonical.Origins p cutoff (pair x (num 0)) t → ¬ bit t formula := by
  obtain ⟨x,dx,nonord,big⟩ := Chains.large (add (KFailure.body 4 : M) (num 1))
  have large : lt (KFailure.body 4) x :=
    lt_of_le_of_lt (le_add_right _ _) big
  have one : lt (num 1) x := lt_of_le_of_lt (le_add_left _ _) big
  have different : x ≠ num 1 := by
    intro eq
    rw [eq] at one
    exact lt_irrefl _ one
  have env := Paths.base dx
  have identity : Free.Positive (names (num 0)) (chart selector) left (pair x (num 0)) :=
    Free.generalIdentity (num 6) antecedent _ env
  obtain ⟨p,s,live,forced⟩ := Stable.positiveIff.mp identity
  obtain ⟨t,compatible,_,origins,_⟩ := NormCanonical.nonempty live cutoff (pair x (num 0))
  refine ⟨x,p,s,env,live,forced,⟨t,compatible,origins⟩,?_⟩
  intro w comp orig
  have small : lt (left : M) cutoff :=
    lt_trans (Choice.leftSmall 3 left (atom 3 antecedent right)) (lt_succ_self formula)
  exact fails dx nonord large different live comp orig
    ((forced w (comp.atCode small)).mpr trivial)

#print axioms originPositive
#print axioms fails
#print axioms actual
end LTF.RULES.DistCanonicalFailure
