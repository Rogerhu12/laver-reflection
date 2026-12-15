import LTF.RULES.RankTailReachEnvironment
import LTF.RULES.KeyAgreement
import LTF.RULES.KeyPointBound
import LTF.RULES.RankTailCodedCandidate

/-! A finite catalogue of possible essential-parent keys at one
fixed child assignment.  The parent's original assignment is not
bounded: updating its bound variable leaves the whole universal
key unchanged, so that key has a representative at the child
assignment itself. -/
namespace LTF.RULES.RankTail.ParentCatalogue
open LTF.A.Model LTF.H6
open Diagonal (atom)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {syntaxBound childEnv keys bound scope e i body x key : M}

/-- Erasing the bound-variable value gives an actual key graph at
the updated assignment, with exactly the original output code. -/
theorem atChild (wf : WF body) (step : Choice.Next e i x childEnv)
    (original : Key.Graph scope e (atom 4 i body) key) :
    Key.Graph scope childEnv (atom 4 i body) key := by
  obtain ⟨updated,graph⟩ := Key.total childEnv (atom 4 i body) scope
  have same := Key.absentChange (RawTree.wfAllIntro i wf)
    (RawTree.absentAllBound i body) step.1 original graph
  exact same.symm ▸ graph

def Possible (syntaxBound childEnv key : M) :=
  ∃ i body, lt (atom 4 i body) syntaxBound ∧ WF body ∧
    Key.Graph (num 0) childEnv (atom 4 i body) key

def Code (syntaxBound childEnv keys : M) :=
  ∀ key, bit keys key ↔ Possible syntaxBound childEnv key

theorem possibleDefined (syntaxBound childEnv : M) :
    Definable (Possible syntaxBound childEnv) := by
  unfold Definable Possible Diagonal.atom
  repeat' first
    | apply app₁ NormImages.wfDefined
    | apply app₄ Key.defGraph
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_and
    | apply dp_ex

theorem codeDefined (syntaxBound childEnv : M) :
    Definable (Code syntaxBound childEnv) := by
  unfold Definable Code
  apply dp_all
  exact dp_iff (dp_bit (dt_var 1) (dt_var 0))
    (app₁ (possibleDefined syntaxBound childEnv) (dt_var 0))

theorem possibleBound (syntaxBound childEnv : M) :
    ∃ bound, ∀ key, Possible syntaxBound childEnv key → lt key bound := by
  obtain ⟨bound,bounded⟩ := Key.pointBound (pair syntaxBound (S childEnv))
  refine ⟨bound,?_⟩
  rintro key ⟨i,body,small,wf,graph⟩
  exact bounded (atom 4 i body) childEnv key
    (pair_lt_pair small (lt_succ_self childEnv)) graph

/-- This code and its size bound are chosen before the mask,
the essential-parent witness, or the parent's source assignment. -/
theorem prepare (syntaxBound childEnv : M) :
    ∃ bound keys, lt keys (pow (num 2) bound) ∧ Code syntaxBound childEnv keys ∧
      ∀ key, bit keys key → lt key bound := by
  obtain ⟨bound,bounded⟩ := possibleBound syntaxBound childEnv
  obtain ⟨keys,small,matching⟩ :=
    Coded.boundedCode (possibleDefined syntaxBound childEnv) bound bounded
  exact ⟨bound,keys,small,matching,fun key hit => bounded key ((matching key).mp hit)⟩

theorem Code.accept (catalogue : Code syntaxBound childEnv keys)
    (small : lt (atom 4 i body) syntaxBound) (wf : WF body)
    (step : Choice.Next e i x childEnv)
    (original : Key.Graph (num 0) e (atom 4 i body) key) :
    bit keys key :=
  (catalogue key).mpr ⟨i,body,small,wf,atChild wf step original⟩

theorem Code.represent (catalogue : Code syntaxBound childEnv keys) (hit : bit keys key) :
    ∃ i body, lt (atom 4 i body) syntaxBound ∧ WF body ∧
      Key.Graph (num 0) childEnv (atom 4 i body) key :=
  (catalogue key).mp hit

#print axioms atChild
#print axioms prepare
#print axioms Code.accept
end LTF.RULES.RankTail.ParentCatalogue
