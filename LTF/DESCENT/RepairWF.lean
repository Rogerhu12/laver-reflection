import LTF.DESCENT.Repair

/-! Every raw input yields a well-formed result, by the actual fold
invariant in the arithmetic model. Unused child values are harmless. -/
namespace LTF.DESCENT.Repair
open LTF.A.Model LTF.H6 LTF.B.HeadCheck
open LTF.RULES LTF.RULES.RawTree LTF.RULES.RawAccess LTF.RULES.RawRun
open LTF.LA2.Checker (WF)
open LTF.DESCENT.Code
open LTF.B.Raw (A)
open LTF.H6.Diagonal (atom)
open LTF.H6.Choice (negCode)
variable {M : Type} [Ops M] [IsPA M]

theorem produced {n a b u v y : M} (l : RawFold.Left n a) (r : RawFold.Right n b)
    (p : WF (padded u)) (q : WF (padded v)) (h : Runs step (frame (num 0) n u v) y) :
    WF y := by
  have root := frameNode (num 0) n u v
  have i := RawFold.leftFrom root l
  have j := RawFold.rightFrom root r
  have x := padRun (frameFirst (num 0) n u v)
  have z := padRun (frameSecond (num 0) n u v)
  obtain ⟨k,hk⟩ := RawRun.total nodeP.hd (frame (num 0) n u v)
  unfold step mux at h
  rcases branch hk (show Runs (.lit 0) _ (num 0) from rfl) h with ⟨_,hit⟩|⟨_,h⟩
  · rw [RawRun.unique hit (two 0 i j)]
    exact wfEqIntro _ _
  rcases branch hk (show Runs (.lit 1) _ (num 1) from rfl) h with ⟨_,hit⟩|⟨_,h⟩
  · rw [RawRun.unique hit (two 1 i j)]
    exact wfMemIntro _ _
  rcases branch hk (show Runs (.lit 2) _ (num 2) from rfl) h with ⟨_,hit⟩|⟨_,h⟩
  · rw [RawRun.unique hit (RawTree.one 2 x)]
    exact wfNegIntro p
  rcases branch hk (show Runs (.lit 3) _ (num 3) from rfl) h with ⟨_,hit⟩|⟨_,hit⟩
  · rw [RawRun.unique hit (two 3 x z)]
    exact wfImpIntro p q
  · rw [RawRun.unique hit (two 4 i z)]
    exact wfAllIntro _ q

theorem formed (p : M) : WF (code p) := by
  apply RawFold.invariant (.lit 0) A.id step _ invariantDef (num 0) _ _
    (show Runs (.lit 0) p (num 0) from rfl)
    (show Runs A.id p p from rfl) (computes p)
  · simp only [padded,↓reduceIte]
    exact wfEqIntro _ _
  intro n a b u v y _ l r hu hv run
  have w := produced l r hu hv run
  rwa [keep w]

end LTF.DESCENT.Repair
