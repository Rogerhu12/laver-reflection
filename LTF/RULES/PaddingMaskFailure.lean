import LTF.RULES.DistCompletion
import LTF.RULES.RankSlice
import LTF.RULES.KeyPaddingBatch

/-! Fresh padding preserves the actual formula key, but it need not
preserve an individual finite mask.  This remains false after the
support has been restricted to a strictly lower structural degree.
The source below is a mask at challenge zero, not a persistent seed.
-/
namespace LTF.RULES.PaddingMaskFailure
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next chart)
open Tower (names selector)
open Chains (NonOrd Route)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]

private theorem pathWF (n : Nat) (i : M) : WF (KFailure.path n i) := by
  induction n generalizing i with
  | zero => exact RawTree.wfMemIntro (num 0) i
  | succ n ih =>
    exact RawTree.wfNegIntro
      (RawTree.wfAllIntro (S i)
        (RawTree.wfImpIntro (RawTree.wfMemIntro (S i) i)
          (RawTree.wfNegIntro (ih (S i)))))

theorem denialWF (n : Nat) : WF (Paths.denial n : M) :=
  RawTree.wfAllIntro (num 1) (RawTree.wfNegIntro (pathWF n (num 1)))

/-- Storing an actual route endpoint at a fresh coordinate makes it
eligible for the unchanged selector.  The body now has the opposite
global sign. -/
theorem negativeAfter {x e j z f : M} (n : Nat)
    (root : Lookup e (num 0) x) (nonord : NonOrd x)
    (domain : names (num 0) z) (route : Route n x z)
    (different : num 0 ≠ j) (padding : Assignment.Change e j z f) :
    Free.Negative (names (num 0)) (chart selector) (Paths.denial n) f := by
  have old : Lookup f (num 0) x := padding.2 (num 0) different x root
  have selected := Tower.available (num 1) (KFailure.body n) f j z padding.1
  obtain ⟨v,next⟩ := Choice.nextExists f (num 1) z
  have base := next.1.2 (num 0) (Ne.symm B.HeadCheck.oneNe) x old
  have positive := Paths.supply n base next.1.1 nonord domain route
  exact Free.negativeAll domain selected next (Free.Intro.deny positive)

/-- A globally negative leaf cannot occur positively in any actual
mask, even when the challenge of that mask is unrelated to the
challenge used to extract the negative mark. -/
theorem noPositiveMask {D : M → Prop} {W : Choice.Choices M} {a f : M}
    (leaf : Free.Leaf a) (negative : Free.Negative D W a f) :
    ∀ b q r, Free.Mask D W b q r → ¬ mark q a f := by
  obtain ⟨u,v,mask,forced⟩ := negative (num 0)
  have hit := Free.forceNeg mask leaf forced
  exact fun _ _ _ other yes => Free.coherent other mask a f yes hit

/-- The two exact padding images satisfy their proved key-preservation
specifications.  Nevertheless they cannot be semantic masks at any
challenge.  Every original entry already lies below the degree of
one fixed larger universal. -/
theorem counterexample :
    ∃ bound p s e j z f q r : M,
      KeyDegree.Degree (atom 4 (num 6) (Paths.denial 4)) bound ∧
      Free.Mask (names (num 0)) (chart selector) (num 0) p s ∧
      (∀ c v, mark p c v ∨ mark s c v → RankSlice.Family bound c) ∧
      Assignment.Admissible (names (num 0)) e ∧
      mark p (Paths.denial 4) e ∧
      lt (add p s) j ∧ lt (Paths.denial 4) j ∧ lt (num 1) j ∧
      names (num 0) z ∧ Next e j z f ∧
      Assignment.Admissible (names (num 0)) f ∧
      (∀ d, Key.Graph (num 0) e (Paths.denial 4) d ↔
        Key.Graph (num 0) f (Paths.denial 4) d) ∧
      KeyPadding.Image (KeyPadding.Eligible (num 0)) p j z q ∧
      KeyPadding.Image (KeyPadding.Eligible (num 0)) s j z r ∧
      KeyPadding.Preserves (num 0) p j z q ∧
      KeyPadding.Preserves (num 0) s j z r ∧
      ∀ b, ¬ Free.Mask (names (num 0)) (chart selector) b q r := by
  obtain ⟨x,domainX,nonord,large⟩ := Chains.large (KFailure.body 4 : M)
  let e := pair x (num 0)
  have admitted : Assignment.Admissible (names (num 0)) e := Paths.base domainX
  have formed : WF (Paths.denial 4 : M) := denialWF 4
  obtain ⟨degree,inner⟩ := KeyDegree.total (Paths.denial 4 : M)
  obtain ⟨bound,outer⟩ := KeyDegree.total (atom 4 (num 6) (Paths.denial 4 : M))
  have member : RankSlice.Family bound (Paths.denial 4 : M) :=
    ⟨formed,degree,inner,KeyDegree.forallBody formed outer inner⟩
  obtain ⟨p₀,s₀,original,old⟩ := DistCompletion.denialAtZero nonord large
  obtain ⟨p,left⟩ := RankSlice.clip p₀ bound
  obtain ⟨s,right⟩ := RankSlice.clip s₀ bound
  have source := RankSlice.mask original left right
  have hit : mark p (Paths.denial 4) e := left.keeps member old
  have closed : ∀ c v, mark p c v ∨ mark s c v → RankSlice.Family bound c :=
    fun _ _ own => own.elim left.member right.member
  obtain ⟨z,domainZ,route⟩ := Chains.witness 4 domainX
  obtain ⟨j,q,r,above,binder,positive,negative,keepPositive,keepNegative⟩ :=
    KeyPadding.batch (num 0) p s (num 1) z domainZ
  obtain ⟨f,padding,targetHit⟩ := positive.forward hit ⟨formed,admitted⟩
  have low : lt (Paths.denial 4 : M) j :=
    lt_trans (lt_trans (fst_lt_pair (Paths.denial 4) e) (Names.bit_lt hit))
      (lt_of_le_of_lt (le_add_right p s) above)
  have different : (num 0 : M) ≠ j := by
    intro eq
    rw [← eq] at binder
    exact not_lt_zero _ binder
  have bad := negativeAfter 4 (Assignment.first x (num 0)) nonord
    domainZ route different padding.1
  have impossible := noPositiveMask
    (show Free.Leaf (Paths.denial 4 : M) from
      ⟨num 1,KFailure.body 4,.inr (.inr rfl)⟩) bad
  refine ⟨bound,p,s,e,j,z,f,q,r,outer,source,closed,admitted,hit,
    above,low,binder,domainZ,padding,
    Assignment.preserves admitted domainZ padding.1,?_,
    positive,negative,keepPositive,keepNegative,?_⟩
  · exact fun _ => KeyReading.graphFresh formed
      (RawTree.freshAbove formed (.inl low)) padding.1
  · exact fun b mask => impossible b q r mask targetHit

#print axioms denialWF
#print axioms negativeAfter
#print axioms noPositiveMask
#print axioms counterexample
end LTF.RULES.PaddingMaskFailure
