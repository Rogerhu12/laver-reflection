import LTF.RULES.RankTailWindowRecode
import LTF.RULES.RankBooleanSubst
import LTF.RULES.RankTailFiniteCut
import LTF.RULES.RankTailMarkedDist

/-! Universal-body restoration by the Boolean hull of lower leaves.
The hull can contain arbitrary internally finite Boolean syntax,
including negated quantifiers. Membership is proved independent of
the representative of a universal key, rather than inferred from a
bound on that universal's degree. -/
namespace LTF.RULES.RankTail.BodyHull
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (negCode)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF)
open Patch (Read)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h p s plan top r chosen key z bound a b c e f i j root rootEnv : M}

/-- Same-key transport of an internal Boolean-hull certificate.
The induction visits source Boolean nodes, and the leaf case uses
the proved equality of ordinary structural normal forms. -/
theorem keyHull (member : RankBoolean.Hull r a) (formed : WF b)
    (left : Key.Graph (num 0) e a key)
    (right : Key.Graph (num 0) f b key) :
    RankBoolean.Hull r b := by
  let R := fun c : M => RankBoolean.Hull r c → ∀ d output,
    WF d → Key.Graph (num 0) e c output →
      Key.Graph (num 0) f d output → RankBoolean.Hull r d
  have defined : Definable R := by
    unfold Definable R
    apply dp_imp (app₁ (RankBoolean.defined r) (dt_var 0))
    apply dp_all
    apply dp_all
    apply dp_imp (app₁ NormImages.wfDefined (dt_var 1))
    apply dp_imp
    · exact app₄ Key.defGraph (dt_const (num 0)) (dt_const e)
        (dt_var 2) (dt_var 0)
    apply dp_imp
    · exact app₄ Key.defGraph (dt_const (num 0)) (dt_const f)
        (dt_var 1) (dt_var 0)
    exact app₁ (RankBoolean.defined r) (dt_var 1)
  have result : R a := by
    apply strong_induction_on a defined
    intro c ih covered d output wf first second
    obtain ⟨visits,hit,closed⟩ := covered
    rcases closed c hit with family | ⟨child,shape,childHit⟩ |
      ⟨leftChild,rightChild,shape,leftHit,rightHit⟩
    · obtain ⟨oldWF,q,oldRank,small⟩ := family
      obtain ⟨other,otherRank⟩ := KeyDegree.total d
      have same := Key.measureCoincide oldWF first second oldRank otherRank
      exact RankBoolean.base ⟨wf,other,otherRank,same ▸ small⟩
    · subst c
      obtain ⟨childKey,keyShape,childGraph⟩ := first.neg
      have mapped : Key.Graph (num 0) f d (negCode childKey) :=
        keyShape ▸ second
      obtain ⟨other,otherShape,otherGraph⟩ := mapped.outputNeg
      have otherWF : WF other := NormImages.wfNeg (otherShape ▸ wf)
      have transferred := ih child (Choice.negSmall child)
        ⟨visits,childHit,closed⟩ other childKey otherWF childGraph otherGraph
      exact otherShape.symm ▸ RankBoolean.negate transferred
    · subst c
      obtain ⟨leftKey,rightKey,keyShape,leftGraph,rightGraph⟩ := first.imp
      have mapped : Key.Graph (num 0) f d (atom 3 leftKey rightKey) :=
        keyShape ▸ second
      obtain ⟨otherLeft,otherRight,otherShape,otherLeftGraph,otherRightGraph⟩ :=
        mapped.outputImp
      have otherWF := NormImages.wfImp (otherShape ▸ wf)
      have firstTransferred := ih leftChild (Choice.leftSmall 3 leftChild rightChild)
        ⟨visits,leftHit,closed⟩ otherLeft leftKey otherWF.1 leftGraph otherLeftGraph
      have secondTransferred := ih rightChild (Choice.rightSmall 3 leftChild rightChild)
        ⟨visits,rightHit,closed⟩ otherRight rightKey otherWF.2 rightGraph otherRightGraph
      exact otherShape.symm ▸ RankBoolean.imply firstTransferred secondTransferred
  exact result member b key formed left right

/-- Release both representatives at one identical actual value.
This uses no admissibility or response assumption: hull membership
is a syntactic fact about the two released bodies. -/
theorem hullAcross (formed : WF b)
    (left : Key.Graph (num 0) e (atom 4 i a) key)
    (right : Key.Graph (num 0) f (atom 4 j b) key)
    (member : RankBoolean.Hull r a) : RankBoolean.Hull r b := by
  obtain ⟨updated,next⟩ := Choice.nextExists e i (num 1)
  obtain ⟨otherUpdated,otherNext⟩ := Choice.nextExists f j (num 1)
  obtain ⟨bodyKey,first,second⟩ :=
    _root_.LTF.RULES.RankTail.releaseHeads (RankBoolean.formed member)
      left right next otherNext
  exact keyHull member formed first second

def BodyLow (r key : M) :=
  ∃ i a e, RankBoolean.Hull r a ∧ Key.Graph (num 0) e (atom 4 i a) key

theorem bodyLowDefined (r : M) : Definable (BodyLow r) := by
  unfold Definable BodyLow atom
  repeat' first
    | apply app₁ (RankBoolean.defined r)
    | apply app₄ Key.defGraph
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_and
    | apply dp_ex

theorem bodyLowAt (formed : WF a)
    (graph : Key.Graph (num 0) e (atom 4 i a) key) :
    BodyLow r key ↔ RankBoolean.Hull r a := by
  constructor
  · rintro ⟨j,b,f,covered,other⟩
    exact hullAcross formed other graph covered
  · exact fun covered => ⟨i,a,e,covered,graph⟩

def Terminal (P : M → Prop) (h p plan top r chosen key : M) :=
  WindowPatch.Terminal P h p plan top r chosen key ∨
    (P key ∧ BodyLow r key)

theorem terminalDefined (predicate : Definable P) (h p plan top r chosen : M) :
    Definable (Terminal P h p plan top r chosen) := by
  unfold Definable Terminal
  exact dp_or
    (app₁ (WindowPatch.terminalDefined predicate h p plan top r chosen) (dt_var 0))
    (dp_and (app₁ predicate (dt_var 0)) (app₁ (bodyLowDefined r) (dt_var 0)))

theorem lowerTruth (predicate : Definable P)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (member : RankBoolean.Hull r c) (graph : Key.Graph (num 0) f c key) :
    BooleanValue.Truth (Terminal P h p plan top r chosen) key ↔
      BooleanValue.Truth P key := by
  apply Patch.Protected.hullAgreement
    (terminalDefined predicate h p plan top r chosen) predicate _ member graph
  intro code output family leaf reading
  obtain ⟨wf,q,rank,small⟩ := family
  have low : Patch.Low r output := (Patch.lowAt wf reading rank).mpr (.inl small)
  have different : output ≠ chosen := by
    intro equal
    have same := Key.measureCoincide formed origin (equal ▸ reading) degree rank
    rw [← same] at small
    exact lt_irrefl _ small
  constructor
  · rintro (window | ⟨old,_⟩)
    · rcases window with ⟨old,_⟩ | equal
      · exact old
      · exact (different equal).elim
    · exact old
  · exact fun old => .inl (.inl ⟨old,.inr (.inl low)⟩)

theorem lowerRead (predicate : Definable P)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (member : RankBoolean.Hull r c) :
    Read (Terminal P h p plan top r chosen) c e ↔ Read P c e := by
  obtain ⟨output,graph⟩ := Key.total e c (num 0)
  exact (Patch.readAt graph).trans
    ((lowerTruth predicate formed degree origin member graph).trans
      (Patch.readAt graph).symm)

theorem restored (predicate : Definable P)
    (graph : Key.Graph (num 0) e (atom 4 i a) key)
    (low : BodyLow r key) (old : Read P (atom 4 i a) e) :
    Read (Terminal P h p plan top r chosen) (atom 4 i a) e := by
  have leaf := Key.leaf graph ⟨i,a,.inr (.inr rfl)⟩
  have yes := (BooleanValue.truthLeaf predicate leaf).mp ((Patch.readAt graph).mp old)
  exact (Patch.readAt graph).mpr
    ((BooleanValue.truthLeaf
      (terminalDefined predicate h p plan top r chosen) leaf).mpr (.inr ⟨yes,low⟩))

theorem falseOld (predicate : Definable P)
    (graph : Key.Graph (num 0) e (atom 4 i a) key)
    (low : BodyLow r key)
    (failed : ¬ Read (Terminal P h p plan top r chosen) (atom 4 i a) e) :
    ¬ Read P (atom 4 i a) e :=
  fun old => failed (restored predicate graph low old)

/-- All actual tails are preserved for the restored class. Raw
Safe/Subst preserves the Boolean hull, and the distribution tail
restores its old-true right universal in the same operation. -/
theorem tailOfOld {head tail : M} (predicate : Definable P)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (law : FiniteCut.Clause head tail)
    (graph : Key.Graph (num 0) e head key) (low : BodyLow r key)
    (old : Read P tail e) :
    Read (Terminal P h p plan top r chosen) tail e := by
  rcases law with ⟨x,y,a,rfl,wf,safe,sub⟩ |
    ⟨i,a,b,rfl,rfl,wa,wb,_⟩ | ⟨i,a,rfl,rfl,wf⟩
  · have covered := (bodyLowAt wf graph).mp low
    exact (lowerRead predicate formed degree origin
      (RankBoolean.substitution covered safe sub)).mpr old
  · have covered := (bodyLowAt (RawTree.wfImpIntro wa wb) graph).mp low
    have children := RankBoolean.implication covered
    obtain ⟨rightKey,rightGraph⟩ := Key.total e (atom 4 i b) (num 0)
    have rightLow : BodyLow r rightKey := ⟨i,b,e,children.2,rightGraph⟩
    apply (Patch.implication
      (terminalDefined predicate h p plan top r chosen) a (atom 4 i b) e).mpr
    intro condition
    have before := (lowerRead predicate formed degree origin children.1).mp condition
    exact restored predicate rightGraph rightLow
      ((Patch.implication predicate a (atom 4 i b) e).mp old before)
  · exact (lowerRead predicate formed degree origin
      ((bodyLowAt wf graph).mp low)).mpr old

/-- The enlarged restored set still lies in the original finite
key bound, and the exact actual positive and negative source
requirements are preserved by the constructed code. -/
theorem recode (candidate : Coded.Candidate h p s plan top bound z)
    (selected : Truncate.Universal chosen) (smallChosen : lt chosen bound)
    (safe : ¬ Windows.Source h s plan top chosen) :
    ∃ fresh, Coded.Candidate h p s plan top bound fresh ∧
      ∀ key, Coded.Terminal fresh key ↔
        Terminal (Coded.Terminal z) h p plan top r chosen key := by
  apply Coded.recode (h := h) (p := p) (s := s)
    (plan := plan) (top := top) (bound := bound)
    (terminalDefined (Coded.terminalDefined z) h p plan top r chosen)
  · intro key ordinary
    constructor
    · rintro (window | ⟨old,_⟩)
      · exact (Coded.patchOrdinary selected ordinary).mp window
      · exact (Coded.terminalOrdinary ordinary).mp old
    · exact fun atomic =>
        .inl ((Coded.patchOrdinary selected ordinary).mpr atomic)
  · intro key universal yes
    rcases yes with window | ⟨old,_⟩
    · exact Coded.patchBounded candidate.1 smallChosen universal window
    · rcases old with atomic | ⟨_,hit⟩
      · exact (Coded.atomicNotUniversal atomic universal).elim
      · exact Coded.codeBitBelow candidate.1 hit
  · intro key source
    exact .inl (candidate.patchPositive source)
  · intro key source yes
    rcases yes with window | ⟨old,_⟩
    · exact candidate.patchNegative safe source window
    · exact candidate.2.2 key source old

#print axioms keyHull
#print axioms hullAcross
#print axioms bodyLowAt
#print axioms lowerRead
#print axioms tailOfOld
#print axioms recode
end LTF.RULES.RankTail.BodyHull
