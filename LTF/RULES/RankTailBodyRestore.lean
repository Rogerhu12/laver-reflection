import LTF.RULES.RankTailWindowRecode
import LTF.RULES.RankBooleanSubst
import LTF.RULES.NormTransport

/-! Restore old-true universal keys whose bodies lie strictly below
the chosen degree. Bodies may contain quantifiers and negation.
The restored set uses the original finite key bound. It retains the
actual signed-source candidate and the original strict-lower reading;
no assertion of atomic-family extension is made here. -/
namespace LTF.RULES.RankTail.BodyRestore
open LTF.A.Model LTF.H6
open Diagonal (atom)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h p s plan top r chosen key z bound a b c d e f i j root rootEnv : M}

/-- Releasing the same protected binder also gives the same
structural body degree. This is independent of current lookup values. -/
theorem bodyDegree
    (wa : WF a) (wb : WF b)
    (left : Key.Graph (num 0) e (atom 4 i a) key)
    (right : Key.Graph (num 0) f (atom 4 j b) key)
    (first : Degree a c) (second : Degree b d) : c = d := by
  have sameBinder := Patch.sameBinder left right
  subst j
  obtain ⟨scope,leftKey,leftShape,adds,leftBody⟩ := left.all
  obtain ⟨otherScope,rightKey,rightShape,otherAdds,rightBody⟩ := right.all
  have sameKey : leftKey = rightKey :=
    (pair_inj (pair_inj (pair_inj (leftShape.symm.trans rightShape)).2).2).1
  have aligned : Key.Graph scope f b leftKey := by
    rw [sameKey]
    exact rightBody.changeScope
      (fun n => (otherAdds n).trans (adds n).symm)
  obtain ⟨firstBody,firstNorm⟩ := Norm.total (num 0) a scope
  obtain ⟨secondBody,secondNorm⟩ := Norm.total (num 0) b scope
  have sameNormal := Key.measureCoincide wa leftBody aligned firstNorm secondNorm
  have secondAt : Norm.Graph scope (num 0) b firstBody :=
    sameNormal.symm ▸ secondNorm
  obtain ⟨result,normal⟩ := Norm.total (num 0) firstBody (num 0)
  have update : Assignment.Change (num 0 : M) i (num 1) (num 0) :=
    ⟨Assignment.nilValue i,fun _ _ _ hit => hit⟩
  exact (NormTransport.underBinder wa adds update firstNorm first normal).trans
    (NormTransport.underBinder wb adds update secondAt second normal).symm

def BodyLow (r key : M) :=
  ∃ i a e d, WF a ∧ Degree a d ∧ lt d r ∧
    Key.Graph (num 0) e (atom 4 i a) key

theorem bodyLowDefined (r : M) : Definable (BodyLow r) := by
  unfold Definable BodyLow atom
  repeat' first
    | apply app₁ NormImages.wfDefined
    | apply app₂ KeyDegree.defined
    | apply app₄ Key.defGraph
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_and
    | apply dp_ex

theorem bodyLowAt (wf : WF a)
    (graph : Key.Graph (num 0) e (atom 4 i a) key)
    (rank : Degree a d) : BodyLow r key ↔ lt d r := by
  constructor
  · rintro ⟨j,b,f,c,wb,other,small,head⟩
    have same := bodyDegree wf wb graph head rank other
    exact same.symm ▸ small
  · exact fun small => ⟨i,a,e,d,wf,rank,small,graph⟩

theorem bodyFamily (wf : WF a)
    (graph : Key.Graph (num 0) e (atom 4 i a) key)
    (low : BodyLow r key) : RankSlice.Family r a := by
  obtain ⟨degree,rank⟩ := KeyDegree.total a
  exact ⟨wf,degree,rank,(bodyLowAt wf graph rank).mp low⟩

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
    Truncate.Read (Terminal P h p plan top r chosen) c e ↔
      Truncate.Read P c e := by
  obtain ⟨output,graph⟩ := Key.total e c (num 0)
  exact (Truncate.readAt graph).trans
    ((lowerTruth predicate formed degree origin member graph).trans
      (Truncate.readAt graph).symm)

theorem restored (predicate : Definable P)
    (graph : Key.Graph (num 0) e (atom 4 i a) key)
    (low : BodyLow r key) (old : Truncate.Read P (atom 4 i a) e) :
    Truncate.Read (Terminal P h p plan top r chosen) (atom 4 i a) e := by
  have leaf := Key.leaf graph ⟨i,a,.inr (.inr rfl)⟩
  have yes := (BooleanValue.truthLeaf predicate leaf).mp
    ((Truncate.readAt graph).mp old)
  exact (Truncate.readAt graph).mpr
    ((BooleanValue.truthLeaf
      (terminalDefined predicate h p plan top r chosen) leaf).mpr (.inr ⟨yes,low⟩))

theorem falseOld (predicate : Definable P)
    (graph : Key.Graph (num 0) e (atom 4 i a) key)
    (low : BodyLow r key)
    (failed : ¬ Truncate.Read (Terminal P h p plan top r chosen) (atom 4 i a) e) :
    ¬ Truncate.Read P (atom 4 i a) e :=
  fun old => failed (restored predicate graph low old)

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

#print axioms bodyDegree
#print axioms bodyLowAt
#print axioms lowerRead
#print axioms restored
#print axioms recode
end LTF.RULES.RankTail.BodyRestore
