import LTF.RULES.RankTailBodyRestore
import LTF.RULES.RankTailFiniteCut
import LTF.RULES.RankTailTable

/-! The restored class is closed under all three actual raw tails.
The proof reads the original tail from the same actual joint table;
it does not presume a response in an enlarged or modified family.
The output is a genuine finite signed candidate, with these rows
verified, rather than an asserted completion of the entire family. -/
namespace LTF.RULES.RankTail.BodyRestore
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF)
open FiniteCut (Clause)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h p s u v plan top r chosen z bound key root rootEnv head tail e cut tableCode : M}

/-- A distribution consequent is handled as a whole. Its fresh
guard is unchanged below r, and its old-true right universal is
restored by the same body predicate. -/
theorem tailOfOld (predicate : Definable P)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (law : Clause head tail)
    (graph : Key.Graph (num 0) e head key) (low : BodyLow r key)
    (old : Truncate.Read P tail e) :
    Truncate.Read (Terminal P h p plan top r chosen) tail e := by
  rcases law with ⟨x,y,a,rfl,wf,safe,sub⟩ |
    ⟨i,a,b,rfl,rfl,wa,wb,_⟩ | ⟨i,a,rfl,rfl,wf⟩
  · have member := RankBoolean.substitution
      (RankBoolean.base (bodyFamily wf graph low)) safe sub
    exact (lowerRead predicate formed degree origin member).mpr old
  · obtain ⟨_,bodyDegree,bodyRank,small⟩ :=
      bodyFamily (RawTree.wfImpIntro wa wb) graph low
    obtain ⟨leftDegree,rightDegree,leftRank,rightRank,leftLower,rightLower⟩ :=
      KeyDegree.implication bodyRank
    have leftMember : RankBoolean.Hull r a :=
      RankBoolean.base ⟨wa,leftDegree,leftRank,lt_trans leftLower small⟩
    obtain ⟨rightKey,rightGraph⟩ := Key.total e (atom 4 i b) (num 0)
    have rightLow : BodyLow r rightKey :=
      ⟨i,b,e,rightDegree,wb,rightRank,lt_trans rightLower small,rightGraph⟩
    apply (Truncate.implication
      (terminalDefined predicate h p plan top r chosen) a (atom 4 i b) e).mpr
    intro condition
    have before := (lowerRead predicate formed degree origin leftMember).mp condition
    have yes := (Truncate.implication predicate a (atom 4 i b) e).mp old before
    exact restored predicate rightGraph rightLow yes
  · exact (lowerRead predicate formed degree origin
      (RankBoolean.base (bodyFamily wf graph low))).mpr old

/-- The original tail is read from a real local projection of the
given joint table. The self case uses the table's actual checked
self law, rather than a supplied instantiated rule. -/
theorem tableTail
    (actual : GlobalFiniteTable h u v cut tableCode)
    (typed : Assignment.Admissible (names h) e)
    (point : lt (pair (atom 3 head tail) e) cut)
    (law : Clause head tail) (yes : mark tableCode head e) :
    mark tableCode tail e := by
  obtain ⟨row,good,matching⟩ := actual.1 (atom 3 head tail) e typed point
  have headSmall : lt head (S (atom 3 head tail)) :=
    lt_trans (Choice.leftSmall 3 head tail) (lt_succ_self _)
  have tailSmall : lt tail (S (atom 3 head tail)) :=
    lt_trans (Choice.rightSmall 3 head tail) (lt_succ_self _)
  have before : bit row head := (matching head headSmall).mpr yes
  have after : bit row tail := by
    rcases law with ⟨x,y,a,rfl,wf,safe,sub⟩ |
      ⟨i,a,b,rfl,rfl,wa,wb,fresh⟩ | ⟨i,a,rfl,rfl,wf⟩
    · exact (good.1.imp (lt_succ_self (KeyTruth.instCode x a tail))).mp
        (good.2.1 x y a tail (lt_succ_self _) wf safe sub) before
    · exact (good.1.imp (lt_succ_self (DistGeneral.code i a b))).mp
        (good.2.2.1 i a b wa wb fresh (lt_succ_self _)) before
    · exact good.2.2.2.2.1 i _ wf headSmall before
  exact (matching tail tailSmall).mp after

/-- No new same-family response is assumed. Matching is solely
between the original reading and the one actual original table. -/
theorem tailFromTable (predicate : Definable P)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (actual : GlobalFiniteTable h u v cut tableCode)
    (reading : ∀ code env, WF code →
      Assignment.Admissible (names h) env → lt (pair code env) cut →
      (Truncate.Read P code env ↔ mark tableCode code env))
    (typed : Assignment.Admissible (names h) e)
    (point : lt (pair (atom 3 head tail) e) cut)
    (law : Clause head tail)
    (graph : Key.Graph (num 0) e head key) (low : BodyLow r key)
    (oldHead : Truncate.Read P head e) :
    Truncate.Read (Terminal P h p plan top r chosen) tail e := by
  obtain ⟨i,a,shape,wf⟩ := law.universalHead
  have headWF : WF head := shape.symm ▸ RawTree.wfAllIntro i wf
  obtain ⟨q,rank⟩ := KeyDegree.total head
  have tailWF : WF tail := RankBoolean.formed (law.lower rank)
  have headPoint := MultiArchiveMax.pointSmall
    (.inl (Choice.leftSmall 3 head tail)) point
  have tailPoint := MultiArchiveMax.pointSmall
    (.inl (Choice.rightSmall 3 head tail)) point
  have marked := (reading head e headWF typed headPoint).mp oldHead
  have trueTail := tableTail actual typed point law marked
  exact tailOfOld predicate formed degree origin law graph low
    ((reading tail e tailWF typed tailPoint).mpr trueTail)

/-- The finite code is constructed, and every original-prefix
inst/self/dist row with an old-true restored head is checked in the
same output reading. This does not assert validity for other heads. -/
theorem recodeTable
    (candidate : Coded.Candidate h p s plan top bound z)
    (selected : Truncate.Universal chosen) (smallChosen : lt chosen bound)
    (safe : ¬ Windows.Source h s plan top chosen)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (actual : GlobalFiniteTable h u v cut tableCode)
    (reading : ∀ code env, WF code →
      Assignment.Admissible (names h) env → lt (pair code env) cut →
      (Truncate.Read (Coded.Terminal z) code env ↔ mark tableCode code env)) :
    ∃ fresh, Coded.Candidate h p s plan top bound fresh ∧
      (∀ key, Coded.Terminal fresh key ↔
        Terminal (Coded.Terminal z) h p plan top r chosen key) ∧
      ∀ head tail env key,
        Assignment.Admissible (names h) env →
        lt (pair (atom 3 head tail) env) cut →
        Clause head tail → Key.Graph (num 0) env head key →
        BodyLow r key → Truncate.Read (Coded.Terminal z) head env →
        Truncate.Read (Coded.Terminal fresh) tail env := by
  obtain ⟨fresh,valid,same⟩ := recode (r := r) candidate selected smallChosen safe
  refine ⟨fresh,valid,same,?_⟩
  intro head tail env key typed point law graph low yes
  have restoredTail := tailFromTable (h := h) (p := p) (plan := plan) (top := top)
    (Coded.terminalDefined z)
    formed degree origin actual reading typed point law graph low yes
  have predicates : Coded.Terminal fresh =
      Terminal (Coded.Terminal z) h p plan top r chosen :=
    funext fun output => propext (same output)
  rw [predicates]
  exact restoredTail

#print axioms tailOfOld
#print axioms tableTail
#print axioms tailFromTable
#print axioms recodeTable
end LTF.RULES.RankTail.BodyRestore
