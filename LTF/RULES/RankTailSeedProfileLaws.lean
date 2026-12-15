import LTF.RULES.RankTailSeedProfile

/-! Every realized lower profile already satisfies all lower window
rules. This uses its single actual stable witness, without identifying
the restricted maximum with the unrestricted Coded maximum. -/
namespace LTF.RULES.RankTail.SeedProfile
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r p s plan n start bottom bound z seed q : M}

theorem Candidate.lowerValid
    (candidate : Candidate h r p s plan bottom bound z)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le (S r) n) (first : Lookup plan (num 0) bottom)
    (lower : lt q r) :
    MajorWindow.Valid (Coded.Terminal z) h plan q := by
  obtain ⟨table,stable,profile⟩ := candidate.2
  obtain ⟨fresh,actual,history⟩ := stable bottom (le_refl bottom)
  obtain ⟨a,d,u,v,_,_,_,_,joint⟩ := actual.1
  have matching (c e : M) (member : RankBoolean.Hull r c)
      (typed : Assignment.Admissible (names h) e)
      (point : lt (pair c e) bottom) :
      Truncate.Read (Coded.Terminal z) c e ↔ mark fresh c e :=
    (profile c e member typed point).trans (history (pair c e) point)
  intro c e window atWindow small typed
  have point : lt (pair c e) bottom :=
    lt_of_lt_of_le small
      (built.belowFirst (le_trans (le_of_lt (lt_trans lower (lt_succ_self r)))
        within) atWindow first)
  obtain ⟨localCode,family,reads⟩ := joint.1 c e typed point
  refine ⟨?_,?_,?_⟩
  · intro x y body tail shape wf safe sub rank
    subst c
    obtain ⟨t,tailRank⟩ := KeyDegree.total tail
    have head : RankBoolean.Hull r (atom 4 x body) :=
      RankBoolean.base ⟨RawTree.wfAllIntro x wf,q,rank,lower⟩
    have goal : RankBoolean.Hull r tail :=
      RankBoolean.base ⟨RawTree.substWF wf sub,t,tailRank,
        lt_trans (KeyDegree.substitutedBelow wf safe sub rank tailRank) lower⟩
    have truth : bit localCode (KeyTruth.instCode x body tail) :=
      family.2.1 x y body tail (lt_succ_self _) wf safe sub
    exact (matching _ e (RankBoolean.imply head goal) typed point).mpr
      ((reads _ (lt_succ_self _)).mp truth)
  · intro i leftBody rightBody shape wl wr absent rank
    subst c
    have head : RankBoolean.Hull r (atom 4 i (atom 3 leftBody rightBody)) :=
      RankBoolean.base
        ⟨RawTree.wfAllIntro i (RawTree.wfImpIntro wl wr),q,rank,lower⟩
    have tail : RankBoolean.Hull r (atom 3 leftBody (atom 4 i rightBody)) :=
      DistRank.consequentBelow wl wr rank (le_of_lt lower)
    have truth : bit localCode (DistGeneral.code i leftBody rightBody) :=
      family.2.2.1 i leftBody rightBody wl wr absent (lt_succ_self _)
    exact (matching _ e (RankBoolean.imply head tail) typed point).mpr
      ((reads _ (lt_succ_self _)).mp truth)
  · intro i body shape wf rank yes
    subst c
    obtain ⟨t,bodyRank⟩ := KeyDegree.total body
    have head : RankBoolean.Hull r (atom 4 i body) :=
      RankBoolean.base ⟨RawTree.wfAllIntro i wf,q,rank,lower⟩
    have tail : RankBoolean.Hull r body :=
      RankBoolean.base ⟨wf,t,bodyRank,
        lt_trans (KeyDegree.forallBody wf rank bodyRank) lower⟩
    have localHead : bit localCode (atom 4 i body) :=
      (reads _ (lt_succ_self _)).mpr
        ((matching _ e head typed point).mp yes)
    have localBody : bit localCode body :=
      family.2.2.2.2.1 i body wf (lt_succ_self _) localHead
    have bodySmall := lt_trans (Choice.rightSmall 4 i body)
      (lt_succ_self (atom 4 i body))
    have bodyPoint := MultiArchiveMax.pointSmall
      (le_of_lt (Choice.rightSmall 4 i body)) point
    exact (matching body e tail typed bodyPoint).mpr
      ((reads body bodySmall).mp localBody)

theorem Best.lowerValid
    (best : Best h r p s plan bottom bound z)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le (S r) n) (first : Lookup plan (num 0) bottom)
    (lower : lt q r) :
    MajorWindow.Valid (Coded.Terminal z) h plan q :=
  Candidate.lowerValid best.1 built within first lower

#print axioms Candidate.lowerValid
#print axioms Best.lowerValid
end LTF.RULES.RankTail.SeedProfile
