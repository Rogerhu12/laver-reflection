import LTF.RULES.RankTailPositiveForm

/-! An actual rank cut for the positive Boolean-universal fragment.
The PA induction predicate quantifies over every continuation history.
Disjunction can therefore select a true branch in a later stable
member without changing the table family or reversing a projection.

Only real positive and atomic certificates are constructed. No false
universal bit is converted into a negative-source witness. -/
namespace LTF.RULES.RankTail.PositiveForm
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Next)
open Tower (names)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h ceiling seedP seedS k old c a b i e r bound : M}

private theorem eventualUniform (familyDefined : Definable₂ F) :
    Definable₄ (RelativeResponses.EventuallyTrue F) := by
  unfold Definable₄ RelativeResponses.EventuallyTrue ExtendibleTables.Prefix le
  repeat' first
    | apply app₂ familyDefined
    | apply dp_mark
    | apply dp_bit
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_or
    | apply dp_imp
    | apply dp_iff
    | apply dp_all
    | apply dp_ex

private def Supported (h bound c e : M) :=
  ∃ p s, RankedLive h bound p s ∧ LocalForces p s c e True

private theorem supportedDefined (h : M) :
    Definable₃ (Supported h (M := M)) := by
  unfold Definable₃ Supported
  apply dp_ex
  apply dp_ex
  exact dp_and
    (app₄ (R := fun r p s (_ : M) => RankedLive h r p s)
      (rankedUniform h) (dt_var 2) (dt_var 1) (dt_var 0) (dt_const (num 0)))
    (localTrueDef (dt_var 1) (dt_var 0) (dt_var 3) (dt_var 4))

/-- Both the history and the requested support degree are quantified
inside the definable induction predicate. The result supplies actual
RankedLive supports, not a truth condition on a proposed table. -/
theorem eventualCut
    (familyDefined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h ceiling seedP seedS cut table)
    (member : Form c) (large : le (num 16) bound)
    (lower : RankSlice.Family bound c)
    (typed : Assignment.Admissible (names h) e)
    (stable : ExtendibleTables.Extendible F k old)
    (response : RelativeResponses.EventuallyTrue F k old c e) :
    ∃ p s, RankedLive h bound p s ∧ LocalForces p s c e True := by
  let P := fun c : M => Form c → ∀ historyCut history env boundary,
    le (num 16) boundary → RankSlice.Family boundary c →
    Assignment.Admissible (names h) env →
    ExtendibleTables.Extendible F historyCut history →
    RelativeResponses.EventuallyTrue F historyCut history c env →
    Supported h boundary c env
  have dp : Definable P := by
    unfold Definable P
    apply dp_imp
    · exact app₁ defined (dt_var 0)
    · apply dp_all
      apply dp_all
      apply dp_all
      apply dp_all
      apply dp_imp
      · exact dp_or (dp_lt (dt_const (num 16)) (dt_var 0))
          (dp_eq (dt_const (num 16)) (dt_var 0))
      · apply dp_imp
        · exact lowerFamilyDef (dt_var 0) (dt_var 4)
        · apply dp_imp
          · exact SelfInner.admittedDef (dt_const h) (dt_var 1)
          · exact dp_imp
              (app₂ (ExtendibleTables.defined familyDefined) (dt_var 3) (dt_var 2))
              (dp_imp (app₄ (eventualUniform familyDefined)
                (dt_var 3) (dt_var 2) (dt_var 4) (dt_var 1))
                (app₃ (supportedDefined h) (dt_var 0) (dt_var 4) (dt_var 1)))
  suffices P c from this member k old e bound large lower typed stable response
  apply strong_induction_on c dp
  intro c ih member historyCut history env boundary large lower typed stable response
  rcases view member with qf | ⟨i,body,rfl,child⟩ |
    ⟨a,b,rfl,left,right⟩ | ⟨a,b,rfl,left,right⟩
  · have value := QuantifierFree.eventualValue actual stable response qf typed
    obtain ⟨p,s,signs⟩ := AtomicPrefix.collect (S (pair c env))
    have forcing := QuantifierFree.atomicForce qf signs.covers
    exact ⟨p,s,signs.ranked h large,fun row table =>
      (forcing row table).trans (iff_of_true value trivial)⟩
  · obtain ⟨_,degree,rank,smaller⟩ := lower
    have bodyWF := formed child
    have bodyResponse := RelativeResponses.Responds.ofHead actual response bodyWF typed
    obtain ⟨bodyDegree,bodyRank⟩ := KeyDegree.total body
    have bodyMember : RankSlice.Family degree body :=
      ⟨bodyWF,bodyDegree,bodyRank,KeyDegree.forallBody bodyWF rank bodyRank⟩
    have good (value : M) (domain : names h value)
        (updated : M) (next : Next env i value updated) (challenge : M) :
        ∃ p s, Mask h challenge p s ∧ RankPersistent.Closed degree p s ∧
          LocalForces p s body updated True := by
      obtain ⟨p,s,source,forced⟩ :=
        ih body (Choice.rightSmall 4 i body) child
          historyCut history updated degree
          (universalDegreeLower rank) bodyMember
          (Assignment.preserves typed domain next.1) stable
          (bodyResponse value updated domain next)
      obtain ⟨u,v,mask,keep,confined⟩ := source challenge
      exact ⟨u,v,mask,confined,forced.mono keep⟩
    obtain ⟨p,_,_,forced,ranked⟩ := genLower bodyWF rank good
    refine ⟨p,num 0,?_,forced⟩
    intro challenge
    obtain ⟨u,v,mask,keep,confined⟩ := ranked challenge
    exact ⟨u,v,mask,keep,
      fun c e hit => (confined c e hit).mono (succ_le_of_lt smaller)⟩
  · have responses := eventualAnd actual typed response
    have members := andMembers lower
    obtain ⟨p,s,first,forceA⟩ :=
      ih a (andSmall a b).1 left historyCut history env boundary
        large members.1 typed stable responses.1
    obtain ⟨u,v,second,forceB⟩ :=
      ih b (andSmall a b).2 right historyCut history env boundary
        large members.2 typed stable responses.2
    obtain ⟨outP,outS,joined,keepA,keepB⟩ := first.merge second
    exact ⟨outP,outS,joined,forceAnd (forceA.mono keepA) (forceB.mono keepB)⟩
  · have members := orMembers lower
    obtain ⟨later,table,_,_,_,continued,either⟩ :=
      chooseDisj familyDefined closed actual stable typed response
    rcases either with yesA | yesB
    · obtain ⟨p,s,source,forced⟩ :=
        ih a (orSmall a b).1 left later table env boundary
          large members.1 typed continued yesA
      exact ⟨p,s,source,forceOrLeft forced⟩
    · obtain ⟨p,s,source,forced⟩ :=
        ih b (orSmall a b).2 right later table env boundary
          large members.2 typed continued yesB
      exact ⟨p,s,source,forceOrRight forced⟩

theorem respondsParent
    (familyDefined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h ceiling seedP seedS cut table)
    (stable : ExtendibleTables.Extendible F k old)
    (member : Form a) (rank : Degree (atom 4 i a) r)
    (typed : Assignment.Admissible (names h) e)
    (response : RelativeResponses.Responds F h k old i a e) :
    ∃ p, RankedLive h (S r) p (num 0) ∧ mark p (atom 4 i a) e ∧
      LocalForces p (num 0) (atom 4 i a) e True := by
  have wf := formed member
  obtain ⟨degree,childRank⟩ := KeyDegree.total a
  have lower : RankSlice.Family r a :=
    ⟨wf,degree,childRank,KeyDegree.forallBody wf rank childRank⟩
  have good (value : M) (domain : names h value)
      (updated : M) (next : Next e i value updated) (challenge : M) :
      ∃ p s, Mask h challenge p s ∧ RankPersistent.Closed r p s ∧
        LocalForces p s a updated True := by
    obtain ⟨p,s,source,forced⟩ := eventualCut familyDefined closed actual
      member (universalDegreeLower rank) lower
      (Assignment.preserves typed domain next.1) stable
      (response value updated domain next)
    obtain ⟨u,v,mask,keep,confined⟩ := source challenge
    exact ⟨u,v,mask,confined,forced.mono keep⟩
  obtain ⟨p,_,marked,forced,ranked⟩ := genLower wf rank good
  exact ⟨p,ranked,marked,forced⟩

theorem distributionParent
    (familyDefined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h ceiling seedP seedS cut table)
    (stable : ExtendibleTables.Extendible F k old)
    (parent : mark seedP (atom 4 i (atom 3 a b)) e)
    (major : Degree (atom 4 i (atom 3 a b)) r) (room : le r ceiling)
    (wa : WF a) (absent : Absent i a) (member : Form b)
    (typed : Assignment.Admissible (names h) e)
    (point : lt (pair a e) k) (condition : mark old a e) :
    ∃ p, RankedLive h r p (num 0) ∧ mark p (atom 4 i b) e := by
  have parentResponse : RelativeResponses.Responds F h k old i (atom 3 a b) e := by
    intro value updated domain next
    obtain ⟨bound,ready⟩ :=
      AtomicResponses.parentRespondsBelow
        (h := h) (r := ceiling) (seedP := seedP) (seedS := seedS)
        (k := k) (t := old) parent major room typed value updated domain next
    exact ⟨bound,fun cut table large good matching =>
      ready cut table large (actual cut table good) matching⟩
  have response := RelativeResponses.Responds.drop actual parentResponse
    wa absent typed point condition
  obtain ⟨q,rank⟩ := KeyDegree.total (atom 4 i b)
  obtain ⟨p,ranked,marked,_⟩ :=
    respondsParent familyDefined closed actual stable member rank typed response
  have lower : le (S q) r := succ_le_of_lt (DistRank.targetBelow major rank)
  refine ⟨p,?_,marked⟩
  intro challenge
  obtain ⟨u,v,mask,keep,confined⟩ := ranked challenge
  exact ⟨u,v,mask,keep,fun c f hit => (confined c f hit).mono lower⟩

#print axioms eventualCut
#print axioms respondsParent
#print axioms distributionParent
end LTF.RULES.RankTail.PositiveForm
