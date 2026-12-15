import LTF.RULES.RankTailCounterBottom

/-! A tight counter is allowed by the original Mask challenge.
Freshness transfers its failure to the literal positive source at
the same value. Any remaining smaller source or raw-row failure
lies outside its own rank window. -/
namespace LTF.RULES.RankTail.Coded
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s plan top bound z b q window key : M}

theorem conditionalBodyCounter {i a d env value updated : M}
    (source : Mask h b p s)
    (atWindow : Lookup plan q window)
    (origin : Windows.Source h p plan top key)
    (head : Key.Graph (num 0) env (atom 4 i (atom 3 a d)) key)
    (rank : Degree (atom 4 i (atom 3 a d)) q)
    (formed : WF a) (fresh : Absent i a)
    (condition : Truncate.Read (Terminal z) a env)
    (domain : names h value) (allowed : lt value b)
    (next : Next env i value updated)
    (denied : ¬ Truncate.Read (Terminal z) d updated) :
    ∃ body sourceEnv sourceUpdated,
      mark p (atom 4 i body) sourceEnv ∧ WF body ∧
      Assignment.Admissible (names h) sourceEnv ∧
      Degree (atom 4 i body) q ∧
      lt (pair (atom 4 i body) sourceEnv) window ∧
      Key.Graph (num 0) sourceEnv (atom 4 i body) key ∧
      Next sourceEnv i value sourceUpdated ∧
      TailForces p s q body sourceUpdated True ∧
      ¬ Truncate.Read (Terminal z) body sourceUpdated := by
  obtain ⟨body,sourceEnv,actualWindow,marked,wf,typed,degree,
    below,actualAt,point,graph⟩ := Windows.universalSource origin head rank
  have same : actualWindow = window := Diagonal.unique actualAt atWindow
  subst actualWindow
  obtain ⟨sourceUpdated,sourceNext,forced⟩ :=
    ((source (atom 4 i body) sourceEnv (.inl marked)).2.2.2
      i body q rfl degree).1 marked value (.inl allowed) domain
  obtain ⟨bodyKey,sourceBody,displayedBody⟩ :=
    _root_.LTF.RULES.RankTail.releaseHeads wf graph head sourceNext next
  have guard : Truncate.Read (Terminal z) a updated :=
    (Truncate.fresh formed fresh next.1).mp condition
  have falseBody : ¬ Truncate.Read (Terminal z) body sourceUpdated := by
    intro yes
    have implication : Truncate.Read (Terminal z) (atom 3 a d) updated :=
      (Truncate.readAt displayedBody).mpr ((Truncate.readAt sourceBody).mp yes)
    exact denied ((Truncate.implication (terminalDefined z) a d updated).mp implication guard)
  exact ⟨body,sourceEnv,sourceUpdated,marked,wf,typed,degree,point,graph,
    sourceNext,forced,falseBody⟩

def OutsideFault (z p s plan r env cut : M) :=
  ∃ degree code, lt degree r ∧ lt code cut ∧
    (∀ window, Lookup plan degree window → ¬ lt (pair code env) window) ∧
    ((WF code ∧ Degree code degree ∧
      ((mark p code env ∧ ¬ Truncate.Read (Terminal z) code env) ∨
        (mark s code env ∧ Truncate.Read (Terminal z) code env))) ∨
      LocalObstruction.LogicalFault (Terminal z) env (S code) degree)

theorem Candidate.signOutside {env cut : M}
    (candidate : Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (typed : Assignment.Admissible (names h) env) (inside : le q top)
    (fault : LocalObstruction.SignFault (Terminal z) p s q env cut) :
    OutsideFault z p s plan q env cut := by
  obtain ⟨code,small,member,lost⟩ := fault
  obtain ⟨wf,degree,rank,lower⟩ := member
  have outside : ∀ window, Lookup plan degree window →
      ¬ lt (pair code env) window := by
    intro window lookup point
    obtain ⟨key,graph⟩ := Key.total env code (num 0)
    rcases lost with ⟨marked,no⟩ | ⟨marked,yes⟩
    · exact no (candidate.sourcePositive (source.leaf (.inl marked)) graph
        (Windows.sourceAt marked wf typed rank (lt_of_lt_of_le lower inside)
          lookup point graph))
    · exact candidate.sourceNegative (source.leaf (.inr marked)) graph
        (Windows.sourceAt marked wf typed rank (lt_of_lt_of_le lower inside)
          lookup point graph) yes
  exact ⟨degree,code,lower,small,outside,.inl ⟨wf,rank,lost⟩⟩

theorem logicalOutside {env cut degree : M}
    (earlier : ∀ j, lt j q → MajorWindow.Valid (Terminal z) h plan j)
    (typed : Assignment.Admissible (names h) env)
    (lower : lt degree q)
    (fault : LocalObstruction.LogicalFault (Terminal z) env cut degree) :
    OutsideFault z p s plan q env cut := by
  have make (code : M) (small : lt code cut)
      (actual : LocalObstruction.LogicalFault (Terminal z) env (S code) degree) :
      OutsideFault z p s plan q env cut := by
    refine ⟨degree,code,lower,small,?_,.inr actual⟩
    intro window lookup point
    exact (LocalObstruction.Window.invalidAt (terminalDefined z)
      actual typed lookup point) (earlier degree lower)
  rcases fault with ⟨x,y,a,d,small,wf,safe,sub,rank,yes,no⟩ |
    ⟨i,a,d,small,wa,wd,fresh,rank,yes,condition,no⟩ |
    ⟨i,a,small,wf,rank,yes,no⟩
  · exact make _ small
      (.inl ⟨x,y,a,d,lt_succ_self _,wf,safe,sub,rank,yes,no⟩)
  · exact make _ small
      (.inr (.inl ⟨i,a,d,lt_succ_self _,wa,wd,fresh,rank,yes,condition,no⟩))
  · exact make _ small
      (.inr (.inr ⟨i,a,lt_succ_self _,wf,rank,yes,no⟩))

theorem Candidate.forceOutside {env body : M}
    (candidate : Candidate h p s plan top bound z)
    (source : Mask h b p s)
    (typed : Assignment.Admissible (names h) env)
    (inside : le q top)
    (earlier : ∀ j, lt j q → MajorWindow.Valid (Terminal z) h plan j)
    (member : RankBoolean.Hull q body)
    (forced : TailForces p s q body env True)
    (denied : ¬ Truncate.Read (Terminal z) body env) :
    OutsideFault z p s plan q env (S body) := by
  rcases LocalObstruction.tailExit (terminalDefined z) (atomicAt z env) member
      forced (fun reading => denied (reading.mpr trivial)) with lost | failure
  · exact candidate.signOutside source typed inside lost
  · obtain ⟨failure⟩ := failure
    exact logicalOutside earlier typed failure.below failure.failed

#print axioms conditionalBodyCounter
#print axioms Candidate.forceOutside
end LTF.RULES.RankTail.Coded

namespace LTF.RULES.RankTail.LowPinned
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s plan top bound floor initial oldZ z chosen selectedRoot selectedEnv b : M}
variable {seed n start bottom : M}

theorem Best.sourceOutside
    (best : Best h p s plan top bound floor initial z)
    (original : Coded.Best h p s plan top bound oldZ)
    (matching : ∀ key, Coded.Terminal initial key ↔
      WindowPatch.Terminal (Coded.Terminal oldZ) h p plan top floor chosen key)
    (selectedWF : WF selectedRoot) (selectedRank : Degree selectedRoot floor)
    (selectedGraph : Key.Graph (num 0) selectedEnv selectedRoot chosen)
    (first : LocalObstruction.Window.First (Coded.Terminal z) h plan top)
    (above : lt floor first.degree)
    (source : Mask h b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (large : le bottom b)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound) :
    ∃ i body env value updated window,
      mark p (atom 4 i body) env ∧ WF body ∧
      Assignment.Admissible (names h) env ∧
      Degree (atom 4 i body) first.degree ∧
      Lookup plan first.degree window ∧
      lt (pair (atom 4 i body) env) window ∧
      lt value bottom ∧ names h value ∧ Next env i value updated ∧
      TailForces p s first.degree body updated True ∧
      ¬ Truncate.Read (Coded.Terminal z) body updated ∧
      Coded.OutsideFault z p s plan first.degree updated (S body) := by
  obtain ⟨i,a,d,aliasEnv,window,key,value,aliasUpdated,atWindow,point,typed,
    wa,wd,fresh,rank,head,positive,condition,denied,valueSmall,
    domain,aliasNext,falseBody,_,_⟩ :=
    best.sourceEscapeBottom original matching selectedWF selectedRank selectedGraph
      first above source built within atBottom large keys
  obtain ⟨body,env,updated,marked,wf,admitted,degree,sourcePoint,
    graph,next,forced,failed⟩ :=
    Coded.conditionalBodyCounter source atWindow positive head rank wa fresh
      condition domain (lt_of_lt_of_le valueSmall large) aliasNext falseBody
  obtain ⟨bodyRank,bodyDegree⟩ := KeyDegree.total body
  have member : RankBoolean.Hull first.degree body :=
    RankBoolean.base ⟨wf,bodyRank,bodyDegree,
      KeyDegree.forallBody wf degree bodyDegree⟩
  have outside := best.member.forceOutside source
    (Assignment.preserves admitted domain next.1) (.inl first.below)
    first.earlier member forced failed
  exact ⟨i,body,env,value,updated,window,marked,wf,admitted,degree,
    atWindow,sourcePoint,valueSmall,domain,next,forced,failed,outside⟩

#print axioms Best.sourceOutside
end LTF.RULES.RankTail.LowPinned
