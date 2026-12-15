import LTF.RULES.RankTailPinnedFamily

/-! Select the smallest cofinal actual positive universal source.
A finite query box then has a uniform threshold excluding all
intermediate source degrees before its response mask is selected. -/
namespace LTF.RULES.RankTail.FiniteRefutation.Pinned
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k old l base rows goalCut columns q chosen keyCut limit graph a d : M}

def Occurs (h r seedP seedS k old l base rows goalCut columns q chosen keyCut
    limit graph a d point requested : M) :=
  ∃ c e table actual p s u v,
    point = pair c e ∧ mark u c e ∧
    le requested actual ∧ le l actual ∧ le goalCut actual ∧ le limit actual ∧
    le (pair requested requested) actual ∧
    Mask h actual p s ∧ Free.Includes seedP seedS p s ∧
    RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
    GlobalFiniteTable h u v actual table ∧ AtomicResponses.AtomicTable h actual table ∧
    ExtendibleTables.Prefix l base table ∧
    Record h rows goalCut k columns q chosen old keyCut u v graph ∧
    WindowProjection.Cut limit u a ∧ WindowProjection.Cut limit v d ∧
    OwnResponses.OwnReady h requested chosen table ∧
    ResponsePrefixes.NoNegativeBelow h requested s chosen

theorem occursDefined (h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph a d : M) :
    Definable₂ (Occurs h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d) := by
  unfold Definable₂ Occurs Free.Includes ResponsePrefixes.NoNegativeBelow atom le
  repeat' first
    | apply app₃ (recordDefined h rows goalCut k columns q chosen old keyCut)
    | apply app₂ (WindowProjection.cutDefined limit)
    | apply app₃ (OwnResponses.ownReadyDefined h)
    | apply app₄ (tableDefined h)
    | apply app₂ (AtomicResponses.atomicDefined h)
    | apply app₂ (ExtendibleTables.prefixDefined l)
    | apply app₄ Key.defGraph
    | apply SelfInner.admittedDef
    | apply maskDef h
    | apply sliceDef
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem Occurs.lower {point requested smaller : M}
    (source : Occurs h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d point requested) (below : le smaller requested) :
    Occurs h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d point smaller := by
  obtain ⟨c,e,table,actual,p,s,u,v,equal,hit,large,above,goalRoom,windowRoom,box,
    mask,keep,left,right,joint,atoms,history,record,positive,negative,ready,safe⟩ := source
  have pairBelow : le (pair smaller smaller) (pair requested requested) := by
    rcases below with low | equal
    · exact .inl (pair_lt_pair low low)
    · rw [equal]
      exact le_refl _
  refine ⟨c,e,table,actual,p,s,u,v,equal,hit,le_trans below large,above,goalRoom,
    windowRoom,le_trans pairBelow box,mask,keep,left,right,joint,atoms,history,
    record,positive,negative,OwnResponses.OwnReady.lower ready below,?_⟩
  intro i body env small typed origin
  exact safe i body env (lt_of_lt_of_le small below) typed origin

theorem occursFromUsed {c e : M}
    (every : ∀ requested, ∃ table,
      Family h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d requested table)
    (used : Used 0 graph c e) :
    ∀ requested, Occurs h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d (pair c e) requested := by
  intro requested
  obtain ⟨table,actual,p,s,u,v,large,above,goalRoom,windowRoom,box,mask,keep,left,right,
    joint,atoms,history,record,positive,negative,ready,safe⟩ := every requested
  have marked := (Record.certificate record).usedPositive used
  exact ⟨c,e,table,actual,p,s,u,v,rfl,marked.2.2,large,above,goalRoom,windowRoom,
    box,mask,keep,left,right,joint,atoms,history,record,positive,negative,ready,safe⟩

def PositiveLevel (h r seedP seedS k old l base rows goalCut columns q chosen keyCut
    limit graph a d degree : M) :=
  ∃ i body env, WF body ∧ Assignment.Admissible (names h) env ∧
    Degree (atom 4 i body) degree ∧ lt q degree ∧
    ∀ requested, Occurs h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d (pair (atom 4 i body) env) requested

theorem positiveLevelDefined (h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph a d : M) :
    Definable (PositiveLevel h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d) := by
  unfold Definable PositiveLevel atom
  repeat' first
    | apply app₂ (occursDefined h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d)
    | apply app₁ NormImages.wfDefined
    | apply SelfInner.admittedDef
    | apply app₂ KeyDegree.defined
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_and
    | apply dp_all
    | apply dp_ex

theorem PositiveLevel.below {degree : M}
    (source : PositiveLevel h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d degree) : lt degree r := by
  obtain ⟨i,body,env,wf,typed,rank,higher,every⟩ := source
  obtain ⟨c,e,table,actual,p,s,u,v,equal,marked,large,above,goalRoom,windowRoom,box,
    mask,keep,left,right,joint,atoms,history,record,positive,negative,ready,safe⟩ :=
    every (num 0)
  have codes : atom 4 i body = c := (pair_inj equal).1
  have environments : env = e := (pair_inj equal).2
  subst c e
  obtain ⟨_,other,atOther,lower⟩ := left.member marked
  have equalDegree := KeyDegree.unique rank atOther
  rw [equalDegree]
  exact lower

theorem levelFromUsed {i body env degree : M}
    (every : ∀ requested, ∃ table,
      Family h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d requested table)
    (used : Used 0 graph (atom 4 i body) env)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) degree) (higher : lt q degree) :
    PositiveLevel h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d degree :=
  ⟨i,body,env,wf,typed,rank,higher,occursFromUsed every used⟩

/-- Leastness ranges over actual cofinal source points, including
ones outside the original graph window. Its witness is still one
fixed admitted universal and one fixed assignment. -/
theorem leastPositive
    (inhabited : ∃ degree,
      PositiveLevel h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d degree) :
    ∃ degree,
      PositiveLevel h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d degree ∧
      lt degree r ∧
      ∀ smaller, lt smaller degree →
        ¬ PositiveLevel h r seedP seedS k old l base rows goalCut columns q chosen
          keyCut limit graph a d smaller := by
  obtain ⟨witness,actual⟩ := inhabited
  obtain ⟨degree,source,least⟩ := Names.least
    (positiveLevelDefined h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d) witness actual
  exact ⟨degree,source,PositiveLevel.below source,least⟩

def Between (h r seedP seedS k old l base rows goalCut columns q chosen keyCut
    limit graph a d pointBox minimum code requested : M) :=
  ∃ i body env degree, code = pair (pair (atom 4 i body) env) degree ∧
    lt (pair (atom 4 i body) env) pointBox ∧
    WF body ∧ Assignment.Admissible (names h) env ∧
    Degree (atom 4 i body) degree ∧ lt q degree ∧ lt degree minimum ∧
    Occurs h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d (pair (atom 4 i body) env) requested

theorem betweenDefined (h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph a d pointBox minimum : M) :
    Definable₂ (Between h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d pointBox minimum) := by
  unfold Definable₂ Between atom
  repeat' first
    | apply app₂ (occursDefined h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d)
    | apply app₁ NormImages.wfDefined
    | apply SelfInner.admittedDef
    | apply app₂ KeyDegree.defined
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_ex

theorem Between.bounded {pointBox minimum code requested : M}
    (source : Between h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d pointBox minimum code requested) :
    lt code (pair pointBox minimum) := by
  obtain ⟨i,body,env,degree,equal,small,wf,typed,rank,higher,lower,hit⟩ := source
  rw [equal]
  exact pair_lt_pair small lower

theorem Between.lower {pointBox minimum code requested smaller : M}
    (source : Between h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d pointBox minimum code requested)
    (below : le smaller requested) :
    Between h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d pointBox minimum code smaller := by
  obtain ⟨i,body,env,degree,equal,small,wf,typed,rank,higher,lower,hit⟩ := source
  exact ⟨i,body,env,degree,equal,small,wf,typed,rank,higher,lower,Occurs.lower hit below⟩

/-- The query box is fixed before the threshold. The latter is
independent of the later mask's source codes. -/
theorem eventualGap {minimum : M}
    (least : ∀ degree, lt degree minimum →
      ¬ PositiveLevel h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d degree)
    (pointBox : M) :
    ∃ bound, ∀ requested, le bound requested → ∀ i body env degree,
      lt (pair (atom 4 i body) env) pointBox → WF body →
      Assignment.Admissible (names h) env →
      Degree (atom 4 i body) degree → lt q degree → lt degree minimum →
      ¬ Occurs h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d (pair (atom 4 i body) env) requested := by
  have stop : ∃ bound, ∀ code,
      ¬ Between h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d pointBox minimum code bound := by
    apply Classical.byContradiction
    intro none
    have finite (requested : M) :
        ∃ code, lt code (pair pointBox minimum) ∧
          Between h r seedP seedS k old l base rows goalCut columns q chosen
            keyCut limit graph a d pointBox minimum code requested := by
      by_cases existsHit : ∃ code,
          Between h r seedP seedS k old l base rows goalCut columns q chosen
            keyCut limit graph a d pointBox minimum code requested
      · obtain ⟨code,hit⟩ := existsHit
        exact ⟨code,Between.bounded hit,hit⟩
      · exact (none ⟨requested,fun code hit => existsHit ⟨code,hit⟩⟩).elim

    have down (code requested smaller : M) (below : le smaller requested) :
        Between h r seedP seedS k old l base rows goalCut columns q chosen
          keyCut limit graph a d pointBox minimum code requested →
        Between h r seedP seedS k old l base rows goalCut columns q chosen
          keyCut limit graph a d pointBox minimum code smaller :=
      fun source => Between.lower source below
    obtain ⟨code,_,every⟩ := Choice.persistent
      (betweenDefined h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d pointBox minimum) down (pair pointBox minimum) finite
    obtain ⟨i,body,env,degree,equal,small,wf,typed,rank,higher,lower,_⟩ := every (num 0)
    apply least degree lower
    refine ⟨i,body,env,wf,typed,rank,higher,?_⟩
    intro requested
    obtain ⟨j,other,otherEnv,otherDegree,otherEqual,_,_,_,_,_,_,hit⟩ := every requested
    have outer := pair_inj (equal.symm.trans otherEqual)
    have points := pair_inj outer.1
    have binders : i = j := (pair_inj (pair_inj points.1).2).1
    have bodies : body = other := (pair_inj (pair_inj (pair_inj points.1).2).2).1
    have environments : env = otherEnv := points.2
    have degrees : degree = otherDegree := outer.2
    subst j other otherEnv otherDegree
    exact hit
  obtain ⟨bound,stopped⟩ := stop
  refine ⟨bound,?_⟩
  intro requested large i body env degree small wf typed rank higher lower hit
  exact stopped (pair (pair (atom 4 i body) env) degree)
    ⟨i,body,env,degree,rfl,small,wf,typed,rank,higher,lower,Occurs.lower hit large⟩

#print axioms occursDefined
#print axioms occursFromUsed
#print axioms positiveLevelDefined
#print axioms leastPositive
#print axioms eventualGap
end LTF.RULES.RankTail.FiniteRefutation.Pinned
