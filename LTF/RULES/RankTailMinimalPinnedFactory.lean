import LTF.RULES.RankTailPinnedMinimal
import LTF.RULES.RankTailMinimalReach
import LTF.RULES.RankTailPinnedPrepared

/-! Minimize actual responses over the original signed seed before
fixing their failure graph and point projections. The two projection
codes are outputs of the finite-persistence argument, never extra
roots of the supporting-mask minimum. -/
namespace LTF.RULES.RankTail.FiniteRefutation.Pinned
open LTF.A.Model LTF.H6
open ResponsePrefixes (Valued Visible)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS rootP rootS k old l base rows goalCut columns levels
  q chosen keyCut limit graph a d : M}

/-- Definability does not require identifying this family with a
previously constructed, nonminimal response family. -/
theorem minimalDirectDefined
    (h r seedP seedS rootP rootS k old l base rows goalCut columns q chosen
      keyCut limit graph a d : M) :
    Definable₂ (MinimalFamily h r seedP seedS rootP rootS k old l base rows
      goalCut columns q chosen keyCut limit graph a d) := by
  unfold Definable₂ MinimalFamily
  apply dp_ex
  apply dp_ex
  exact app₄ (minimalWitnessDefined h r seedP seedS rootP rootS k old l base
    rows goalCut columns q chosen keyCut limit graph a d)
    (dt_var 2) (dt_var 3) (dt_var 1) (dt_var 0)

/-- Only the requested bound decreases. The actual stage, table,
minimal mask, exact slices and fixed projections remain the same. -/
theorem minimalDirectClosed
    (h r seedP seedS rootP rootS k old l base rows goalCut columns q chosen
      keyCut limit graph a d : M) :
    ExtendibleTables.Closed
      (MinimalFamily h r seedP seedS rootP rootS k old l base rows goalCut
        columns q chosen keyCut limit graph a d) := by
  intro smaller requested table below source
  obtain ⟨p,s,witness⟩ := source
  exact ⟨p,s,witness.lower below⟩

theorem minimalStable
    (every : ∀ requested, ∃ table,
      MinimalFamily h r seedP seedS rootP rootS k old l base rows goalCut
        columns q chosen keyCut limit graph a d requested table) :
    ExtendibleTables.Extendible
      (MinimalFamily h r seedP seedS rootP rootS k old l base rows goalCut
        columns q chosen keyCut limit graph a d) l base := by
  intro requested _
  obtain ⟨table,good⟩ := every requested
  exact ⟨table,good,(MinimalFamily.forget good).history⟩

/-- All finite coefficients are pinned together. The minimal roots
in this stage are literally the original positive and negative seed. -/
def MinimalStage (h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit code requested : M) :=
  ∃ graph a d, code = pair graph (pair a d) ∧
    lt graph (graphBound goalCut rows columns q keyCut) ∧
    lt a (pow (num 2) limit) ∧ lt d (pow (num 2) limit) ∧
    ∃ table,
      MinimalFamily h r seedP seedS seedP seedS k old l base rows goalCut
        columns q chosen keyCut limit graph a d requested table

theorem minimalStageDefined
    (h r seedP seedS k old l base rows goalCut columns q chosen keyCut limit : M) :
    Definable₂ (MinimalStage h r seedP seedS k old l base rows goalCut
      columns q chosen keyCut limit) := by
  unfold Definable₂ MinimalStage MinimalFamily MinimalWitness
    MinimalMask.Minimal MinimalMask.Candidate MinimalMask.Subset
    Free.Includes ResponsePrefixes.NoNegativeBelow Diagonal.atom le
  repeat' first
    | apply app₃ (recordDefined h rows goalCut k columns q chosen old keyCut)
    | apply app₂ (WindowProjection.cutDefined limit)
    | apply app₂ (SyntaxCut.boundedDefined (S (add seedP seedS)))
    | apply app₃ (OwnResponses.ownReadyDefined h)
    | apply app₄ (tableDefined h)
    | apply app₂ (AtomicResponses.atomicDefined h)
    | apply app₂ (ExtendibleTables.prefixDefined l)
    | apply app₄ Key.defGraph
    | apply SelfInner.admittedDef
    | apply maskDef h
    | apply sliceDef
    | apply dp_mark
    | apply dp_bit
    | apply dt_pair
    | apply dt_add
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

theorem MinimalStage.lower {code requested smaller : M}
    (source : MinimalStage h r seedP seedS k old l base rows goalCut
      columns q chosen keyCut limit code requested) (below : le smaller requested) :
    MinimalStage h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit code smaller := by
  obtain ⟨graph,a,d,equal,smallGraph,smallA,smallD,table,p,s,witness⟩ := source
  exact ⟨graph,a,d,equal,smallGraph,smallA,smallD,table,p,s,witness.lower below⟩

/-- The original cofinal responses are first clipped and minimized.
Their same tables then supply the certificates on the new exact
slices. Finite persistence is applied only after this replacement. -/
theorem fixMinimal
    (responses : OwnResponses.Cofinal h r seedP seedS l base chosen)
    (certificates : ∀ later p s u v : M,
      le goalCut later → Mask h later p s → Free.Includes seedP seedS p s →
      RankSlice.Slice p r u → RankSlice.Slice s r v →
      ∃ graph, Certificate h u v rows goalCut k columns q chosen old keyCut graph) :
    ∃ graph a d,
      lt graph (graphBound goalCut rows columns q keyCut) ∧
      lt a (pow (num 2) limit) ∧ lt d (pow (num 2) limit) ∧
      ∀ requested, ∃ table,
        MinimalFamily h r seedP seedS seedP seedS k old l base rows goalCut
          columns q chosen keyCut limit graph a d requested table := by
  let bound := pair (graphBound goalCut rows columns q keyCut)
    (pair (pow (num 2) limit) (pow (num 2) limit))
  have finite (requested : M) :
      ∃ code, lt code bound ∧
        MinimalStage h r seedP seedS k old l base rows goalCut columns q chosen
          keyCut limit code requested := by
    let request := add requested (add goalCut limit)
    have lower : le requested request := le_add_right requested (add goalCut limit)
    obtain ⟨actual,table,p,s,u,v,large,above,box,mask,keep,left,right,
      joint,atoms,matching,ready,safe,_⟩ := responses request
    have goalRoom : le goalCut actual := le_trans
      (le_trans (le_add_right goalCut limit)
        (le_add_left requested (add goalCut limit))) large
    have windowRoom : le limit actual := le_trans
      (le_trans (le_add_left goalCut limit)
        (le_add_left requested (add goalCut limit))) large
    have pairBelow : le (pair requested requested) (pair request request) := by
      rcases lower with low | equal
      · exact .inl (pair_lt_pair low low)
      · rw [equal]
        exact le_refl _

    obtain ⟨beforeP,_,cutP⟩ := SyntaxCut.clip p (S (add seedP seedS))
    obtain ⟨beforeS,_,cutS⟩ := SyntaxCut.clip s (S (add seedP seedS))
    have beforeMask := SyntaxCut.mask mask cutP cutS
    have beforeKeep := SyntaxCut.preservesSeed (SyntaxCut.seedBound seedP seedS)
      keep cutP cutS
    obtain ⟨newP,newS,minimal⟩ := MinimalMask.choose beforeMask beforeKeep
    obtain ⟨newU,newLeft⟩ := RankSlice.clip newP r
    obtain ⟨newV,newRight⟩ := RankSlice.clip newS r
    have smaller : Free.Includes newP newS p s :=
      ⟨fun c e hit => cutP.forget (minimal.1.2.2.1 _ hit),
        fun c e hit => cutS.forget (minimal.1.2.2.2 _ hit)⟩
    have sliced : Free.Includes newU newV u v :=
      ⟨fun c e hit => left.keeps (newLeft.member hit)
          (smaller.1 c e (newLeft.forget hit)),
        fun c e hit => right.keeps (newRight.member hit)
          (smaller.2 c e (newRight.forget hit))⟩
    obtain ⟨graph,certificate⟩ :=
      certificates actual newP newS newU newV goalRoom minimal.mask minimal.seed
        newLeft newRight
    obtain ⟨a,smallA,positive⟩ := WindowProjection.cut limit newU
    obtain ⟨d,smallD,negative⟩ := WindowProjection.cut limit newV
    have good :
        MinimalFamily h r seedP seedS seedP seedS k old l base rows goalCut
          columns q chosen keyCut limit graph a d requested table := by
      refine ⟨newP,newS,actual,beforeP,beforeS,newU,newV,
        le_trans lower large,above,goalRoom,windowRoom,le_trans pairBelow box,
        minimal,SyntaxCut.bounded cutP cutS,minimal.seed,newLeft,newRight,
        joint.pull sliced,atoms,matching,certificate.record,positive,negative,
        OwnResponses.OwnReady.lower ready lower,?_⟩
      intro i body env small typed origin hit
      exact safe i body env (lt_of_lt_of_le small lower) typed origin
        (smaller.2 _ _ hit)
    exact ⟨pair graph (pair a d),
      pair_lt_pair certificate.bounded (pair_lt_pair smallA smallD),
      graph,a,d,rfl,certificate.bounded,smallA,smallD,table,good⟩

  have down (code requested smaller : M) (below : le smaller requested) :
      MinimalStage h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit code requested →
      MinimalStage h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit code smaller := fun source => source.lower below
  obtain ⟨code,_,persistent⟩ := Choice.persistent
    (minimalStageDefined h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit) down bound finite
  obtain ⟨graph,a,d,equal,smallGraph,smallA,smallD,_⟩ := persistent (num 0)
  refine ⟨graph,a,d,smallGraph,smallA,smallD,?_⟩
  intro requested
  obtain ⟨otherGraph,otherA,otherD,otherEqual,_,_,_,table,good⟩ := persistent requested
  have outside := pair_inj (equal.symm.trans otherEqual)
  have inside := pair_inj outside.2
  have graphs : graph = otherGraph := outside.1
  have positive : a = otherA := inside.1
  have negative : d = otherD := inside.2
  subst otherGraph otherA otherD
  exact ⟨table,good⟩

theorem completeMinimal
    (responses : OwnResponses.Cofinal h r seedP seedS l base chosen)
    (certificates : ∀ later p s u v : M,
      le goalCut later → Mask h later p s → Free.Includes seedP seedS p s →
      RankSlice.Slice p r u → RankSlice.Slice s r v →
      ∃ graph, Certificate h u v rows goalCut k columns q chosen old keyCut graph)
    (room : le goalCut limit) :
    ∃ graph a d,
      lt graph (graphBound goalCut rows columns q keyCut) ∧
      lt a (pow (num 2) limit) ∧ lt d (pow (num 2) limit) ∧
      RankedLive h r a d ∧
      Certificate h a d rows goalCut k columns q chosen old keyCut graph ∧
      (∀ requested, ∃ table,
        MinimalFamily h r seedP seedS seedP seedS k old l base rows goalCut
          columns q chosen keyCut limit graph a d requested table) ∧
      ExtendibleTables.Extendible
        (MinimalFamily h r seedP seedS seedP seedS k old l base rows goalCut
          columns q chosen keyCut limit graph a d) l base := by
  obtain ⟨graph,a,d,smallGraph,smallA,smallD,every⟩ := fixMinimal responses certificates
  have original : ∀ requested, ∃ table,
      Family h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d requested table := by
    intro requested
    obtain ⟨table,good⟩ := every requested
    exact ⟨table,MinimalFamily.forget good⟩
  obtain ⟨table,good⟩ := original (num 0)
  exact ⟨graph,a,d,smallGraph,smallA,smallD,ranked original,good.certificate room,
    every,minimalStable every⟩

/-- Use the original blocked-improvement preparation unchanged.
Only the response factory is replaced, before fixing graph and
projections. Its roots remain the original seed on both signs. -/
theorem preparedMinimal
    (best : ResponsePrefixes.Best h r seedP seedS k columns levels old)
    (lower : lt q levels) (small : lt chosen columns)
    (atDegree : Coded.UniversalAt q chosen)
    (denied : ¬ Valued h k old chosen)
    (visible : Visible h k chosen)
    (responses : OwnResponses.Cofinal h r seedP seedS l base chosen)
    (requestedWindow : M) :
    ∃ goalCut rows queryCut keyCut graph a d,
      Queries rows goalCut k queryCut ∧
      le l queryCut ∧ le requestedWindow queryCut ∧
      FiniteCut.Catalogue goalCut rows ∧ le columns keyCut ∧
      (∀ c e key, lt (pair c e) queryCut →
        Key.Graph (num 0) e c key → lt key keyCut) ∧
      lt graph (graphBound goalCut rows columns q keyCut) ∧
      lt a (pow (num 2) queryCut) ∧ lt d (pow (num 2) queryCut) ∧
      RankedLive h r a d ∧
      Certificate h a d rows goalCut k columns q chosen old keyCut graph ∧
      (∀ requested, ∃ table,
        MinimalFamily h r seedP seedS seedP seedS k old l base rows goalCut
          columns q chosen keyCut queryCut graph a d requested table) ∧
      ExtendibleTables.Extendible
        (MinimalFamily h r seedP seedS seedP seedS k old l base rows goalCut
          columns q chosen keyCut queryCut graph a d) l base := by
  have bigger : le r (add r (S q)) := le_add_right r (S q)
  have inside : lt q (add r (S q)) :=
    lt_of_lt_of_le (lt_succ_self q) (le_add_left r (S q))
  obtain ⟨bound,reject⟩ :=
    blocked best lower small atDegree denied visible bigger inside
  obtain ⟨rows,catalog⟩ := FiniteCut.catalogue bound
  obtain ⟨queryCut,largeBox⟩ := queries rows bound (add k (add l requestedWindow))
  have box : Queries rows bound k queryCut :=
    ⟨largeBox.1,
      le_trans (le_add_right k (add l requestedWindow)) largeBox.2.1,
      largeBox.2.2⟩
  have conditionRoom : le l queryCut :=
    le_trans (le_trans (le_add_right l requestedWindow)
      (le_add_left k (add l requestedWindow))) largeBox.2.1
  have requestedRoom : le requestedWindow queryCut :=
    le_trans (le_trans (le_add_left l requestedWindow)
      (le_add_left k (add l requestedWindow))) largeBox.2.1
  obtain ⟨rawBound,rawKeys⟩ := Key.pointBound queryCut
  let keyCut := add columns rawBound
  have keys : ∀ c e key, lt (pair c e) queryCut →
      Key.Graph (num 0) e c key → lt key keyCut :=
    fun c e key point graph =>
      lt_of_lt_of_le (rawKeys c e key point graph) (le_add_left columns rawBound)
  have certificates : ∀ later p s u v : M,
      le bound later → Mask h later p s → Free.Includes seedP seedS p s →
      RankSlice.Slice p r u → RankSlice.Slice s r v →
      ∃ graph, Certificate h u v rows bound k columns q chosen old keyCut graph := by
    intro later p s u v enough source keep left right
    exact build keyCut (fun z _ =>
      reject bound (le_refl bound) rows catalog later p s u v
        source enough keep left right z)
  obtain ⟨graph,a,d,smallGraph,smallA,smallD,live,certificate,every,stable⟩ :=
    completeMinimal responses certificates box.1
  exact ⟨bound,rows,queryCut,keyCut,graph,a,d,box,conditionRoom,requestedRoom,
    catalog,le_add_right columns rawBound,keys,smallGraph,smallA,smallD,
    live,certificate,every,stable⟩

#print axioms minimalDirectDefined
#print axioms minimalDirectClosed
#print axioms minimalStable
#print axioms minimalStageDefined
#print axioms fixMinimal
#print axioms completeMinimal
#print axioms preparedMinimal
end LTF.RULES.RankTail.FiniteRefutation.Pinned
