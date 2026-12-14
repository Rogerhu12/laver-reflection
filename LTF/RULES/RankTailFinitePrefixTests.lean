import LTF.RULES.RankTailFiniteTableTests
import LTF.RULES.RankTailTableCode
import LTF.RULES.RankTailAtomicResponses

/-! Replay the actual counterrequests of one finite maximum.
Only their original tail and guard observations are matched.
The catalogue can be larger than that observation prefix: no unused
catalogue row is allowed to enlarge the matching obligation. -/
namespace LTF.RULES.RankTail.FinitePrefixTests
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open Patch (Read)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s actualP actualS seed n start plan top bound z bottom rows : M}
variable {nodes points challenge u v ceiling table i originEnv body r key : M}

/-- Only strict lower Boolean observations at their actual degree
windows are compared. This excludes unrelated keys placed only
inside the larger bottom prefix. -/
def GradedAgrees (P : M → Prop) (h plan top table : M) :=
  ∀ q window c e, le q top → Lookup plan q window →
    RankBoolean.Hull q c → Assignment.Admissible (names h) e →
    lt (pair c e) window → (Read P c e ↔ mark table c e)

theorem gradedOfBottom {P : M → Prop}
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (matching : FiniteTableTests.Agrees P h bottom table) :
    GradedAgrees P h plan top table := by
  intro q window c e lower lookup hull admitted small
  exact matching c e (RankBoolean.formed hull) admitted
    (lt_of_lt_of_le small
      (built.belowFirst (le_trans lower within) lookup first))

private theorem aliasDegree {a b e f chosen degree : M}
    (formed : WF a) (rank : Degree a degree)
    (origin : Key.Graph (num 0) e a chosen)
    (alias : Key.Graph (num 0) f b chosen) : Degree b degree := by
  obtain ⟨q,other⟩ := KeyDegree.total b
  have same := Key.measureCoincide formed origin alias rank other
  exact same.symm ▸ other

/-- Each real exit reads only a strict lower Boolean tail or guard
inside that counterrequest's own degree window. Larger updated body
queries are consumed in the actual table, without candidate matching. -/
theorem fromGraded
    (best : Coded.Best h p s plan top bound z)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (catalog : FiniteCut.Catalogue bottom rows)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (source : Mask h challenge actualP actualS)
    (negativeKeep : ∀ c e, mark s c e → mark actualS c e)
    (left : RankSlice.Slice actualP ceiling u)
    (right : RankSlice.Slice actualS ceiling v)
    (joint : GlobalFiniteTable h u v points table)
    (atoms : Coded.TableAtoms h points table)
    (matching : GradedAgrees (Coded.Terminal z) h plan top table)
    (typed : Assignment.Admissible (names h) originEnv)
    (formed : WF body) (rank : Degree (atom 4 i body) r)
    (lower : lt r top) (rankRoom : le r ceiling)
    (origin : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (point : lt (pair (atom 4 i body) originEnv) bottom)
    (denied : ¬ Read (Coded.Terminal z) (atom 4 i body) originEnv) :
    FiniteTableTests.Counter h (prefixWitnessLimit nodes) table i originEnv body := by
  obtain ⟨newBound,code,_,newReading⟩ := Coded.encodeTable joint atoms
  have agrees : FiniteTableTests.Agrees (Coded.Terminal code) h nodes table :=
    fun c e wf admitted small =>
      newReading c e wf admitted (lt_of_lt_of_le small budget.2.1)
  let R := fun body => ∀ r key, WF body →
    Degree (atom 4 i body) r → lt r top → le r ceiling →
    Key.Graph (num 0) originEnv (atom 4 i body) key →
    lt (pair (atom 4 i body) originEnv) bottom →
    lt key bound → ¬ Coded.Terminal z key →
    FiniteTableTests.Counter h (prefixWitnessLimit nodes) table i originEnv body
  have predicate := Coded.terminalDefined z
  have defined : Definable R := by
    unfold Definable R atom le
    repeat' first
      | apply app₁ (FiniteTableTests.counterDefined h (prefixWitnessLimit nodes)
          table i originEnv)
      | apply app₁ NormImages.wfDefined
      | apply app₂ KeyDegree.defined
      | apply app₄ Key.defGraph
      | apply app₁ predicate
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_lt
      | apply dp_eq
      | apply dp_or
      | apply dp_not
      | apply dp_imp
      | apply dp_all
  have no : ¬ Coded.Terminal z key :=
    fun yes => denied ((Coded.readLeaf
      (z := z) ⟨i,body,.inr (.inr rfl)⟩ origin).mpr yes)
  suffices R body from
    this r key formed rank lower rankRoom origin point (keys _ _ _ point origin) no
  apply strong_induction_on body defined
  intro body ih r key formed rank lower rankRoom origin point smallKey no
  rcases best.falseAlternative (RawTree.wfAllIntro i formed) rank origin
      (Truncate.universalKey origin) lower smallKey no with negative | bad
  · have retained : Windows.Source h actualS plan top key := by
      obtain ⟨c,e,q,window,marked,wf,admitted,degree,smaller,lookup,small,graph⟩ := negative
      exact ⟨c,e,q,window,negativeKeep c e marked,wf,admitted,degree,
        smaller,lookup,small,graph⟩
    exact FiniteTableTests.negativeCounter built within first budget source
      left right joint typed ⟨formed,r,key,rank,rankRoom,point,origin,retained⟩
  have windowBelow (window : M) (lookup : Lookup plan r window) :
      le window bottom :=
    built.belowFirst (le_trans (le_of_lt lower) within) lookup first
  rcases bad with ⟨j,name,a,d,env,window,lookup,small,admitted,wf,safe,sub,graph,noTail⟩ |
    ⟨j,a,b,env,window,lookup,small,admitted,wa,wb,fresh,graph,condition,noTail⟩ |
    ⟨j,a,env,window,lookup,small,admitted,wf,graph,noTail⟩
  · have binders := Patch.sameBinder origin graph
    subst j
    have whole : lt (pair (KeyTruth.instCode i a d) env) bottom :=
      lt_of_lt_of_le small (windowBelow window lookup)
    have codeSmall : lt (KeyTruth.instCode i a d) bottom :=
      lt_trans (fst_lt_pair (KeyTruth.instCode i a d) env) whole
    have envSmall : lt env bottom :=
      lt_trans (snd_lt_pair (KeyTruth.instCode i a d) env) whole
    have row : FiniteCut.At rows (atom 4 i a) d env :=
      (catalog (atom 4 i a) d env).mpr
        ⟨lt_trans (Choice.leftSmall 3 (atom 4 i a) d) codeSmall,
          lt_trans (Choice.rightSmall 3 (atom 4 i a) d) codeSmall,envSmall,
          .inl ⟨i,name,a,rfl,wf,safe,sub⟩⟩
    have tailSmall : lt (pair d env) bottom :=
      MultiArchiveMax.pointSmall
        (le_of_lt (Choice.rightSmall 3 (atom 4 i a) d)) whole
    have tailWindow : lt (pair d env) window :=
      MultiArchiveMax.pointSmall
        (le_of_lt (Choice.rightSmall 3 (atom 4 i a) d)) small
    have tailHull : RankBoolean.Hull r d :=
      (catalog.valid (atom 4 i a) d env row).lower
        (aliasDegree (RawTree.wfAllIntro i formed) rank origin graph)
    have deniedCode : ¬ Read (Coded.Terminal code) d env := by
      intro yes
      exact noTail ((matching r window d env (le_of_lt lower) lookup
        tailHull admitted tailWindow).mpr
        ((agrees d env (RawTree.substWF wf sub) admitted
          (budget.sourcePoint tailSmall)).mp yes))
    have direct : FiniteTests.Direct (Coded.Terminal code) h rows i originEnv body :=
      ⟨formed,atom 4 i a,d,env,key,row,.inl ⟨i,name,a,rfl,wf,safe,sub⟩,
        admitted,origin,graph,deniedCode⟩
    exact FiniteTableTests.directCounter budget joint agrees typed
      (budget.sourcePoint point) direct
  · have binders := Patch.sameBinder origin graph
    subst j
    have whole : lt (pair (DistGeneral.code i a b) env) bottom :=
      lt_of_lt_of_le small (windowBelow window lookup)
    have codeSmall : lt (DistGeneral.code i a b) bottom :=
      lt_trans (fst_lt_pair (DistGeneral.code i a b) env) whole
    have envSmall : lt env bottom :=
      lt_trans (snd_lt_pair (DistGeneral.code i a b) env) whole
    have row : FiniteCut.At rows (atom 4 i (atom 3 a b))
        (atom 3 a (atom 4 i b)) env :=
      (catalog (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) env).mpr
        ⟨lt_trans (Choice.leftSmall 3 (atom 4 i (atom 3 a b))
            (atom 3 a (atom 4 i b))) codeSmall,
          lt_trans (Choice.rightSmall 3 (atom 4 i (atom 3 a b))
            (atom 3 a (atom 4 i b))) codeSmall,envSmall,
          .inr (.inl ⟨i,a,b,rfl,rfl,wa,wb,fresh⟩)⟩
    have tailSmall : lt (pair (atom 3 a (atom 4 i b)) env) bottom :=
      MultiArchiveMax.pointSmall
        (le_of_lt (Choice.rightSmall 3 (atom 4 i (atom 3 a b))
          (atom 3 a (atom 4 i b)))) whole
    have guardSmall : lt (pair a env) bottom :=
      MultiArchiveMax.pointSmall (le_of_lt (Choice.leftSmall 3 a (atom 4 i b))) tailSmall
    have tailWindow : lt (pair (atom 3 a (atom 4 i b)) env) window :=
      MultiArchiveMax.pointSmall
        (le_of_lt (Choice.rightSmall 3 (atom 4 i (atom 3 a b))
          (atom 3 a (atom 4 i b)))) small
    have guardWindow : lt (pair a env) window :=
      MultiArchiveMax.pointSmall
        (le_of_lt (Choice.leftSmall 3 a (atom 4 i b))) tailWindow
    have tailHull : RankBoolean.Hull r (atom 3 a (atom 4 i b)) :=
      (catalog.valid (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) env row).lower
        (aliasDegree (RawTree.wfAllIntro i formed) rank origin graph)
    have conditionCode : Read (Coded.Terminal code) a env :=
      (agrees a env wa admitted (budget.sourcePoint guardSmall)).mpr
        ((matching r window a env (le_of_lt lower) lookup
          (RankBoolean.implication tailHull).1 admitted guardWindow).mp condition)
    obtain ⟨leftBody,child,targetKey,shape,rootTarget,aliasTarget⟩ :=
      Conditional.rightHead origin graph
    have children : WF leftBody ∧ WF child :=
      DistFresh.wfImpChildren (shape ▸ formed)
    have shorter : lt child body := by
      rw [shape]
      exact Choice.rightSmall 3 leftBody child
    obtain ⟨targetDegree,targetRank⟩ := KeyDegree.total (atom 4 i child)
    have rootRank : Degree (atom 4 i (atom 3 leftBody child)) r := shape ▸ rank
    have lowerDegree : lt targetDegree r := DistRank.targetBelow rootRank targetRank
    have targetPoint : lt (pair (atom 4 i b) env) bottom :=
      MultiArchiveMax.pointSmall (le_of_lt (Choice.rightSmall 3 a (atom 4 i b))) tailSmall
    have targetSmall : lt targetKey bound :=
      keys (atom 4 i b) env targetKey targetPoint aliasTarget
    have targetDenied : ¬ Coded.Terminal z targetKey :=
      fun yes => noTail ((Coded.readLeaf
        (z := z) ⟨i,b,.inr (.inr rfl)⟩ aliasTarget).mpr yes)
    have originalPoint : lt (pair (atom 4 i child) originEnv) bottom :=
      MultiArchiveMax.pointSmall (le_of_lt (Conditional.headSmall i shorter)) point
    have counter := ih child shorter targetDegree targetKey children.2 targetRank
      (lt_trans lowerDegree lower) (le_trans (le_of_lt lowerDegree) rankRoom)
      rootTarget originalPoint targetSmall targetDenied
    have edge : FiniteTests.Step (Coded.Terminal code) h rows i originEnv body child :=
      ⟨leftBody,a,b,env,key,shape,children.1,children.2,row,
        wa,wb,fresh,admitted,origin,graph,conditionCode⟩
    exact FiniteTableTests.stepCounter budget joint agrees typed
      (budget.sourcePoint point) edge counter
  · have binders := Patch.sameBinder origin graph
    subst j
    have whole : lt (pair (atom 4 i a) env) bottom :=
      lt_of_lt_of_le small (windowBelow window lookup)
    have codeSmall : lt (atom 4 i a) bottom :=
      lt_trans (fst_lt_pair (atom 4 i a) env) whole
    have envSmall : lt env bottom :=
      lt_trans (snd_lt_pair (atom 4 i a) env) whole
    have row : FiniteCut.At rows (atom 4 i a) a env :=
      (catalog (atom 4 i a) a env).mpr
        ⟨codeSmall,lt_trans (Choice.rightSmall 4 i a) codeSmall,envSmall,
          .inr (.inr ⟨i,a,rfl,rfl,wf⟩)⟩
    have tailSmall : lt (pair a env) bottom :=
      MultiArchiveMax.pointSmall (le_of_lt (Choice.rightSmall 4 i a)) whole
    have tailWindow : lt (pair a env) window :=
      MultiArchiveMax.pointSmall (le_of_lt (Choice.rightSmall 4 i a)) small
    have tailHull : RankBoolean.Hull r a :=
      (catalog.valid (atom 4 i a) a env row).lower
        (aliasDegree (RawTree.wfAllIntro i formed) rank origin graph)
    have deniedCode : ¬ Read (Coded.Terminal code) a env := by
      intro yes
      exact noTail ((matching r window a env (le_of_lt lower) lookup
        tailHull admitted tailWindow).mpr
        ((agrees a env wf admitted (budget.sourcePoint tailSmall)).mp yes))
    have direct : FiniteTests.Direct (Coded.Terminal code) h rows i originEnv body :=
      ⟨formed,atom 4 i a,a,env,key,row,.inr ⟨i,a,rfl,rfl,wf⟩,
        admitted,origin,graph,deniedCode⟩
    exact FiniteTableTests.directCounter budget joint agrees typed
      (budget.sourcePoint point) direct

/-- Every observation read from the old candidate lies below
bottom, although the actual lower table covers the larger update box.
The negative sources may be included in a later response Mask. -/
theorem fromFalse
    (best : Coded.Best h p s plan top bound z)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (catalog : FiniteCut.Catalogue bottom rows)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (source : Mask h challenge actualP actualS)
    (negativeKeep : ∀ c e, mark s c e → mark actualS c e)
    (left : RankSlice.Slice actualP ceiling u)
    (right : RankSlice.Slice actualS ceiling v)
    (joint : GlobalFiniteTable h u v points table)
    (atoms : Coded.TableAtoms h points table)
    (matching : FiniteTableTests.Agrees (Coded.Terminal z) h bottom table)
    (typed : Assignment.Admissible (names h) originEnv)
    (formed : WF body) (rank : Degree (atom 4 i body) r)
    (lower : lt r top) (rankRoom : le r ceiling)
    (origin : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (point : lt (pair (atom 4 i body) originEnv) bottom)
    (denied : ¬ Read (Coded.Terminal z) (atom 4 i body) originEnv) :
    FiniteTableTests.Counter h (prefixWitnessLimit nodes) table i originEnv body := by
  exact fromGraded best built within first keys catalog budget source
    negativeKeep left right joint atoms (gradedOfBottom built within first matching)
    typed formed rank lower rankRoom origin point denied

variable {seedP seedS old : M}

/-- A genuine atomic response prefix can answer the entire bounded
exit without changing any old observation. The candidate maximum
itself is not reselected in the extension. -/
theorem stableSourceGraded
    (best : Coded.Best h p s plan top bound z)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (catalog : FiniteCut.Catalogue bottom rows)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (stable : ExtendibleTables.Extendible
      (AtomicResponses.Family h ceiling seedP seedS) bottom old)
    (matching : GradedAgrees (Coded.Terminal z) h plan top old)
    (negativeKeep : ∀ c e, mark s c e → mark seedS c e)
    (marked : mark seedP (atom 4 i body) originEnv)
    (typed : Assignment.Admissible (names h) originEnv)
    (formed : WF body) (rank : Degree (atom 4 i body) r)
    (lower : lt r top) (rankRoom : le r ceiling)
    (origin : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (point : lt (pair (atom 4 i body) originEnv) bottom) :
    Read (Coded.Terminal z) (atom 4 i body) originEnv := by
  apply Classical.byContradiction
  intro denied
  obtain ⟨later,fresh,a,d,yes,no,after,_,mask,keep,left,right,joint,atoms,history,_⟩ :=
    AtomicResponses.continueAt stable (add points (prefixWitnessLimit nodes))
  have room : le points later := le_trans
    (le_add_right points (prefixWitnessLimit nodes)) after
  have large : le (prefixWitnessLimit nodes) later := le_trans
    (le_add_left points (prefixWitnessLimit nodes)) after
  have actualTable := joint.restrict room
  have actualAtoms := (atoms.restrict room).tableAtoms
  have actualMatching : GradedAgrees (Coded.Terminal z) h plan top fresh := by
    intro q window c e lower lookup hull admitted small
    have room := built.belowFirst (le_trans lower within) lookup first
    exact (matching q window c e lower lookup hull admitted small).trans
      (history (pair c e) (lt_of_lt_of_le small room))
  obtain ⟨value,updated,below,domain,next,falseBody⟩ :=
    fromGraded best built within first keys catalog budget mask
      (fun c e hit => keep.2 c e (negativeKeep c e hit))
      left right actualTable actualAtoms actualMatching typed formed rank
      lower rankRoom origin point denied
  have actualMarked := keep.1 (atom 4 i body) originEnv marked
  obtain ⟨actual,actualNext,forced⟩ :=
    ((mask (atom 4 i body) originEnv (.inl actualMarked)).2.2.2
      i body r rfl rank).1 actualMarked value
        (.inl (lt_of_lt_of_le below large)) domain
  have same : actual = updated := Choice.nextUnique actualNext next
  subst actual
  have query := budget.allUpdates i body originEnv value updated
    (budget.sourcePoint point) below next
  have trueBody := (actualTable.forces (Assignment.preserves typed domain next.1)
    query (FiniteMarked.TailForces.onHigher forced rankRoom left right)).mpr trivial
  exact falseBody trueBody

/-- A genuine atomic response prefix can answer the entire bounded
exit without changing any old observation. The candidate maximum
itself is not reselected in the extension. -/
theorem stableSource
    (best : Coded.Best h p s plan top bound z)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (catalog : FiniteCut.Catalogue bottom rows)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (stable : ExtendibleTables.Extendible
      (AtomicResponses.Family h ceiling seedP seedS) bottom old)
    (matching : FiniteTableTests.Agrees (Coded.Terminal z) h bottom old)
    (negativeKeep : ∀ c e, mark s c e → mark seedS c e)
    (marked : mark seedP (atom 4 i body) originEnv)
    (typed : Assignment.Admissible (names h) originEnv)
    (formed : WF body) (rank : Degree (atom 4 i body) r)
    (lower : lt r top) (rankRoom : le r ceiling)
    (origin : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (point : lt (pair (atom 4 i body) originEnv) bottom) :
    Read (Coded.Terminal z) (atom 4 i body) originEnv := by
  exact stableSourceGraded best built within first keys catalog budget stable
    (gradedOfBottom built within first matching) negativeKeep marked typed
    formed rank lower rankRoom origin point

#print axioms gradedOfBottom
#print axioms fromGraded
#print axioms stableSourceGraded
#print axioms fromFalse
#print axioms stableSource
end LTF.RULES.RankTail.FinitePrefixTests
