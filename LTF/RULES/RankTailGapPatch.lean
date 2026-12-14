import LTF.RULES.RankTailResponseDrop
import LTF.RULES.RankTailOwnResponses

/-! A plain critical patch is compatible with the actual strict
source slices when the intervening positive universal levels are
absent in a preassigned query box. No higher source keys are protected.
The logical rows are reconstructed from the same real old table and
its simultaneous own-clause responses. -/
namespace LTF.RULES.RankTail.GapPatch
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names selector)
open Choice (Next)
open LTF.LA2.Checker (WF Safe Subst Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h challenge p s upper globalP globalS tableCode box q chosen boundary
  localP localS body env binder rootBody rootEnv : M}

/-- Equality remains the actual equality of looked-up values. -/
theorem atomic (predicate : Definable P) (selected : Patch.Universal chosen)
    (before : Truncate.AtomicAt P env) :
    Truncate.AtomicAt (Patch.Terminal P q chosen) env := by
  intro x y z w left right
  obtain ⟨key,graph⟩ := Key.total env (atom 0 x y) (num 0)
  have same := Patch.fixedTerminal (r := q) predicate selected
    (Key.leaf graph ⟨x,y,.inl rfl⟩) (Patch.equalKeyOrdinary graph)
  exact (Truncate.readAt graph).trans
    (same.trans ((Truncate.readAt graph).symm.trans (before x y z w left right)))

/-- Every nonraised negative leaf survives. Bounded safety excludes
the whole raised key class, including different source spellings. -/
theorem negativeKept (predicate : Definable P)
    (source : Mask h challenge p s) (selected : Patch.Universal chosen)
    (safe : ResponsePrefixes.NoNegativeBelow h box s chosen)
    {c : M} (marked : mark s c env)
    (admitted : Assignment.Admissible (names h) env)
    (small : lt (pair c env) box)
    (before : ¬ Truncate.Read P c env) :
    ¬ Truncate.Read (Patch.Terminal P q chosen) c env := by
  intro gained
  have origin := Patch.negativeGain predicate selected
    (source.formed (.inr marked)) (source.leaf (.inr marked)) before gained
  obtain ⟨i,bodyKey,shape⟩ := selected
  have shaped : Key.Graph (num 0) env c (atom 4 (Key.boundKey i) bodyKey) :=
    shape ▸ origin
  obtain ⟨a,scope,equal,_,_⟩ := shaped.outputAll
  subst c
  exact safe i a env small admitted origin marked

/-- The old signed readings are obtained from the actual larger
slice table. They are not supplied as a new-mask consistency flag. -/
theorem originalSigns (left : RankSlice.Slice p upper globalP)
    (right : RankSlice.Slice s upper globalS)
    (joint : GlobalFiniteTable h globalP globalS challenge tableCode)
    (localLeft : RankSlice.Slice p boundary localP)
    (localRight : RankSlice.Slice s boundary localS)
    (inside : le boundary upper)
    (admitted : Assignment.Admissible (names h) env)
    (query : lt (pair body env) box) (room : le box challenge)
    (matching : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) box → (Truncate.Read P c e ↔ mark tableCode c e)) :
    RowRead.Signs P localP localS env (S body) := by
  intro c below
  have point := MultiArchiveMax.pointSmall (lt_succ.mp below) query
  have actualPoint := lt_of_lt_of_le point room
  constructor
  · intro marked
    have member := localLeft.member marked
    have actual := left.keeps (member.mono inside) (localLeft.forget marked)
    exact (matching c env member.1 admitted point).mpr
      ((joint.asserts admitted actualPoint).1 actual)
  · intro marked yes
    have member := localRight.member marked
    have actual := right.keeps (member.mono inside) (localRight.forget marked)
    exact (joint.asserts admitted actualPoint).2 actual
      ((matching c env member.1 admitted point).mp yes)

/-- No positive universal between q and boundary occurs in this
actual response below the fixed point box. Positive atoms and lower
universals survive the plain patch; negative leaves use the one
bounded exclusion above. -/
theorem signs (predicate : Definable P)
    (source : Mask h challenge p s)
    (left : RankSlice.Slice p boundary localP)
    (right : RankSlice.Slice s boundary localS)
    (selected : Patch.Universal chosen)
    (admitted : Assignment.Admissible (names h) env)
    (query : lt (pair body env) box)
    (gap : ∀ i a e degree, lt (pair (atom 4 i a) e) box →
      WF a → Assignment.Admissible (names h) e →
      Degree (atom 4 i a) degree → lt q degree → lt degree boundary →
      ¬ mark p (atom 4 i a) e)
    (safe : ResponsePrefixes.NoNegativeBelow h box s chosen)
    (before : RowRead.Signs P localP localS env (S body)) :
    RowRead.Signs (Patch.Terminal P q chosen) localP localS env (S body) := by
  intro c below
  have point := MultiArchiveMax.pointSmall (lt_succ.mp below) query
  constructor
  · intro marked
    apply Classical.byContradiction
    intro lost
    have actual := left.forget marked
    obtain ⟨i,a,degree,equal,rank,higher⟩ := Patch.positiveLoss
      predicate selected (source.formed (.inl actual)) (source.leaf (.inl actual))
      ((before c below).1 marked) lost
    subst c
    obtain ⟨formed,other,atOther,lower⟩ := left.member marked
    have ranks := KeyDegree.unique rank atOther
    have bound : lt degree boundary := by
      rw [ranks]
      exact lower
    exact gap i a env degree point (NormImages.wfAll formed) admitted rank higher bound actual
  · intro marked
    exact negativeKept predicate source selected safe (right.forget marked)
      admitted point ((before c below).2 marked)

/-- Every retained raw clause is valid if the old table supplies its
old implication and, at the selected class, its actual own response.
All higher nonselected heads are false in this plain patch. -/
theorem clause (predicate : Definable P)
    (formed : WF rootBody)
    (rank : Degree (atom 4 binder rootBody) q)
    (origin : Key.Graph (num 0) rootEnv (atom 4 binder rootBody) chosen)
    {head tail e : M} (law : FiniteCut.Clause head tail)
    (old : Truncate.Read P head e → Truncate.Read P tail e)
    (own : Key.Graph (num 0) e head chosen → Truncate.Read P tail e) :
    Truncate.Read (Patch.Terminal P q chosen) head e →
      Truncate.Read (Patch.Terminal P q chosen) tail e := by
  intro yes
  obtain ⟨i,a,equal,wf⟩ := law.universalHead
  subst head
  obtain ⟨key,graph⟩ := Key.total e (atom 4 i a) (num 0)
  obtain ⟨degree,atDegree⟩ := KeyDegree.total (atom 4 i a)
  rcases (Patch.head predicate wf graph atDegree).mp yes with ⟨before,lower⟩ | same
  · exact (Patch.lowerRead predicate (RawTree.wfAllIntro binder formed) rank origin
      (RankBoolean.mono (law.lower atDegree) lower)).mpr (old before)
  · have chosenGraph : Key.Graph (num 0) e (atom 4 i a) chosen := same ▸ graph
    have ranks := Key.measureCoincide (RawTree.wfAllIntro binder formed)
      origin chosenGraph rank atDegree
    have member : RankBoolean.Hull q tail := by
      rw [ranks]
      exact law.lower atDegree
    exact (Patch.lowerRead predicate (RawTree.wfAllIntro binder formed) rank origin member).mpr
      (own chosenGraph)

/-- The three lower-major obligations are proved from the actual old
local table and the selected key's simultaneous own clauses. They are
not hypotheses about the patched reading. -/
theorem laws (predicate : Definable P)
    (formed : WF rootBody)
    (rank : Degree (atom 4 binder rootBody) q)
    (origin : Key.Graph (num 0) rootEnv (atom 4 binder rootBody) chosen)
    (joint : GlobalFiniteTable h globalP globalS challenge tableCode)
    (admitted : Assignment.Admissible (names h) env)
    (query : lt (pair body env) box) (room : le box challenge)
    (matching : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) box → (Truncate.Read P c e ↔ mark tableCode c e))
    (ready : OwnResponses.OwnReady h box chosen tableCode) :
    Truncate.LowInstances (Patch.Terminal P q chosen) env boundary (S body) ∧
      Truncate.LowDistribution (Patch.Terminal P q chosen) env boundary (S body) ∧
      Truncate.LowSelf (Patch.Terminal P q chosen) env boundary (S body) := by
  obtain ⟨oldRow,family,oldReads⟩ :=
    joint.1 body env admitted (lt_of_lt_of_le query room)
  have entry (c : M) (small : lt c (S body)) (wf : WF c) :
      Truncate.Read P c env ↔ bit oldRow c :=
    (matching c env wf admitted
      (MultiArchiveMax.pointSmall (lt_succ.mp small) query)).trans (oldReads c small).symm
  have ownTail (head tail : M) (law : FiniteCut.Clause head tail)
      (headSmall : lt head (S body)) (tailSmall : lt tail (S body))
      (tailWF : WF tail) (graph : Key.Graph (num 0) env head chosen) :
      Truncate.Read P tail env := by
    have headPoint := MultiArchiveMax.pointSmall (lt_succ.mp headSmall) query
    have tailPoint := MultiArchiveMax.pointSmall (lt_succ.mp tailSmall) query
    exact (matching tail env tailWF admitted tailPoint).mpr
      (ready head tail env (lt_trans (fst_lt_pair head env) headPoint)
        (lt_trans (fst_lt_pair tail env) tailPoint)
        (lt_trans (snd_lt_pair body env) query) law admitted graph)
  have newPredicate := Patch.terminalDefined predicate q chosen
  refine ⟨?_,?_,?_⟩
  · intro x y a d degree small wf safe sub atDegree lower
    have headSmall : lt (atom 4 x a) (S body) :=
      lt_trans (Choice.leftSmall 3 (atom 4 x a) d) small
    have tailSmall : lt d (S body) :=
      lt_trans (Choice.rightSmall 3 (atom 4 x a) d) small
    have tailWF := RawTree.substWF wf sub
    have before : Truncate.Read P (KeyTruth.instCode x a d) env :=
      (entry _ small (RawTree.wfImpIntro (RawTree.wfAllIntro x wf) tailWF)).mpr
        (family.2.1 x y a d small wf safe sub)
    have law : FiniteCut.Clause (atom 4 x a) d :=
      .inl ⟨x,y,a,rfl,wf,safe,sub⟩
    exact (Truncate.implication newPredicate (atom 4 x a) d env).mpr
      (clause predicate formed rank origin law
        ((Truncate.implication predicate (atom 4 x a) d env).mp before)
        (ownTail _ _ law headSmall tailSmall tailWF))
  · intro i a b degree wa wb absent small atDegree lower
    have headSmall : lt (atom 4 i (atom 3 a b)) (S body) :=
      lt_trans (Choice.leftSmall 3 (atom 4 i (atom 3 a b))
        (atom 3 a (atom 4 i b))) small
    have tailSmall : lt (atom 3 a (atom 4 i b)) (S body) :=
      lt_trans (Choice.rightSmall 3 (atom 4 i (atom 3 a b))
        (atom 3 a (atom 4 i b))) small
    have tailWF := RawTree.wfImpIntro wa (RawTree.wfAllIntro i wb)
    have before : Truncate.Read P (DistGeneral.code i a b) env :=
      (entry _ small (RawTree.wfImpIntro
        (RawTree.wfAllIntro i (RawTree.wfImpIntro wa wb)) tailWF)).mpr
        (family.2.2.1 i a b wa wb absent small)
    have law : FiniteCut.Clause (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) :=
      .inr (.inl ⟨i,a,b,rfl,rfl,wa,wb,absent⟩)
    exact (Truncate.implication newPredicate
      (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) env).mpr
      (clause predicate formed rank origin law
        ((Truncate.implication predicate
          (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) env).mp before)
        (ownTail _ _ law headSmall tailSmall tailWF))
  · intro i a degree wf small atDegree lower yes
    have tailSmall : lt a (S body) := lt_trans (Choice.rightSmall 4 i a) small
    have before : Truncate.Read P (atom 4 i a) env → Truncate.Read P a env := by
      intro head
      exact (entry a tailSmall wf).mpr
        (family.2.2.2.2.1 i a wf small
          ((entry _ small (RawTree.wfAllIntro i wf)).mp head))
    have law : FiniteCut.Clause (atom 4 i a) a := .inr (.inr ⟨i,a,rfl,rfl,wf⟩)
    exact clause predicate formed rank origin law before
      (ownTail _ _ law small tailSmall wf) yes

/-- One full checked local table now reads every lower-hull formula
according to the plain patch. The actual strict boundary slices,
including their negative markers, are retained. -/
theorem complete (predicate : Definable P)
    (source : Mask h challenge p s)
    (left : RankSlice.Slice p upper globalP)
    (right : RankSlice.Slice s upper globalS)
    (joint : GlobalFiniteTable h globalP globalS challenge tableCode)
    (localLeft : RankSlice.Slice p boundary localP)
    (localRight : RankSlice.Slice s boundary localS)
    (inside : le boundary upper)
    (formed : WF rootBody)
    (rank : Degree (atom 4 binder rootBody) q)
    (origin : Key.Graph (num 0) rootEnv (atom 4 binder rootBody) chosen)
    (admitted : Assignment.Admissible (names h) env)
    (query : lt (pair body env) box) (room : le box challenge)
    (matching : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) box → (Truncate.Read P c e ↔ mark tableCode c e))
    (ready : OwnResponses.OwnReady h box chosen tableCode)
    (atoms : Truncate.AtomicAt P env)
    (gap : ∀ i a e degree, lt (pair (atom 4 i a) e) box →
      WF a → Assignment.Admissible (names h) e →
      Degree (atom 4 i a) degree → lt q degree → lt degree boundary →
      ¬ mark p (atom 4 i a) e)
    (safe : ResponsePrefixes.NoNegativeBelow h box s chosen) :
    ∃ localTable, CheckedTables.Family localP localS env (S body) localTable ∧
      ∀ c, lt c (S body) → RankBoolean.Hull boundary c →
        (bit localTable c ↔ Truncate.Read (Patch.Terminal P q chosen) c env) := by
  have original := originalSigns left right joint localLeft localRight inside
    admitted query room matching
  have kept := signs predicate source localLeft localRight (Patch.universalKey origin)
    admitted query gap safe original
  obtain ⟨instances,distributions,own⟩ :=
    laws (boundary := boundary) predicate formed rank origin joint admitted query room matching ready
  obtain ⟨localTable,family,_,readings⟩ := Truncate.complete
    (Patch.terminalDefined predicate q chosen)
    (atomic predicate (Patch.universalKey origin) atoms) instances distributions own
    (RankPersistent.closed localLeft localRight) kept
  exact ⟨localTable,family,readings⟩

/-- A real positive parent's response is consumed in this table.
There is no remaining assumption of patched lower-row validity. -/
theorem positive (predicate : Definable P)
    (source : Mask h challenge p s)
    (left : RankSlice.Slice p upper globalP)
    (right : RankSlice.Slice s upper globalS)
    (joint : GlobalFiniteTable h globalP globalS challenge tableCode)
    (localLeft : RankSlice.Slice p boundary localP)
    (localRight : RankSlice.Slice s boundary localS)
    (inside : le boundary upper)
    (formed : WF rootBody)
    (rank : Degree (atom 4 binder rootBody) q)
    (origin : Key.Graph (num 0) rootEnv (atom 4 binder rootBody) chosen)
    {parentBinder parentEnv value : M}
    (marked : mark p (atom 4 parentBinder body) parentEnv)
    (parentRank : Degree (atom 4 parentBinder body) boundary)
    (allowed : lt value challenge ∨ Choice.chart selector parentBinder body parentEnv value)
    (domain : names h value) (next : Next parentEnv parentBinder value env)
    (admitted : Assignment.Admissible (names h) env)
    (query : lt (pair body env) box) (room : le box challenge)
    (matching : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) box → (Truncate.Read P c e ↔ mark tableCode c e))
    (ready : OwnResponses.OwnReady h box chosen tableCode)
    (atoms : Truncate.AtomicAt P env)
    (gap : ∀ i a e degree, lt (pair (atom 4 i a) e) box →
      WF a → Assignment.Admissible (names h) e →
      Degree (atom 4 i a) degree → lt q degree → lt degree boundary →
      ¬ mark p (atom 4 i a) e)
    (safe : ResponsePrefixes.NoNegativeBelow h box s chosen) :
    Truncate.Read (Patch.Terminal P q chosen) body env := by
  have original := originalSigns left right joint localLeft localRight inside
    admitted query room matching
  have kept := signs predicate source localLeft localRight (Patch.universalKey origin)
    admitted query gap safe original
  obtain ⟨instances,distributions,own⟩ :=
    laws (boundary := boundary) predicate formed rank origin joint admitted query room matching ready
  exact RowRead.positive source marked parentRank allowed domain next localLeft localRight
    (Patch.terminalDefined predicate q chosen)
    (atomic predicate (Patch.universalKey origin) atoms) instances distributions own kept

#print axioms signs
#print axioms laws
#print axioms complete
#print axioms positive
end LTF.RULES.RankTail.GapPatch
