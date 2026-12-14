import LTF.RULES.RankTailGapPatch
import LTF.RULES.RankTailPlainBatch

/-! Simultaneous ordinary repair at one degree. The real source gap
preserves all strict lower slice signs for the whole batch. One old
table supplies every added key's own clauses, and one simultaneous
negative exclusion controls that same actual Mask. -/
namespace LTF.RULES.RankTail.GapBatch
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names selector)
open Choice (Next)
open LTF.LA2.Checker (WF Safe Subst Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h challenge p s upper globalP globalS tableCode box q batch boundary
  localP localS body env : M}

theorem atomic (predicate : Definable P) (ranked : BatchPatch.AtRank q batch)
    (before : Truncate.AtomicAt P env) :
    Truncate.AtomicAt (PlainBatch.Terminal P q batch) env := by
  intro x y z w left right
  obtain ⟨key,graph⟩ := Key.total env (atom 0 x y) (num 0)
  have same := PlainBatch.fixedTerminal predicate ranked
    (Key.leaf graph ⟨x,y,.inl rfl⟩) (Patch.equalKeyOrdinary graph)
  exact (Truncate.readAt graph).trans
    (same.trans ((Truncate.readAt graph).symm.trans (before x y z w left right)))

theorem negativeKept (predicate : Definable P)
    (source : Mask h challenge p s) (ranked : BatchPatch.AtRank q batch)
    (safe : ∀ key, bit batch key → ResponsePrefixes.NoNegativeBelow h box s key)
    {c : M} (marked : mark s c env)
    (admitted : Assignment.Admissible (names h) env)
    (small : lt (pair c env) box)
    (before : ¬ Truncate.Read P c env) :
    ¬ Truncate.Read (PlainBatch.Terminal P q batch) c env := by
  intro gained
  obtain ⟨key,origin,added⟩ := PlainBatch.negativeGain predicate
    (source.leaf (.inr marked)) before gained
  obtain ⟨i,bodyKey,shape⟩ := (ranked key added).1
  have shaped : Key.Graph (num 0) env c (atom 4 (Key.boundKey i) bodyKey) :=
    shape ▸ origin
  obtain ⟨a,scope,equal,_,_⟩ := shaped.outputAll
  subst c
  exact safe key added i a env small admitted origin marked

theorem signs (predicate : Definable P)
    (source : Mask h challenge p s)
    (left : RankSlice.Slice p boundary localP)
    (right : RankSlice.Slice s boundary localS)
    (ranked : BatchPatch.AtRank q batch)
    (admitted : Assignment.Admissible (names h) env)
    (query : lt (pair body env) box)
    (gap : ∀ i a e degree, lt (pair (atom 4 i a) e) box →
      WF a → Assignment.Admissible (names h) e →
      Degree (atom 4 i a) degree → lt q degree → lt degree boundary →
      ¬ mark p (atom 4 i a) e)
    (safe : ∀ key, bit batch key → ResponsePrefixes.NoNegativeBelow h box s key)
    (before : RowRead.Signs P localP localS env (S body)) :
    RowRead.Signs (PlainBatch.Terminal P q batch) localP localS env (S body) := by
  intro c below
  have point := MultiArchiveMax.pointSmall (lt_succ.mp below) query
  constructor
  · intro marked
    apply Classical.byContradiction
    intro lost
    have actual := left.forget marked
    obtain ⟨i,a,degree,equal,rank,higher⟩ := PlainBatch.positiveLoss
      predicate ranked (source.formed (.inl actual)) (source.leaf (.inl actual))
      ((before c below).1 marked) lost
    subst c
    obtain ⟨formed,other,atOther,lower⟩ := left.member marked
    have ranks := KeyDegree.unique rank atOther
    have bound : lt degree boundary := by
      rw [ranks]
      exact lower
    exact gap i a env degree point (NormImages.wfAll formed) admitted rank higher bound actual
  · intro marked
    exact negativeKept predicate source ranked safe (right.forget marked)
      admitted point ((before c below).2 marked)

/-- Each new head is either an old head at degree at most q or an
actual member of the same-rank batch. Its entire lower consequent is
unchanged, including negations and distribution implications. -/
theorem clause (predicate : Definable P) (ranked : BatchPatch.AtRank q batch)
    {head tail e : M} (law : FiniteCut.Clause head tail)
    (old : Truncate.Read P head e → Truncate.Read P tail e)
    (own : ∀ key, bit batch key → Key.Graph (num 0) e head key →
      Truncate.Read P tail e) :
    Truncate.Read (PlainBatch.Terminal P q batch) head e →
      Truncate.Read (PlainBatch.Terminal P q batch) tail e := by
  intro yes
  obtain ⟨i,a,equal,wf⟩ := law.universalHead
  subst head
  obtain ⟨key,graph⟩ := Key.total e (atom 4 i a) (num 0)
  obtain ⟨degree,atDegree⟩ := KeyDegree.total (atom 4 i a)
  rcases (PlainBatch.head predicate wf graph atDegree).mp yes with ⟨before,lower⟩ | added
  · exact (PlainBatch.lowerRead predicate ranked (RankBoolean.mono (law.lower atDegree) lower)).mpr
      (old before)
  · obtain ⟨_,root,rootEnv,formed,origin,rank⟩ := ranked key added
    have ranks := Key.measureCoincide formed origin graph rank atDegree
    have member : RankBoolean.Hull q tail := by
      rw [ranks]
      exact law.lower atDegree
    exact (PlainBatch.lowerRead predicate ranked member).mpr (own key added graph)

/-- The three lower-major obligations are proved from the actual old
local table and every batch key's simultaneous own clauses. They are
not hypotheses about the patched reading. -/
theorem laws (predicate : Definable P)
    (ranked : BatchPatch.AtRank q batch)
    (joint : GlobalFiniteTable h globalP globalS challenge tableCode)
    (admitted : Assignment.Admissible (names h) env)
    (query : lt (pair body env) box) (room : le box challenge)
    (matching : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) box → (Truncate.Read P c e ↔ mark tableCode c e))
    (ready : ∀ key, bit batch key → OwnResponses.OwnReady h box key tableCode) :
    Truncate.LowInstances (PlainBatch.Terminal P q batch) env boundary (S body) ∧
      Truncate.LowDistribution (PlainBatch.Terminal P q batch) env boundary (S body) ∧
      Truncate.LowSelf (PlainBatch.Terminal P q batch) env boundary (S body) := by
  obtain ⟨oldRow,family,oldReads⟩ :=
    joint.1 body env admitted (lt_of_lt_of_le query room)
  have entry (c : M) (small : lt c (S body)) (wf : WF c) :
      Truncate.Read P c env ↔ bit oldRow c :=
    (matching c env wf admitted
      (MultiArchiveMax.pointSmall (lt_succ.mp small) query)).trans (oldReads c small).symm
  have ownTail (head tail : M) (law : FiniteCut.Clause head tail)
      (headSmall : lt head (S body)) (tailSmall : lt tail (S body))
      (tailWF : WF tail) (key : M) (added : bit batch key)
      (graph : Key.Graph (num 0) env head key) :
      Truncate.Read P tail env := by
    have headPoint := MultiArchiveMax.pointSmall (lt_succ.mp headSmall) query
    have tailPoint := MultiArchiveMax.pointSmall (lt_succ.mp tailSmall) query
    exact (matching tail env tailWF admitted tailPoint).mpr
      (ready key added head tail env (lt_trans (fst_lt_pair head env) headPoint)
        (lt_trans (fst_lt_pair tail env) tailPoint)
        (lt_trans (snd_lt_pair body env) query) law admitted graph)
  have newPredicate := PlainBatch.terminalDefined predicate q batch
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
      (clause predicate ranked law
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
      (clause predicate ranked law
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
    exact clause predicate ranked law before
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
    (ranked : BatchPatch.AtRank q batch)
    (admitted : Assignment.Admissible (names h) env)
    (query : lt (pair body env) box) (room : le box challenge)
    (matching : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) box → (Truncate.Read P c e ↔ mark tableCode c e))
    (ready : ∀ key, bit batch key → OwnResponses.OwnReady h box key tableCode)
    (atoms : Truncate.AtomicAt P env)
    (gap : ∀ i a e degree, lt (pair (atom 4 i a) e) box →
      WF a → Assignment.Admissible (names h) e →
      Degree (atom 4 i a) degree → lt q degree → lt degree boundary →
      ¬ mark p (atom 4 i a) e)
    (safe : ∀ key, bit batch key → ResponsePrefixes.NoNegativeBelow h box s key) :
    ∃ localTable, CheckedTables.Family localP localS env (S body) localTable ∧
      ∀ c, lt c (S body) → RankBoolean.Hull boundary c →
        (bit localTable c ↔ Truncate.Read (PlainBatch.Terminal P q batch) c env) := by
  have original := GapPatch.originalSigns left right joint localLeft localRight inside
    admitted query room matching
  have kept := signs predicate source localLeft localRight ranked
    admitted query gap safe original
  obtain ⟨instances,distributions,own⟩ :=
    laws (boundary := boundary) predicate ranked joint admitted query room matching ready
  obtain ⟨localTable,family,_,readings⟩ := Truncate.complete
    (PlainBatch.terminalDefined predicate q batch)
    (atomic predicate ranked atoms) instances distributions own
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
    (ranked : BatchPatch.AtRank q batch)
    {parentBinder parentEnv value : M}
    (marked : mark p (atom 4 parentBinder body) parentEnv)
    (parentRank : Degree (atom 4 parentBinder body) boundary)
    (allowed : lt value challenge ∨ Choice.chart selector parentBinder body parentEnv value)
    (domain : names h value) (next : Next parentEnv parentBinder value env)
    (admitted : Assignment.Admissible (names h) env)
    (query : lt (pair body env) box) (room : le box challenge)
    (matching : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) box → (Truncate.Read P c e ↔ mark tableCode c e))
    (ready : ∀ key, bit batch key → OwnResponses.OwnReady h box key tableCode)
    (atoms : Truncate.AtomicAt P env)
    (gap : ∀ i a e degree, lt (pair (atom 4 i a) e) box →
      WF a → Assignment.Admissible (names h) e →
      Degree (atom 4 i a) degree → lt q degree → lt degree boundary →
      ¬ mark p (atom 4 i a) e)
    (safe : ∀ key, bit batch key → ResponsePrefixes.NoNegativeBelow h box s key) :
    Truncate.Read (PlainBatch.Terminal P q batch) body env := by
  have original := GapPatch.originalSigns left right joint localLeft localRight inside
    admitted query room matching
  have kept := signs predicate source localLeft localRight ranked
    admitted query gap safe original
  obtain ⟨instances,distributions,own⟩ :=
    laws (boundary := boundary) predicate ranked joint admitted query room matching ready
  exact RowRead.positive source marked parentRank allowed domain next localLeft localRight
    (PlainBatch.terminalDefined predicate q batch)
    (atomic predicate ranked atoms) instances distributions own kept

#print axioms signs
#print axioms laws
#print axioms complete
#print axioms positive
end LTF.RULES.RankTail.GapBatch
