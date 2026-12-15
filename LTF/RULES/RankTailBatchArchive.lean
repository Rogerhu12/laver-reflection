import LTF.RULES.RankTailImageReading
import LTF.RULES.RankTailPlainBatch

/-! Finite archives above an unchanged initial batch. A later critical
patch is represented by an internal trim-and-add operation in the same
bounded archive universe. This is exact algebraic and image-family
closure; source signs and logical rows remain separate obligations. -/
namespace LTF.RULES.RankTail.BatchArchive
open LTF.A.Model LTF.H6
open KeyDegree (Degree)
open LTF.LA2.Checker (WF)
open Tower (names)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop} {F : M → M → Prop}
variable {q initial archive fresh stage added bound key c e degree : M}

def Above (q archive : M) :=
  ∀ key, bit archive key →
    ∃ degree, lt q degree ∧ Coded.UniversalAt degree key

def Candidate (q bound archive : M) :=
  lt archive (pow (num 2) bound) ∧ Above q archive

def Terminal (P : M → Prop) (q initial archive key : M) :=
  PlainBatch.Terminal P q initial key ∨ bit archive key

def Update (archive stage added fresh : M) :=
  ∀ key, bit fresh key ↔
    (bit archive key ∧ Patch.Low stage key) ∨ bit added key

theorem aboveDefined (q : M) : Definable (Above (M := M) q) := by
  unfold Definable Above
  apply dp_all
  apply dp_imp (dp_bit (dt_var 1) (dt_var 0))
  apply dp_ex
  exact dp_and (dp_lt (dt_const q) (dt_var 0))
    (app₂ Coded.universalAtDefined (dt_var 0) (dt_var 1))

theorem candidateDefined (q bound : M) :
    Definable (Candidate (M := M) q bound) := by
  unfold Definable Candidate
  exact dp_and (dp_lt (dt_var 0) (dt_const (pow (num 2) bound)))
    (app₁ (aboveDefined q) (dt_var 0))

theorem updateDefined (stage added : M) :
    Definable₂ (fun archive fresh : M => Update archive stage added fresh) := by
  unfold Definable₂ Update
  apply dp_all
  exact dp_iff (dp_bit (dt_var 2) (dt_var 0))
    (dp_or
      (dp_and (dp_bit (dt_var 1) (dt_var 0))
        (app₂ Patch.lowDefined (dt_const stage) (dt_var 0)))
      (dp_bit (dt_const added) (dt_var 0)))

theorem terminalDefined (predicate : Definable P) (q initial archive : M) :
    Definable (Terminal P q initial archive) := by
  unfold Definable Terminal
  exact dp_or
    (app₁ (PlainBatch.terminalDefined predicate q initial) (dt_var 0))
    (dp_bit (dt_const archive) (dt_var 0))

theorem terminalUniform (q initial archive : M) :
    Definable₂ (fun z key : M => Terminal (Coded.Terminal z) q initial archive key) := by
  unfold Definable₂ Terminal
  exact dp_or
    (app₂ (EvaluationImage.plainTerminalUniform q initial) (dt_var 0) (dt_var 1))
    (dp_bit (dt_const archive) (dt_var 1))

theorem readUniform (q initial archive : M) :
    Definable₃ (fun z c e : M =>
      Truncate.Read (Terminal (Coded.Terminal z) q initial archive) c e) :=
  EvaluationImage.readUniform (terminalUniform q initial archive)

theorem Above.empty (q : M) : Above q (num 0 : M) := by
  intro key present
  exact (not_lt_zero _ (Names.bit_lt present)).elim

theorem emptyCandidate (q bound : M) :
    ∃ archive, Candidate q bound archive ∧ ∀ key, ¬ bit archive key := by
  obtain ⟨archive,bounded,bits⟩ := Coded.boundedCode
    (P := fun key : M => key ≠ key)
    (by unfold Definable; exact dp_not (dp_eq (dt_var 0) (dt_var 0)))
    bound (fun key impossible => (impossible rfl).elim)
  have empty : ∀ key, ¬ bit archive key :=
    fun key hit => (bits key).mp hit rfl
  exact ⟨archive,⟨bounded,fun key hit => (empty key hit).elim⟩,empty⟩

theorem emptyTerminal (empty : ∀ key, ¬ bit archive key) :
    Terminal P q initial archive = PlainBatch.Terminal P q initial := by
  funext key
  apply propext
  exact ⟨fun yes => yes.elim id (fun hit => (empty key hit).elim),Or.inl⟩

/-- The output remains below the original fixed code bound. -/
theorem trimAdd (bounded : lt archive (pow (num 2) bound))
    (newBound : ∀ key, bit added key → lt key bound) (stage : M) :
    ∃ fresh, lt fresh (pow (num 2) bound) ∧ Update archive stage added fresh := by
  let Keep := fun key : M =>
    (bit archive key ∧ Patch.Low stage key) ∨ bit added key
  have defined : Definable Keep := by
    unfold Definable Keep
    exact dp_or
      (dp_and (dp_bit (dt_const archive) (dt_var 0))
        (app₂ Patch.lowDefined (dt_const stage) (dt_var 0)))
      (dp_bit (dt_const added) (dt_var 0))
  exact Coded.boundedCode defined bound (by
    intro key hit
    rcases hit with retained | new
    · exact Coded.codeBitBelow bounded retained.1
    · exact newBound key new)

theorem Update.above (step : Update archive stage added fresh)
    (old : Above q archive) (higher : lt q stage)
    (ranked : BatchPatch.AtRank stage added) : Above q fresh := by
  intro key present
  rcases (step key).mp present with retained | new
  · exact old key retained.1
  · exact ⟨stage,higher,ranked key new⟩

private theorem lowMono (low : Patch.Low q key) (room : le q stage) :
    Patch.Low stage key := by
  obtain ⟨c,e,degree,wf,graph,rank,below⟩ := low
  exact ⟨c,e,degree,wf,graph,rank,le_trans below room⟩

private theorem baseKept (ranked : BatchPatch.AtRank q initial) (room : le q stage)
    (yes : PlainBatch.Terminal P q initial key) :
    ¬ Patch.Universal key ∨ Patch.Low stage key := by
  rcases yes with ⟨_,ordinary | low⟩ | new
  · exact .inl ordinary
  · exact .inr (lowMono low room)
  · obtain ⟨_,c,e,wf,graph,rank⟩ := ranked key new
    exact .inr ⟨c,e,q,wf,graph,rank,room⟩

/-- The initial batch is unchanged; only the archive is trimmed. -/
theorem updateTerminal (initialRank : BatchPatch.AtRank q initial)
    (old : Above q archive) (room : le q stage)
    (step : Update archive stage added fresh) :
    PlainBatch.Terminal (Terminal P q initial archive) stage added =
      Terminal P q initial fresh := by
  funext key
  apply propext
  constructor
  · rintro (⟨before,allowed⟩ | new)
    · rcases before with base | retained
      · exact .inl base
      · rcases allowed with ordinary | low
        · obtain ⟨_,_,universal,_⟩ := old key retained
          exact (ordinary universal).elim
        · exact .inr ((step key).mpr (.inl ⟨retained,low⟩))
    · exact .inr ((step key).mpr (.inr new))
  · rintro (base | archived)
    · exact .inl ⟨.inl base,baseKept initialRank room base⟩
    · rcases (step key).mp archived with retained | new
      · exact .inl ⟨.inr retained.1,.inr retained.2⟩
      · exact .inr new

theorem candidateStep (initialRank : BatchPatch.AtRank q initial)
    (candidate : Candidate q bound archive) (higher : lt q stage)
    (ranked : BatchPatch.AtRank stage added)
    (newBound : ∀ key, bit added key → lt key bound) :
    ∃ fresh, Candidate q bound fresh ∧ Update archive stage added fresh ∧
      ∀ P : M → Prop,
        PlainBatch.Terminal (Terminal P q initial archive) stage added =
          Terminal P q initial fresh := by
  obtain ⟨fresh,bounded,step⟩ := trimAdd candidate.1 newBound stage
  exact ⟨fresh,⟨bounded,step.above candidate.2 higher ranked⟩,step,
    fun _ => updateTerminal initialRank candidate.2 (le_of_lt higher) step⟩

/-- These are the actual finite observations used by the
degree-first preference: lower bits agree and old bits at the
changed degree are kept. -/
theorem Update.lowerBit (step : Update archive stage added fresh)
    (ranked : BatchPatch.AtRank stage added)
    (atDegree : Coded.UniversalAt degree key) (lower : lt degree stage) :
    bit fresh key ↔ bit archive key := by
  constructor
  · intro hit
    rcases (step key).mp hit with kept | new
    · exact kept.1
    · obtain ⟨_,root,env,wf,origin,rank⟩ := atDegree
      obtain ⟨_,other,otherEnv,otherWF,otherGraph,otherRank⟩ := ranked key new
      have same := Key.measureCoincide wf origin otherGraph rank otherRank
      exact (lt_irrefl stage (same ▸ lower)).elim
  · intro hit
    obtain ⟨_,root,env,wf,origin,rank⟩ := atDegree
    exact (step key).mpr
      (.inl ⟨hit,root,env,degree,wf,origin,rank,le_of_lt lower⟩)

theorem Update.sameKept (step : Update archive stage added fresh)
    (atDegree : Coded.UniversalAt stage key) (hit : bit archive key) :
    bit fresh key := by
  obtain ⟨_,root,env,wf,origin,rank⟩ := atDegree
  exact (step key).mpr (.inl ⟨hit,root,env,stage,wf,origin,rank,le_refl stage⟩)

theorem Update.addedBit (step : Update archive stage added fresh)
    (hit : bit added key) : bit fresh key :=
  (step key).mpr (.inr hit)

/-- All low-degree Boolean combinations are unchanged, even when
their full source codes are much larger than their leaves. -/
theorem lowRead (predicate : Definable P) (above : Above q archive)
    (member : RankBoolean.Hull (S q) c) :
    Truncate.Read (Terminal P q initial archive) c e ↔
      Truncate.Read (PlainBatch.Terminal P q initial) c e := by
  obtain ⟨key,graph⟩ := Key.total e c (num 0)
  have same : BooleanValue.Truth (Terminal P q initial archive) key ↔
      BooleanValue.Truth (PlainBatch.Terminal P q initial) key := by
    apply Patch.Protected.hullAgreement
      (terminalDefined predicate q initial archive)
      (PlainBatch.terminalDefined predicate q initial)
      (r := S q) (f := e) (member := member) (graph := graph)
    intro leafCode leafKey family _ leafGraph
    obtain ⟨wf,low,rank,small⟩ := family
    constructor
    · rintro (base | archived)
      · exact base
      · obtain ⟨high,higher,_,root,env,formed,origin,degree⟩ :=
          above leafKey archived
        have equalRank := Key.measureCoincide wf leafGraph origin rank degree
        have lowBound : le low q := lt_succ.mp small
        have highBound : le high q := equalRank ▸ lowBound
        exact (not_lt_of_le highBound higher).elim
    · exact fun base => .inl base
  exact (Truncate.readAt graph).trans (same.trans (Truncate.readAt graph).symm)

theorem degreeRead (predicate : Definable P) (above : Above q archive)
    (formed : WF c) (rank : Degree c degree) (below : le degree q) :
    Truncate.Read (Terminal P q initial archive) c e ↔
      Truncate.Read (PlainBatch.Terminal P q initial) c e :=
  lowRead predicate above (RankBoolean.base ⟨formed,degree,rank,lt_succ.mpr below⟩)

/-- A step preserves every strict lower hull through the complete
Boolean reading, not merely already atomic observations. -/
theorem Update.lowerRead (step : Update archive stage added fresh)
    (predicate : Definable P) (initialRank : BatchPatch.AtRank q initial)
    (above : Above q archive) (higher : lt q stage)
    (ranked : BatchPatch.AtRank stage added)
    (member : RankBoolean.Hull stage c) :
    Truncate.Read (Terminal P q initial fresh) c e ↔
      Truncate.Read (Terminal P q initial archive) c e := by
  rw [← updateTerminal initialRank above (le_of_lt higher) step]
  exact PlainBatch.lowerRead (terminalDefined predicate q initial archive) ranked member

/-- Equality of evaluation functions gives equality of the actual
image families, retaining their same underlying source family. -/
theorem Update.image (step : Update archive stage added fresh)
    (initialRank : BatchPatch.AtRank q initial)
    (above : Above q archive) (room : le q stage) (h : M) :
    EvaluationImage.Family h F
      (fun z c e => Truncate.Read
        (PlainBatch.Terminal (Terminal (Coded.Terminal z) q initial archive)
          stage added) c e) =
      EvaluationImage.Family h F
        (fun z c e => Truncate.Read (Terminal (Coded.Terminal z) q initial fresh) c e) := by
  have same :
      (fun z c e => Truncate.Read
        (PlainBatch.Terminal (Terminal (Coded.Terminal z) q initial archive)
          stage added) c e) =
      (fun z c e => Truncate.Read (Terminal (Coded.Terminal z) q initial fresh) c e) := by
    funext z c e
    rw [updateTerminal initialRank above room step]
  rw [same]

/-- With the archive fixed, an actual original continuation preserves
the entire old image prefix, at every degree. -/
theorem transportExact {h z w cut oldSource newSource output : M}
    (matching : ExtendibleTables.Prefix cut oldSource newSource)
    (oldRead : EvaluationImage.Exact h
      (fun z c e => Truncate.Read (Coded.Terminal z) c e) z cut oldSource)
    (newRead : EvaluationImage.Exact h
      (fun z c e => Truncate.Read (Coded.Terminal z) c e) w cut newSource)
    (history : EvaluationImage.Exact h
      (fun z c e => Truncate.Read (Terminal (Coded.Terminal z) q initial archive) c e)
      z cut output) :
    EvaluationImage.Exact h
      (fun z c e => Truncate.Read (Terminal (Coded.Terminal z) q initial archive) c e)
      w cut output := by
  apply EvaluationImage.transportExact (terminalUniform q initial archive) ?_
    matching oldRead newRead history
  intro z w key same
  exact or_congr (or_congr (and_congr same Iff.rfl) Iff.rfl) Iff.rfl

/-- A fixed archive transports a whole image history along a real
source continuation and then encodes the larger image. Untyped and
nonformula bits are kept literally by encodeAfter. -/
theorem continueImage {h z w cut later oldSource newSource output : M}
    (source : F later newSource)
    (matching : ExtendibleTables.Prefix cut oldSource newSource)
    (oldRead : EvaluationImage.Exact h
      (fun z c e => Truncate.Read (Coded.Terminal z) c e) z cut oldSource)
    (newRead : EvaluationImage.Exact h
      (fun z c e => Truncate.Read (Coded.Terminal z) c e) w later newSource)
    (room : le cut later)
    (history : EvaluationImage.Exact h
      (fun z c e => Truncate.Read (Terminal (Coded.Terminal z) q initial archive) c e)
      z cut output) :
    ∃ table, EvaluationImage.Family h F
        (fun z c e => Truncate.Read (Terminal (Coded.Terminal z) q initial archive) c e)
        later table ∧ ExtendibleTables.Prefix cut output table := by
  have retained := transportExact matching oldRead (newRead.restrict room) history
  exact EvaluationImage.familyAfter (readUniform q initial archive)
    source newRead room retained

/-- Changing the archive also preserves a whole prefix whenever
every meaningful query of that prefix belongs to the preserved hull.
No preservation of higher-degree true cells is asserted. -/
theorem Update.lowExact (step : Update archive stage added fresh)
    (initialRank : BatchPatch.AtRank q initial)
    (above : Above q archive) (higher : lt q stage)
    (ranked : BatchPatch.AtRank stage added)
    {h z cut output : M}
    (window : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) cut → RankBoolean.Hull stage c)
    (history : EvaluationImage.Exact h
      (fun z c e => Truncate.Read (Terminal (Coded.Terminal z) q initial archive) c e)
      z cut output) :
    EvaluationImage.Exact h
      (fun z c e => Truncate.Read (Terminal (Coded.Terminal z) q initial fresh) c e)
      z cut output := by
  intro c e wf typed point
  exact (step.lowerRead (Coded.terminalDefined z) initialRank above higher ranked
    (window c e wf typed point)).trans (history c e wf typed point)

theorem Update.encodeAfter (step : Update archive stage added fresh)
    (initialRank : BatchPatch.AtRank q initial)
    (above : Above q archive) (higher : lt q stage)
    (ranked : BatchPatch.AtRank stage added)
    {h z cut later output : M}
    (window : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) cut → RankBoolean.Hull stage c)
    (history : EvaluationImage.Exact h
      (fun z c e => Truncate.Read (Terminal (Coded.Terminal z) q initial archive) c e)
      z cut output) (room : le cut later) :
    ∃ table, lt table (pow (num 2) later) ∧
      EvaluationImage.Exact h
        (fun z c e => Truncate.Read (Terminal (Coded.Terminal z) q initial fresh) c e)
        z later table ∧ ExtendibleTables.Prefix cut output table :=
  EvaluationImage.encodeAfter (readUniform q initial fresh) room
    (step.lowExact initialRank above higher ranked window history)

#print axioms emptyCandidate
#print axioms trimAdd
#print axioms candidateStep
#print axioms lowRead
#print axioms Update.lowerBit
#print axioms Update.image
#print axioms continueImage
#print axioms Update.encodeAfter
#print axioms transportExact
end LTF.RULES.RankTail.BatchArchive
