import LTF.RULES.RankTailQuantifierFreeRules
import LTF.RULES.OldKeyReading
import LTF.RULES.DistCode

/-! Boolean combinations of QF formulas and universals with QF
bodies. The visit certificate is internally finite. At height zero
each base has a genuine original positive or negative certificate;
internal source induction transports those certificates through both
Boolean polarities. The value is the existing partial OldKeyReading,
and becomes total only on this specified fragment. -/
namespace LTF.RULES.RankTail.QFBoolean
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode chart)
open Tower (names selector)
open LTF.LA2.Checker (WF Safe Subst Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {nodes other a b c d e f i x y key : M}

def Rule (nodes c : M) :=
  QuantifierFree.Form c ∨
    (∃ i a, c = atom 4 i a ∧ QuantifierFree.Form a) ∨
    (∃ a, c = negCode a ∧ mark nodes a (num 0)) ∨
    ∃ a b, c = atom 3 a b ∧ mark nodes a (num 0) ∧ mark nodes b (num 0)

def Closed (nodes : M) := ∀ c, mark nodes c (num 0) → Rule nodes c
def Form (c : M) := ∃ nodes, mark nodes c (num 0) ∧ Closed nodes

theorem defined : Definable (Form (M := M)) := by
  unfold Definable Form Closed Rule negCode atom
  repeat' first
    | apply app₁ QuantifierFree.defined
    | apply dp_mark
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem Rule.mono (source : Rule nodes c)
    (keep : ∀ d, mark nodes d (num 0) → mark other d (num 0)) :
    Rule other c := by
  rcases source with qf | universal | ⟨a,shape,child⟩ | ⟨a,b,shape,left,right⟩
  · exact .inl qf
  · exact .inr (.inl universal)
  · exact .inr (.inr (.inl ⟨a,shape,keep a child⟩))
  · exact .inr (.inr (.inr ⟨a,b,shape,keep a left,keep b right⟩))

theorem record (closed : Closed nodes) (source : Rule nodes c) : Form c := by
  obtain ⟨one,singleton⟩ := Diagonal.singleton c (num 0)
  obtain ⟨out,joined⟩ := Join.combine nodes one
  have keep : ∀ d, mark nodes d (num 0) → mark out d (num 0) :=
    fun d hit => (joined d (num 0)).mpr (.inl hit)
  refine ⟨out,(joined c (num 0)).mpr
    (.inr ((singleton c (num 0)).mpr ⟨rfl,rfl⟩)),?_⟩
  intro d hit
  rcases (joined d (num 0)).mp hit with before | added
  · exact (closed d before).mono keep
  · obtain ⟨rfl,_⟩ := (singleton d (num 0)).mp added
    exact source.mono keep

theorem ofQuantifierFree (member : QuantifierFree.Form c) : Form c :=
  record (nodes := num 0)
    (fun _ hit => (not_lt_zero _ (Names.bit_lt hit)).elim) (.inl member)

theorem universal (i : M) (member : QuantifierFree.Form a) : Form (atom 4 i a) :=
  record (nodes := num 0)
    (fun _ hit => (not_lt_zero _ (Names.bit_lt hit)).elim)
    (.inr (.inl ⟨i,a,rfl,member⟩))

theorem negate (member : Form a) : Form (negCode a) := by
  obtain ⟨nodes,hit,closed⟩ := member
  exact record closed (.inr (.inr (.inl ⟨a,rfl,hit⟩)))

theorem imply (left : Form a) (right : Form b) : Form (atom 3 a b) := by
  obtain ⟨u,left,first⟩ := left
  obtain ⟨v,right,second⟩ := right
  obtain ⟨out,joined⟩ := Join.combine u v
  have keepU : ∀ d, mark u d (num 0) → mark out d (num 0) :=
    fun d hit => (joined d (num 0)).mpr (.inl hit)
  have keepV : ∀ d, mark v d (num 0) → mark out d (num 0) :=
    fun d hit => (joined d (num 0)).mpr (.inr hit)
  have closed : Closed out := by
    intro d hit
    exact ((joined d (num 0)).mp hit).elim
      (fun yes => (first d yes).mono keepU)
      (fun yes => (second d yes).mono keepV)
  exact record closed (.inr (.inr (.inr ⟨a,b,rfl,keepU a left,keepV b right⟩)))

theorem view (member : Form c) :
    QuantifierFree.Form c ∨
      (∃ i a, c = atom 4 i a ∧ QuantifierFree.Form a) ∨
      (∃ a, c = negCode a ∧ Form a) ∨
      ∃ a b, c = atom 3 a b ∧ Form a ∧ Form b := by
  obtain ⟨nodes,hit,closed⟩ := member
  rcases closed c hit with qf | universal |
    ⟨a,shape,child⟩ | ⟨a,b,shape,left,right⟩
  · exact .inl qf
  · exact .inr (.inl universal)
  · exact .inr (.inr (.inl ⟨a,shape,nodes,child,closed⟩))
  · exact .inr (.inr (.inr
      ⟨a,b,shape,⟨nodes,left,closed⟩,⟨nodes,right,closed⟩⟩))

theorem formed (member : Form c) : WF c := by
  let P := fun d : M => Form d → WF d
  have dp : Definable P := by
    unfold Definable P
    exact dp_imp (app₁ defined (dt_var 0))
      (app₁ NormImages.wfDefined (dt_var 0))
  suffices P c from this member
  apply strong_induction_on c dp
  intro d ih member
  rcases view member with qf | ⟨i,a,rfl,body⟩ |
    ⟨a,rfl,child⟩ | ⟨a,b,rfl,left,right⟩
  · exact QuantifierFree.formed qf
  · exact RawTree.wfAllIntro i (QuantifierFree.formed body)
  · exact RawTree.wfNegIntro (ih a (Choice.negSmall a) child)
  · exact RawTree.wfImpIntro
      (ih a (Choice.leftSmall 3 a b) left)
      (ih b (Choice.rightSmall 3 a b) right)

/-- This is the existing original-sign key reading. No total
quantified truth predicate is introduced. -/
abbrev Value (c e : M) := OldKeyReading.Read (num 0) c e

theorem valueDefined : Definable₂ (Value (M := M)) :=
  OldKeyReading.defined (num 0)

theorem valueNegation (a e : M) : Value (negCode a) e ↔ ¬ Value a e :=
  Truncate.negation (OldKeyReading.originDefined (num 0)) a e

theorem valueImplication (a b e : M) :
    Value (atom 3 a b) e ↔ (Value a e → Value b e) :=
  Truncate.implication (OldKeyReading.originDefined (num 0)) a b e

theorem quantifierFreeValue (member : QuantifierFree.Form c)
    (typed : Assignment.Admissible (names (num 0)) e) :
    Value c e ↔ AtomicPrefix.Value c e := by
  constructor
  · intro yes
    apply Classical.byContradiction
    intro no
    exact OldKeyReading.oldNegative (QuantifierFree.formed member) typed
      (QuantifierFree.Original.negative member no) yes
  · exact fun yes => OldKeyReading.oldPositive (QuantifierFree.formed member) typed
      (QuantifierFree.Original.positive member yes)

theorem universalValue (member : QuantifierFree.Form a)
    (typed : Assignment.Admissible (names (num 0)) e) :
    Value (atom 4 i a) e ↔ QuantifierFree.AllValues (num 0) i a e := by
  have wf := RawTree.wfAllIntro i (QuantifierFree.formed member)
  constructor
  · intro yes
    apply Classical.byContradiction
    intro no
    exact OldKeyReading.oldNegative wf typed
      ((QuantifierFree.Original.universalNegativeAtZero_iff member typed).mpr no) yes
  · exact fun yes => OldKeyReading.oldPositive wf typed
      ((QuantifierFree.Original.universalPositive_iff member).mpr yes)

/-- Every semantic decision is realized by genuine original
supports. Boolean recursion is PA induction on the internal code. -/
theorem certificates (member : Form c)
    (typed : Assignment.Admissible (names (num 0)) e) :
    (Value c e → Free.Positive (names (num 0)) (chart selector) c e) ∧
    (¬ Value c e → Free.Negative (names (num 0)) (chart selector) c e) := by
  let P := fun d : M => Form d →
    (Value d e → Free.Positive (names (num 0)) (chart selector) d e) ∧
    (¬ Value d e → Free.Negative (names (num 0)) (chart selector) d e)
  have dp : Definable P := by
    unfold Definable P
    exact dp_imp (app₁ defined (dt_var 0))
      (dp_and
        (dp_imp (app₂ valueDefined (dt_var 0) (dt_const e))
          (DistCode.positiveDef selector (dt_const (num 0)) (dt_var 0) (dt_const e)))
        (dp_imp (dp_not (app₂ valueDefined (dt_var 0) (dt_const e)))
          (DistCode.negativeDef selector (dt_const (num 0)) (dt_var 0) (dt_const e))))
  suffices P c from this member
  apply strong_induction_on c dp
  intro d ih member
  rcases view member with qf | ⟨i,a,rfl,body⟩ |
    ⟨a,rfl,child⟩ | ⟨a,b,rfl,left,right⟩
  · have same := quantifierFreeValue qf typed
    exact ⟨fun yes => QuantifierFree.Original.positive qf (same.mp yes),
      fun no => QuantifierFree.Original.negative qf (fun yes => no (same.mpr yes))⟩
  · have same := universalValue (i := i) body typed
    exact ⟨fun yes => (QuantifierFree.Original.universalPositive_iff body).mpr
        (same.mp yes),
      fun no => (QuantifierFree.Original.universalNegativeAtZero_iff body typed).mpr
        (fun yes => no (same.mpr yes))⟩
  · have childSigns := ih a (Choice.negSmall a) child
    constructor
    · intro yes
      exact Free.Intro.negate (childSigns.2 ((valueNegation a e).mp yes))
    · intro no
      apply Free.Intro.deny
      apply childSigns.1
      exact Classical.byContradiction
        (fun denied => no ((valueNegation a e).mpr denied))
  · have leftSigns := ih a (Choice.leftSmall 3 a b) left
    have rightSigns := ih b (Choice.rightSmall 3 a b) right
    constructor
    · intro yes
      by_cases guard : Value a e
      · exact Free.Intro.right (rightSigns.1 ((valueImplication a b e).mp yes guard))
      · exact Free.Intro.left (leftSigns.2 guard)
    · intro no
      have guard : Value a e := by
        apply Classical.byContradiction
        intro denied
        exact no ((valueImplication a b e).mpr (fun yes => (denied yes).elim))
      have denied : ¬ Value b e :=
        fun yes => no ((valueImplication a b e).mpr (fun _ => yes))
      exact Free.Intro.denyImp (leftSigns.1 guard) (rightSigns.2 denied)

theorem positive_iff (member : Form c)
    (typed : Assignment.Admissible (names (num 0)) e) :
    Free.Positive (names (num 0)) (chart selector) c e ↔ Value c e :=
  ⟨OldKeyReading.oldPositive (formed member) typed,(certificates member typed).1⟩

theorem negative_iff (member : Form c)
    (typed : Assignment.Admissible (names (num 0)) e) :
    Free.Negative (names (num 0)) (chart selector) c e ↔ ¬ Value c e :=
  ⟨OldKeyReading.oldNegative (formed member) typed,(certificates member typed).2⟩

/-- The larger Boolean fragment is closed under actual safe raw
substitution; the only quantified bases still have QF bodies. -/
theorem substitution (member : Form c) (safe : Safe x y c)
    (run : Subst x y c d) : Form d := by
  let P := fun c => Form c → ∀ d, Safe x y c → Subst x y c d → Form d
  have dp : Definable P := by
    unfold Definable P
    apply dp_imp
    · exact app₁ defined (dt_var 0)
    apply dp_all
    apply dp_imp
    · unfold Safe
      exact app₂ (RawRec.runDef (M := M) B.Raw.safe)
        (dt_pair (dt_const x) (dt_pair (dt_const y) (dt_var 1)))
        (dt_const (num 1))
    apply dp_imp
    · exact app₂ (CodeMap.substDefined x y) (dt_var 1) (dt_var 0)
    · exact app₁ defined (dt_var 0)
  suffices P c from this member d safe run
  apply strong_induction_on c dp
  intro c ih member d safe run
  rcases view member with qf | ⟨i,a,rfl,body⟩ |
    ⟨a,rfl,child⟩ | ⟨a,b,rfl,left,right⟩
  · exact ofQuantifierFree (QuantifierFree.substitutionForm qf safe run)
  · rcases RawTree.substAll run with ⟨_,rfl⟩ | ⟨different,u,sub,rfl⟩
    · exact universal i body
    · have bodySafe := ((RawTree.safeAll safe).resolve_left different).2.1
      exact universal i (QuantifierFree.substitutionForm body bodySafe sub)
  · obtain ⟨u,sub,rfl⟩ := RawTree.substNeg run
    exact negate (ih a (Choice.negSmall a) child u (RawTree.safeNeg safe) sub)
  · obtain ⟨u,v,subLeft,subRight,rfl⟩ := RawTree.substImp run
    have both := RawTree.safeImp safe
    exact imply (ih a (Choice.leftSmall 3 a b) left u both.1 subLeft)
      (ih b (Choice.rightSmall 3 a b) right v both.2 subRight)

theorem valueSameKey (left : Key.Graph (num 0) e c key)
    (right : Key.Graph (num 0) f d key) : Value c e ↔ Value d f :=
  (OldKeyReading.readAt left).trans (OldKeyReading.readAt right).symm

theorem valueCopy (member : Form c) (same : Copy.Same e f) :
    Value c e ↔ Value c f := by
  obtain ⟨source,left⟩ := Key.total e c (num 0)
  obtain ⟨target,right⟩ := Key.total f c (num 0)
  have equal := Key.agreement (formed member) (fun _ => Iff.rfl)
    (fun j _ _ z => same j z) left right
  rw [OldKeyReading.readAt left,OldKeyReading.readAt right,equal]

theorem valueSubstitution (member : Form a) (safe : Safe x y a)
    (run : Subst x y a d) (relation : SubstitutionEnv.Replaces x y e f) :
    Value a f ↔ Value d e := by
  obtain ⟨source,left⟩ := Key.total f a (num 0)
  obtain ⟨target,right⟩ := Key.total e d (num 0)
  have equal := Key.substituted (formed member) safe run relation left right
  rw [OldKeyReading.readAt left,OldKeyReading.readAt right,equal]

theorem originalSubstitution (member : Form a) (safe : Safe x y a)
    (run : Subst x y a d) (relation : SubstitutionEnv.Replaces x y e f)
    (typed : Assignment.Admissible (names (num 0)) e) :
    (Free.Positive (names (num 0)) (chart selector) a f ↔
      Free.Positive (names (num 0)) (chart selector) d e) ∧
    (Free.Negative (names (num 0)) (chart selector) a f ↔
      Free.Negative (names (num 0)) (chart selector) d e) := by
  have target := substitution member safe run
  have updated := SubstitutionEnv.admissible relation typed
  have same := valueSubstitution member safe run relation
  exact ⟨(positive_iff member updated).trans ((same.trans (positive_iff target typed).symm)),
    (negative_iff member updated).trans
      ((not_congr same).trans (negative_iff target typed).symm)⟩

theorem valueFresh (member : Form c) (absent : Absent i c)
    {value : M} (change : Assignment.Change e i value f) :
    Value c e ↔ Value c f :=
  OldKeyReading.fresh (formed member) absent change

#print axioms formed
#print axioms quantifierFreeValue
#print axioms universalValue
#print axioms certificates
#print axioms positive_iff
#print axioms negative_iff
#print axioms substitution
#print axioms originalSubstitution
#print axioms valueFresh
end LTF.RULES.RankTail.QFBoolean
