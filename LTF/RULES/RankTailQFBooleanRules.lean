import LTF.RULES.RankTailQFBoolean

/-! Original logical rules for the larger mixed Boolean fragment.
Instantiation and equality substitution allow Boolean combinations
of QF universals in the body. Distribution allows that whole fragment
as its fresh guard and retains a QF consequent body. The output is
the original Pieces.Good, with the stated actual instruction checks. -/
namespace LTF.RULES.RankTail.QFBoolean
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open Diagonal (atom)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (Safe Subst Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {a b d e i x y o c : M}

theorem instantiation (member : Form a) (safe : Safe x y a)
    (run : Subst x y a d) (typed : Assignment.Admissible (names (num 0)) e) :
    Free.Positive (names (num 0)) (chart selector) (atom 3 (atom 4 x a) d) e := by
  have target := substitution member safe run
  by_cases yes : Value d e
  · exact Free.Intro.right ((positive_iff target typed).mpr yes)
  · obtain ⟨value,atName⟩ := Diagonal.existsLookup e y
    obtain ⟨updated,next⟩ := Choice.nextExists e x value
    have relation : SubstitutionEnv.Replaces x y e updated :=
      ⟨value,atName,next.1⟩
    have domain := typed y value atName
    have updatedTyped := Assignment.preserves typed domain next.1
    have denied : ¬ Value a updated :=
      fun body => yes ((valueSubstitution member safe run relation).mp body)
    exact Free.Intro.left (Free.negativeAll domain
      (Tower.available x a e y value atName) next
      ((negative_iff member updatedTyped).mpr denied))

theorem selfInstantiation (member : Form a)
    (typed : Assignment.Admissible (names (num 0)) e) :
    Free.Positive (names (num 0)) (chart selector) (atom 3 (atom 4 i a) a) e := by
  by_cases yes : Value a e
  · exact Free.Intro.right ((positive_iff member typed).mpr yes)
  · obtain ⟨value,atName⟩ := Diagonal.existsLookup e i
    obtain ⟨updated,next⟩ := Choice.nextExists e i value
    have own : Assignment.Change e i value e :=
      ⟨atName,fun _ _ _ hit => hit⟩
    have same := valueCopy member (Copy.updates own next.1)
    have domain := typed i value atName
    exact Free.Intro.left (Free.negativeAll domain
      (Tower.available i a e i value atName) next
      ((negative_iff member (Assignment.preserves typed domain next.1)).mpr
        (fun body => yes (same.mpr body))))

theorem equalitySubstitution (member : Form a) (safe : Safe x y a)
    (run : Subst x y a d) (typed : Assignment.Admissible (names (num 0)) e) :
    Free.Positive (names (num 0)) (chart selector)
      (atom 3 (atom 0 x y) (atom 3 a d)) e := by
  have whole : Form (atom 3 (atom 0 x y) (atom 3 a d)) :=
    imply (ofQuantifierFree (QuantifierFree.equalityForm x y))
      (imply member (substitution member safe run))
  have atoms : Truncate.AtomicAt (OldKeyReading.Origin (num 0)) e := by
    intro x y z w left right
    exact OldKeyReading.equality typed left right
  exact (positive_iff whole typed).mpr
    (Truncate.substitution (OldKeyReading.originDefined (num 0))
      atoms (formed member) safe run)

/-- The guard can contain negative QF universal literals. A genuine
target counter is promoted to the larger major-body selector budget,
then the original positive guard and negative body are combined at
that very update. -/
theorem distribution (left : Form a) (right : QuantifierFree.Form b)
    (fresh : Absent i a) (typed : Assignment.Admissible (names (num 0)) e) :
    Free.Positive (names (num 0)) (chart selector)
      (atom 3 (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b))) e := by
  by_cases guard : Value a e
  · by_cases responses : QuantifierFree.AllValues (num 0) i b e
    · exact Free.Intro.right (Free.Intro.right
        ((QuantifierFree.Original.universalPositive_iff right).mpr responses))
    · obtain ⟨value,updated,domain,selected,next,denied⟩ :=
        QuantifierFree.counterFromNotAllValues right typed responses
      obtain ⟨small,kept⟩ := (Tower.eligible i b e value).mp selected
      have majorSelected : chart selector i (atom 3 a b) e value :=
        (Tower.eligible i (atom 3 a b) e value).mpr
          ⟨lt_of_lt_of_le small
            (Copy.limitMono (le_refl e) (.inl (Choice.rightSmall 3 a b))),kept⟩
      have updatedTyped := Assignment.preserves typed domain next.1
      have positiveGuard := (positive_iff left updatedTyped).mpr
        ((valueFresh left fresh next.1).mp guard)
      have negativeBody := Free.Intro.denyImp positiveGuard
        (QuantifierFree.Original.negative right denied)
      exact Free.Intro.left (Free.negativeAll domain majorSelected next negativeBody)
  · exact Free.Intro.right (Free.Intro.left ((negative_iff left typed).mpr guard))

theorem instantiationGood (member : Form a) (safe : Safe x y a)
    (run : Subst x y a d) : Pieces.Good (atom 3 (atom 4 x a) d) :=
  fun _ typed => instantiation member safe run typed

theorem selfInstantiationGood (member : Form a) :
    Pieces.Good (atom 3 (atom 4 i a) a) :=
  fun _ typed => selfInstantiation member typed

theorem equalitySubstitutionGood (member : Form a)
    (safe : Safe x y a) (run : Subst x y a d) :
    Pieces.Good (atom 3 (atom 0 x y) (atom 3 a d)) :=
  fun _ typed => equalitySubstitution member safe run typed

theorem distributionGood (left : Form a) (right : QuantifierFree.Form b)
    (fresh : Absent i a) :
    Pieces.Good (atom 3 (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b))) :=
  fun _ typed => distribution left right fresh typed

def RuleParameters (o : M) :=
  (∀ x y a, o = H.pack 3 [x,y,a] → Form a) ∧
  (∀ x a b, o = H.pack 4 [x,a,b] → Form a ∧ QuantifierFree.Form b) ∧
  (∀ x y a, o = H.pack 6 [x,y,a] → Form a)

theorem checkedGood (checked : LA2.Checker.Cases o c)
    (parameters : RuleParameters o) : Pieces.Good c := by
  cases checked with
  | k a b _ _ => exact Free.K a b
  | s a b c _ _ _ => exact Free.Srule a b c
  | contra a b _ _ => exact Free.contra a b
  | inst x y a d _ safe run =>
      exact instantiationGood (parameters.1 x y a rfl) safe run
  | dist i a b _ _ fresh =>
      have members := parameters.2.1 i a b rfl
      exact distributionGood members.1 members.2 fresh
  | refl x => exact Free.ofValid (Choice.reflexive x)
  | repl x y a d _ safe run =>
      exact equalitySubstitutionGood (parameters.2.2 x y a rfl) safe run

theorem compiledGood (compiled : RawCatalogue.Built o c)
    (parameters : RuleParameters o) : Pieces.Good c := by
  cases compiled with
  | k a b => exact Free.K a b
  | s a b c => exact Free.Srule a b c
  | contra a b => exact Free.contra a b
  | selfInst i a _ => exact selfInstantiationGood (parameters.1 i i a rfl)
  | dist i a b _ _ fresh =>
      have members := parameters.2.1 i a b rfl
      exact distributionGood members.1 members.2 fresh

theorem acceptedGood (ρ : Fin 8 → M) {label data head tail : M}
    (checked : sat ρ (B.prfAt (.var 1) (.var 0)))
    (small : lt label (num 7))
    (shape : ρ 1 = row head (one 0 (pair label data)) tail)
    (parameters : RuleParameters (pair label data)) :
    ρ 0 = head ∧ Pieces.Good (ρ 0) := by
  obtain ⟨equal,raw | compiled⟩ :=
    RawCatalogue.source ρ checked head tail label data small shape
  · exact ⟨equal,checkedGood (LA2.Checker.splitLogical raw) parameters⟩
  · exact ⟨equal,compiledGood compiled parameters⟩

#print axioms instantiation
#print axioms selfInstantiation
#print axioms equalitySubstitution
#print axioms distribution
#print axioms instantiationGood
#print axioms equalitySubstitutionGood
#print axioms distributionGood
#print axioms checkedGood
#print axioms compiledGood
#print axioms acceptedGood
end LTF.RULES.RankTail.QFBoolean
