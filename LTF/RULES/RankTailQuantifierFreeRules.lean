import LTF.RULES.RankTailQuantifierFreeValues
import LTF.RULES.RawCatalogue
import LTF.H6.PieceLogic
import LTF.H6.FreeIntro

/-! Original Free proofs for the actual QF logical fragment. Raw
instantiation and equality substitution work at every height. At
height zero the genuine permitted QF counter also proves distribution.
The final consumers return the unchanged Pieces.Good and consume both
raw checker rows and the strengthened actual compiled catalogue. -/
namespace LTF.RULES.RankTail.QuantifierFree.Original
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open Diagonal (atom)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (Safe Subst Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {h a b d e i x y o c : M}

/-- A false substituted QF body supplies an actual available lookup
counter for its universal premise, at any height. -/
theorem instantiation (member : Form a) (safe : Safe x y a)
    (run : Subst x y a d) (admitted : Assignment.Admissible (names h) e) :
    Free.Positive (names h) (chart selector) (atom 3 (atom 4 x a) d) e := by
  by_cases yes : AtomicPrefix.Value d e
  · exact Free.Intro.right (positive (substitutionForm member safe run) yes)
  · obtain ⟨value,atName⟩ := Diagonal.existsLookup e y
    obtain ⟨updated,next⟩ := Choice.nextExists e x value
    have relation : SubstitutionEnv.Replaces x y e updated :=
      ⟨value,atName,next.1⟩
    have denied : ¬ AtomicPrefix.Value a updated :=
      fun body => yes ((valueSubstitution member safe run relation).mp body)
    exact Free.Intro.left (Free.negativeAll
      (admitted y value atName) (Tower.available x a e y value atName)
      next (negative member denied))

/-- This also consumes compiled self-instantiation directly; no
unverified raw substitution run is manufactured for that constructor. -/
theorem selfInstantiation (member : Form a)
    (admitted : Assignment.Admissible (names h) e) :
    Free.Positive (names h) (chart selector) (atom 3 (atom 4 i a) a) e := by
  by_cases yes : AtomicPrefix.Value a e
  · exact Free.Intro.right (positive member yes)
  · obtain ⟨value,atName⟩ := Diagonal.existsLookup e i
    obtain ⟨updated,next⟩ := Choice.nextExists e i value
    have own : Assignment.Change e i value e :=
      ⟨atName,fun _ _ _ hit => hit⟩
    have same := valueCopy member (Copy.updates own next.1)
    exact Free.Intro.left (Free.negativeAll
      (admitted i value atName) (Tower.available i a e i value atName)
      next (negative member (fun body => yes (same.mpr body))))

theorem equalitySubstitution (member : Form a)
    (safe : Safe x y a) (run : Subst x y a d) :
    Free.Positive (names h) (chart selector)
      (atom 3 (atom 0 x y) (atom 3 a d)) e := by
  have target := substitutionForm member safe run
  exact positive (implicationForm (equalityForm x y) (implicationForm member target))
    (equalitySubstitutionValue member safe run)

/-- The selector counter is obtained from the real QF value. It is
used for the major universal itself; no false table bit is a premise. -/
theorem distributionAtZero (left : Form a) (right : Form b)
    (fresh : Absent i a) (admitted : Assignment.Admissible (names (num 0)) e) :
    Free.Positive (names (num 0)) (chart selector)
      (atom 3 (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b))) e := by
  by_cases guard : AtomicPrefix.Value a e
  · by_cases responses : AllValues (num 0) i b e
    · exact Free.Intro.right (Free.Intro.right
        ((universalPositive_iff right).mpr responses))
    · have denied : ¬ AllValues (num 0) i (atom 3 a b) e := by
        intro major
        apply responses
        intro value updated domain next
        exact (valueImplication a b updated).mp (major value updated domain next)
          ((valueFresh left fresh next.1).mp guard)
      exact Free.Intro.left
        ((universalNegativeAtZero_iff (implicationForm left right) admitted).mpr denied)
  · exact Free.Intro.right (Free.Intro.left (negative left guard))

theorem instantiationGood (member : Form a) (safe : Safe x y a)
    (run : Subst x y a d) : Pieces.Good (atom 3 (atom 4 x a) d) :=
  fun _ admitted => instantiation member safe run admitted

theorem selfInstantiationGood (member : Form a) :
    Pieces.Good (atom 3 (atom 4 i a) a) :=
  fun _ admitted => selfInstantiation member admitted

theorem equalitySubstitutionGood (member : Form a)
    (safe : Safe x y a) (run : Subst x y a d) :
    Pieces.Good (atom 3 (atom 0 x y) (atom 3 a d)) :=
  fun _ _ => equalitySubstitution member safe run

theorem distributionGood (left : Form a) (right : Form b) (fresh : Absent i a) :
    Pieces.Good (atom 3 (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b))) :=
  fun _ admitted => distributionAtZero left right fresh admitted

/-- Only the formerly open tags have a QF side condition. All
parameters are actual model elements from the original instruction. -/
def RuleParameters (o : M) :=
  (∀ x y a, o = H.pack 3 [x,y,a] → Form a) ∧
  (∀ x a b, o = H.pack 4 [x,a,b] → Form a ∧ Form b) ∧
  (∀ x y a, o = H.pack 6 [x,y,a] → Form a)

theorem ruleParametersDefined : Definable (RuleParameters (M := M)) := by
  unfold Definable RuleParameters
  apply dp_and
  · apply dp_all
    apply dp_all
    apply dp_all
    exact dp_imp
      (dp_eq (dt_var 3) (dt_pair (dt_const (num 3))
        (dt_pair (dt_var 2) (dt_pair (dt_var 1)
          (dt_pair (dt_var 0) (dt_const (num 0)))))))
      (app₁ defined (dt_var 0))
  apply dp_and
  · apply dp_all
    apply dp_all
    apply dp_all
    exact dp_imp
      (dp_eq (dt_var 3) (dt_pair (dt_const (num 4))
        (dt_pair (dt_var 2) (dt_pair (dt_var 1)
          (dt_pair (dt_var 0) (dt_const (num 0)))))))
      (dp_and (app₁ defined (dt_var 1)) (app₁ defined (dt_var 0)))
  · apply dp_all
    apply dp_all
    apply dp_all
    exact dp_imp
      (dp_eq (dt_var 3) (dt_pair (dt_const (num 6))
        (dt_pair (dt_var 2) (dt_pair (dt_var 1)
          (dt_pair (dt_var 0) (dt_const (num 0)))))))
      (app₁ defined (dt_var 0))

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

/-- The original accepted proof row is read with its actual source
classification. Template freshness is not substituted for raw absence. -/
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

#print axioms acceptedGood
#print axioms instantiation
#print axioms selfInstantiation
#print axioms equalitySubstitution
#print axioms distributionAtZero
#print axioms instantiationGood
#print axioms distributionGood
#print axioms equalitySubstitutionGood
#print axioms ruleParametersDefined
#print axioms checkedGood
#print axioms compiledGood
end LTF.RULES.RankTail.QuantifierFree.Original
