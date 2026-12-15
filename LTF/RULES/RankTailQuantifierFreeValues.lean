import LTF.RULES.RankTailQuantifierFreeOriginal
import LTF.RULES.RankBooleanSubst

/-! Actual raw substitution and freshness for the QF fragment. The
Boolean certificate is preserved by the original Safe/Subst relation;
the value comparison uses actual assignment replacement and the same
key. Both signs below are those of the unchanged Free interpretation. -/
namespace LTF.RULES.RankTail.QuantifierFree
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode chart)
open Tower (names selector)
open LTF.LA2.Checker (Safe Subst Absent)
open AtomicPrefix (Value)
variable {M : Type} [Ops M] [IsPA M]
variable {h a b c d e f x y i value key : M}

theorem equalityForm (x y : M) : Form (atom 0 x y) :=
  RankBoolean.base (AtomicPrefix.family ⟨x,y,.inl rfl⟩)

theorem membershipForm (x y : M) : Form (atom 1 x y) :=
  RankBoolean.base (AtomicPrefix.family ⟨x,y,.inr rfl⟩)

theorem negationForm (member : Form a) : Form (negCode a) :=
  RankBoolean.negate member

theorem implicationForm (left : Form a) (right : Form b) :
    Form (atom 3 a b) :=
  RankBoolean.imply left right

/-- The actual internal raw run preserves QF Boolean leaves even
when the magnitude of the complete output code changes. -/
theorem substitutionForm (member : Form a) (safe : Safe x y a)
    (run : Subst x y a d) : Form d :=
  RankBoolean.substitution member safe run

theorem valueNegation (a e : M) :
    Value (negCode a) e ↔ ¬ Value a e :=
  Truncate.negation (Coded.terminalDefined (num 0)) a e

theorem valueImplication (a b e : M) :
    Value (atom 3 a b) e ↔ (Value a e → Value b e) :=
  Truncate.implication (Coded.terminalDefined (num 0)) a b e

theorem valueEquality (left : Diagonal.Lookup e x a)
    (right : Diagonal.Lookup e y b) :
    Value (atom 0 x y) e ↔ a = b :=
  Coded.equality (num 0) left right

theorem valueMembership (left : Diagonal.Lookup e x a)
    (right : Diagonal.Lookup e y b) :
    Value (atom 1 x y) e ↔ Names.mem a b :=
  Coded.membership (num 0) left right

theorem valueSameKey (left : Key.Graph (num 0) e c key)
    (right : Key.Graph (num 0) f d key) : Value c e ↔ Value d f :=
  (Truncate.readAt left).trans (Truncate.readAt right).symm

theorem valueCopy (member : Form c) (same : Copy.Same e f) :
    Value c e ↔ Value c f := by
  obtain ⟨source,left⟩ := Key.total e c (num 0)
  obtain ⟨target,right⟩ := Key.total f c (num 0)
  have equal := Key.agreement (formed member) (fun _ => Iff.rfl)
    (fun j _ _ z => same j z) left right
  change Truncate.Read (Coded.Terminal (num 0)) c e ↔
    Truncate.Read (Coded.Terminal (num 0)) c f
  rw [Truncate.readAt left,Truncate.readAt right,equal]

theorem valueFresh (member : Form c) (absent : Absent i c)
    (change : Assignment.Change e i value f) : Value c e ↔ Value c f :=
  Truncate.fresh (formed member) absent change

/-- The unmodified body is read at the replacement assignment f;
the genuine substituted output is read at the original assignment e. -/
theorem valueSubstitution (member : Form a) (safe : Safe x y a)
    (run : Subst x y a d) (relation : SubstitutionEnv.Replaces x y e f) :
    Value a f ↔ Value d e := by
  obtain ⟨source,left⟩ := Key.total f a (num 0)
  obtain ⟨target,right⟩ := Key.total e d (num 0)
  have equal := Key.substituted (formed member) safe run relation left right
  change Truncate.Read (Coded.Terminal (num 0)) a f ↔
    Truncate.Read (Coded.Terminal (num 0)) d e
  rw [Truncate.readAt left,Truncate.readAt right,equal]

/-- The full equality-substitution formula is QF and has its actual
value, without any assumed completion or assignment admissibility. -/
theorem equalitySubstitutionValue (member : Form a)
    (safe : Safe x y a) (run : Subst x y a d) :
    Value (atom 3 (atom 0 x y) (atom 3 a d)) e :=
  Truncate.substitution (Coded.terminalDefined (num 0))
    (Coded.atomicAt (num 0) e) (formed member) safe run

theorem originalFresh (member : Form c) (absent : Absent i c)
    (change : Assignment.Change e i value f) :
    (Free.Positive (names h) (chart selector) c e ↔
      Free.Positive (names h) (chart selector) c f) ∧
    (Free.Negative (names h) (chart selector) c e ↔
      Free.Negative (names h) (chart selector) c f) := by
  have same := valueFresh member absent change
  exact ⟨(Original.positive_iff member).trans
      (same.trans (Original.positive_iff member).symm),
    (Original.negative_iff member).trans
      ((not_congr same).trans (Original.negative_iff member).symm)⟩

theorem originalSubstitution (member : Form a) (safe : Safe x y a)
    (run : Subst x y a d) (relation : SubstitutionEnv.Replaces x y e f) :
    (Free.Positive (names h) (chart selector) a f ↔
      Free.Positive (names h) (chart selector) d e) ∧
    (Free.Negative (names h) (chart selector) a f ↔
      Free.Negative (names h) (chart selector) d e) := by
  have target := substitutionForm member safe run
  have same := valueSubstitution member safe run relation
  exact ⟨(Original.positive_iff member).trans
      (same.trans (Original.positive_iff target).symm),
    (Original.negative_iff member).trans
      ((not_congr same).trans (Original.negative_iff target).symm)⟩

#print axioms substitutionForm
#print axioms valueSubstitution
#print axioms equalitySubstitutionValue
#print axioms originalFresh
#print axioms originalSubstitution
end LTF.RULES.RankTail.QuantifierFree
