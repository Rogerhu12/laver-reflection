import LTF.RULES.RankTailFiniteCut
import LTF.RULES.RankTailCodedObservations
import LTF.RULES.RankTailRaiseEncoding

/-! The actual finite constraint problem forced by a blocked prefix
improvement. Source assertions, checked raw clauses and every part of
the rank-priority improvement are retained in the same assignment. -/
namespace LTF.RULES.RankTail.FiniteRefutation
open LTF.A.Model LTF.H6
open Tower (names)
open LTF.LA2.Checker (WF)
open ResponsePrefixes (Valued Visible)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s rows cut k columns q chosen old z index : M}

def Signs (h p s cut z : M) :=
  ∀ c e, Assignment.Admissible (names h) e → lt (pair c e) cut →
    (mark p c e → Truncate.Read (Coded.Terminal z) c e) ∧
    (mark s c e → ¬ Truncate.Read (Coded.Terminal z) c e)

def Checked (h rows z : M) :=
  ∀ head tail env, FiniteCut.At rows head tail env →
    Assignment.Admissible (names h) env →
    (Truncate.Read (Coded.Terminal z) head env →
      Truncate.Read (Coded.Terminal z) tail env)

def RaiseBits (h k columns q chosen old z : M) :=
  (∀ a b, lt a q → lt b columns → Coded.UniversalAt a b →
    (Valued h k old b ↔ Visible h k b ∧ bit z b)) ∧
  (∀ b, lt b columns → Coded.UniversalAt q b →
    Valued h k old b → bit z b) ∧
  bit z chosen

def Good (h p s rows cut k columns q chosen old z : M) :=
  Signs h p s cut z ∧ Checked h rows z ∧
    RaiseBits h k columns q chosen old z

/-- Each tag records a literal failed constraint, including the
three distinct priority requirements supplied by blockRaise. -/
def Failure (h p s rows cut k columns q chosen old z index : M) :=
  (∃ c e, index = pair (num 0) (pair c e) ∧
    lt (pair c e) cut ∧ Assignment.Admissible (names h) e ∧
    mark p c e ∧ ¬ Truncate.Read (Coded.Terminal z) c e) ∨
  (∃ c e, index = pair (num 1) (pair c e) ∧
    lt (pair c e) cut ∧ Assignment.Admissible (names h) e ∧
    mark s c e ∧ Truncate.Read (Coded.Terminal z) c e) ∨
  (∃ head tail env, index = pair (num 2) (pair head (pair tail env)) ∧
    FiniteCut.At rows head tail env ∧
    Assignment.Admissible (names h) env ∧
    Truncate.Read (Coded.Terminal z) head env ∧
    ¬ Truncate.Read (Coded.Terminal z) tail env) ∨
  (∃ a b, index = pair (num 3) (pair a b) ∧
    lt a q ∧ lt b columns ∧ Coded.UniversalAt a b ∧
    Valued h k old b ∧ ¬ bit z b) ∨
  (∃ a b, index = pair (num 4) (pair a b) ∧
    lt a q ∧ lt b columns ∧ Coded.UniversalAt a b ∧
    Visible h k b ∧ ¬ Valued h k old b ∧ bit z b) ∨
  (∃ b, index = pair (num 5) b ∧
    lt b columns ∧ Coded.UniversalAt q b ∧
    Valued h k old b ∧ ¬ bit z b) ∨
  (index = pair (num 6) (num 0) ∧ ¬ bit z chosen)

/-- This index universe is fixed before the source Mask is chosen.
Only its constraint truth values depend on p and s. -/
def constraintBound (cut rows columns q : M) : M :=
  pair (num 7) (S (add (add cut rows) (pair (S q) (S columns))))

theorem valuedVisible {key : M} (yes : Valued h k old key) :
    Visible h k key := by
  obtain ⟨c,e,wf,typed,small,graph,_⟩ := yes
  exact ⟨c,e,wf,typed,small,graph⟩

end LTF.RULES.RankTail.FiniteRefutation
