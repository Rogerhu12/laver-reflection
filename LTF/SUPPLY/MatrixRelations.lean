import LTF.SUPPLY.TranslateKernels
import LTF.SUPPLY.MatrixLiteral

/-! Both signs of the two primitive relational matrix translations.
The negative direction tests the actual internally evaluated operands
and uses one Boolean completion for the three distinct literal leaves. -/
namespace LTF.SUPPLY.MatrixRelations
open LTF.A.Model LTF.H6
open LTF.H6.History (beta)
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Assignment (Admissible)
open LTF.H6.Tower (names)
open LTF.I.Translate LTF.I.Translate.Internal LTF.I.Translate.PAInd
open LTF.SUPPLY.TranslatePositive (Input)
open LTF.SUPPLY.TranslateSignedGraph (Graph)
open LTF.SUPPLY.TranslateFinite (Reflection Literal)

variable {M : Type} [Ops M] [IsPA M]
variable {c t d p q a e v w : M}

def Meaning (k : Nat) (v w : M) := if k = 0 then v = w else lt v w

private theorem numericAtom (k : Nat) (kind : k = 0 ∨ k = 1)
    (left : Lookup e (high d) (beta v)) (right : Lookup e (high (S d)) (beta w)) :
    Reflection (bin k (high d) (high (S d))) e (Meaning k v w) := by
  rcases kind with rfl|rfl
  · have atom := Free.equality (D := names (num 0)) (W := Choice.chart Tower.selector) left right
    change Reflection (bin 0 (high d) (high (S d))) e (v = w)
    constructor
    · intro yes
      exact (Names.ord_inj (atom.1.mp yes)).2
    · intro no eq
      exact atom.2.mp no (congrArg beta eq)
  · have atom := Free.membership (D := names (num 0)) (W := Choice.chart Tower.selector) left right
    change Reflection (bin 1 (high d) (high (S d))) e (lt v w)
    constructor
    · intro yes
      exact ((Names.comparable.mp (atom.1.mp yes)).resolve_left (lt_irrefl _)).2
    · intro no small
      exact atom.2.mp no (Names.comparable.mpr (.inr ⟨rfl,small⟩))

private theorem relationLiteral (k : Nat) (kind : k = 0 ∨ k = 1) (d : M) :
    Literal (bin k (high d) (high (S d))) (bin k (high d) (high (S d))) := by
  refine .inl ⟨rfl,high d,high (S d),?_⟩
  rcases kind with rfl|rfl
  · exact .inl rfl
  · exact .inr rfl

theorem reflection (k : Nat) (kind : k = 0 ∨ k = 1)
    (leftProof : Derived program (termRow c d (S (S d)) (high d) p))
    (rightProof : Derived program (termRow t d (S (S d)) (high (S d)) q))
    (left : Graph d a p (high d) v) (right : Graph d a q (high (S d)) w)
    (input : Input a d e) (adm : Admissible (names (num 0)) e) :
    Reflection (relationAt k d p q) e (Meaning k v w) := by
  constructor
  · rcases kind with rfl|rfl
    · exact TranslatePositive.equalityPositive left.positive right.positive input adm
    · exact TranslatePositive.membershipPositive left.positive right.positive input adm
  · intro no truth
    obtain ⟨u,first⟩ := Choice.nextExists e (high d) (beta v)
    obtain ⟨s,second⟩ := Choice.nextExists u (high (S d)) (beta w)
    have dv : names (num 0) (beta v) := Names.finite_dom _ _
    have dw : names (num 0) (beta w) := Names.finite_dom _ _
    have du := Assignment.preserves adm dv first.1
    have ds := Assignment.preserves du dw second.1
    have iu := input.fresh (le_refl d) first.1
    have is := iu.fresh (le_of_lt (lt_succ_self d)) second.1
    have firstValue := second.1.2 (high d) (TranslateSignedGraph.adjacent d) (beta v) first.1.1
    have negative := TranslateNegative.existsInstance
      (TranslateNegative.existsInstance no dv first) dw second
    obtain ⟨leftTip,lp⟩ := TranslateSignedGraph.termLiteral leftProof
    obtain ⟨rightTip,lq⟩ := TranslateSignedGraph.termLiteral rightProof
    have lr := relationLiteral k kind d
    have different := TranslateSignedGraph.differentTerms leftProof rightProof lp lq
      (TranslateSignedGraph.adjacent d)
    have leftAtom := MatrixLiteral.termAtomDifferent k kind leftProof lp
    have rightAtom := MatrixLiteral.termAtomDifferent k kind rightProof lq
    have read := TranslateFinite.threeConj lp lq lr different leftAtom rightAtom
      (left s is ds (beta v) firstValue) (right s is ds (beta w) second.1.1)
      (numericAtom k kind firstValue second.1.1)
    exact read.2 negative ⟨rfl,rfl,truth⟩

private theorem leftFresh (d : M) : Fresh d (S (S d)) (high d) :=
  ⟨d,rfl,le_refl _,lt_trans (lt_succ_self d) (lt_succ_self _)⟩

private theorem rightFresh (d : M) : Fresh d (S (S d)) (high (S d)) :=
  ⟨S d,rfl,le_of_lt (lt_succ_self d),lt_succ_self _⟩

theorem equality
    (left : Derived program (termRow c d (S (S d)) (high d) p))
    (right : Derived program (termRow t d (S (S d)) (high (S d)) q))
    (input : Input a d e) (adm : Admissible (names (num 0)) e) :
    Reflection (relationAt 0 d p q) e (Holds (node 6 c t) a) := by
  obtain ⟨v,hv,lv⟩ := TranslateSignedTerms.sound left a input.1 (leftFresh d)
  obtain ⟨w,hw,rw⟩ := TranslateSignedTerms.sound right a input.1 (rightFresh d)
  have read := reflection 0 (.inl rfl) left right lv rw input adm
  exact read.congr (Source.eqCell hv hw).truth.symm

theorem membership
    (left : Derived program (termRow c d (S (S d)) (high d) p))
    (right : Derived program (termRow t d (S (S d)) (high (S d)) q))
    (input : Input a d e) (adm : Admissible (names (num 0)) e) :
    Reflection (relationAt 1 d p q) e (Holds (node 7 c t) a) := by
  obtain ⟨v,hv,lv⟩ := TranslateSignedTerms.sound left a input.1 (leftFresh d)
  obtain ⟨w,hw,rw⟩ := TranslateSignedTerms.sound right a input.1 (rightFresh d)
  have read := reflection 1 (.inr rfl) left right lv rw input adm
  exact read.congr (Source.ltCell hv hw).truth.symm

#print axioms reflection
#print axioms equality
#print axioms membership
end LTF.SUPPLY.MatrixRelations
