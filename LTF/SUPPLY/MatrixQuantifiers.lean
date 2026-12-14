import LTF.SUPPLY.MatrixLiteral
import LTF.SUPPLY.TranslateNatural
import LTF.SUPPLY.TranslateSignedGraph
import LTF.SUPPLY.TranslateKernels
import LTF.SUPPLY.OutputInduction

/-! Both forced signs of bounded matrix quantifiers.
Negative existential signs are tested at actual internal numerals
through their positive universal. The witness need not be selected. -/
namespace LTF.SUPPLY.MatrixQuantifiers
open LTF.A.Model LTF.H6
open LTF.H6.History (beta)
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Assignment (Admissible)
open LTF.H6.Tower (names)
open LTF.H6.Binders (Pos)
open LTF.I.Translate LTF.I.Translate.Internal LTF.I.Translate.PAInd
open LTF.I.Translate.Source
open LTF.SUPPLY.TranslatePositive (Input)
open LTF.SUPPLY.TranslateFinite (Reflection Literal)
open LTF.SUPPLY.TranslateNegative (Neg existsInstance conjunctionRight)
open LTF.SUPPLY.TranslateSignedGraph (Graph)

variable {M : Type} [Ops M] [IsPA M]
variable {a d e q p v c : M}

def Children (a d q : M) (P : M → Prop) :=
  ∀ i u, Input (pair i a) (S d) u → Admissible (names (num 0)) u →
    Reflection q u (P i)

theorem trueGuard {u i : M} (current : Lookup u (high d) (beta i))
    (limit : Lookup u (high (S d)) (beta v)) (small : lt i v) :
    Pos (guardAt d) u :=
  Free.Intro.both (TranslateNatural.positive d i current)
    ((Free.membership current limit).1.mpr (Names.comparable.mpr (.inr ⟨rfl,small⟩)))

theorem readGuard {u x : M}
    (adm : Admissible (names (num 0)) u) (current : Lookup u (high d) x)
    (limit : Lookup u (high (S d)) (beta v)) (yes : Pos (guardAt d) u) :
    ∃ i, x = beta i ∧ lt i v := by
  obtain ⟨natural,member⟩ := Free.splitConj yes
  obtain ⟨i,equal⟩ := Binders.numeralOf (Binders.readNumber adm natural current)
  have edge := Free.readMem member current limit
  rw [equal] at edge
  exact ⟨i,equal,((Names.comparable.mp edge).resolve_left (lt_irrefl _)).2⟩

theorem innerAll {P : M → Prop}
    (children : Children a d q P) (input : Input a d e)
    (adm : Admissible (names (num 0)) e)
    (limit : Lookup e (high (S d)) (beta v)) :
    Reflection (bin 4 (high d) (bin 3 (guardAt d) q)) e
      (∀ i, lt i v → P i) := by
  constructor
  · intro yes i small
    obtain ⟨u,next⟩ := Choice.nextExists e (high d) (beta i)
    have di : names (num 0) (beta i) := Names.finite_dom _ _
    have du := Assignment.preserves adm di next.1
    have iu := TranslateMatrix.appendInput input i next.1
    have old := next.1.2 (high (S d)) (Ne.symm (TranslateSignedGraph.adjacent d)) _ limit
    have guard := trueGuard next.1.1 old small
    exact (children i u iu du).1 (Free.mpAt guard (Free.positiveInstance yes di next))
  · intro no every
    obtain ⟨x,dx,_,u,next,body⟩ := Free.selectorCounter no
    obtain ⟨guard,negative⟩ := Free.sides body
    have du := Assignment.preserves adm dx next.1
    have old := next.1.2 (high (S d)) (Ne.symm (TranslateSignedGraph.adjacent d)) _ limit
    obtain ⟨i,equal,small⟩ := readGuard du next.1.1 old guard
    have iu := TranslateMatrix.appendInput input i (equal ▸ next.1)
    exact (children i u iu du).2 negative (every i small)

theorem innerExists {P : M → Prop}
    (children : Children a d q P) (input : Input a d e)
    (adm : Admissible (names (num 0)) e)
    (limit : Lookup e (high (S d)) (beta v)) :
    Reflection (someAt (high d) (conj (guardAt d) q)) e
      (∃ i, lt i v ∧ P i) := by
  constructor
  · intro yes
    obtain ⟨x,dx,u,next,body⟩ := Free.openEx yes
    obtain ⟨guard,positive⟩ := Free.splitConj body
    have du := Assignment.preserves adm dx next.1
    have old := next.1.2 (high (S d)) (Ne.symm (TranslateSignedGraph.adjacent d)) _ limit
    obtain ⟨i,equal,small⟩ := readGuard du next.1.1 old guard
    have iu := TranslateMatrix.appendInput input i (equal ▸ next.1)
    exact ⟨i,small,(children i u iu du).1 positive⟩
  · rintro no ⟨i,small,truth⟩
    obtain ⟨u,next⟩ := Choice.nextExists e (high d) (beta i)
    have di : names (num 0) (beta i) := Names.finite_dom _ _
    have du := Assignment.preserves adm di next.1
    have iu := TranslateMatrix.appendInput input i next.1
    have old := next.1.2 (high (S d)) (Ne.symm (TranslateSignedGraph.adjacent d)) _ limit
    have negative := conjunctionRight (existsInstance no di next)
      (trueGuard next.1.1 old small)
    exact (children i u iu du).2 negative truth

theorem allReflection {P : M → Prop}
    (proof : Derived program (termRow c d (S (S d)) (high (S d)) p))
    (bound : Graph d a p (high (S d)) v) (children : Children a d q P)
    (input : Input a d e) (adm : Admissible (names (num 0)) e) :
    Reflection (allAt d p q) e (∀ i, lt i v → P i) := by
  constructor
  · exact TranslateMatrix.forallPositive (TranslateNatural.guards d) bound.positive
      (fun i u iu du => (children i u iu du).1) input adm
  · intro no every
    obtain ⟨u,next⟩ := Choice.nextExists e (high (S d)) (beta v)
    have dv : names (num 0) (beta v) := Names.finite_dom _ _
    have du := Assignment.preserves adm dv next.1
    have iu := input.fresh (le_of_lt (lt_succ_self d)) next.1
    obtain ⟨tip,lit⟩ := TranslateSignedGraph.termLiteral proof
    have separate := MatrixLiteral.termBinderDifferent
      (r := bin 3 (guardAt d) q) proof lit (MatrixLiteral.workDifferent d)
    have direct : Free.Leaf (bin 4 (high d) (bin 3 (guardAt d) q)) :=
      ⟨_,_,.inr (.inr rfl)⟩
    have read := TranslateFinite.twoConjDirect lit direct separate
      (bound u iu du (beta v) next.1.1) (innerAll children iu du next.1.1)
    exact read.2 (existsInstance no dv next) ⟨rfl,every⟩

theorem existsReflection {P : M → Prop}
    (proof : Derived program (termRow c d (S (S d)) (high (S d)) p))
    (bound : Graph d a p (high (S d)) v) (children : Children a d q P)
    (input : Input a d e) (adm : Admissible (names (num 0)) e) :
    Reflection (exAt d p q) e (∃ i, lt i v ∧ P i) := by
  constructor
  · exact TranslateMatrix.existsPositive bound.positive
      (fun i u iu du => (children i u iu du).1) input adm
  · intro no witness
    obtain ⟨u,next⟩ := Choice.nextExists e (high (S d)) (beta v)
    have dv : names (num 0) (beta v) := Names.finite_dom _ _
    have du := Assignment.preserves adm dv next.1
    have iu := input.fresh (le_of_lt (lt_succ_self d)) next.1
    obtain ⟨tip,lit⟩ := TranslateSignedGraph.termLiteral proof
    have separate := MatrixLiteral.termBinderDifferent
      (r := unary 2 (conj (guardAt d) q)) proof lit (MatrixLiteral.workDifferent d)
    have other := TranslateSignedGraph.someLiteral (high d) (conj (guardAt d) q)
    have read := TranslateFinite.twoConj lit other separate
      (bound u iu du (beta v) next.1.1) (innerExists children iu du next.1.1)
    exact read.2 (existsInstance no dv next) ⟨rfl,witness⟩

private theorem boundFresh (d : M) : Fresh d (S (S d)) (high (S d)) :=
  ⟨S d,rfl,le_of_lt (lt_succ_self _),lt_succ_self _⟩

theorem allHolds {x y d p q a e : M}
    (left : Derived program (termRow x d (S (S d)) (high (S d)) p))
    (right : Derived program (matrixRow y (S d) q))
    (child : Output.CodeReads q) (input : Input a d e)
    (adm : Admissible (names (num 0)) e) :
    Reflection (allAt d p q) e (Holds (node 11 x y) a) := by
  obtain ⟨v,hv,graph⟩ := TranslateSignedTerms.sound left a input.1 (boundFresh d)
  have cell := allCell hv (fun i => Output.matrixCell right (drops_next i input.1))
  have children : Children a d q (fun i => Holds y (pair i a)) :=
    fun i u iu du => child y (S d) (pair i a) u right iu du
  exact (allReflection left graph children input adm).congr cell.truth.symm

theorem existsHolds {x y d p q a e : M}
    (left : Derived program (termRow x d (S (S d)) (high (S d)) p))
    (right : Derived program (matrixRow y (S d) q))
    (child : Output.CodeReads q) (input : Input a d e)
    (adm : Admissible (names (num 0)) e) :
    Reflection (exAt d p q) e (Holds (node 12 x y) a) := by
  obtain ⟨v,hv,graph⟩ := TranslateSignedTerms.sound left a input.1 (boundFresh d)
  have cell := exCell hv (fun i => Output.matrixCell right (drops_next i input.1))
  have children : Children a d q (fun i => Holds y (pair i a)) :=
    fun i u iu du => child y (S d) (pair i a) u right iu du
  exact (existsReflection left graph children input adm).congr cell.truth.symm

#print axioms innerAll
#print axioms innerExists
#print axioms allHolds
#print axioms existsHolds
end LTF.SUPPLY.MatrixQuantifiers
