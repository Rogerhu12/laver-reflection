import LTF.SUPPLY.TranslateNegative
import LTF.SUPPLY.OutputName
import LTF.SUPPLY.OutputKernel

/-! Signed term graphs. Every source and target code is internal.
The common completion at a compiler instruction uses distinct literal
leaves, whose separation follows from the actual translation rows. -/
namespace LTF.SUPPLY.TranslateSignedGraph
open LTF.A.Model LTF.H6
open LTF.H6.History (beta)
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Assignment (Admissible)
open LTF.H6.Tower (names)
open LTF.I.Translate LTF.I.Translate.Internal LTF.I.Translate.PAInd
open LTF.SUPPLY.TranslateFinite (Reflection Literal)
open LTF.SUPPLY.TranslatePositive (Input fresh_ne fresh_more)
open LTF.SUPPLY.TranslateNegative (Neg)

variable {M : Type} [Ops M] [IsPA M]
variable {a b c d e j z p q v w : M}

def Graph (d a p z v : M) :=
  ∀ e, Input a d e → Admissible (names (num 0)) e →
    ∀ x, Lookup e z x → Reflection p e (x = beta v)

theorem Graph.positive (h : Graph d a p z v) : TranslatePositive.Graph d a p z v :=
  fun e input adm x hx => (h e input adm x hx).1

theorem someLiteral (i p : M) :
    Literal (someAt i p) (bin 4 i (unary 2 p)) :=
  .inr ⟨rfl,i,unary 2 p,rfl⟩

theorem localLiteral (i : Nat) (x p : M) :
    Literal (loc i x p) (bin 4 (num i) (unary 2 (conj (bin 0 (num i) x) p))) :=
  someLiteral _ _

theorem termLiteral (h : Derived program (termRow c d j z p)) :
    ∃ a, Literal p a := by
  cases Output.invertTerm h with
  | var i l depth out =>
    rw [out]
    exact ⟨_,.inl ⟨rfl,high l,z,.inl rfl⟩⟩
  | zero out =>
    rw [out]
    exact ⟨_,localLiteral 0 z _⟩
  | succ t q child out =>
    rw [out]
    exact ⟨_,someLiteral (high j) _⟩
  | op o t s q r left right out =>
    rw [out]
    exact ⟨_,someLiteral (high j) _⟩

theorem differentTerms {c' d' j' z' u t : M}
    (left : Derived program (termRow c d j z p))
    (right : Derived program (termRow c' d' j' z' q))
    (lp : Literal p u) (lq : Literal q t) (different : z ≠ z') : u ≠ t := by
  intro same
  rw [same] at lp
  have codes := lp.codeEq lq
  rw [← codes] at right
  exact different (Output.outputName left right)

theorem differentKernel {x y k u t : M}
    (proof : Derived program (termRow c d j z p))
    (lp : Literal p u) (lk : Literal (loc 0 x (loc 1 y k)) t) : u ≠ t := by
  intro same
  rw [same] at lp
  exact Output.term_ne_kernel proof x y k (lp.codeEq lk)

theorem adjacent (j : M) : high j ≠ high (S j) := by
  intro eq
  have same : j = S j := add_right_cancel eq
  have bad := lt_succ_self j
  rw [← same] at bad
  exact lt_irrefl _ bad

theorem variableGraph {l i : M} (entry : Gets a i v) :
    Graph (add l (S i)) a (bin 0 (high l) z) z v := by
  intro e input _ x hx
  have depth : add l (S i) = add i (S l) := by
    rw [add_succ,add_succ,add_comm l i]
  have source := input.2 i l depth v entry
  have atom := Free.equality (D := names (num 0)) (W := Choice.chart Tower.selector) source hx
  exact ⟨fun yes => (atom.1.mp yes).symm,fun no eq => atom.2.mp no eq.symm⟩

theorem zeroGraph (fresh : Fresh d j z) :
    Graph d a (emptyAt z) z (num 0) := by
  obtain ⟨i,rfl,lo,hi⟩ := fresh
  intro e input adm x hx
  refine ⟨TranslatePositive.zeroGraph ⟨i,rfl,lo,hi⟩ e input adm x hx,?_⟩
  intro no
  obtain ⟨u,du,_,hu,pu⟩ := TranslateNegative.localize 0
    (TranslatePositive.high_ne_low i 0 (by decide)) adm hx no
  exact TranslateNegative.zero du hu pu

theorem successorGraph
    (proof : Derived program (termRow c d (S j) (high j) p))
    (bound : le d j) (fresh : Fresh d j z)
    (child : Graph d a p (high j) v) :
    Graph d a (Internal.succAt j z p) z (S v) := by
  obtain ⟨i,rfl,lo,hi⟩ := fresh
  have f : Fresh d j (high i) := ⟨i,rfl,lo,hi⟩
  obtain ⟨tip,lp⟩ := termLiteral proof
  let body := loc 1 (high i) (num (B.succAt 0 1).code)
  have kernelLit := localLiteral 0 (high j) body
  have separate := differentKernel proof lp kernelLit
  intro e input adm x hx
  refine ⟨TranslatePositive.successorGraph bound f child.positive e input adm x hx,?_⟩
  intro no same
  obtain ⟨u,next⟩ := Choice.nextExists e (high j) (beta v)
  have dv : names (num 0) (beta v) := Names.finite_dom _ _
  have du := Assignment.preserves adm dv next.1
  have iu := input.fresh bound next.1
  have out := next.1.2 (high i) (fresh_ne f) x hx
  have negative := TranslateNegative.existsInstance no dv next
  have childRead := child u iu du (beta v) next.1.1
  have kernelRead := TranslateNegative.successorKernel i j v du next.1.1 out
  have read := TranslateFinite.twoConj lp kernelLit separate childRead kernelRead
  exact read.2 negative ⟨rfl,same⟩

theorem operationGraph {t : M} (g : B.ArithGraph.Ternary) (f : M → M → M)
    (kernel : TranslateNegative.Kernel g f)
    (leftProof : Derived program (termRow c d (S (S j)) (high j) p))
    (rightProof : Derived program (termRow t d (S (S j)) (high (S j)) q))
    (bound : le d j) (fresh : Fresh d j z)
    (left : Graph d a p (high j) v) (right : Graph d a q (high (S j)) w) :
    Graph d a (opAt g j z p q) z (f v w) := by
  obtain ⟨i,rfl,lo,hi⟩ := fresh
  have fresh' : Fresh d j (high i) := ⟨i,rfl,lo,hi⟩
  obtain ⟨ltip,lp⟩ := termLiteral leftProof
  obtain ⟨rtip,lq⟩ := termLiteral rightProof
  have different := differentTerms leftProof rightProof lp lq (adjacent j)
  let body := loc 1 (high (S j)) (loc 2 (high i) (num (g (j := 3) 0 1 2).body.code))
  have lk := localLiteral 0 (high j) body
  have leftKernel := differentKernel leftProof lp lk
  have rightKernel := differentKernel rightProof lq lk
  intro e input adm x hx
  refine ⟨TranslatePositive.operationGraph g f kernel.positive bound fresh'
    left.positive right.positive e input adm x hx,?_⟩
  intro no same
  obtain ⟨u,first⟩ := Choice.nextExists e (high j) (beta v)
  obtain ⟨s,second⟩ := Choice.nextExists u (high (S j)) (beta w)
  have dv : names (num 0) (beta v) := Names.finite_dom _ _
  have dw : names (num 0) (beta w) := Names.finite_dom _ _
  have du := Assignment.preserves adm dv first.1
  have ds := Assignment.preserves du dw second.1
  have iu := input.fresh bound first.1
  have nextBound := le_trans bound (le_of_lt (lt_succ_self j))
  have is := iu.fresh nextBound second.1
  have firstValue := second.1.2 (high j) (adjacent j) (beta v) first.1.1
  have outU := first.1.2 (high i) (fresh_ne fresh') x hx
  have outS := second.1.2 (high i) (fresh_ne (fresh_more fresh')) x outU
  have negative := TranslateNegative.existsInstance
    (TranslateNegative.existsInstance no dv first) dw second
  have lpRead := left s is ds (beta v) firstValue
  have rqRead := right s is ds (beta w) second.1.1
  have kernelRead := TranslateNegative.kernelThree kernel j (S j) i v w ds
    firstValue second.1.1 outS
  have read := TranslateFinite.threeConj lp lq lk different leftKernel rightKernel
    lpRead rqRead kernelRead
  exact read.2 negative ⟨rfl,rfl,same⟩

#print axioms termLiteral
#print axioms successorGraph
#print axioms operationGraph
end LTF.SUPPLY.TranslateSignedGraph
