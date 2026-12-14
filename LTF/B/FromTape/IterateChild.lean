import LTF.B.FromTape.IterateMove
import LTF.B.FromTape.OperationSyntax

/-! Literal child-name substitution, proved one graph constructor at a time.
The public equations retain the actual ArithGraph bodies required by
Move.internal; neither endpoint is replaced by an index quotient. -/
namespace LTF.B.FromTape.Iterate.Child
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Move (run child)

private theorem negResult {p q : Formula} (h : run child p = q) :
    run child (neg p) = neg q := congrArg neg h

private theorem impResult {p q r s : Formula}
    (left : run child p = q) (right : run child r = s) :
    run child (imp p r) = imp q s := by
  change imp (run child p) (run child r) = imp q s
  rw [left,right]

private theorem conjResult {p q r s : Formula}
    (left : run child p = q) (right : run child r = s) :
    run child (conj p r) = conj q s :=
  negResult (impResult left (negResult right))

private theorem allChange (n : Nat) (hn : 33 ≤ n) (p : Formula) :
    run child (all n p) = all n (run child p) := by
  have h31 : n ≠ 31 := by omega
  have h0 : n ≠ 0 := by omega
  have h32 : n ≠ 32 := by omega
  change change 32 11 (change 0 31 (change 31 10 (all n p))) =
    all n (change 32 11 (change 0 31 (change 31 10 p)))
  simp only [change,if_neg h31,if_neg h0,if_neg h32]

private theorem allResult (n : Nat) (hn : 33 ≤ n) {p q : Formula}
    (h : run child p = q) : run child (all n p) = all n q :=
  (allChange n hn p).trans (congrArg (all n) h)

private theorem exResult (n : Nat) (hn : 33 ≤ n) {p q : Formula}
    (h : run child p = q) : run child (ex n p) = ex n q :=
  negResult (allResult n hn (negResult h))

private theorem naturalHigh (n : Nat) (hn : 8 ≤ n) :
    OperationSyntax.natural n = LTF.C.Statement.inductiveAtZero.change 0 n :=
  LTF.UD1.GraphNat.literal (⟨n,Nat.lt_succ_self n⟩ : Fin (n+1)) hn

private theorem naturalZero :
    OperationSyntax.natural 0 = LTF.C.Statement.inductiveAtZero := by
  unfold OperationSyntax.natural
  rw [B.Fm.subCA_eq_sub (B.Fm.safe_self 0 (B.X.natFm 0)),B.Fm.sub_self]
  rfl

private theorem natural31 :
    run child (OperationSyntax.natural 31) = OperationSyntax.natural 10 := by
  rw [naturalHigh 31 (by decide),naturalHigh 10 (by decide)]
  rfl

private theorem natural0 :
    run child (OperationSyntax.natural 0) = OperationSyntax.natural 31 := by
  rw [naturalZero,naturalHigh 31 (by decide)]
  rfl

private theorem natural43 :
    run child (OperationSyntax.natural 43) = OperationSyntax.natural 43 := by
  rw [naturalHigh 43 (by decide)]
  rfl

private theorem natural48 :
    run child (OperationSyntax.natural 48) = OperationSyntax.natural 48 := by
  rw [naturalHigh 48 (by decide)]
  rfl

private theorem pairs40 :
    run child (OperationSyntax.pairs 41 40 0) = OperationSyntax.pairs 41 40 31 := by
  unfold OperationSyntax.pairs
  apply allResult 41 (by decide)
  apply impResult
  · rfl
  · apply exResult 42 (by decide)
    apply exResult 43 (by decide)
    apply conjResult
    · rfl
    · exact conjResult natural43 (by rfl)

private theorem total40 :
    run child (OperationSyntax.totalAt 41 40 0) = OperationSyntax.totalAt 41 40 31 := by
  change run child (LTF.UD1.GraphForm.totalAt 41 40 0) =
    LTF.UD1.GraphForm.totalAt 41 40 31
  unfold LTF.UD1.GraphForm.totalAt
  apply allResult 41 (by decide)
  apply impResult
  · rfl
  · apply exResult 42 (by decide)
    apply conjResult
    · rfl
    · apply allResult 43 (by decide)
      exact impResult (by rfl) (by rfl)

private theorem initial40 {p q : Formula} (h : run child p = q) :
    run child (OperationSyntax.initial 41 40 p) = OperationSyntax.initial 41 40 q := by
  unfold OperationSyntax.initial
  apply exResult 41 (by decide)
  apply exResult 42 (by decide)
  exact conjResult (by rfl) (conjResult (by rfl) h)

private theorem steps40 {p q : Formula} (h : run child p = q) :
    run child (OperationSyntax.steps 41 40 0 p) = OperationSyntax.steps 41 40 31 q := by
  unfold OperationSyntax.steps
  apply allResult 41 (by decide)
  apply impResult
  · rfl
  · apply allResult 42 (by decide)
    apply impResult
    · rfl
    · apply allResult 43 (by decide)
      apply impResult
      · rfl
      · apply allResult 44 (by decide)
        exact impResult (by rfl) h

private theorem graph40 {a b p q : Formula}
    (base : run child a = b) (step : run child p = q) :
    run child (OperationSyntax.graph 40 31 0 32 a p) =
      OperationSyntax.graph 40 10 31 11 b q := by
  unfold OperationSyntax.graph
  apply conjResult
  · exact natural31
  · apply conjResult
    · exact natural0
    · apply exResult 40 (by decide)
      exact conjResult pairs40 (conjResult total40
        (conjResult (initial40 base) (conjResult (steps40 step) (by rfl))))

private theorem pairs45 :
    run child (OperationSyntax.pairs 46 45 31) = OperationSyntax.pairs 46 45 10 := by
  unfold OperationSyntax.pairs
  apply allResult 46 (by decide)
  apply impResult
  · rfl
  · apply exResult 47 (by decide)
    apply exResult 48 (by decide)
    apply conjResult
    · rfl
    · exact conjResult natural48 (by rfl)

private theorem total45 :
    run child (OperationSyntax.totalAt 46 45 31) = OperationSyntax.totalAt 46 45 10 := by
  change run child (LTF.UD1.GraphForm.totalAt 46 45 31) =
    LTF.UD1.GraphForm.totalAt 46 45 10
  unfold LTF.UD1.GraphForm.totalAt
  apply allResult 46 (by decide)
  apply impResult
  · rfl
  · apply exResult 47 (by decide)
    apply conjResult
    · rfl
    · apply allResult 48 (by decide)
      exact impResult (by rfl) (by rfl)

private theorem initial45 {p q : Formula} (h : run child p = q) :
    run child (OperationSyntax.initial 46 45 p) = OperationSyntax.initial 46 45 q := by
  unfold OperationSyntax.initial
  apply exResult 46 (by decide)
  apply exResult 47 (by decide)
  exact conjResult (by rfl) (conjResult (by rfl) h)

private theorem steps45 {p q : Formula} (h : run child p = q) :
    run child (OperationSyntax.steps 46 45 31 p) = OperationSyntax.steps 46 45 10 q := by
  unfold OperationSyntax.steps
  apply allResult 46 (by decide)
  apply impResult
  · rfl
  · apply allResult 47 (by decide)
    apply impResult
    · rfl
    · apply allResult 48 (by decide)
      apply impResult
      · rfl
      · apply allResult 49 (by decide)
        exact impResult (by rfl) h

private theorem graph45 {a b p q : Formula}
    (base : run child a = b) (step : run child p = q) :
    run child (OperationSyntax.graph 45 43 31 44 a p) =
      OperationSyntax.graph 45 43 10 44 b q := by
  unfold OperationSyntax.graph
  apply conjResult
  · exact natural43
  · apply conjResult
    · exact natural31
    · apply exResult 45 (by decide)
      exact conjResult pairs45 (conjResult total45
        (conjResult (initial45 base) (conjResult (steps45 step) (by rfl))))

private theorem additionForm :
    run child (OperationSyntax.addition 40 31 0 32) =
      OperationSyntax.addition 40 10 31 11 :=
  graph40 (by rfl) (by rfl)

private theorem nestedAdditionForm :
    run child (OperationSyntax.addition 45 43 31 44) =
      OperationSyntax.addition 45 43 10 44 :=
  graph45 (by rfl) (by rfl)

private theorem multiplicationForm :
    run child (OperationSyntax.multiplication 40 31 0 32) =
      OperationSyntax.multiplication 40 10 31 11 :=
  graph40 (by rfl) nestedAdditionForm

theorem addition :
    run child (fromB (B.ArithGraph.addition (31 : Fin 40) 0 32).body) =
      fromB (B.ArithGraph.addition (10 : Fin 40) 31 11).body := by
  rw [OperationSyntax.additionEq (31 : Fin 40) 0 32,
    OperationSyntax.additionEq (10 : Fin 40) 31 11]
  exact additionForm

theorem multiplication :
    run child (fromB (B.ArithGraph.multiplication (31 : Fin 40) 0 32).body) =
      fromB (B.ArithGraph.multiplication (10 : Fin 40) 31 11).body := by
  rw [OperationSyntax.multiplicationEq (31 : Fin 40) 0 32,
    OperationSyntax.multiplicationEq (10 : Fin 40) 31 11]
  exact multiplicationForm

#print axioms addition
#print axioms multiplication
end LTF.B.FromTape.Iterate.Child
