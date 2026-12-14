import LTF.UD1.GraphForm

/-! Exact arithmetic syntax with the scoped constructors read one layer
at a time. The natural predicates and numeral leaves retain B's actual
capture-avoiding templates, including at the small canonical names. -/
namespace LTF.B.FromTape.OperationSyntax
open LTF.C.Hilbert LTF.C.Hilbert.Formula

def natural (i : Nat) := fromB ((LTF.B.X.natFm 0).subCA 0 i)
abbrev entry := LTF.UD1.GraphForm.entry
abbrev totalAt := LTF.UD1.GraphForm.totalAt

def numeral (k i : Nat) := fromB (LTF.B.nm k i)
def successor (i j : Nat) := fromB (LTF.B.succAt i j)

def pairs (m f y : Nat) :=
  all m (imp (mem m f)
    (ex (m+1) (ex (m+2) (conj (LTF.U1.Arithmetic.le (m+1) y)
      (conj (natural (m+2)) (LTF.UD1.GraphForm.op (m+3) m (m+1) (m+2)))))))

def initial (m f : Nat) (p : Formula) :=
  ex m (ex (m+1) (conj (numeral 0 m) (conj (entry (m+2) f m (m+1)) p)))

def steps (m f y : Nat) (p : Formula) :=
  all m (imp (mem m y) (all (m+1) (imp (successor m (m+1))
    (all (m+2) (imp (entry (m+3) f m (m+2))
      (all (m+3) (imp (entry (m+4) f (m+1) (m+3)) p)))))))

def graph (m x y z : Nat) (base step : Formula) :=
  conj (natural x) (conj (natural y) (ex m
    (conj (pairs (m+1) m y) (conj (totalAt (m+1) m y)
      (conj (initial (m+1) m base)
        (conj (steps (m+1) m y step) (entry (m+1) m y z)))))))

def addition (m x y z : Nat) :=
  graph m x y z (eq x (m+2)) (successor (m+3) (m+4))

def multiplication (m x y z : Nat) :=
  graph m x y z (numeral 0 (m+2)) (addition (m+5) (m+3) x (m+4))

def exponentiation (m x y z : Nat) :=
  graph m x y z (numeral 1 (m+2)) (multiplication (m+5) (m+3) x (m+4))

variable {m : Nat}

theorem entryEq (f i a : Fin m) :
    fromB (LTF.B.ArithGraph.entry f i a).body = entry m f.val i.val a.val :=
  LTF.UD1.GraphForm.entryEq f i a

theorem pairsEq (f y : Fin m) :
    fromB (LTF.B.ArithGraph.pairsOnly f y).body = pairs m f.val y.val := rfl

theorem totalEq (f y : Fin m) :
    fromB (LTF.B.ArithGraph.totalSingle f y).body = totalAt m f.val y.val :=
  LTF.UD1.GraphForm.totalEq f y

theorem initialEq (base : LTF.B.ArithGraph.Binary) (x f : Fin m) :
    fromB (LTF.B.ArithGraph.starts base x f).body =
      initial m f.val
        (fromB (base (LTF.B.ArithGraph.u₂ x) (Fin.last (m+1))).body) := rfl

theorem stepsEq (next : LTF.B.ArithGraph.Ternary) (x y f : Fin m) :
    fromB (LTF.B.ArithGraph.steps next x y f).body =
      steps m f.val y.val
        (fromB (next (LTF.B.ArithGraph.u₄ x)
          (Fin.last (m+2)).castSucc (Fin.last (m+3))).body) := rfl

theorem graphEq (base : LTF.B.ArithGraph.Binary) (next : LTF.B.ArithGraph.Ternary)
    (x y z : Fin m) :
    fromB (LTF.B.ArithGraph.recursion base next x y z).body =
      graph m x.val y.val z.val
        (fromB (base (LTF.B.ArithGraph.u₃ x) (Fin.last (m+2))).body)
        (fromB (next (LTF.B.ArithGraph.u₄ x.castSucc)
          (Fin.last (m+3)).castSucc (Fin.last (m+4))).body) := by
  let f := Fin.last m
  change conj (natural x.val) (conj (natural y.val) (ex m
    (conj (fromB (LTF.B.ArithGraph.pairsOnly f y.castSucc).body)
      (conj (fromB (LTF.B.ArithGraph.totalSingle f y.castSucc).body)
        (conj (fromB (LTF.B.ArithGraph.starts base x.castSucc f).body)
          (conj (fromB (LTF.B.ArithGraph.steps next x.castSucc y.castSucc f).body)
            (fromB (LTF.B.ArithGraph.entry f y.castSucc z.castSucc).body))))))) = _
  rw [pairsEq,totalEq,initialEq,stepsEq,entryEq]
  rfl

theorem additionEq (x y z : Fin m) :
    fromB (LTF.B.ArithGraph.addition x y z).body = addition m x.val y.val z.val := by
  unfold LTF.B.ArithGraph.addition
  rw [graphEq]
  rfl

theorem multiplicationEq (x y z : Fin m) :
    fromB (LTF.B.ArithGraph.multiplication x y z).body = multiplication m x.val y.val z.val := by
  unfold LTF.B.ArithGraph.multiplication
  rw [graphEq]
  rw [additionEq (Fin.last (m+3)).castSucc (LTF.B.ArithGraph.u₄ x.castSucc)
    (Fin.last (m+4))]
  rfl

theorem exponentiationEq (x y z : Fin m) :
    fromB (LTF.B.ArithGraph.exponentiation x y z).body = exponentiation m x.val y.val z.val := by
  unfold LTF.B.ArithGraph.exponentiation
  rw [graphEq]
  rw [multiplicationEq (Fin.last (m+3)).castSucc (LTF.B.ArithGraph.u₄ x.castSucc)
    (Fin.last (m+4))]
  rfl

#print axioms graphEq
#print axioms additionEq
#print axioms multiplicationEq
#print axioms exponentiationEq
end LTF.B.FromTape.OperationSyntax
