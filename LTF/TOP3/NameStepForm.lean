import LTF.TOP3.NameStarts

/-! Peel the four universal binders of the successor clause of
the original bounded recursion template. -/
namespace LTF.TOP3.Command.Names.Recursion
open LTF.A.Model LTF.LA2.Checker
open LTF.H6.Names (mem ord)
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {s t h H l d v i k x y j n r u z a b c q o : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {F : M → M}
open LTF.B.ArithGraph (Binary Ternary Scoped u₂ u₃ u₄ fresh)

variable {m : Nat}

def afterValue (N : Ternary) (x g j a : Fin m) : M :=
  quant (num m) (arrow (label (B.ArithGraph.entry (B.ArithGraph.u g) (B.ArithGraph.u j) (B.ArithGraph.fresh m)))
    (label (N (B.ArithGraph.u x) (B.ArithGraph.u a) (B.ArithGraph.fresh m))))

def beforeValue (N : Ternary) (x g i j : Fin m) : M :=
  quant (num m) (arrow (label (B.ArithGraph.entry (B.ArithGraph.u g) (B.ArithGraph.u i) (B.ArithGraph.fresh m)))
    (afterValue N (B.ArithGraph.u x) (B.ArithGraph.u g) (B.ArithGraph.u j) (B.ArithGraph.fresh m)))

def nextIndex (N : Ternary) (x g i : Fin m) : M :=
  quant (num m) (arrow (num (B.succAt i.val m).code)
    (beforeValue N (B.ArithGraph.u x) (B.ArithGraph.u g) (B.ArithGraph.u i) (B.ArithGraph.fresh m)))

def oldIndex (N : Ternary) (x y g : Fin m) : M :=
  quant (num m) (arrow (holds (num m) (num y.val))
    (nextIndex N (B.ArithGraph.u x) (B.ArithGraph.u g) (B.ArithGraph.fresh m)))

theorem stepsLabel (N : Ternary) (i j k : Fin m) :
    (label (B.ArithGraph.steps N i j k) : M) = oldIndex N i j k := by
  simp only [B.ArithGraph.steps,allLabel,arrLabel,memLabel]
  <;> rfl

end LTF.TOP3.Command.Names.Recursion
