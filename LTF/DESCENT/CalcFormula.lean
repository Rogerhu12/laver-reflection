import LTF.DESCENT.CalcTransfer
import LTF.TOPQUOT.DigitInduction

/-! The induction predicate compares the filtered row and a
recursion formula at a common output. The argument to induction
occupies slot zero. The fixed input and the row are parameters. -/
namespace LTF.TOPQUOT
open LTF.A.Model (Ops IsPA)
open LTF.B.ArithGraph
variable {M X : Type} [Ops M] [IsPA M]

open LTF.B.Fm (Holds setAt)

def CalcAgreement (r : X → X → Prop) (c : X → X → X → Prop) (g x y : X) :=
  ∃ z, CalcCell r g x y z ∧ c x y z

def calcFormula (test : Ternary) : Scoped 3 :=
  existsF (conj (existsF (conj (orderedPair 4 1 0) (entry 2 4 3))) (test 1 0 3))

theorem calcFormulaAt {r : X → X → Prop} {c : X → X → X → Prop} (test : Ternary)
    (law : ∀ θ : Nat → X, Holds r θ (test (j := 4) 1 0 3).body ↔ c (θ 1) (θ 0) (θ 3))
    (θ : Nat → X) :
    Holds r θ (calcFormula test).body ↔ CalcAgreement r c (θ 2) (θ 1) (θ 0) := by
  simp only [calcFormula,holds_ex,holds_conj,holds_pair,holds_entry,law]
  <;> rfl

theorem calcSlice {w : DESCENT.World M X} (s : Slicing w) {c : X → X → X → Prop}
    (test : Ternary)
    (law : ∀ θ : Nat → X, Holds w.mem θ (test (j := 4) 1 0 3).body ↔ c (θ 1) (θ 0) (θ 3))
    (g x : X) :
    G.Slice w.mem (CalcAgreement w.mem c g x) := by
  let θ := setAt (fun _ : Nat => x) 2 g
  apply cutAt s (calcFormula test).body θ
  intro y
  exact calcFormulaAt test law (setAt θ 0 y)

#print axioms calcSlice
end LTF.TOPQUOT
