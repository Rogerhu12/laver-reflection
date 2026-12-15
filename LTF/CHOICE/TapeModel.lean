import LTF.CHOICE.Collection
import LTF.TOP2.TableCoding

/-! An arithmetic presentation of a universe admitting the full internal
language and its Tarski tables. No enumeration of its omega by the
arithmetic model is assumed. -/
namespace LTF.CHOICE.TapeModel
open LTF.A.Model LTF.DESCENT
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}

structure Data (M X : Type) [Ops M] [IsPA M] (r : X → X → Prop) extends Naming M X where
  edge : Definable₂ (fun i j => r (read i) (read j))
  base : Base r
  omega : X
  natural : ∀ n, r n omega ↔ B.ArithGraph.InOmega r n
  coding : G.Internal.Coding r (TOP2.internalForms r) omega

end LTF.CHOICE.TapeModel
