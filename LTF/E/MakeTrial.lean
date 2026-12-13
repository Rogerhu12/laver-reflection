import LTF.A.Outer
import LTF.E.RestrictionQuery

/-! PA derivations using only the checked trial. -/
namespace LTF.E.Coded
open Laver.Arith
open LTF.D.Internal.Supply (trial5)
open LTF.I

set_option maxRecDepth 4096

theorem makeTriple : Proof [] (.imp trial5 (.ex onTriple)) := by
  have h := A.Outer.proof_sub unpack (Sub.shift 0).up.up
  have j := A.Outer.proof_sub h (Sub.shift 0).up.up.up
  exact A.Outer.proof_sub j (Sub.shift 0).up.up.up.up

theorem makeTrial {Γ : Context 8} (t : Proof Γ trial5.lift.lift.lift) :
    restriction.Make Γ := by
  have h := A.Outer.proof_sub makeTriple (Sub.shift 5)
  have k := A.Outer.proof_sub h (Sub.shift 6)
  exact (A.Outer.proof_sub k (Sub.shift 7)).closed.mp t

end LTF.E.Coded
