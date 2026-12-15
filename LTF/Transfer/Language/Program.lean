import LTF.Transfer.Language.Check
import LTF.GROWTH.Unpacked
import LTF.A.SubTotal

/-! The register program is the sole parameter of both presentations.
The original matrix leaves three slots for the input, record and output.
The bounded output quantifier in the packed matrix leaves just two. -/
namespace LTF.Transfer.Language
open LTF.A.Model
open LTF.GROWTH
open Laver.Arith (BForm)
variable {M : Type} [Ops M] [IsPA M]

private theorem blockFormed (n d : Nat) (p : A.Bd (n + d)) :
    Formed (pair (num d : M) (num p.code)) (num n) := by
  rw [← num_pair]
  exact formed_num n ⟨d,p⟩

theorem programArgs (e : M) : Drops (pair e (num 0)) (num 1) (num 0) := by
  rw [numeral 0]
  exact drops_next e (drops_start _)

theorem verifierThree (v : BForm 4) :
    Formed (pair (num 3 : M) (num (Unpacked.code v))) (num 1) :=
  blockFormed 1 3 (A.encodeBd v)

theorem verifierTwo (v : BForm 4) :
    Formed (pair (num 2 : M) (num (Record.code v))) (num 1) :=
  blockFormed 1 2 (A.encodeBd (Record.body v))

theorem programThree :
    Formed (pair (num 3 : M) (num (Unpacked.code Machine.verifier))) (num 1) :=
  verifierThree Machine.verifier

theorem programTwo :
    Formed (pair (num 2 : M) (num (Record.code Machine.verifier))) (num 1) :=
  verifierTwo Machine.verifier

theorem programMatrix :
    Formed (pair (num 4 : M) (num (Unpacked.code Machine.verifier))) (num 0) :=
  blockFormed 0 4 (A.encodeBd Machine.verifier)

private theorem specializeMatrix (d : Nat) (p : A.Bd (1 + d)) (e : M) :
    ∃ r, Inst.Cert (pair e (num 0)) (num 2) (num p.code) (num d) r :=
  Inst.bd_total (d := d) (ext e (Fin.elim0 : Fin 0 → M)) p rfl

theorem programOriginal (e : M) :
    ∃ r, Instantiated₃ (num (Unpacked.code Machine.verifier)) (pair e (num 0)) r :=
  specializeMatrix 3 (A.encodeBd Machine.verifier) e

theorem programPacked (e : M) :
    ∃ r, Instantiated (num (Record.code Machine.verifier)) (pair e (num 0)) r :=
  specializeMatrix 2 (A.encodeBd (Record.body Machine.verifier)) e

#print axioms programArgs
#print axioms programThree
#print axioms programTwo
#print axioms programMatrix
#print axioms programOriginal
#print axioms programPacked
end LTF.Transfer.Language
