import LTF.B.FromTape.Natural
import LTF.B.FromTape.Pad

/-! Compile the two fixed guard proofs and make them available at
any point of an implementation proof tape. -/
namespace LTF.B.FromTape.Natural
open LTF.A.Model
open LTF.C.Hilbert (Tree toB roundtrip)
open Source (member equal allS exS andS impS negS iffS orS)
variable {M : Type} [Ops M]

def guard : M := Source.closedCode (LaverReflection.natZ
  (LaverReflection.N 0) (LaverReflection.N 1))

private def atName (i : M) :=
  let j := S i
  let k := S j
  let t := S k
  let z := exS j (andS (member j i) (allS k (negS (member k j))))
  let u := allS t (iffS (member t k) (orS (member t j) (equal t j)))
  let s := allS j (impS (member j i) (exS k (andS (member k i) u)))
  allS i (impS (andS z s) (member (num 0) i))

variable [IsPA M]

theorem original_code : (num (toB original).code : M) = guard := by
  rw [← ZFAx.structural_num]
  change atName (S (num 0 : M)) = atName (num 1)
  unfold S
  rw [zero_add]

theorem fromTree {a b : LTF.C.Hilbert.Formula}
    (proof : Tree (.imp a b)) :
    Implies (num (toB a).code : M) (num (toB b).code) := by
  refine ⟨Syntax.code _,Syntax.code _,?_⟩
  intro p hp
  let compiled := LTF.C.Hilbert.compile proof
  have h : B.check .zf compiled.val (.imp (toB a) (toB b)) = true :=
    compiled.property
  obtain ⟨t,ht,_⟩ := Scan.appendNum hp (lift_check embedding h)
  rw [Scan.impNum] at ht
  exact ⟨t,ht⟩

theorem equivalent :
    Pad.Both (guard : M) (num (B.ArithGraph.natural (m := 1) 0).body.code) := by
  have h := fromTree (M := M) towardsFormal
  have g := fromTree (M := M) towardsOriginal
  rw [original_code,formal,roundtrip] at h g
  exact ⟨h,g⟩

end LTF.B.FromTape.Natural
