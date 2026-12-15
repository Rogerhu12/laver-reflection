import LTF.RULES.DistCanonicalFailure
import LTF.B.Equations

/-! The canonical-policy regression is an actual raw distribution line. -/
namespace LTF.RULES.DistCanonicalChecked
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)

def source : B.Fm := .neg (KFailure.denial 4)

def claim : B.Fm :=
  .imp (.all 6 (.imp source source)) (.imp source (.all 6 source))

def tape : B.Tape := B.single (.dist 6 source source) claim

theorem fresh : source.free 6 = false :=
  InstNorm.denialFree 4 6 (by decide)

theorem checked (t : B.Theory) : B.check t tape claim = true :=
  B.single_correct rfl

theorem raw :
    B.Raw.logical.run (B.cons (B.Origin.dist 6 source source).code claim.code) = 1 := by
  apply (B.Raw.logical_iff _ _).mpr
  exact ⟨.dist 6 source source,claim,rfl,rfl,rfl,by intro z; simp⟩

variable {M : Type} [Ops M] [IsPA M]

private def family (n : Nat) : B.Fm :=
  .imp (.all 6 (.imp (.neg (KFailure.denial n)) (.neg (KFailure.denial n))))
    (.imp (.neg (KFailure.denial n)) (.all 6 (.neg (KFailure.denial n))))

private theorem familyCode (n : Nat) :
    (num (family n).code : M) =
      atom 3 (atom 4 (num 6) (atom 3 (negCode (Paths.denial n)) (negCode (Paths.denial n))))
        (atom 3 (negCode (Paths.denial n)) (atom 4 (num 6) (negCode (Paths.denial n)))) := by
  simp only [family,KFailure.denial,B.Fm.code,B.node,B.encList,id_eq,
    B.HeadCheck.numCons,KFailure.pathCode]
  <;> rfl

theorem claimCode : (num claim.code : M) = DistCanonicalFailure.formula := by
  rw [show claim = family 4 from rfl]
  exact familyCode 4

theorem oneLine : PA (B.prfAt (.num (B.tapeCode tape)) (.num claim.code)) := by
  apply (B.prf_ground _ _).mpr
  rw [B.Prf_TE,B.Prf_code]
  exact checked _

#print axioms fresh
#print axioms checked
#print axioms raw
#print axioms claimCode
#print axioms oneLine
end LTF.RULES.DistCanonicalChecked
