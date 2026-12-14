import LTF.RULES.Undecided
import LTF.RULES.Leaves
import LTF.H6.FreeBoundary
import LTF.H6.FreeUpdate
import LTF.B.Equations

/-!
# A raw distribution instance outside the current Free interpretation

The fresh variable is checked on the actual formula, and the original
raw logical checker accepts the line.  The failure uses the actual
Tower selector in every PA model.  It is independent of a selected
trial and does not assert that Pieces.Origin is false: that sequent
also carries the accepted-instance and failed-trial context.
-/
namespace LTF.RULES.Dist
open Laver.Arith LTF.A.Model
open LTF.H6
open Diagonal (atom)
open Choice (chart)
open Tower (names selector)

def source : B.Fm := KFailure.denial 4

def formula : B.Fm :=
  .imp (.all 6 (.imp source source)) (.imp source (.all 6 source))

def tape : B.Tape := B.single (.dist 6 source source) formula

theorem fresh : source.free 6 = false := by decide

theorem checked (t : B.Theory) : B.check t tape formula = true :=
  B.single_correct rfl

theorem raw :
    B.Raw.logical.run (B.cons (B.Origin.dist 6 source source).code formula.code) = 1 := by
  apply (B.Raw.logical_iff _ _).mpr
  exact ⟨.dist 6 source source,formula,rfl,rfl,rfl,by intro z; simp⟩

variable {M : Type} [Ops M] [IsPA M]

private def family (n : Nat) : B.Fm :=
  .imp (.all 6 (.imp (KFailure.denial n) (KFailure.denial n)))
    (.imp (KFailure.denial n) (.all 6 (KFailure.denial n)))

/-- Keep the path depth symbolic while translating its code. -/
private theorem familyCode (n : Nat) :
    (num (family n).code : M) =
      atom 3 (atom 4 (num 6) (atom 3 (Paths.denial n) (Paths.denial n)))
        (atom 3 (Paths.denial n) (atom 4 (num 6) (Paths.denial n))) := by
  simp only [family,KFailure.denial,B.Fm.code,B.node,B.encList,
    id_eq,B.HeadCheck.numCons,KFailure.pathCode]
  <;> rfl

theorem formulaCode :
    (num formula.code : M) =
      atom 3 (atom 4 (num 6) (atom 3 (Paths.denial 4) (Paths.denial 4)))
        (atom 3 (Paths.denial 4) (atom 4 (num 6) (Paths.denial 4))) := by
  rw [show formula = family 4 from rfl]
  exact familyCode 4

theorem actual :
    ¬ Free.Valid (names (num 0 : M)) (chart selector) (num formula.code) := by
  rw [formulaCode]
  intro good
  obtain ⟨x,dx,nonord,large⟩ := Chains.large (KFailure.body 4 : M)
  let e := pair x (num 0)
  let a : M := Paths.denial 4
  have env : Assignment.Admissible (names (num 0)) e := Paths.base dx
  have signs := Paths.noSigns4 dx nonord large
  have noAll : ¬ Free.Positive (names (num 0)) (chart selector) (atom 4 (num 6) a) e := by
    intro yes
    obtain ⟨z,hz⟩ := Diagonal.existsLookup e (num 6)
    exact signs.1 (Free.instantiate yes (env _ _ hz) ⟨hz,fun _ _ _ h => h⟩)
  have different : a ≠ atom 4 (num 6) a := by
    intro eq
    have small := Choice.rightSmall 4 (num 6) a
    rw [← eq] at small
    exact lt_irrefl _ small
  have leftLeaf : Free.Leaf a := ⟨num 1,KFailure.body 4,.inr (.inr rfl)⟩
  have rightLeaf : Free.Leaf (atom 4 (num 6) a) := ⟨num 6,a,.inr (.inr rfl)⟩
  have impossible := Leaves.noImp leftLeaf rightLeaf different signs.2 noAll
  exact impossible (Free.mpAt ((Free.generalIdentity (num 6) a) e env) (good e env))

theorem counterexamplePA :
    Proof [] (.neg (Free.validF selector (.num 0 : Term 0) (.num formula.code))) := by
  apply I.consequence
  intro N ops pa ρ _
  rw [sat,Free.sat_valid]
  exact actual

theorem oneLine :
    PA (B.prfAt (.num (B.tapeCode tape)) (.num formula.code)) := by
  apply (B.prf_ground _ _).mpr
  rw [B.Prf_TE,B.Prf_code]
  exact checked _

theorem checkedFailure : PA (.and
    (B.prfAt (.num (B.tapeCode tape)) (.num formula.code))
    (.neg (Free.validF selector (.num 0) (.num formula.code)))) :=
  .pair oneLine counterexamplePA

#print axioms fresh
#print axioms checked
#print axioms raw
#print axioms actual
#print axioms counterexamplePA
#print axioms checkedFailure
end LTF.RULES.Dist
