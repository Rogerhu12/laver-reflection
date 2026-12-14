import LTF.H6.PieceEnd
import LTF.H6.Bridge
import LTF.H6.Elimination
import LTF.H6.Members
import LTF.H6.Quantifiers
import LTF.H6.FreeLogic
import LTF.H6.FreeConservative
import LTF.H6.FreeBoundary
import LTF.H6.FreeUpdate
import LTF.H6.NaturalRead
import LTF.H6.RankFinite
import LTF.H6.RankTest
import LTF.H6.TablePA
import LTF.H6.AllWidths
import LTF.H6.NormOpen
import LTF.H6.SubstLogic

/-! The checker and the reading are applied to the identical conclusion.
There is no trial premise on any one-line regression. -/
namespace LTF.H6.Audit
open Laver.Arith LTF.A.Model
open LTF.D.Internal.Supply (hide)

def reads (o : B.Origin) (p : B.Fm) : Form 0 :=
  .and (B.prfAt (.num (B.tapeCode (B.single o p))) (.num p.code))
    (Free.validF Tower.selector (.num 0) (.num p.code))

theorem single (o : B.Origin) (p : B.Fm) (ck : o.read B.TE = some p)
    (v : PA (Free.validF Tower.selector (.num 0) (.num p.code))) : PA (reads o p) := by
  refine Proof.pair ?_ v
  apply (B.prf_ground _ _).mpr
  rw [B.Prf_TE,B.Prf_code]
  exact B.single_correct ck

theorem diagonal (x : Nat) : PA (reads (.refl x) (.eq x x)) := by
  apply single _ _ rfl
  apply I.consequence
  intro M _ _ ρ _
  simp only [Free.sat_valid,val,B.Fm.code,Readback.binary]
  exact Free.ofValid (Choice.reflexive _)

def axiomRead (z : B.ZAx) := reads (.zf z) z.form

theorem literals : PA (.and (axiomRead .ext) (.and (axiomRead .empty)
    (.and (axiomRead .pair) (.and (axiomRead .infinity) (axiomRead .foundation))))) :=
  .pair (single (.zf .ext) _ rfl Free.extensionalPA)
    (.pair (single (.zf .empty) _ rfl (Free.emptyPA _))
      (.pair (single (.zf .pair) _ rfl (Free.pairPA _))
        (.pair (single (.zf .infinity) _ rfl (Free.infinityPA _))
          (single (.zf .foundation) _ rfl Free.foundationPA))))

/-- Same eight slots, no failed trial and no query hypothesis. -/
theorem common : Proof [] (.and a.represented
    (.and (Free.strictSigned Tower.selector I.Lines.Reading.height)
      (.and (hide 8 6 Joint.fields)
        (.and (G.Derivation.backward r.level) (Rank.finiteAt (.var 0)))))) :=
  .pair (Adjacent.represented stage _)
    (.pair (Free.strictSignedPA _ _) (.pair Joint.joint
      (.pair Free.allLevels (Rank.finitePA _))))

example : Proof [] ((F.Internal.skip r.truth).inst
    (B.Internal.nodeT 0 [.var 0,.var 0])) := equality
example : Proof (Pieces.qualified) Route.Observed := Pieces.observed
example : Proof (Pieces.selected) (G.Derivation.backward Pieces.atHeight) := Pieces.back
example : Proof (Time.selected r) (G.Derivation.backward r.level) := backAt

#print axioms common
#print axioms diagonal
#print axioms literals
#print axioms Free.repaired
#print axioms Binders.numeralPA
#print axioms Pieces.lower
end LTF.H6.Audit
