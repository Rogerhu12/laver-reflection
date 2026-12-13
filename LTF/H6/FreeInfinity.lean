import LTF.H6.InfiniteWitness
import LTF.H6.FreeTower
import LTF.L1.ZF

/-! The checker's own axiom of infinity at every internal height. -/
namespace LTF.H6.Free
open Laver.Arith LTF.A.Model
open Tower (names selector)
open Choice (chart)
open LTF.L1.ZFStep (LiteralCase literal)
variable {M : Type} [Ops M] [IsPA M]

namespace Infinity
open LTF.B.ZFHelpers (andF iffF orF exF)

def formula (i j k l : Nat) : B.Fm :=
  exF i (andF
    (exF j (andF (.all l (.neg (.mem l j))) (.mem j i)))
    (.all j (.imp (.mem j i)
      (exF k (andF (.all l (iffF (.mem l k) (orF (.mem l j) (.eq l j)))) (.mem k i))))))

theorem raw (i j k l : Nat) :
    (num (formula i j k l).code : M) = code (num i) (num j) (num k) (num l) := by
  simp only [formula,exF,andF,iffF,orF,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

theorem label :
    (num B.ZAx.infinity.form.code : M) = code (num 6) (num 4) (num 5) (num 7) := by
  have e : B.ZAx.infinity.form = formula 6 4 5 7 := rfl
  exact (congrArg (fun a : B.Fm => (num a.code : M)) e).trans (raw 6 4 5 7)

end Infinity

theorem validInfinity (h : M) :
    Valid (names h) (chart selector) (num B.ZAx.infinity.form.code) := by
  rw [Infinity.label]
  have distinct {a b : Nat} (neq : a ≠ b) : (num a : M) ≠ num b :=
    fun eq => neq (num_inj.mp eq)
  apply Infinity.valid <;> exact distinct (by decide)

theorem infinityPA {n : Nat} (h : Term n) :
    Proof [] (validF selector h (.num B.ZAx.infinity.form.code)) := by
  apply I.consequence
  intro N _ _ ρ _
  rw [sat_valid]
  exact validInfinity _

theorem infinityCase (r : I.Lines.Reading) (hr : r.truth = bottom selector) :
    LiteralCase r .infinity := by
  unfold LiteralCase
  apply I.consequence
  intro N _ _ σ ctx
  have hx : sat σ (literal .infinity) := ctx _ (.head _)
  have hc : σ 1 = num B.ZAx.infinity.form.code := ((sat_and ..).mp hx).2
  rw [hr,Form.lift,sat_sub,F.Internal.skip,sat_sub,bottom,holdsAt]
  change Valid (names (num 0)) (chart selector) (σ 1)
  rw [hc]
  exact validInfinity _

#print axioms validInfinity
#print axioms infinityPA
#print axioms infinityCase
end LTF.H6.Free
