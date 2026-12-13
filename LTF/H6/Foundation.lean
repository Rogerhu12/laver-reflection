import LTF.H6.Minimal
import LTF.H6.FreeIntro
import LTF.H6.FreeAtoms
import LTF.H6.FreeTower
import LTF.L1.ZF

/-!
# Foundation for the bottom reading

On an empty row the antecedent has a negative certificate. Otherwise
the selected member and the disjointness test use the same update of
the assignment. Each challenge to that test is settled by one of the
two membership signs.
-/
namespace LTF.H6.Free
open Laver.Arith LTF.A.Model
open Tower (names selector)
open Choice (chart negCode)
open Diagonal (atom Lookup)
open BoolSigns (existsCode conjCode)
open LTF.L1.ZFStep (LiteralCase literal)
variable {M : Type} [Ops M] [IsPA M]

namespace Foundation
variable {i j k l e a : M}

def body (i j k : M) :=
  conjCode (atom 1 j i) (atom 4 k (atom 3 (atom 1 k j) (negCode (atom 1 k i))))

def code (i j k l : M) :=
  atom 4 i (atom 3 (negCode (atom 4 l (negCode (atom 1 l i)))) (existsCode j (body i j k)))

theorem chosen (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ha : Lookup e i a) (da : Names.domain a (num 0)) (ne : ∃ x, Names.mem x a) :
    Positive (names (num 0)) (chart selector) (existsCode j (body i j k)) e := by
  obtain ⟨x,dx,wx,hit,minimal⟩ := Minimal.pick j (negCode (body i j k)) ha da ne
  obtain ⟨v,hv⟩ := Choice.nextExists e j x
  have old := hv.1.2 i ij _ ha
  apply Intro.witness (D := names (num 0)) (W := chart selector) dx wx hv
  unfold body
  apply Intro.both
  · exact (membership hv.1.1 old).1.mpr hit
  · apply genAt
    intro z _ u hu
    by_cases hz : Names.mem z x
    · have original := hu.1.2 i ik _ old
      exact Intro.right (Intro.negate ((membership hu.1.1 original).2.mpr (minimal z hz)))
    · have selected := hu.1.2 j jk _ hv.1.1
      exact Intro.left ((membership hu.1.1 selected).2.mpr hz)

theorem valid (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) :
    Valid (names (num 0)) (chart selector) (code i j k l) := by
  intro u _
  unfold code
  apply genAt
  intro x dx v hv
  by_cases ne : ∃ z, Names.mem z x
  · exact Intro.right (chosen ij ik jk hv.1.1 dx ne)
  · apply Intro.left
    apply Intro.deny
    apply genAt
    intro z _ w hw
    have original := hw.1.2 i il _ hv.1.1
    exact Intro.negate ((membership hw.1.1 original).2.mpr (fun hz => ne ⟨z,hz⟩))

def formula (i j k l : Nat) : B.Fm :=
  .all i (.imp (.neg (.all l (.neg (.mem l i))))
    (B.ZFHelpers.exF j (B.ZFHelpers.andF (.mem j i)
      (.all k (.imp (.mem k j) (.neg (.mem k i)))))))

theorem raw (i j k l : Nat) :
    (num (formula i j k l).code : M) = code (num i) (num j) (num k) (num l) := by
  simp only [formula,B.ZFHelpers.exF,B.ZFHelpers.andF,B.Fm.code,
    B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

theorem label :
    (num B.ZAx.foundation.form.code : M) = code (num 0) (num 1) (num 2) (num 7) := by
  have e : B.ZAx.foundation.form = formula 0 1 2 7 := rfl
  exact (congrArg (fun a : B.Fm => (num a.code : M)) e).trans (raw 0 1 2 7)
end Foundation

theorem validFoundation :
    Valid (names (num 0 : M)) (chart selector) (num B.ZAx.foundation.form.code) := by
  rw [Foundation.label]
  have distinct {a b : Nat} (neq : a ≠ b) : (num a : M) ≠ num b :=
    fun eq => neq (num_inj.mp eq)
  apply Foundation.valid <;> exact distinct (by decide)

theorem foundationPA {n : Nat} :
    Proof [] (validF Tower.selector (.num 0 : Term n) (.num B.ZAx.foundation.form.code)) := by
  apply I.consequence
  intro N _ _ ρ _
  rw [sat_valid]
  exact validFoundation

theorem foundationCase (r : I.Lines.Reading) (hr : r.truth = bottom selector) :
    LiteralCase r .foundation := by
  unfold LiteralCase
  apply I.consequence
  intro N _ _ σ ctx
  have hx : sat σ (literal .foundation) := ctx _ (.head _)
  have hc : σ 1 = num B.ZAx.foundation.form.code := ((sat_and ..).mp hx).2
  rw [hr,Form.lift,sat_sub,F.Internal.skip,sat_sub,bottom,holdsAt]
  change Valid (names (num 0)) (chart selector) (σ 1)
  rw [hc]
  exact validFoundation

#print axioms validFoundation
#print axioms foundationPA
#print axioms foundationCase
end LTF.H6.Free
