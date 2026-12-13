import LTF.H6.Separator
import LTF.H6.FreeRegression

/-!
# Extensionality on the bottom line

The selector supplies an actual distinguishing member in the negative
case. The positive case answers all admissible challenges. The final
literal rule is for the checker code and the partial semantics.
-/
namespace LTF.H6.Free
open Laver.Arith LTF.A.Model
open Tower (names selector)
open Choice (chart)
open Diagonal (Lookup atom)
open BoolSigns (Realizes iffCode memRealized eqRealized)
open LTF.L1.ZFStep (LiteralCase literal)
variable {M : Type} [Ops M] [IsPA M] {i j k x y e : M}

def sameMembers (i j k : M) :=
  iffCode (atom 1 k i) (atom 1 k j)

def extCode (i j k : M) :=
  atom 4 i (atom 4 j (atom 3 (atom 4 k (sameMembers i j k)) (atom 0 i j)))

private theorem compareAt {v z : M} (ik : i ≠ k) (jk : j ≠ k)
    (hx : Lookup e i x) (hy : Lookup e j y) (a : Choice.Next e k z v) :
    Realizes (names (num 0)) (chart selector) v (sameMembers i j k)
      (Names.mem z x ↔ Names.mem z y) :=
  (memRealized a.1.1 (a.1.2 i ik x hx)).iff (memRealized a.1.1 (a.1.2 j jk y hy))

private theorem universal (ik : i ≠ k) (jk : j ≠ k)
    (hx : Lookup e i x) (hy : Lookup e j y)
    (dx : Names.domain x (num 0)) (dy : Names.domain y (num 0)) :
    Realizes (names (num 0)) (chart selector) e
      (atom 4 k (sameMembers i j k)) (x = y) := by
  by_cases eq : x = y
  · refine BoolSigns.ofYes ?_ eq
    apply Tower.genAt
    intro z _ v a
    apply (compareAt ik jk hx hy a).yes
    rw [eq]
  · refine BoolSigns.ofNo ?_ eq
    obtain ⟨z,dz,allowed,bad⟩ := Separator.selected k (sameMembers i j k) hx hy dx dy eq
    obtain ⟨v,a⟩ := Choice.nextExists e k z
    exact Choice.negativeAll (D := names (num 0)) (W := chart selector)
      dz allowed a ((compareAt ik jk hx hy a).no bad)

theorem extensional (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Valid (names (num 0)) (chart selector) (extCode i j k) := by
  apply ofValid
  intro u _
  unfold extCode
  apply Tower.genAt
  intro a da v ha
  apply Tower.genAt
  intro b db w hb
  have hx := hb.1.2 i ij a ha.1.1
  have hy := hb.1.1
  exact ((universal ik jk hx hy da db).imp (eqRealized hx hy)).yes id

def extFormula (i j k : Nat) : B.Fm :=
  .all i (.all j (.imp (.all k (B.ZFHelpers.iffF (.mem k i) (.mem k j))) (.eq i j)))

theorem extRaw (i j k : Nat) :
    (num (extFormula i j k).code : M) = extCode (num i) (num j) (num k) := by
  simp only [extFormula,B.ZFHelpers.iffF,B.ZFHelpers.andF,
    B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

theorem extLabel :
    (num (B.ZAx.ext.form.code) : M) = extCode (num 0) (num 1) (num 2) := by
  have e : B.ZAx.ext.form = extFormula 0 1 2 := rfl
  exact (congrArg (fun a : B.Fm => (num a.code : M)) e).trans (extRaw 0 1 2)

theorem validExt :
    Valid (names (num 0 : M)) (chart selector) (num B.ZAx.ext.form.code) := by
  rw [extLabel]
  have distinct {a b : Nat} (neq : a ≠ b) : (num a : M) ≠ num b :=
    fun h => neq (num_inj.mp h)
  apply extensional <;> exact distinct (by decide)

theorem extensionalPA {n : Nat} :
    Proof [] (validF selector (.num 0 : Term n) (.num B.ZAx.ext.form.code)) := by
  apply I.consequence
  intro N _ _ ρ _
  rw [sat_valid]
  exact validExt

theorem extensionalCase (r : I.Lines.Reading) (hr : r.truth = bottom selector) :
    LiteralCase r .ext := by
  unfold LiteralCase
  apply I.consequence
  intro N _ _ σ ctx
  have hx : sat σ (literal .ext) := ctx _ (.head _)
  have hc : σ 1 = num B.ZAx.ext.form.code := ((sat_and ..).mp hx).2
  rw [hr,Form.lift,sat_sub,F.Internal.skip,sat_sub,bottom,holdsAt]
  change Valid (names (num 0)) (chart selector) (σ 1)
  rw [hc]
  exact validExt

#print axioms validExt
#print axioms extensionalPA
#print axioms extensionalCase
end LTF.H6.Free
