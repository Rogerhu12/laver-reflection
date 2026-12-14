import LTF.L1.ZF
import LTF.H6.Generalize
import LTF.H6.Scope
import LTF.H6.Connectives
import LTF.H6.Extensional

/-! Constructing finite sets inside the actual common-choice reading.
The existential witnesses, all updates and all mask signs are supplied
in each PA model, including for nonstandard variable indices. -/
namespace LTF.H6.Literal
open Laver.Arith LTF.A.Model
open Tower (names selector genAt)
open LTF.L1.ZFStep (literal LiteralCase)
set_option maxRecDepth 4096
open Choice (chart negCode Positive)
open Diagonal (Lookup atom)
open BoolSigns
variable {M : Type} [Ops M] [IsPA M] {i j k l : M}

def emptyCode (k l : M) :=
  existsCode k (atom 4 l (negCode (atom 1 l k)))

def pairBody (i j k l : M) :=
  iffCode (atom 1 l k) (disjCode (atom 0 l i) (atom 0 l j))

def pairCode (i j k l : M) :=
  atom 4 i (atom 4 j (existsCode k (atom 4 l (pairBody i j k l))))

private theorem emptyLabel : Names.ord (num 0) (num 0) = (num 1 : M) := by
  rw [Names.numeral_label,pair,pow_zero,one_mul,S,mul_zero,zero_add]

private theorem eligibleZero (i y e : M) : chart selector i y e (num 1) := by
  apply (Tower.eligible _ _ _ _).mpr
  refine ⟨lt_trans ?_ (Tower.lt_lim _),fun h _ => Assignment.defaultDomain h⟩
  rw [numeral 0]
  exact succ_lt_succ (zero_lt_succ _)

theorem empty (h : M) (ne : k ≠ l) :
    Choice.Valid (names h) (chart selector) (emptyCode k l) := by
  intro e _
  obtain ⟨v,hv⟩ := Choice.nextExists e k (num 1)
  unfold emptyCode
  apply witness (D := names h) (W := chart selector) (Assignment.defaultDomain h) (eligibleZero k _ e) hv
  apply genAt
  intro x _ u hu
  have kx := hu.1.2 k ne (num 1) hv.1.1
  apply (memRealized hu.1.1 kx).neg.yes
  rw [← emptyLabel]
  exact Names.zeroEmpty _

private theorem pairRoot (h : M)
    (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (e x y : M) (a : Lookup e i x) (b : Lookup e j y)
    (dx : Names.domain x h) (dy : Names.domain y h) :
    Positive (names h) (chart selector) (existsCode k (atom 4 l (pairBody i j k l))) e := by
  obtain ⟨r,w,pr⟩ := Scope.pairSelected k (negCode (atom 4 l (pairBody i j k l))) a b
  obtain ⟨v,hv⟩ := Choice.nextExists e k r
  apply witness (D := names h) (W := chart selector) (pr.2 h dx dy) w hv
  apply genAt
  intro z _ u hu
  have hx := hu.1.2 i il x (hv.1.2 i ik x a)
  have hy := hu.1.2 j jl y (hv.1.2 j jk y b)
  have hr := hu.1.2 k kl r hv.1.1
  have hz := hu.1.1
  unfold pairBody
  exact ((memRealized hz hr).iff ((eqRealized hz hx).disj (eqRealized hz hy))).yes (pr.1 z)

theorem pairing (h : M) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    Choice.Valid (names h) (chart selector) (pairCode i j k l) := by
  intro e _
  unfold pairCode
  apply genAt
  intro x dx v hv
  apply genAt
  intro y dy u hu
  exact pairRoot h ik il jk jl kl u x y (hu.1.2 i ij x hv.1.1) hu.1.1 dx dy

/-- Symbolic expansion by constructor. Keeping the variable indices
open avoids evaluating closed natural powers in the coding function. -/
def emptyFormula (i j : Nat) :=
  B.ZFHelpers.exF i (.all j (.neg (.mem j i)))

def pairFormula (i j k l : Nat) : B.Fm :=
  .all i (.all j (B.ZFHelpers.exF k (.all l (B.ZFHelpers.iffF
    (.mem l k) (B.ZFHelpers.orF (.eq l i) (.eq l j))))))

theorem emptyRaw (i j : Nat) :
    (num (emptyFormula i j).code : M) = emptyCode (num i) (num j) := by
  simp only [emptyFormula,B.ZFHelpers.exF,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

theorem pairRaw (i j k l : Nat) :
    (num (pairFormula i j k l).code : M) = pairCode (num i) (num j) (num k) (num l) := by
  simp only [pairFormula,B.ZFHelpers.exF,B.ZFHelpers.iffF,B.ZFHelpers.andF,
    B.ZFHelpers.orF,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
  <;> rfl

theorem emptyLabelCode :
    (num (B.ZAx.empty.form.code) : M) = emptyCode (num 0) (num 7) := by
  have e : B.ZAx.empty.form = emptyFormula 0 7 := rfl
  exact (congrArg (fun a : B.Fm => (num a.code : M)) e).trans (emptyRaw 0 7)

theorem pairLabelCode :
    (num (B.ZAx.pair.form.code) : M) = pairCode (num 0) (num 1) (num 2) (num 3) := by
  have e : B.ZAx.pair.form = pairFormula 0 1 2 3 := rfl
  exact (congrArg (fun a : B.Fm => (num a.code : M)) e).trans (pairRaw 0 1 2 3)

private theorem distinct {a b : Nat} (ne : a ≠ b) : (num a : M) ≠ num b :=
  fun h => ne (num_inj.mp h)

theorem validEmpty (h : M) :
    Choice.Valid (names h) (chart selector) (num B.ZAx.empty.form.code) := by
  rw [emptyLabelCode]
  exact empty h (distinct (by decide))

theorem validPair (h : M) :
    Choice.Valid (names h) (chart selector) (num B.ZAx.pair.form.code) := by
  rw [pairLabelCode]
  apply pairing h <;> exact distinct (by decide)

theorem emptyPA {n : Nat} (h : Term n) :
    Proof [] (Choice.validF selector h (.num B.ZAx.empty.form.code)) := by
  apply I.consequence
  intro A o a ρ _
  rw [Choice.sat_valid]
  exact validEmpty _

theorem pairPA {n : Nat} (h : Term n) :
    Proof [] (Choice.validF selector h (.num B.ZAx.pair.form.code)) := by
  apply I.consequence
  intro A o a ρ _
  rw [Choice.sat_valid]
  exact validPair _

variable (r : I.Lines.Reading) (hr : r.truth = Tower.bottom selector)

private theorem readAt (z : B.ZAx) (σ : Fin 7 → M) (hc : σ 0 = num z.form.code)
    (good : Choice.Valid (names (num 0 : M)) (chart selector) (num z.form.code)) :
    sat σ (Tower.bottom selector) := by
  rw [Tower.bottom,Choice.holdsAt]
  change Choice.Valid (names (num 0)) (chart selector) (σ 0)
  rw [hc]
  exact good

include hr in
theorem emptyCase : LiteralCase r .empty := by
  unfold LiteralCase
  apply I.consequence
  intro A o a σ ctx
  have hx : sat σ (literal .empty) := ctx _ (.head _)
  have hc : σ 1 = num B.ZAx.empty.form.code := ((sat_and ..).mp hx).2
  rw [hr,Form.lift,sat_sub,F.Internal.skip,sat_sub]
  exact readAt .empty _ hc (validEmpty _)

include hr in
theorem pairCase : LiteralCase r .pair := by
  unfold LiteralCase
  apply I.consequence
  intro A o a σ ctx
  have hx : sat σ (literal .pair) := ctx _ (.head _)
  have hc : σ 1 = num B.ZAx.pair.form.code := ((sat_and ..).mp hx).2
  rw [hr,Form.lift,sat_sub,F.Internal.skip,sat_sub]
  exact readAt .pair _ hc (validPair _)

#print axioms emptyPA
#print axioms pairPA
#print axioms emptyCase
#print axioms pairCase
end LTF.H6.Literal
