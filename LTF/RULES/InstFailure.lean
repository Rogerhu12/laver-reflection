import LTF.RULES.Paths
import LTF.RULES.Leaves
import LTF.H6.FreeUpdate

/-! A standard checked self-instantiation whose original Free reading
fails at the actual height-zero selector. This is a statement about
Good; it does not assert satisfiability of the H6 trial context. -/
namespace LTF.RULES.InstFailure
open Laver.Arith LTF.A.Model
open LTF.H6
open Diagonal (atom Lookup)
open Choice (chart)
open Tower (names selector cap lim)

def family (n : Nat) : B.Fm :=
  .imp (.all 1 (KFailure.denial n)) (KFailure.denial n)

def formula : B.Fm := family 14

def tape : B.Tape := B.single (.inst 1 1 (KFailure.denial 14)) formula

theorem checked (t : B.Theory) : B.check t tape formula = true := by
  apply B.single_correct
  simp [B.Origin.read,formula,family]

theorem oneLine :
    PA (B.prfAt (.num (B.tapeCode tape)) (.num formula.code)) := by
  apply (B.prf_ground _ _).mpr
  rw [B.Prf_TE,B.Prf_code]
  exact checked _

variable {M : Type} [Ops M] [IsPA M]
variable {x t v w c : M}

def denial : M := atom 4 (num 1) (KFailure.body 14)

theorem familyCode (n : Nat) :
    (num (family n).code : M) =
      atom 3 (atom 4 (num 1) (atom 4 (num 1) (KFailure.body n)))
        (atom 4 (num 1) (KFailure.body n)) := by
  simp only [family,KFailure.denial,B.Fm.code,B.node,B.encList,id_eq,
    B.HeadCheck.numCons,KFailure.pathCode]
  rfl

theorem formulaCode :
    (num formula.code : M) = atom 3 (atom 4 (num 1) denial) denial :=
  familyCode 14

private theorem zero_ne_one : (num 0 : M) ≠ num 1 :=
  fun h => Nat.zero_ne_one (num_inj.mp h)

private theorem pairBelow {a b z : M} (ha : lt a z) (hb : lt b z) :
    lt (pair a b) (cap z) := by
  have up : lt z (S (mul (num 2) (pow (num 2) z))) :=
    lt_trans (lt_of_lt_of_le (lt_two_pow_self z)
      (le_mul_of_pos_left zero_lt_two _)) (lt_succ_self _)
  exact pair_lt_pair (lt_trans ha up)
    (lt_trans hb (lt_trans (lt_succ_self _) (lt_succ_self _)))

private theorem sumBelow {a b z : M} (ha : lt a z) (hb : lt b z) :
    lt (S (S (add a b))) (cap z) := by
  have sum : lt (add a b) (mul (num 2) z) := by
    rw [two_mul]
    exact lt_trans (add_lt_add_right ha _) (add_lt_add_left hb _)
  have up : le (S (S (add a b))) (S (mul (num 2) z)) :=
    add_le_add_right (succ_le_of_lt sum) _
  have strict : lt (S (mul (num 2) z))
      (S (mul (num 2) (pow (num 2) z))) :=
    succ_lt_succ (mul_lt_mul_of_pos_left (lt_two_pow_self z) zero_lt_two)
  exact lt_trans (lt_of_le_of_lt up strict) (fst_lt_pair _ _)

private theorem updateOne (x t : M) :
    Assignment.Change (pair x (num 0)) (num 1) t
      (pair x (pair t (num 0))) := by
  constructor
  · rw [numeral 0]
    exact (Assignment.tail _ _ _ _).mpr (Assignment.first _ _)
  · intro j ne y hy
    rcases zero_or_succ j with rfl | ⟨j,rfl⟩
    · rw [Diagonal.unique hy (Assignment.first _ _)]
      exact Assignment.first _ _
    · have old := (Assignment.tail _ _ _ _).mp hy
      rw [Diagonal.unique old (Assignment.nilValue j)]
      apply (Assignment.tail _ _ _ _).mpr
      rcases zero_or_succ j with rfl | ⟨j,rfl⟩
      · exact (ne (numeral 0).symm).elim
      · exact (Assignment.tail _ _ _ _).mpr (Assignment.nilValue _)

private theorem base (dx : Names.domain x (num 0)) :
    Assignment.Admissible (names (num 0)) (pair x (num 0)) := by
  intro i y hy
  rcases zero_or_succ i with rfl | ⟨i,rfl⟩
  · rw [Diagonal.unique hy (Assignment.first _ _)]
    exact dx
  · rw [Assignment.tail] at hy
    rw [Diagonal.unique hy (Assignment.nilValue _)]
    exact Assignment.defaultDomain _

theorem noPositive (dx : Names.domain x (num 0)) (non : Chains.NonOrd x) :
    ¬ Free.Positive (names (num 0)) (chart selector) denial (pair x (num 0)) := by
  intro pos
  obtain ⟨z,dz,route⟩ := Chains.witness 14 dx
  obtain ⟨v,next⟩ := Choice.nextExists (pair x (num 0)) (num 1) z
  have neg : Free.Negative (names (num 0)) (chart selector)
      (KFailure.path 14 (num 1)) v :=
    Free.negativeOfNeg (Free.positiveInstance pos dz next)
  have old : Lookup v (num 0) x :=
    next.1.2 _ zero_ne_one _ (Assignment.first _ _)
  exact Free.exclude (Paths.supply 14 old next.1.1 non dz route) neg

theorem noNegativeOuter (non : Chains.NonOrd x) (large : lt (denial : M) x) :
    ¬ Free.Negative (names (num 0)) (chart selector)
      (atom 4 (num 1) denial) (pair x (num 0)) := by
  intro neg
  obtain ⟨t,_,sel,v,next,child⟩ := Free.selectorCounter neg
  obtain ⟨z,dz,inner,w,step,last⟩ := Free.selectorCounter child
  let Z : M := S (S (add (pair x (num 0)) denial))
  let B : M := lim Z
  have xZ : lt x Z :=
    lt_trans (fst_lt_pair _ _) (lt_trans
      (lt_of_le_of_lt (le_add_right _ _) (lt_succ_self _)) (lt_succ_self _))
  have xB : lt x B := lt_trans xZ (Tower.lt_lim _)
  have tB : lt t B := ((Tower.eligible _ _ _ _).mp sel).1
  have zeroB : lt (num 0 : M) B :=
    lt_trans (zero_lt_succ _) (Tower.lt_lim Z)
  have innerCode : lt (KFailure.body 14 : M) denial :=
    Choice.rightSmall 4 (num 1) _
  have cB : lt (KFailure.body 14 : M) B :=
    lt_trans innerCode (lt_trans large xB)
  have tailBound : lt (pair t (num 0)) (cap B) := pairBelow tB zeroB
  have wholeBound : lt (pair x (pair t (num 0))) (lim B) :=
    pairBelow (lt_trans xB (Tower.lt_cap _)) tailBound
  have least : le v (pair x (pair t (num 0))) :=
    le_of_not_lt (fun low => next.2 _ low (updateOne x t))
  have vBound : lt v (lim B) := lt_of_le_of_lt least wholeBound
  have cBound : lt (KFailure.body 14 : M) (lim B) :=
    lt_trans cB (Tower.lt_lim _)
  have sum : lt (S (S (add v (KFailure.body 14)))) (cap (lim B)) :=
    sumBelow vBound cBound
  have limit : le (lim (S (S (add v (KFailure.body 14)))))
      (lim (cap (lim B))) :=
    Copy.capMono (Copy.capMono (le_of_lt sum))
  have zBound : lt z (lim (cap (lim B))) :=
    lt_of_lt_of_le ((Tower.eligible _ _ _ _).mp inner).1 limit
  have oldV : Lookup v (num 0) x :=
    next.1.2 _ zero_ne_one _ (Assignment.first _ _)
  have oldW : Lookup w (num 0) x := step.1.2 _ zero_ne_one _ oldV
  have path : Free.Positive (names (num 0)) (chart selector)
      (KFailure.path 14 (num 1)) w := Free.positiveOfNeg last
  have route := Paths.read 14 oldW step.1.1 path
  have beyond := Chains.outgrows 7 denial non dz route large
  change lt (lim (cap (lim B))) z at beyond
  exact lt_asymm zBound beyond

theorem fails :
    ¬ Free.Valid (names (num 0 : M)) (chart selector) (num formula.code) := by
  rw [formulaCode]
  intro valid
  obtain ⟨x,dx,non,large⟩ := Chains.large (denial : M)
  have ne : atom 4 (num 1 : M) denial ≠ denial := by
    intro eq
    have small := Choice.rightSmall 4 (num 1 : M) denial
    rw [eq] at small
    exact lt_irrefl _ small
  exact Leaves.noImp ⟨_,_,.inr (.inr rfl)⟩ ⟨_,_,.inr (.inr rfl)⟩ ne
    (noNegativeOuter non large) (noPositive dx non)
    (valid (pair x (num 0)) (base dx))

theorem counterexamplePA :
    Proof [] (.neg (Free.validF selector (.num 0 : Term 0) (.num formula.code))) := by
  apply I.consequence
  intro A ops pa ρ _
  rw [sat,Free.sat_valid]
  exact fails

theorem checkedFailure :
    PA (.and (B.prfAt (.num (B.tapeCode tape)) (.num formula.code))
      (.neg (Free.validF selector (.num 0) (.num formula.code)))) :=
  .pair oneLine counterexamplePA

#print axioms checkedFailure
end LTF.RULES.InstFailure
