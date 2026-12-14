import LTF.RULES.InstFailure
import LTF.RULES.LocalPaths
import LTF.RULES.Undecided

/-! No fixed number of cap iterations repairs arbitrary self-instantiation.
The argument reads the two rejected universals in one original mask;
it does not require persistence of the alternative selector. -/
namespace LTF.RULES.BoundedInst
open Laver.Arith LTF.A.Model
open LTF.H6
open Diagonal (atom Lookup)
open Choice (Choices chart)
open Tower (names cap lim)

def depth (m : Nat) := m + m + 3
def length (m : Nat) := depth m + depth m
def source (m : Nat) : B.Fm := KFailure.denial (length m)
def formula (m : Nat) : B.Fm := InstFailure.family (length m)
def tape (m : Nat) : B.Tape := B.single (.inst 1 1 (source m)) (formula m)

theorem checked (t : B.Theory) (m : Nat) :
    B.check t (tape m) (formula m) = true := by
  apply B.single_correct
  simp [B.Origin.read,formula,source,InstFailure.family]

theorem oneLine (m : Nat) :
    PA (B.prfAt (.num (B.tapeCode (tape m))) (.num (formula m).code)) := by
  apply (B.prf_ground _ _).mpr
  rw [B.Prf_TE,B.Prf_code]
  exact checked _ m

variable {M : Type} [Ops M] [IsPA M]
variable {W : Choices M} {x : M}

def denial (m : Nat) : M := atom 4 (num 1) (KFailure.body (length m))

theorem formulaCode (m : Nat) :
    (num (formula m).code : M) =
      atom 3 (atom 4 (num 1) (denial m)) (denial m) :=
  InstFailure.familyCode (length m)

theorem budgetLe (n : Nat) (z : M) : le z (Chains.budget n z) := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact le_trans ih (.inl (Tower.lt_cap _))

theorem budgetMono (n : Nat) {a b : M} (h : le a b) :
    le (Chains.budget n a) (Chains.budget n b) := by
  induction n with
  | zero => exact h
  | succ n ih => exact Copy.capMono ih

theorem budgetAdd (m n : Nat) (z : M) :
    Chains.budget m (Chains.budget n z) = Chains.budget (m+n) z := by
  induction m with
  | zero => simp only [Chains.budget,Nat.zero_add]
  | succ m ih =>
    simpa only [Chains.budget,Nat.succ_add] using congrArg (cap (M := M)) ih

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

theorem noPositive (m : Nat) (below : LocalPaths.Below W)
    (dx : Names.domain x (num 0)) (non : Chains.NonOrd x) :
    ¬ Free.Positive (names (num 0)) W (denial m) (pair x (num 0)) := by
  intro pos
  obtain ⟨z,dz,route⟩ := Chains.witness (length m) dx
  obtain ⟨v,next⟩ := Choice.nextExists (pair x (num 0)) (num 1) z
  have neg : Free.Negative (names (num 0)) W
      (KFailure.path (length m) (num 1)) v :=
    Free.negativeOfNeg (Free.positiveInstance pos dz next)
  have old : Lookup v (num 0) x :=
    next.1.2 _ zero_ne_one _ (Assignment.first _ _)
  exact Free.exclude (LocalPaths.supply below (length m) old next.1.1 non dz route) neg

theorem noNegativeOuter (m : Nat) (bounded : KFailure.Bounded m W)
    (non : Chains.NonOrd x) (large : lt (denial m : M) x) :
    ¬ Free.Negative (names (num 0)) W
      (atom 4 (num 1) (denial m)) (pair x (num 0)) := by
  intro no
  obtain ⟨p,s,mask,force⟩ := no (num 0)
  have outerHit := Free.forceNeg mask ⟨num 1,denial m,.inr (.inr rfl)⟩ force
  obtain ⟨t,_,selected,v,next,child⟩ :=
    ((mask _ _ (.inr outerHit)).2.2 _ _ rfl).2 outerHit
  have innerHit := Free.forceNeg mask
    ⟨num 1,KFailure.body (length m),.inr (.inr rfl)⟩ child
  obtain ⟨z,dz,inner,w,step,last⟩ :=
    ((mask _ _ (.inr innerHit)).2.2 _ _ rfl).2 innerHit
  let Z : M := S (S (add (pair x (num 0)) (denial m)))
  let B : M := Chains.budget m Z
  have xZ : lt x Z :=
    lt_trans (fst_lt_pair _ _) (lt_trans
      (lt_of_le_of_lt (le_add_right _ _) (lt_succ_self _)) (lt_succ_self _))
  have xB : lt x B := lt_of_lt_of_le xZ (budgetLe m Z)
  have tB : lt t B := bounded _ _ _ _ selected
  have zeroB : lt (num 0 : M) B :=
    lt_of_lt_of_le (zero_lt_succ _) (budgetLe m Z)
  have innerCode : lt (KFailure.body (length m) : M) (denial m) :=
    Choice.rightSmall 4 (num 1) _
  have cB : lt (KFailure.body (length m) : M) B :=
    lt_trans innerCode (lt_trans large xB)
  have tailBound : lt (pair t (num 0)) (cap B) := pairBelow tB zeroB
  have wholeBound : lt (pair x (pair t (num 0))) (lim B) :=
    pairBelow (lt_trans xB (Tower.lt_cap _)) tailBound
  have least : le v (pair x (pair t (num 0))) :=
    le_of_not_lt (fun low => next.2 _ low (updateOne x t))
  have vBound : lt v (lim B) := lt_of_le_of_lt least wholeBound
  have cBound : lt (KFailure.body (length m) : M) (lim B) :=
    lt_trans cB (Tower.lt_lim _)
  have sum : lt (S (S (add v (KFailure.body (length m))))) (cap (lim B)) :=
    sumBelow vBound cBound
  have limit : le (Chains.budget m (S (S (add v (KFailure.body (length m))))))
      (Chains.budget m (cap (lim B))) := budgetMono m (le_of_lt sum)
  have zBound : lt z (Chains.budget m (cap (lim B))) :=
    lt_of_lt_of_le (bounded _ _ _ _ inner) limit
  have levels : Chains.budget m (cap (lim B)) = Chains.budget (depth m) Z := by
    change Chains.budget m (Chains.budget 3 (Chains.budget m Z)) = _
    rw [budgetAdd,budgetAdd]
    congr 1
    unfold depth
    omega
  rw [levels] at zBound
  have oldV : Lookup v (num 0) x :=
    next.1.2 _ zero_ne_one _ (Assignment.first _ _)
  have oldW : Lookup w (num 0) x := step.1.2 _ zero_ne_one _ oldV
  have path := LocalPaths.negFalse mask last
  have route := LocalPaths.read mask (length m) oldW step.1.1 path
  have beyond := Chains.outgrows (depth m) (denial m) non dz route large
  exact lt_asymm zBound beyond

theorem fails (m : Nat) (bounded : KFailure.Bounded m W)
    (below : LocalPaths.Below W) :
    ¬ Free.Valid (names (num 0 : M)) W (num (formula m).code) := by
  rw [formulaCode]
  intro valid
  obtain ⟨x,dx,non,large⟩ := Chains.large (denial m : M)
  have ne : atom 4 (num 1 : M) (denial m) ≠ denial m := by
    intro eq
    have small := Choice.rightSmall 4 (num 1 : M) (denial m)
    rw [eq] at small
    exact lt_irrefl _ small
  exact Leaves.noImp ⟨_,_,.inr (.inr rfl)⟩ ⟨_,_,.inr (.inr rfl)⟩ ne
    (noNegativeOuter m bounded non large) (noPositive m below dx non)
    (valid (pair x (num 0)) (Paths.base dx))

theorem actual :
    ¬ Free.Valid (names (num 0 : M)) (chart Tower.selector) (num (formula 2).code) :=
  fails 2 (fun i c e x h => ((Tower.eligible i c e x).mp h).1) LocalPaths.actualBelow

theorem counterexamplePA :
    PA (.neg (Free.validF Tower.selector (.num 0) (.num (formula 2).code))) := by
  apply I.consequence
  intro A ops pa ρ _
  rw [sat,Free.sat_valid]
  exact actual

theorem checkedFailure :
    PA (.and (B.prfAt (.num (B.tapeCode (tape 2))) (.num (formula 2).code))
      (.neg (Free.validF Tower.selector (.num 0) (.num (formula 2).code)))) :=
  .pair (oneLine 2) counterexamplePA

#print axioms fails
#print axioms checkedFailure
end LTF.RULES.BoundedInst
