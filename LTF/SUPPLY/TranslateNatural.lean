import LTF.SUPPLY.TranslateMatrix
import LTF.H6.InfiniteWitness
import LTF.H6.Minimal

/-!
# Positive natural guards for arbitrary internal numerals

A missing numeral in an inductive set has a least missing internal
index. Its zero or successor case gives a selected counterexample
to one of the two closure conditions. The index is an element of
the PA model, with no restriction to standard numerals.
-/
namespace LTF.SUPPLY.TranslateNatural
open LTF.A.Model LTF.H6
open LTF.H6.History (beta)
open LTF.H6.Binders (Pos)
open LTF.H6.Diagonal (atom Lookup)
open LTF.H6.Choice (chart negCode)
open LTF.H6.Tower (names selector)
open LTF.H6.BoolSigns (iffCode disjCode)
open LTF.I.Translate.Internal

variable {M : Type} [Ops M] [IsPA M]
variable {h e k i j s : M}

private def emptyCode : M :=
  atom 4 (num 7) (negCode (atom 1 (num 7) (num 4)))

private def successorCode : M :=
  atom 4 (num 7)
    (iffCode (atom 1 (num 7) (num 5))
      (disjCode (atom 1 (num 7) (num 4)) (atom 0 (num 7) (num 4))))

private def baseCode : M :=
  atom 4 (num 4) (atom 3 emptyCode (atom 1 (num 4) (num 3)))

private def stepCode : M :=
  atom 4 (num 4) (atom 3 (atom 1 (num 4) (num 3))
    (atom 4 (num 5) (atom 3 successorCode (atom 1 (num 5) (num 3)))))

private def naturalCode : M :=
  atom 4 (num 3) (atom 3 baseCode (atom 3 stepCode (atom 1 (num 0) (num 3))))

private theorem distinct {i j : Nat} (different : i ≠ j) :
    (num i : M) ≠ num j := fun eq => different (num_inj.mp eq)

private def encoded : B.Fm → M
  | .eq i j => atom 0 (num i) (num j)
  | .mem i j => atom 1 (num i) (num j)
  | .neg a => negCode (encoded a)
  | .imp a b => atom 3 (encoded a) (encoded b)
  | .all i a => atom 4 (num i) (encoded a)

/-- Keep the enormous numeral code symbolic. Only its constructor
equations are transported through the PA numeral interpretation. -/
private theorem encodedCode (a : B.Fm) : (num a.code : M) = encoded a := by
  induction a with
  | eq i j => exact Readback.binary 0 i j
  | mem i j => exact Readback.binary 1 i j
  | neg a ih =>
    rw [B.Fm.code,Readback.unary,ih]
    rfl
  | imp a b ih jh =>
    rw [B.Fm.code,Readback.binary,ih,jh]
    rfl
  | all i a ih =>
    rw [B.Fm.code,Readback.binary,ih]
    rfl

private theorem label :
    (num (B.ArithGraph.natural (m := 1) 0).body.code : M) = naturalCode := by
  have eq : (B.ArithGraph.natural (m := 1) 0).body = B.X.natFm 0 :=
    (B.Fm.subCA_eq_sub (B.Fm.safe_self 0 _)).trans (B.Fm.sub_self 0 _)
  calc
    (num (B.ArithGraph.natural (m := 1) 0).body.code : M) =
        encoded (B.ArithGraph.natural (m := 1) 0).body := encodedCode _
    _ = encoded (B.X.natFm 0) := congrArg encoded eq
    _ = naturalCode := rfl

private theorem betaLE (bound : le j k) : le (beta j) (beta k) := by
  rw [beta,beta,Names.numeral_label,Names.numeral_label]
  exact mul_le_mul_left (add_le_add_right (mul_le_mul_left bound (num 2)) (num 1))
    (pow (num 2) (num 0))

private theorem selectedBelow (b v : M) (bound : le j k)
    (current : Lookup e i (beta k)) :
    chart selector v b e (beta j) := by
  have chosen := (Tower.eligible v b e (beta k)).mp
    (Tower.available v b e i (beta k) current)
  exact (Tower.eligible v b e (beta j)).mpr
    ⟨lt_of_le_of_lt (betaLE bound) chosen.1,fun _ _ => Names.finite_dom _ _⟩

private theorem missingDef (s : M) : Definable (fun j => ¬ Names.mem (beta j) s) := by
  have dm := FiniteGraph.memDef (M := M)
  unfold beta Names.ord pair S
  definable

private theorem emptyPositive (zero : Lookup e (num 4) (beta (num 0))) :
    Free.Positive (names h) (chart selector) emptyCode e := by
  apply Free.genAt
  intro x _ u next
  apply Free.Intro.negate
  have old := next.1.2 (num 4) (distinct (by decide : 4 ≠ 7)) _ zero
  exact (Free.membership next.1.1 old).2.mpr (History.empty x)

private theorem successorPositive
    (left : Lookup e (num 4) (beta j)) (right : Lookup e (num 5) (beta (S j))) :
    Free.Positive (names h) (chart selector) successorCode e := by
  apply Free.genAt
  intro x _ u next
  have oldLeft := next.1.2 (num 4) (distinct (by decide : 4 ≠ 7)) _ left
  have oldRight := next.1.2 (num 5) (distinct (by decide : 5 ≠ 7)) _ right
  apply Free.ofChoice
  exact ((BoolSigns.memRealized next.1.1 oldRight).iff
    ((BoolSigns.memRealized next.1.1 oldLeft).disj
      (BoolSigns.eqRealized next.1.1 oldLeft))).yes (History.successor j x)

private theorem negativeBase (set : Lookup e (num 3) s)
    (missing : ¬ Names.mem (beta (num 0)) s) :
    Free.Negative (names h) (chart selector) baseCode e := by
  obtain ⟨u,next⟩ := Choice.nextExists e (num 4) (beta (num 0))
  apply Free.negativeAll (D := names h) (W := chart selector)
    (Names.finite_dom (num 0) h)
    (Free.Infinity.zeroAllowed (num 4) _ e) next
  apply Free.Intro.denyImp (emptyPositive (h := h) next.1.1)
  exact (Free.membership next.1.1
    (next.1.2 (num 3) (distinct (by decide : 3 ≠ 4)) _ set)).2.mpr missing

private theorem negativeStep (current : Lookup e (num 0) (beta k))
    (set : Lookup e (num 3) s) (bound : le j k)
    (before : Names.mem (beta j) s) (missing : ¬ Names.mem (beta (S j)) s) :
    Free.Negative (names h) (chart selector) stepCode e := by
  obtain ⟨u,first⟩ := Choice.nextExists e (num 4) (beta j)
  apply Free.negativeAll (D := names h) (W := chart selector)
    (Names.finite_dom j h)
    (selectedBelow _ (num 4) bound current) first
  have setFirst := first.1.2 (num 3) (distinct (by decide : 3 ≠ 4)) _ set
  apply Free.Intro.denyImp ((Free.membership first.1.1 setFirst).1.mpr before)
  obtain ⟨v,second⟩ := Choice.nextExists u (num 5) (beta (S j))
  apply Free.negativeAll (D := names h) (W := chart selector)
    (Names.finite_dom (S j) h)
    (Free.Infinity.nextAllowed (num 5) _ first.1.1) second
  have left := second.1.2 (num 4) (distinct (by decide : 4 ≠ 5)) _ first.1.1
  have setSecond := second.1.2 (num 3) (distinct (by decide : 3 ≠ 5)) _ setFirst
  apply Free.Intro.denyImp (successorPositive (h := h) left second.1.1)
  exact (Free.membership second.1.1 setSecond).2.mpr missing

/-- The finite compiler template holds positively at every internal numeral. -/
theorem template (current : Lookup e (num 0) (beta k)) :
    Free.Positive (names h) (chart selector)
      (num (B.ArithGraph.natural (m := 1) 0).body.code) e := by
  rw [label]
  apply Free.genAt
  intro s _ u next
  have current' := next.1.2 (num 0) (distinct (by decide : 0 ≠ 3)) _ current
  by_cases member : Names.mem (beta k) s
  · exact Free.Intro.right (Free.Intro.right
      ((Free.membership current' next.1.1).1.mpr member))
  · obtain ⟨n,missing,first⟩ := Names.least (missingDef s) k member
    have bound : le n k := le_of_not_lt (fun before => first k before member)
    rcases zero_or_succ n with rfl|⟨j,rfl⟩
    · exact Free.Intro.left (negativeBase next.1.1 missing)
    · have old : Names.mem (beta j) s :=
        Classical.byContradiction (first j (lt_succ_self j))
      have small : le j k := le_trans (le_of_lt (lt_succ_self j)) bound
      exact Free.Intro.right (Free.Intro.left (negativeStep current' next.1.1 small old missing))

/-- Localization uses the numeral already present at the high input slot. -/
theorem positive (d i : M) (current : Lookup e (high d) (beta i)) :
    Pos (natural (high d)) e := by
  obtain ⟨u,next⟩ := Choice.nextExists e (num 0) (beta i)
  apply Free.Intro.witness (D := names (num 0)) (W := chart selector)
    (Names.finite_dom i (num 0))
    (Tower.available _ _ e (high d) (beta i) current) next
  apply Free.Intro.both
  · have old := next.1.2 (high d) (TranslatePositive.high_ne_low d 0 (by decide)) _ current
    exact (Free.equality next.1.1 old).1.mpr rfl
  · exact template next.1.1

theorem guards (d : M) : TranslateMatrix.NaturalPositive d :=
  fun _ i _ current => positive d i current

#print axioms template
#print axioms positive
#print axioms guards
end LTF.SUPPLY.TranslateNatural
