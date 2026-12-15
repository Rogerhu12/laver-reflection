import LTF.RULES.RankTailSourceDescent
import LTF.RULES.RankTailBudget

/-! Negative source signs follow from all positive source signs in
one sufficiently large actual logical table. The query bound is
constructed from this fixed Mask's codes, not before a future Mask.
The descent uses PA's definable least-degree principle. -/
namespace LTF.RULES.RankTail.SourceFailure
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart Next)
open Tower (names selector)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h b p s cut larger t tableP tableS : M}

/-- Both the original source point and the whole universal at each
selected update are present. The latter is needed for checked self. -/
def Covers (p s cut : M) :=
  (∀ c e, mark p c e ∨ mark s c e → lt (pair c e) cut) ∧
    ∀ i body e, mark s (atom 4 i body) e →
      ∀ value updated, chart selector i body e value →
        Next e i value updated → lt (pair (atom 4 i body) updated) cut

theorem Covers.grow (cover : Covers p s cut) (room : le cut larger) :
    Covers p s larger := by
  refine ⟨fun c e hit => lt_of_lt_of_le (cover.1 c e hit) room,?_⟩
  intro i body e hit value updated selected next
  exact lt_of_lt_of_le (cover.2 i body e hit value updated selected next) room

/-- This bound is uniform over all actual marked parents in the fixed
two codes and over all of their possible selector witnesses. It may
depend on those two codes; it is not a future-response bound. -/
theorem covers (p s : M) : ∃ cut, Covers p s cut := by
  let sourceCut := add p s
  obtain ⟨updates,bounded⟩ :=
    nextBoxBound sourceCut sourceCut (prefixWitnessLimit sourceCut)
  let updateCut := pair sourceCut updates
  refine ⟨add sourceCut (S updateCut),?_,?_⟩
  · intro c e hit
    exact lt_of_lt_of_le (Dependency.sourceBound hit)
      (le_add_right sourceCut (S updateCut))
  · intro i body e hit value updated selected next
    have sourcePoint : lt (pair (atom 4 i body) e) sourceCut :=
      Dependency.sourceBound (.inr hit)
    have parts := sourcePointParts sourcePoint
    have valueSmall : lt value (prefixWitnessLimit sourceCut) :=
      lt_of_lt_of_le (selectorSmall selected)
        (witnessLimitBelow (.inl parts.2.2) (.inl parts.2.1))
    have updateSmall :=
      bounded e i value updated parts.2.2 parts.1 valueSmall next
    have headSmall : lt (atom 4 i body) sourceCut :=
      lt_trans (fst_lt_pair (atom 4 i body) e) sourcePoint
    have point : lt (pair (atom 4 i body) updated) updateCut :=
      pair_lt_pair headSmall updateSmall
    exact lt_trans point
      (lt_of_lt_of_le (lt_succ_self updateCut)
        (le_add_left sourceCut (S updateCut)))

def PositiveSigns (h p t : M) :=
  ∀ c e, Assignment.Admissible (names h) e → mark p c e → mark t c e

def NegativeSigns (h s t : M) :=
  ∀ c e, Assignment.Admissible (names h) e → mark s c e → ¬ mark t c e

def NegativeFailure (h s t degree : M) :=
  ∃ c e, mark s c e ∧ mark t c e ∧
    Assignment.Admissible (names h) e ∧ Degree c degree

theorem negativeFailureDefined (h s t : M) :
    Definable (NegativeFailure h s t) := by
  unfold Definable NegativeFailure
  apply dp_ex
  apply dp_ex
  exact dp_and (dp_mark (dt_const s) (dt_var 1) (dt_var 0))
    (dp_and (dp_mark (dt_const t) (dt_var 1) (dt_var 0))
      (dp_and (SelfInner.admittedDef (dt_const h) (dt_var 0))
        (app₂ KeyDegree.defined (dt_var 1) (dt_var 2))))

/-- No satisfaction predicate or external induction on degrees is
used. A least failed negative source has a strictly smaller failed
source in the same table. Atomic failures and positive failures are
excluded by the actual premises, so leastness is contradicted. -/
theorem negativeSigns
    (source : Mask h b p s) (cover : Covers p s cut)
    (logical : GlobalFiniteTable h tableP tableS cut t)
    (atoms : Coded.TableAtoms h cut t)
    (positive : PositiveSigns h p t) : NegativeSigns h s t := by
  intro c e admitted marked readTrue
  obtain ⟨initialDegree,initialRank⟩ := KeyDegree.total c
  have initial : NegativeFailure h s t initialDegree :=
    ⟨c,e,marked,readTrue,admitted,initialRank⟩
  obtain ⟨degree,⟨rootCode,rootEnv,negative,yes,typed,rank⟩,least⟩ :=
    Names.least (negativeFailureDefined h s t) initialDegree initial
  have lost : Lost p s t rootCode rootEnv := .inr ⟨negative,yes⟩
  have point := cover.1 rootCode rootEnv (.inr negative)
  obtain ⟨i,body,equal⟩ := lost.universal source atoms typed point
  subst rootCode
  obtain ⟨value,updated,j,a,childDegree,domain,selected,next,
      childRank,lower,childPoint,childLost,edge⟩ :=
    negativeAt source negative rank typed logical atoms point
      (fun value updated selected next =>
        cover.2 i body rootEnv negative value updated selected next) yes
  have childTyped := Assignment.preserves typed domain next.1
  rcases childLost with childPositive | childNegative
  · exact childPositive.2
      (positive (atom 4 j a) updated childTyped childPositive.1)
  · exact least childDegree lower
      ⟨atom 4 j a,updated,childNegative.1,childNegative.2,childTyped,childRank⟩

/-- The real cut is selected from the fixed supports before the
table, atomic interpretation, or positive-sign proof is supplied. -/
theorem prepared (p s : M) :
    ∃ cut, Covers p s cut ∧
      ∀ h b tableP tableS t : M, Mask h b p s →
        GlobalFiniteTable h tableP tableS cut t →
        Coded.TableAtoms h cut t → PositiveSigns h p t →
        NegativeSigns h s t := by
  obtain ⟨cut,cover⟩ := covers p s
  exact ⟨cut,cover,fun _ _ _ _ _ source logical atoms positive =>
    negativeSigns source cover logical atoms positive⟩

/-- The same pair table and the same local projections now satisfy
both original supports. No output table or source is changed. -/
theorem restore
    (source : Mask h b p s) (cover : Covers p s cut)
    (logical : GlobalFiniteTable h tableP tableS cut t)
    (atoms : Coded.TableAtoms h cut t)
    (positive : PositiveSigns h p t) :
    GlobalFiniteTable h p s cut t := by
  have negative := negativeSigns source cover logical atoms positive
  refine ⟨?_,logical.2⟩
  intro c e admitted small
  obtain ⟨row,actual,matching⟩ := logical.1 c e admitted small
  refine ⟨row,⟨⟨actual.1.1,?_⟩,actual.2⟩,matching⟩
  intro d lower
  exact ⟨fun yes => (matching d lower).mpr (positive d e admitted yes),
    fun no yes => negative d e admitted no ((matching d lower).mp yes)⟩

/-- When every negative marker has an admitted environment, the
admissibility filter can be discharged at the actual marker. -/
theorem allNegative
    (source : Mask h b p s) (cover : Covers p s cut)
    (logical : GlobalFiniteTable h tableP tableS cut t)
    (atoms : Coded.TableAtoms h cut t)
    (positive : PositiveSigns h p t)
    (typed : ∀ c e, mark s c e → Assignment.Admissible (names h) e) :
    ∀ c e, mark s c e → ¬ mark t c e :=
  fun c e hit => negativeSigns source cover logical atoms positive c e (typed c e hit) hit

#print axioms covers
#print axioms negativeFailureDefined
#print axioms negativeSigns
#print axioms prepared
#print axioms restore
#print axioms allNegative
end LTF.RULES.RankTail.SourceFailure
