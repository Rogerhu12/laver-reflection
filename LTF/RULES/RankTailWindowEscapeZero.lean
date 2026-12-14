import LTF.RULES.RankTailWindowEscape
import LTF.H6.Domain

/-! At height zero the domain premise already persists to every
height. Selector failure therefore has only its numeric component.
The actual counter remains the one supplied by the negative source;
no new small witness or completion is inferred. -/
namespace LTF.RULES.RankTail.LocalObstruction.Window
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next chart)
open Tower (names selector)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {p s plan top bound z raised chosen b i a e value : M}

/-- The all-height condition follows from the same actual bottom
domain certificate, independently of the environment. -/
theorem selectorAtZero (domain : names (num 0) value) :
    chart selector i a e value ↔ lt value (Tower.lim (S (S (add e a)))) := by
  constructor
  · intro allowed
    exact ((Tower.eligible i a e value).mp allowed).1
  · intro small
    exact (Tower.eligible i a e value).mpr
      ⟨small,fun height _ => Names.mono domain (zero_le height)⟩

theorem selectorGapAtZero (domain : names (num 0) value)
    (denied : ¬ chart selector i a e value) :
    le (Tower.lim (S (S (add e a)))) value :=
  le_of_not_lt (fun small => denied ((selectorAtZero domain).mpr small))

/-- The real remaining counter lies in a precise arithmetic
interval. It is below the already fixed bottom window, but above
the selector bound of every small anchor in the major window. -/
theorem First.numericCounter
    {seed n start bottom i a d key targetKey : M}
    (first : First (edited (num 0) p plan top raised chosen z) (num 0) plan top)
    (candidate : Coded.Candidate (num 0) p s plan top bound z)
    (source : Mask (num 0) b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom) (large : le bottom b)
    (selected : Truncate.Universal chosen)
    (safe : ¬ Windows.Source (num 0) s plan top chosen)
    (wa : WF a) (wd : WF d) (fresh : Absent i a)
    (rank : Degree (atom 4 i (atom 3 a d)) first.degree)
    (rowPoint : lt (pair (DistGeneral.code i a d) first.env) first.window)
    (head : Key.Graph (num 0) first.env (atom 4 i (atom 3 a d)) key)
    (positive : Windows.Source (num 0) p plan top key)
    (condition : Truncate.Read (edited (num 0) p plan top raised chosen z) a first.env)
    (target : Key.Graph (num 0) first.env (atom 4 i d) targetKey)
    (negative : Windows.Source (num 0) s plan top targetKey) :
    ∃ value updated, names (num 0) value ∧ lt value bottom ∧
      Next first.env i value updated ∧
      ¬ Truncate.Read (edited (num 0) p plan top raised chosen z) d updated ∧
      le (Tower.lim (S (S (add first.env d)))) value ∧
      ∀ anchorBody anchorEnv,
        lt (pair (atom 4 i anchorBody) anchorEnv) first.window →
        le (Tower.lim (S (S (add anchorEnv anchorBody)))) value := by
  obtain ⟨value,updated,domain,small,next,denied,outside⟩ :=
    first.selectorCounter candidate source built within atBottom large selected safe
      wa wd fresh rank rowPoint head positive condition target negative
  have numeric : ∀ anchorBody anchorEnv,
      lt (pair (atom 4 i anchorBody) anchorEnv) first.window →
      le (Tower.lim (S (S (add anchorEnv anchorBody)))) value :=
    fun anchorBody anchorEnv point =>
      selectorGapAtZero domain (outside anchorBody anchorEnv point)
  have smaller : lt (atom 4 i d) (DistGeneral.code i a d) :=
    lt_trans (Choice.rightSmall 3 a (atom 4 i d))
      (Choice.rightSmall 3 (atom 4 i (atom 3 a d)) (atom 3 a (atom 4 i d)))
  have point := MultiArchiveMax.pointSmall (.inl smaller) rowPoint
  exact ⟨value,updated,domain,small,next,denied,numeric d first.env point,numeric⟩

#print axioms selectorAtZero
#print axioms selectorGapAtZero
#print axioms First.numericCounter
end LTF.RULES.RankTail.LocalObstruction.Window
