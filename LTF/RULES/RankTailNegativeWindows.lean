import LTF.RULES.RankTailNegativeFromPositive
import LTF.RULES.RankTailWindowSources

/-! Negative signs inside the existing degree windows. The plan and
the ambient query cutoff precede the Mask. Each negative descent
lands inside the child's own strict lower-degree window, so no
later support-code bound or return to a higher rank is used. -/
namespace LTF.RULES.RankTail.WindowSigns
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (chart Next)
open Tower (names selector)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h b p s seed n start plan top bottom cut t tableP tableS : M}

def Positive (h p plan top t : M) :=
  ∀ c e degree window, mark p c e →
    Assignment.Admissible (names h) e → Degree c degree →
    lt degree top → Lookup plan degree window →
    lt (pair c e) window → mark t c e

def Negative (h s plan top t : M) :=
  ∀ c e degree window, mark s c e →
    Assignment.Admissible (names h) e → Degree c degree →
    lt degree top → Lookup plan degree window →
    lt (pair c e) window → ¬ mark t c e

def Failure (h s plan top t degree : M) :=
  lt degree top ∧ ∃ c e window, mark s c e ∧ mark t c e ∧
    Assignment.Admissible (names h) e ∧ Degree c degree ∧
    Lookup plan degree window ∧ lt (pair c e) window

theorem failureDefined (h s plan top t : M) :
    Definable (Failure h s plan top t) := by
  unfold Definable Failure
  apply dp_and
  · exact dp_lt (dt_var 0) (dt_const top)
  apply dp_ex
  apply dp_ex
  apply dp_ex
  exact dp_and (dp_mark (dt_const s) (dt_var 2) (dt_var 1))
    (dp_and (dp_mark (dt_const t) (dt_var 2) (dt_var 1))
      (dp_and (SelfInner.admittedDef (dt_const h) (dt_var 1))
        (dp_and (app₂ KeyDegree.defined (dt_var 2) (dt_var 3))
          (dp_and (Assignment.dpLookup (dt_const plan) (dt_var 3) (dt_var 0))
            (dp_lt (dt_pair (dt_var 2) (dt_var 1)) (dt_var 0))))))

theorem pointInTable {c e degree window : M}
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (room : le (pair bottom bottom) cut)
    (rank : lt degree top) (read : Lookup plan degree window)
    (point : lt (pair c e) window) : lt (pair c e) cut := by
  have low : le degree n := le_trans (.inl rank) within
  have intoBottom := built.belowFirst low read first
  exact lt_of_lt_of_le
    (lt_trans (lt_of_lt_of_le point intoBottom) (fst_lt_pair bottom bottom)) room

private theorem edgeBodySmall {i body e c f : M}
    (edge : Dependency.Edge h b p s (pair (atom 4 i body) e) (pair c f)) :
    lt c (S body) := by
  obtain ⟨j,a,degree,g,value,z,d,first,second,_,_,_,_,_,small⟩ := edge
  have headEqual : atom 4 i body = atom 4 j a := (pair_inj first).1
  have bodyEqual : body = a :=
    (pair_inj (pair_inj (pair_inj headEqual).2).2).1
  have childEqual : c = d := (pair_inj second).1
  rw [childEqual,bodyEqual]
  exact small

/-- Every original source in a degree window lies below the source
bound used by the existing Cover. No Mask-code estimate is involved. -/
private theorem coverInput {c e window : M}
    (point : lt (pair c e) window) :
    lt (pair c e) (S (add seed window)) :=
  lt_trans (lt_of_lt_of_le point (le_add_left seed window)) (lt_succ_self _)

/-- The whole universal at a selected update fits in the ambient
table. Cover itself bounds the body point; its environment and the
original head code both lie below the bottom window. -/
theorem updatedHeadInTable {i body e degree window value updated : M}
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (room : le (pair bottom bottom) cut)
    (positive : lt (num 0) degree) (rank : lt degree top)
    (read : Lookup plan degree window)
    (point : lt (pair (atom 4 i body) e) window)
    (selected : chart selector i body e value)
    (next : Next e i value updated) :
    lt (pair (atom 4 i body) updated) cut := by
  have low : le degree n := le_trans (.inl rank) within
  have rootBelow := lt_of_lt_of_le point (built.belowFirst low read first)
  have rootSmall : lt (atom 4 i body) bottom :=
    lt_trans (fst_lt_pair (atom 4 i body) e) rootBelow
  have covered := built.coverBelow positive low read first
  have sourcePoint := coverInput (seed := seed) point
  have query := covered.2 i body body e e sourcePoint sourcePoint
    value selected updated updated next next
  have updateSmall : lt updated bottom :=
    lt_trans (snd_lt_pair body updated) query.2.1
  exact lt_of_lt_of_le (pair_lt_pair rootSmall updateSmall) room

/-- All relevant positive sources suffice. At a least negative
failure the actual selector response gives a lower failed source;
Cover places that source inside its own window, preserving the
predicate to which PA's least-number principle was applied. -/
theorem negatives
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (room : le (pair bottom bottom) cut)
    (source : Mask h b p s)
    (logical : GlobalFiniteTable h tableP tableS cut t)
    (atoms : Coded.TableAtoms h cut t)
    (positive : Positive h p plan top t) : Negative h s plan top t := by
  intro c e initialDegree initialWindow marked admitted initialRank
    initialBelow initialRead initialPoint readTrue
  have initial : Failure h s plan top t initialDegree :=
    ⟨initialBelow,c,e,initialWindow,marked,readTrue,admitted,
      initialRank,initialRead,initialPoint⟩
  obtain ⟨degree,⟨below,rootCode,rootEnv,window,negative,yes,typed,rank,read,point⟩,least⟩ :=
    Names.least (failureDefined h s plan top t) initialDegree initial
  have rootPoint := pointInTable built within first room below read point
  have lost : SourceFailure.Lost p s t rootCode rootEnv := .inr ⟨negative,yes⟩
  obtain ⟨i,body,equal⟩ := lost.universal source atoms typed rootPoint
  subst rootCode
  have bodyWF := NormImages.wfAll (source.formed (.inr negative))
  obtain ⟨bodyDegree,bodyRank⟩ := KeyDegree.total body
  have rankPositive : lt (num 0) degree :=
    lt_of_le_of_lt (zero_le bodyDegree) (KeyDegree.forallBody bodyWF rank bodyRank)
  obtain ⟨value,updated,j,a,childDegree,domain,selected,next,
      childRank,lower,childPoint,childLost,edge⟩ :=
    SourceFailure.negativeAt source negative rank typed logical atoms rootPoint
      (fun value updated selected next =>
        updatedHeadInTable built within first room rankPositive below
          read point selected next) yes
  have childTyped := Assignment.preserves typed domain next.1
  have childBelow : lt childDegree top := lt_trans lower below
  obtain ⟨childWindow,childRead⟩ := Diagonal.existsLookup plan childDegree
  have coverage := built.coverBelow lower (le_trans (.inl below) within) read childRead
  have sourcePoint := coverInput (seed := seed) point
  have query := coverage.2 i body body rootEnv rootEnv sourcePoint sourcePoint
    value selected updated updated next next
  have inChildWindow : lt (pair (atom 4 j a) updated) childWindow :=
    MultiArchiveMax.pointSmall (lt_succ.mp (edgeBodySmall edge)) query.2.1
  rcases childLost with childPositive | childNegative
  · exact childPositive.2
      (positive (atom 4 j a) updated childDegree childWindow
        childPositive.1 childTyped childRank childBelow childRead inChildWindow)
  · exact least childDegree lower
      ⟨childBelow,atom 4 j a,updated,childWindow,childNegative.1,
        childNegative.2,childTyped,childRank,childRead,inChildWindow⟩

/-- The result reads the existing Windows.Source relation exactly,
and transports its negative sign to any admitted same-key query in
the same coherent table. -/
theorem sourceNegative {key c e : M}
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (room : le (pair bottom bottom) cut)
    (source : Mask h b p s)
    (logical : GlobalFiniteTable h tableP tableS cut t)
    (atoms : Coded.TableAtoms h cut t)
    (positive : Positive h p plan top t)
    (seen : Windows.Source h s plan top key)
    (formed : LA2.Checker.WF c)
    (admitted : Assignment.Admissible (names h) e)
    (point : lt (pair c e) cut) (graph : Key.Graph (num 0) e c key) :
    ¬ mark t c e := by
  obtain ⟨d,f,degree,window,marked,wf,typed,rank,below,read,small,origin⟩ := seen
  have no := negatives built within first room source logical atoms positive
    d f degree window marked typed rank below read small
  have sourcePoint := pointInTable built within first room below read small
  exact fun yes => no
    ((logical.2 d f c e key sourcePoint point wf formed typed admitted origin graph).mpr yes)

/-- Positive source-key preservation implies the pointwise premise
used by the descent, with no change of source predicates or aliases. -/
theorem positiveOfSources
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (room : le (pair bottom bottom) cut)
    (source : Mask h b p s)
    (positive : ∀ key, Windows.Source h p plan top key →
      ∀ c e, LA2.Checker.WF c → Assignment.Admissible (names h) e →
        lt (pair c e) cut → Key.Graph (num 0) e c key → mark t c e) :
    Positive h p plan top t := by
  intro c e degree window marked typed rank below read small
  have wf := source.formed (.inl marked)
  obtain ⟨key,graph⟩ := Key.total e c (num 0)
  have seen := Windows.sourceAt marked wf typed rank below read small graph
  exact positive key seen c e wf typed
    (pointInTable built within first room below read small) graph

/-- The entire plan and ambient table cutoff are fixed before any
later Mask is supplied. The predicate remains the original
Windows.Source at each internal degree. -/
theorem prepare (seed n start : M) :
    ∃ plan bottom, Windows.Plan (Windows.Cover seed) n start plan ∧
      Lookup plan (num 0) bottom ∧
      ∀ h b p s top tableP tableS t : M, le top n → Mask h b p s →
        GlobalFiniteTable h tableP tableS (pair bottom bottom) t →
        Coded.TableAtoms h (pair bottom bottom) t →
        Positive h p plan top t → Negative h s plan top t := by
  obtain ⟨plan,built⟩ := Windows.build seed n start
  obtain ⟨bottom,first⟩ := Diagonal.existsLookup plan (num 0)
  exact ⟨plan,bottom,built,first,
    fun _ _ _ _ _ _ _ _ within source logical atoms positive =>
      negatives built within first (.inr rfl) source logical atoms positive⟩

#print axioms failureDefined
#print axioms updatedHeadInTable
#print axioms negatives
#print axioms sourceNegative
#print axioms positiveOfSources
#print axioms prepare
end LTF.RULES.RankTail.WindowSigns
