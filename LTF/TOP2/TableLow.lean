import LTF.TOP2.TableBound
import LTF.TOP2.LanguageCuts
import LTF.TOP2.LanguageAssignments

/-!
# Satisfaction at each limit and bounds for the source witnesses

Each limit supplies the pair bound for its own satisfaction relation.
Two such limits use a common syntax at the same internal width.

When the source level belongs to the target level, the language, the
source satisfaction set and the set of all source assignments belong
to that same target. The bound is uniform in the assignment.
-/
namespace LTF.TOP2
open LTF.B.ArithGraph (Pair InOmega)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Rank (Stage SubsetOf)
variable {α : Type} {r : α → α → Prop} {A D F S V W l t n : α}

/-- The carrier itself bounds the ordered pairs needed for its own
table. The separated table is an ambient subset of the carrier. -/
theorem Table.boxAtLimit (lim : G.Limit r t) (stage : Stage r t W)
    (hn : InOmega r n) (lang : Language r n F)
    (pairs : ∀ x y, ∃ w, Pair r w x y)
    (sep : B.Valid r (B.ZAx.sep Assignments.rangeMatrix.body).form) :
    Table.Box r n W F W := by
  have bound := rankBound lim stage
  have codes := lang.2 W (bound.generated hn)
  intro p s hp hs
  obtain ⟨w,pair⟩ := pairs p s
  have inside := Assignments.inLimit lim stage hn hs sep
  exact ⟨w,bound.pair (codes p hp) inside pair,pair⟩

/-- The language is given, so only the range test and five table cuts
are used in constructing this particular satisfaction set. -/
theorem fullTableAtLimitOfTests (lim : G.Limit r t) (stage : Stage r t W)
    (hn : InOmega r n) (lang : Language r n F)
    (pairs : ∀ x y, ∃ w, Pair r w x y) (sep : TableSeparation r) :
    ∃ S, FullTable r n W F S :=
  fullTableOfBox lang (Table.boxAtLimit lim stage hn lang pairs sep.range) (sep.cuts n W F)

theorem fullTableAtLimit (lim : G.Limit r t) (stage : Stage r t W)
    (hn : InOmega r n) (lang : Language r n F)
    (pairs : ∀ x y, ∃ w, Pair r w x y) (sep : ∀ p, B.Valid r (B.ZAx.sep p).form) :
    ∃ S, FullTable r n W F S :=
  fullTableAtLimitOfTests lim stage hn lang pairs (TableSeparation.ofAll sep)

/-- The existing insertion cut constructs each required ordered pair
inside this limit. Its components are the formula and its assignment. -/
theorem Table.boxOfTests (lim : G.Limit r t) (stage : Stage r t W)
    (hn : InOmega r n) (lang : Language r n F) (sep : TableSeparation r) :
    Table.Box r n W F W := by
  have codes := lang.2 W ((rankBound lim stage).generated hn)
  intro p s hp hs
  exact sep.pairs lim stage (codes p hp) (Assignments.inLimit lim stage hn hs sep.range)

/-- Seven fixed separation matrices suffice for both tables. The two
carriers share the same language and internal width. Each supplies
its own bound, independently of the order of their indices. -/
theorem tablesOfTests (left : G.Limit r l) (src : Stage r l V)
    (right : G.Limit r t) (tgt : Stage r t W) (hn : InOmega r n)
    (sep : TableSeparation r) :
    ∃ F S T, Language r n F ∧ FullTable r n V F S ∧ FullTable r n W F T := by
  obtain ⟨F,lang⟩ := languageOfSeparation left src hn sep.language
  obtain ⟨S,source⟩ := fullTableOfBox lang
    (Table.boxOfTests left src hn lang sep) (sep.cuts n V F)
  obtain ⟨T,target⟩ := fullTableOfBox lang
    (Table.boxOfTests right tgt hn lang sep) (sep.cuts n W F)
  exact ⟨F,S,T,lang,source,target⟩

/-- The version for an ambient relation with a global pairing operation. -/
theorem tablesAtLimitsOfTests (left : G.Limit r l) (src : Stage r l V)
    (right : G.Limit r t) (tgt : Stage r t W) (hn : InOmega r n)
    (pairs : ∀ x y, ∃ w, Pair r w x y) (sep : TableSeparation r) :
    ∃ F S T, Language r n F ∧ FullTable r n V F S ∧ FullTable r n W F T := by
  obtain ⟨F,lang⟩ := languageOfSeparation left src hn sep.language
  obtain ⟨S,source⟩ := fullTableAtLimitOfTests left src hn lang pairs sep
  obtain ⟨T,target⟩ := fullTableAtLimitOfTests right tgt hn lang pairs sep
  exact ⟨F,S,T,lang,source,target⟩

theorem tablesAtLimits (left : G.Limit r l) (src : Stage r l V)
    (right : G.Limit r t) (tgt : Stage r t W) (hn : InOmega r n)
    (pairs : ∀ x y, ∃ w, Pair r w x y) (sep : ∀ p, B.Valid r (B.ZAx.sep p).form) :
    ∃ F S T, Language r n F ∧ FullTable r n V F S ∧ FullTable r n W F T :=
  tablesAtLimitsOfTests left src right tgt hn pairs (TableSeparation.ofAll sep)

theorem RankBound.containSubset {B : α} (bound : RankBound r A)
    (hb : r B A) (sub : SubsetOf r D B) : r D A := by
  obtain ⟨C,_,tr,bc,_,put⟩ := bound.common B B hb hb
  exact put D (fun z hz => tr B bc z (sub z hz))

theorem Language.inStage (lang : Language r n F) (closed : Generated r n V)
    (bound : RankBound r W) (hv : r V W) : r F W :=
  bound.containSubset hv (lang.2 V closed)

/-- A closed assignment row is a subset of a single earlier level,
even when its members have unbounded codes in the underlying arithmetic. -/
theorem assignmentRowInStage (lim : G.Limit r t) (stage : Stage r t W)
    (hn : r n W) (hv : r V W) (row : ∀ s, r s D ↔ Maps r s n V) : r D W := by
  obtain ⟨C,hc,allMaps⟩ := assignmentBoundInStage lim stage hn hv
  exact (rankBound lim stage).containSubset hc (fun s hs => allMaps s ((row s).mp hs))

/-- This uses only the pair-domain conjunct of the literal table test.
A bound on each entry separately would not establish membership of S. -/
theorem TableDomain.inStage (dom : TableDomain r n V F S)
    (lim : G.Limit r t) (stage : Stage r t W)
    (hn : r n W) (hv : r V W) (hf : r F W) : r S W := by
  obtain ⟨C,hc,allMaps⟩ := assignmentBoundInStage lim stage hn hv
  obtain ⟨P,B,hb,box,subsets⟩ := pairBoundInStage lim stage hf hc
  apply (rankBound lim stage).closed B hb S
  apply subsets S
  intro w hw
  obtain ⟨p,s,hp,hs,pair⟩ := dom w hw
  exact box p s hp (allMaps s hs) w pair

/-- Every simultaneous choice with the required tests fits in W.
In particular a downstream choice of transported tuple cannot affect
the bound on any of the three witnesses. -/
theorem sourceWithinTarget (left : G.Limit r l) (src : Stage r l V)
    (right : G.Limit r t) (tgt : Stage r t W) (inside : r V W)
    (hn : InOmega r n) (lang : Language r n F) (table : FullTable r n V F S)
    (row : ∀ s, r s D ↔ Maps r s n V) : r F W ∧ r S W ∧ r D W := by
  have lower := rankBound left src
  have upper := rankBound right tgt
  have nw := upper.natural hn
  have fw := lang.inStage (lower.generated hn) upper inside
  exact ⟨fw,TableDomain.inStage table.1 right tgt nw inside fw,
    assignmentRowInStage right tgt nw inside row⟩

/-- Choose the three objects simultaneously by literal separation.
Only the two given rank histories are used. S interprets V, and no
assumption puts the target satisfaction set inside its own carrier. -/
theorem lowSourceOfStage (left : G.Limit r l) (src : Stage r l V)
    (right : G.Limit r t) (tgt : Stage r t W) (inside : r V W)
    (hn : InOmega r n) (pairs : ∀ x y, ∃ w, Pair r w x y)
    (sep : ∀ p, B.Valid r (B.ZAx.sep p).form) :
    ∃ F S D, r F W ∧ r S W ∧ r D W ∧ Language r n F ∧ FullTable r n V F S ∧
      ∀ s, r s D ↔ Maps r s n V := by
  obtain ⟨F,lang⟩ := languageOfSeparation left src hn (sep languageMatrix.body)
  have box := Table.boxOfStage right tgt hn inside lang pairs
  obtain ⟨S,table⟩ := fullTableOfSeparation lang box sep
  obtain ⟨C,_,allMaps⟩ := assignmentBoundInStage right tgt ((rankBound right tgt).natural hn) inside
  obtain ⟨D,cut⟩ := mapsSliceOfSeparation
    (sep (B.EmbeddingFormula.mapsTo (m := 3) 0 1 2).body) n V C
  have row (s : α) : r s D ↔ Maps r s n V :=
    (cut s).trans ⟨And.right,fun h => ⟨allMaps s h,h⟩⟩
  obtain ⟨fw,sw,dw⟩ := sourceWithinTarget left src right tgt inside hn lang table row
  exact ⟨F,S,D,fw,sw,dw,lang,table,row⟩

/-- A single power set of W bounds all formula codes and both kinds
of assignment. Its pair box is chosen once, independently of the width.
No power set of a separate tuple box is required. -/
theorem tablesOfTargetPower {P : α} (lim : G.Limit r t) (stage : Stage r t W)
    (sub : SubsetOf r V W) (hn : InOmega r n) (rows : G.Rows r)
    (power : Assignments.Power r W P) (sep : ∀ p, B.Valid r (B.ZAx.sep p).form) :
    ∃ F S T, Language r n F ∧ FullTable r n V F S ∧ FullTable r n W F T := by
  obtain ⟨C,box⟩ := rows.box P
  obtain ⟨F,lang⟩ := languageOfSeparation lim stage hn (sep languageMatrix.body)
  have rank := rankBound lim stage
  have names := rank.closed n (rank.natural hn)
  have codes (p : α) (hp : r p F) : r p P :=
    (power p).mpr (rank.closed p (lang.2 W (rank.generated hn) p hp))
  have table (X : α) (below : SubsetOf r X W) : ∃ S, FullTable r n X F S := by
    have pairs : Assignments.PairBox r n X W :=
      fun i y hi hy _ pair => rank.pair (names i hi) (below y hy) pair
    have small : Table.Box r n X F C := fun p s hp hs =>
      box p s (codes p hp) ((power s).mpr (Assignments.subset_of_maps pairs hs))
    exact fullTableOfSeparation lang small sep
  obtain ⟨S,src⟩ := table V sub
  obtain ⟨T,tgt⟩ := table W (fun _ h => h)
  exact ⟨F,S,T,lang,src,tgt⟩

#print axioms Table.boxOfTests
#print axioms tablesOfTests
#print axioms Table.boxAtLimit
#print axioms fullTableAtLimitOfTests
#print axioms tablesAtLimitsOfTests
#print axioms fullTableAtLimit
#print axioms tablesAtLimits
#print axioms tablesOfTargetPower
#print axioms TableDomain.inStage
#print axioms sourceWithinTarget
#print axioms lowSourceOfStage
end LTF.TOP2
