import LTF.TOP2.Assignments
import LTF.TOP2.TableComprehension
import LTF.TOP2.LanguageRank

/-!
# Bounds for internal satisfaction and uniqueness of the result

An enclosing limit stage gives a pair bound by the actual hierarchy
equations. An alternative for a carrier with no specified larger rank
uses the power set of a bound on its assignment graphs. Both routes
construct the same table when the ambient relation is extensional.
-/
namespace LTF.TOP2
open LTF.B.ArithGraph (Entry Pair Doubleton InOmega)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Rank (Stage SubsetOf)
variable {α : Type} {r : α → α → Prop} {l A n V F S T s : α}

/-- One bound for all ordered pairs and a further bound for every
subset of that pair bound. Both are obtained by climbing the original
hierarchy above a single common lower stage. -/
theorem pairBoundInStage (lim : G.Limit r l) (stage : Stage r l A)
    (hn : r n A) (hv : r V A) :
    ∃ P B, r B A ∧ Assignments.PairBox r n V P ∧ ∀ s, SubsetOf r s P → r s B := by
  obtain ⟨M,hm,closed,nm,vm,_⟩ := (rankBound lim stage).common n V hn hv
  obtain ⟨D,H,succ,fn,last,rules⟩ := stage
  obtain ⟨j,B,hj,eb,sub⟩ := (rules l A last M).mp hm
  obtain ⟨k,hk,jk⟩ := lim.2.2 j hj
  obtain ⟨u,hu,ku⟩ := lim.2.2 k hk
  obtain ⟨v,hv',uv⟩ := lim.2.2 u hu
  obtain ⟨C,ec,_⟩ := fn.2 k ((succ k).mpr (.inl hk))
  obtain ⟨P,ep,_⟩ := fn.2 u ((succ u).mpr (.inl hu))
  obtain ⟨R,er,_⟩ := fn.2 v ((succ v).mpr (.inl hv'))
  have two {x y d : α} (hx : r x B) (hy : r y B) (hd : Doubleton r d x y) :
      r d C := by
    apply (rules k C ec d).mpr
    refine ⟨j,B,jk,eb,?_⟩
    intro z hz
    rcases (hd z).mp hz with e|e
    · exact e.symm ▸ hx
    · exact e.symm ▸ hy
  refine ⟨P,R,(rules l A last R).mpr ⟨v,R,hv',er,fun _ h => h⟩,?_,
    fun s hs => (rules v R er s).mpr ⟨u,P,uv,ep,hs⟩⟩
  intro i x hi hx w pair
  have ib := sub i (closed n nm i hi)
  have xb := sub x (closed V vm x hx)
  obtain ⟨a,b,ha,hb,hw⟩ := pair
  have ac := two ib ib ha
  have bc := two ib xb hb
  apply (rules u P ep w).mpr
  refine ⟨k,C,ku,ec,?_⟩
  intro z hz
  rcases (hw z).mp hz with e|e
  · exact e.symm ▸ ac
  · exact e.symm ▸ bc

/-- The bound is chosen once, before the assignment. -/
theorem assignmentBoundInStage (lim : G.Limit r l) (stage : Stage r l A)
    (hn : r n A) (hv : r V A) : ∃ B, r B A ∧ ∀ s, Maps r s n V → r s B := by
  obtain ⟨P,B,hb,box,allSubsets⟩ := pairBoundInStage lim stage hn hv
  exact ⟨B,hb,fun s hs => allSubsets s (Assignments.subset_of_maps box hs)⟩

theorem assignmentsInStage (lim : G.Limit r l) (stage : Stage r l A)
    (hn : r n A) (hv : r V A) (maps : Maps r s n V) : r s A := by
  obtain ⟨B,hb,bound⟩ := assignmentBoundInStage lim stage hn hv
  exact (rankBound lim stage).closed B hb s (bound s maps)

/-- The common syntax and all assignments fit in the same ambient
rank. The bound itself can serve as the set cut by separation. -/
theorem Table.boxOfStage (lim : G.Limit r l) (stage : Stage r l A)
    (hn : InOmega r n) (hv : r V A) (lang : Language r n F)
    (pairs : ∀ x y, ∃ w, Pair r w x y) : Table.Box r n V F A := by
  have bound := rankBound lim stage
  intro p s hp hs
  have pa := lang.2 A (bound.generated hn) p hp
  have sa := assignmentsInStage lim stage (bound.natural hn) hv hs
  obtain ⟨w,hw⟩ := pairs p s
  exact ⟨w,bound.pair pa sa hw,hw⟩

theorem fullTableOfStage (lim : G.Limit r l) (stage : Stage r l A)
    (hn : InOmega r n) (hv : r V A) (lang : Language r n F)
    (pairs : ∀ x y, ∃ w, Pair r w x y) (comp : G.Comprehension r) :
    ∃ S, FullTable r n V F S :=
  fullTableOfComprehension lang (Table.boxOfStage lim stage hn hv lang pairs) comp

/-- One local power suffices for the set of all assignments. -/
theorem fullTableOfPower {B P : α} (lang : Language r n F) (rows : G.Rows r)
    (box : Assignments.PairBox r n V B) (power : Assignments.Power r B P)
    (comp : G.Comprehension r) : ∃ S, FullTable r n V F S := by
  have cut := comp (fun s => Maps r s n V) (pure_maps .root (.param n) (.param V)) P
  exact fullTableOfRows lang rows (Assignments.ofPower box power cut)
    (tableCutsOfComprehension comp n V F)

theorem fullTableOfPowers (lang : Language r n F) (ext : Update.SetExt r)
    (rows : G.Rows r) (powers : ∀ B, G.Row r (fun s => SubsetOf r s B))
    (comp : G.Comprehension r) (V : α) : ∃ S, FullTable r n V F S := by
  have cut := comp (fun s => Maps r s n V) (pure_maps .root (.param n) (.param V))
  exact fullTableOfRows lang rows (Assignments.ofRows ext rows powers cut)
    (tableCutsOfComprehension comp n V F)

private theorem tableIncluded (lang : Language r n F) (ext : Update.SetExt r)
    (cuts : TableCuts r n V F) (h : FullTable r n V F S) (g : FullTable r n V F T) :
    ∀ w, r w S → r w T := by
  intro w hw
  obtain ⟨p,s,_,_,pair⟩ := h.1 w hw
  obtain ⟨u,hu,other⟩ := (FullTable.entriesOfCuts lang cuts h g p s).mp ⟨w,hw,pair⟩
  exact (Update.pair_unique ext other pair) ▸ hu

/-- Extensionality identifies the actual table objects. In particular,
a shifted table that passes the literal test can replace any independently
constructed target table with the same width, carrier and language. -/
theorem FullTable.uniqueOfCuts (lang : Language r n F) (ext : Update.SetExt r)
    (cuts : TableCuts r n V F) (h : FullTable r n V F S) (g : FullTable r n V F T) :
    S = T :=
  ext (fun w => ⟨tableIncluded lang ext cuts h g w,tableIncluded lang ext cuts g h w⟩)

theorem FullTable.unique (lang : Language r n F) (ext : Update.SetExt r)
    (comp : G.Comprehension r) (h : FullTable r n V F S) (g : FullTable r n V F T) :
    S = T :=
  FullTable.uniqueOfCuts lang ext (tableCutsOfComprehension comp n V F) h g

#print axioms assignmentsInStage
#print axioms fullTableOfStage
#print axioms fullTableOfPowers
#print axioms FullTable.unique
end LTF.TOP2
