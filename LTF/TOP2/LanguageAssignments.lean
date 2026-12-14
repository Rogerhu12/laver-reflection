import LTF.TOP2.LanguageCuts
import LTF.TOP2.TableBound

/-!
# Assignments into a limit rank belong to that rank

For a fixed assignment s, separate the indices at which a single
element of the limit contains all values used so far. The cut is
inductive, including at indices outside the domain of s. Applying
the internal width test gives a bound for the entire range of s.

Each limit rank can therefore bound its own table. Source and target
do not need an additional power set, a higher stage, or an action
preserving a truth test to obtain their two satisfaction sets.
-/
namespace LTF.TOP2
open LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Rank (Stage)
variable {α : Type} {r : α → α → Prop} {θ : Nat → α}
variable {t W n s : α}

namespace Assignments

/-- A bound for the values already read. There is no hypothesis that
the current index i itself lies in the domain of the graph. -/
def Bounded (r : α → α → Prop) (W s i : α) :=
  ∃ B, r B W ∧ ∀ k x, r k i → Entry r s k x → r x B

/-- Slots 0, 1 and 2 denote the running index, W and the assignment s.
Slots 3, 4 and 5 bind the bound B, the argument k and its value x. -/
def rangeMatrix : Scoped 3 :=
  existsF (conj (mem 3 1) (univ (univ
    (arr (mem 4 0) (arr (entry 2 4 5) (mem 5 3))))))

theorem holds_rangeMatrix :
    Holds r θ rangeMatrix.body ↔ Bounded r (θ 1) (θ 2) (θ 0) := by
  simp only [rangeMatrix,holds_ex,holds_conj,holds_univ,holds_arr,holds_mem,
    holds_entry,Bounded]
  <;> rfl

theorem rangeRow (sep : B.Valid r (B.ZAx.sep rangeMatrix.body).form) (W s : α) :
    G.Row r (fun i => r i W ∧ Bounded r W s i) := by
  let σ := fun i : Nat => if i = 1 then W else s
  obtain ⟨D,row⟩ := separate sep σ W
  exact ⟨D,fun i => (row i).trans
    (and_congr Iff.rfl (holds_rangeMatrix (r := r) (θ := setAt σ 0 i)))⟩

/-- The induction runs inside W. At a new argument the unique image
can be included alongside the old bound in one earlier transitive
stage. At a missing argument the same bound suffices. -/
theorem bounded (rank : RankBound r W) (hn : InOmega r n) (maps : Maps r s n W)
    (cut : G.Row r (fun i => r i W ∧ Bounded r W s i)) : Bounded r W s n := by
  obtain ⟨D,row⟩ := cut
  have empty (z : α) (hz : B.IsNum r 0 z) : r z D := by
    have zw := rank.empty z hz
    exact (row z).mpr ⟨zw,z,zw,fun k _ hk _ => (hz k hk).elim⟩
  have step (i : α) (hi : r i D) (j : α) (succ : B.IsSucc r i j) : r j D := by
    obtain ⟨iw,B,hb,prior⟩ := (row i).mp hi
    refine (row j).mpr ⟨rank.successor i iw j succ,?_⟩
    by_cases dom : r i n
    · obtain ⟨y,hy,unique⟩ := maps.1.2 i dom
      obtain ⟨C,hc,closed,bc,yc,_⟩ := rank.common B y hb (maps.2 i y hy)
      refine ⟨C,hc,?_⟩
      intro k x hk e
      rcases (succ k).mp hk with old | eq
      · exact closed B bc x (prior k x old e)
      · subst k
        exact unique x e ▸ yc
    · refine ⟨B,hb,?_⟩
      intro k x hk e
      rcases (succ k).mp hk with old | eq
      · exact prior k x old e
      · subst k
        exact (dom (Update.in_domain maps.1 e)).elim
  exact ((row n).mp (naturalMember hn empty step)).2

/-- One literal separation matrix works for every graph and every
internal width. The earlier bound may depend on s. -/
theorem inLimit (lim : G.Limit r t) (stage : Stage r t W)
    (hn : InOmega r n) (maps : Maps r s n W)
    (sep : B.Valid r (B.ZAx.sep rangeMatrix.body).form) : r s W := by
  have rank := rankBound lim stage
  obtain ⟨B,hb,values⟩ := bounded rank hn maps (rangeRow sep W s)
  have small : Maps r s n B :=
    ⟨maps.1,fun k x e => values k x (Update.in_domain maps.1 e) e⟩
  exact assignmentsInStage lim stage (rank.natural hn) hb small

/-- A uniform set of every assignment is obtained by cutting the
limit itself, without a power set of the limit. -/
theorem atLimit (lim : G.Limit r t) (stage : Stage r t W)
    (hn : InOmega r n) (sep : ∀ p, B.Valid r (B.ZAx.sep p).form) :
    G.Row r (fun s => Maps r s n W) := by
  obtain ⟨D,row⟩ := mapsSliceOfSeparation (sep _) n W W
  exact ⟨D,fun s => (row s).trans
    ⟨And.right,fun h => ⟨inLimit lim stage hn h (sep _),h⟩⟩⟩

end Assignments

/-- The separation matrices are the same in every model. Codes for the
language, the range bound and the five table predicates have no model
or interpretation parameters. Each code binds its own local slots. -/
def tableMatrices : List B.Fm :=
  languageMatrix.body :: Assignments.rangeMatrix.body :: CutSyntax.compiled.formulas

theorem tableMatrices_length : tableMatrices.length = 7 := rfl

def TableSeparation (r : α → α → Prop) :=
  ∀ p ∈ tableMatrices, B.Valid r (B.ZAx.sep p).form

namespace TableSeparation

theorem ofAll (sep : ∀ p, B.Valid r (B.ZAx.sep p).form) : TableSeparation r :=
  fun p _ => sep p

theorem language (sep : TableSeparation r) :
    B.Valid r (B.ZAx.sep languageMatrix.body).form :=
  sep _ (.head _)

theorem range (sep : TableSeparation r) :
    B.Valid r (B.ZAx.sep Assignments.rangeMatrix.body).form :=
  sep _ (.tail _ (.head _))

/-- Use the insertion test on arbitrary bounds, even before the
language and the two satisfaction relations have been chosen. -/
theorem insert (sep : TableSeparation r) (D x : α) :
    G.Slice r (fun y => r y D ∨ y = x) := by
  let η := fun i : Nat => if i = 1 then D else x
  have valid : B.Valid r (B.ZAx.sep CutSyntax.compiled.insert.code.body).form :=
    sep _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  exact CutSyntax.compiled.insert.slice valid η

private theorem singletonOfEntry {H i C : α} (e : Entry r H i C) :
    ∃ A, Doubleton r A i i := by
  obtain ⟨_,_,A,_,single,_⟩ := e
  exact ⟨A,single⟩

/-- In the absence of an empty row, intersecting the singleton of the
last index with any nonempty row forces that index into every object.
The singletons of the other graph arguments then force them all to
equal the last index. Functionality identifies its output as well. -/
private theorem collapsed (sep : TableSeparation r) (stage : Stage r t W)
    (none : ¬ ∃ z, B.IsNum r 0 z) :
    W = t ∧ Doubleton r t t t := by
  obtain ⟨D,H,succ,graph,last,_⟩ := stage
  obtain ⟨A,single⟩ := singletonOfEntry last
  have hit (X : α) : ∃ u, r u X :=
    Classical.byContradiction fun no => none ⟨X,fun u hu => no ⟨u,hu⟩⟩
  have always (X : α) : r t X := by
    obtain ⟨x,hx⟩ := hit X
    obtain ⟨K,row⟩ := sep.insert X x A
    obtain ⟨u,hu⟩ := hit K
    obtain ⟨ua,part⟩ := (row u).mp hu
    have eq : u = t := ((single u).mp ua).elim id id
    subst u
    exact part.elim id (fun e => e.symm ▸ hx)
  have only (i : α) (hi : r i t) : i = t := by
    obtain ⟨C,entry,_⟩ := graph.2 i ((succ i).mpr (.inl hi))
    obtain ⟨B,one⟩ := singletonOfEntry entry
    exact (((one t).mp (always B)).elim id id).symm
  have self : Doubleton r t t t := by
    intro i
    refine ⟨fun hi => .inl (only i hi),?_⟩
    rintro (e | e) <;> subst i <;> exact always t
  have atSelf : Entry r H t t := ⟨t,always H,t,t,self,self,self⟩
  obtain ⟨_,_,unique⟩ := graph.2 t ((succ t).mpr (.inr rfl))
  exact ⟨(unique W last).symm.trans (unique t atSelf),self⟩

private theorem double (sep : TableSeparation r) (bound : RankBound r W)
    {z : α} (empty : B.IsNum r 0 z) {x y : α} (hx : r x W) (hy : r y W) :
    ∃ d, r d W ∧ Doubleton r d x y := by
  obtain ⟨A,first⟩ := sep.insert z x W
  obtain ⟨d,second⟩ := sep.insert A y W
  have pair : Doubleton r d x y := by
    intro u
    constructor
    · intro h
      exact ((second u).mp h).2.imp
        (fun ha => ((first u).mp ha).2.resolve_left (empty u)) id
    · rintro (e | e)
      · subst u
        exact (second x).mpr ⟨hx,.inl ((first x).mpr ⟨hx,.inr rfl⟩)⟩
      · subst u
        exact (second y).mpr ⟨hy,.inr rfl⟩
  exact ⟨d,bound.doubleton hx hy pair,pair⟩

/-- Every ordered pair needed for a table can be constructed inside
its own carrier by the existing insertion matrix. The degenerate case
is included, without any assumption of ambient foundation. -/
theorem pairs (sep : TableSeparation r) (lim : G.Limit r t) (stage : Stage r t W)
    {x y : α} (hx : r x W) (hy : r y W) : ∃ w, r w W ∧ Pair r w x y := by
  by_cases zero : ∃ z, B.IsNum r 0 z
  · obtain ⟨z,hz⟩ := zero
    have bound := rankBound lim stage
    obtain ⟨A,ha,one⟩ := double sep bound hz hx hx
    obtain ⟨B,hb,two⟩ := double sep bound hz hx hy
    obtain ⟨w,hw,both⟩ := double sep bound hz ha hb
    exact ⟨w,hw,A,B,one,two,both⟩
  · obtain ⟨eq,self⟩ := collapsed sep stage zero
    subst W
    have ex : x = t := ((self x).mp hx).elim id id
    have ey : y = t := ((self y).mp hy).elim id id
    subst x
    subst y
    exact ⟨t,hx,t,t,self,self,self⟩

theorem cuts (sep : TableSeparation r) (n W F : α) : TableCuts r n W F :=
  CutSyntax.compiled.cuts (fun p h => sep p (.tail _ (.tail _ h))) n W F

end TableSeparation

#print axioms TableSeparation.pairs
#print axioms TableSeparation.cuts
#print axioms Assignments.bounded
#print axioms Assignments.inLimit
#print axioms Assignments.atLimit
end LTF.TOP2
