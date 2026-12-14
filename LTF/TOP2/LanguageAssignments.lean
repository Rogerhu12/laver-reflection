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

theorem cuts (sep : TableSeparation r) (n W F : α) : TableCuts r n W F :=
  CutSyntax.compiled.cuts (fun p h => sep p (.tail _ (.tail _ h))) n W F

end TableSeparation

#print axioms TableSeparation.cuts
#print axioms Assignments.bounded
#print axioms Assignments.inLimit
#print axioms Assignments.atLimit
end LTF.TOP2
