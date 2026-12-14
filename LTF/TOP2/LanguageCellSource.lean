import LTF.TOP2.LanguageCellLocal
import LTF.TOP2.LanguageStage
import LTF.TOP2.InterfaceSource

/-!
# The two-index test at the chosen target

The rank parameter is the original W in slot 4 of the set-language
environment. The lower rank V belongs to it. Its truth table is
constructed before any image is used.

For both tables the positive membership and Tarski tests still act
in the ambient interpretation. The target is the restriction of the
actual image table to the common language.
-/
namespace LTF.TOP2
open Laver.Arith LTF.A.Model
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula (tarski)
open LTF.B.Fm (Holds)
open LTF.H6.Rank (Stage)
open LTF.L1
open LTF.L1.Rows (env)
open LTF.D.Internal.Supply (hide)
open LTF.TOP3 (Reading)
open LTF.TOP3.Reading (index)
variable {α : Type} {r : α → α → Prop}

namespace RangeCut

/-- Slots 6 and 7 bind the two indices, 8 the resulting row and
9 the candidate graph. The original six names stay in place. -/
def scopedCells : Scoped 6 :=
  let i := u₃ (fresh 6)
  let j := u₂ (fresh 7)
  let D := u (fresh 8)
  let s := fresh 9
  let W := u (u₃ (4 : Fin 6))
  univ (univ (existsF (univ (equivF (mem s D)
    (conj (mem s W) (cellsAt s i j))))))

theorem holds_scopedCells {θ : Nat → α} :
    Holds r θ scopedCells.body ↔ CellRows r (θ 4) := by
  simp only [scopedCells,holds_univ,holds_ex,holds_equiv,holds_conj,holds_mem,
    holds_cellsAt,u₃,u₂,read_new,read_old,CellRows,Rep,G.Row]
  <;> rfl

variable {l t U V W n : α}

theorem tablesByCells {h : α → α}
    (left : G.Limit r l) (src : Stage r l V)
    (right : G.Limit r t) (tgt : Stage r t W) (inside : r V W)
    (rows : G.Rows r) (extn : Update.SetExt r) (cuts : Five r)
    (cells : CellRows r W)
    (base : RankBound r U) (fixed : ∀ x, r x U → h x = x)
    (member : ∀ x y, r x W → r y W → r x y → r (h x) (h y))
    (truth : TableShift.Carries r W h (tarski (m := 4) 0 1 2 3).body)
    (image : h V = W) (hn : InOmega r n) :
    ∃ F S T, Interface.Triple r n V W F S T ∧
      ∀ p s, Entry r T p s ↔ r p F ∧ Entry r (h S) p s := by
  have d : Data r W := ⟨rankBound right tgt,rows,extn,cuts⟩
  exact tablesByImage left src right tgt inside rows extn cuts (d.localOfCellRows cells)
    base fixed member truth image hn

end RangeCut

namespace Interface
variable {a : I.Levels} {Δ : Context 14}

def targetCells (a : I.Levels) : Form 14 := Top.part a 6 RangeCut.scopedCells

def cellSeparation (a : I.Levels) : Form 14 :=
  Typed.test a (B.ZAx.sep RangeCut.cellMatrix.body).form

private theorem cellsAtTarget {M : Type} [Ops M] (σ : Fin 14 → M)
    (R : Reading a (env 6 σ) r) (θ : Nat → α)
    (names : ∀ i, R.link (σ (index 6 i)) (θ i)) :
    sat σ (targetCells a) ↔ RangeCut.CellRows r (θ 4) :=
  (R.part RangeCut.scopedCells σ θ rfl names).trans RangeCut.holds_scopedCells

/-- A full separation sequent suffices. The rank-specific sequent
below quantifies only over the two index parameters at this W. -/
theorem targetOfSeparation (shared : SharedInput a Δ)
    (domain : Proof Δ (Top.domain a)) (cut : Proof Δ (cellSeparation a)) :
    Proof Δ (targetCells a) := by
  apply I.consequence
  intro M _ _ σ ctx
  obtain ⟨A,r,⟨R⟩,_⟩ := shared M σ ctx
  have h := soundCtx domain σ ctx
  obtain ⟨θ,names⟩ := labels σ R h
  have valid : RangeCut.CellSeparation r :=
    (Typed.testAt σ R h (.sep RangeCut.cellMatrix.body)).mp (soundCtx cut σ ctx)
  exact (cellsAtTarget σ R θ names).mpr (valid.rows (θ 4))

theorem source_iff_cells (shared : SharedInput a Δ) (P : Premises a Δ) :
    SourceInput a Δ ↔ Proof Δ (targetCells a) := by
  constructor
  · intro input
    apply I.consequence
    intro M _ _ σ ctx
    obtain ⟨A,r,R,rows,extn,cuts,localRows⟩ := input M σ ctx
    obtain ⟨θ,names⟩ := labels σ R (soundCtx P.labels σ ctx)
    have H := histories P σ ctx R θ names
    have d : RangeCut.Data r (θ 4) := ⟨rankBound H.right H.target,rows,extn,cuts⟩
    exact (cellsAtTarget σ R θ names).mpr (d.cellRowsOfLocal (localRows θ names))
  · intro proof M _ _ σ ctx
    obtain ⟨A,r,⟨R⟩,rows,extn,cuts⟩ := shared M σ ctx
    refine ⟨A,r,R,rows,extn,cuts,?_⟩
    intro θ names
    have H := histories P σ ctx R θ names
    have d : RangeCut.Data r (θ 4) := ⟨rankBound H.right H.target,rows,extn,cuts⟩
    exact d.localOfCellRows ((cellsAtTarget σ R θ names).mp (soundCtx proof σ ctx))

theorem hiddenSourceOfCells (shared : SharedInput a Δ) (P : Premises a Δ)
    (inside : Proof Δ (Top.member a 6 2 1)) (cells : Proof Δ (targetCells a)) :
    Proof (widths a Δ) (hide 15 2 (sourceCut a)) :=
  hiddenSource ((source_iff_cells shared P).mpr cells) P inside

end Interface

#print axioms RangeCut.holds_scopedCells
#print axioms RangeCut.tablesByCells
#print axioms Interface.targetOfSeparation
#print axioms Interface.source_iff_cells
#print axioms Interface.hiddenSourceOfCells
end LTF.TOP2
