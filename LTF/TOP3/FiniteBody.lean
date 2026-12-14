import LTF.TOP3.FiniteGraph
import LTF.TOP3.Presentation

/-!
# Selected rows at internal height m

The table list has seven fixed formulas and the rank and critical
list has eleven. The fixed lower level comes from the initial row
of the same orbit, with the same quotient as both rank witnesses.
The restriction used by the tables is also used for the critical
sequence, including the entry at index m.
-/
namespace LTF.TOP3.Offset
open Laver.Arith LTF.A.Model LTF.L1
open LTF.D.Internal.Supply (hide)
open Family (top dst src)
variable {M : Type} [Ops M] [IsPA M] {ρ : Fin 8 → M} {D : Display}

structure Scheme (D : Display) (ρ : Fin 8 → M) where
  A : Family M
  fits : D.Fits ρ A
  raw : ∃ x, A.cut (num 0) x
  rows : G.Rows (A.rel (top (ρ 0)))
  catalog : A.Catalog (top (ρ 0))
  tables : ∀ p ∈ TOP2.tableMatrices, A.Listed (top (ρ 0)) (TOP2.Quotient.matrix p).body
  orbit : A.Orbit (src (ρ 0)) (top (ρ 0))
  rank : A.StageTests (top (ρ 0))
  forward : A.Forward (dst (ρ 0))

namespace Scheme
variable (S : Scheme D ρ)

def level : G.Level (S.A.rel (top (ρ 0))) := ⟨S.rows,S.catalog.bisim⟩

def read : Reading D.levels ρ S.level.mem :=
  S.A.reading (top (ρ 0)) S.level S.fits.guard

theorem seven : TOP2.TableSeparation S.level.mem :=
  fun p hp => Family.Listed.project (p := p) S.level (S.tables p hp) S.catalog.high

theorem presents : S.A.Presents S.level S.read :=
  Family.presentsOn S.level S.fits.guard S.orbit.down

theorem lowerBound :
    ∃ U : S.level.World, TOP2.RankBound S.level.mem U ∧
      (∃ b, S.A.cut (LTF.A.Model.S (num 0)) b ∧ S.read.link b U) ∧
      ∀ X, S.level.mem X U ↔ ∃ b, S.A.cut (num 0) b ∧ S.read.link b X :=
  S.catalog.base S.presents S.orbit.toFilters S.rank S.raw

/-- The first unit already belongs to the source. Every natural number
belongs to that unit, so the source contains the natural-number set
by closure under subsets. There is no reflection test for that set. -/
theorem levels {U V W : S.level.World}
    (base : TOP2.RankBound S.level.mem U)
    (name : ∃ b, S.A.cut (LTF.A.Model.S (num 0)) b ∧ S.read.link b U)
    (left : ∀ X, S.level.mem X V ↔ ∃ x, S.A.cut (src (ρ 0)) x ∧ S.read.link x X)
    (right : ∀ X, S.level.mem X W ↔ ∃ x, S.A.cut (dst (ρ 0)) x ∧ S.read.link x X)
    (edge : S.level.mem V W) :
    ∃ l t, G.Limit S.level.mem l ∧ G.Limit S.level.mem t ∧
      (∃ w, S.level.mem w l ∧ ∀ i, S.level.mem i w ↔ B.ArithGraph.InOmega S.level.mem i) ∧
      S.level.mem l t ∧ H6.Rank.Stage S.level.mem l V ∧ H6.Rank.Stage S.level.mem t W := by
  have one : le (LTF.A.Model.S (num 0)) (src (ρ 0)) := succ_le_of_lt (zero_lt_succ _)
  have it : le (src (ρ 0)) (top (ρ 0)) :=
    le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))
  have jt : le (dst (ρ 0)) (top (ρ 0)) := le_of_lt (lt_succ_self _)
  have F := S.orbit.toFilters
  have D₀ := S.presents
  have cuts := S.catalog.stageCuts S.level
  have reg := S.catalog.minimal S.level
  have rows := S.catalog.worldRows S.level
  have extn : Unit.Extensional S.level.mem := fun {_ _} e => S.level.extensional e
  have vs := Family.inStage (S.rank.specific.reflect D₀ F.rise it left)
    (S.rank.bounds.reflect D₀ F.rise it left) (S.rank.stages.reflect D₀ F.rise it left)
  have ws := Family.inStage (S.rank.specific.reflect D₀ F.rise jt right)
    (S.rank.bounds.reflect D₀ F.rise jt right) (S.rank.stages.reflect D₀ F.rise jt right)
  have uv : S.level.mem U V := by
    obtain ⟨b,old,x⟩ := name
    exact (left U).mpr ⟨b,(S.A.embed F.rise one it ⟨b,old⟩).property,x⟩
  have sv := S.catalog.subset D₀ F.rise it left
  have sw := S.catalog.subset D₀ F.rise jt right
  obtain ⟨l,cut,ll,lo⟩ :=
    Stage.identifyAt cuts reg extn rows (F.closed D₀ it left) sv vs ⟨U,uv⟩
  obtain ⟨u,last,lu,hi⟩ :=
    Stage.identifyAt cuts reg extn rows (F.closed D₀ jt right) sw ws ⟨V,edge⟩
  obtain ⟨w,ow,nat⟩ := Stage.fromLimitAt cuts reg extn ll
  have wv := sv U uv w (fun y hy => base.natural ((nat y).mp hy))
  have lw := Reading.underStage hi edge (fun x hx => ((cut x).mp hx).1)
  exact ⟨l,u,ll,lu,⟨w,(cut w).mpr ⟨wv,ow⟩,nat⟩,(last l).mpr ⟨lw,ll.1⟩,lo,hi⟩

include S in
theorem body : sat ρ (hide 8 6 (Top.body D.levels)) := by
  obtain ⟨V,W,e,f,left,right,vw,row,maps,tests,image,act,fixed,graph⟩ :=
    S.catalog.graphAt S.orbit S.forward S.level S.fits.guard
  obtain ⟨U,base,name,atU⟩ := S.lowerBound
  obtain ⟨l,t,ll,ltm,above,order,a,b⟩ := S.levels base name left right vw
  have stops (X) (inside : S.level.mem X U) : f X = X := by
    obtain ⟨x,old,link⟩ := (atU _).mp inside
    exact fixed x old X link
  have rows := S.catalog.worldRows S.level
  have reg := S.catalog.minimal S.level
  have empty : ∃ z, B.IsNum S.level.mem 0 z := Stage.emptyAt rows reg V
  have widths := Seven.widths ll a ltm b vw S.seven empty base stops tests image act
  have step : Unit.Steps S.read (ρ 0) e :=
    S.orbit.prefixOf.stepsAt S.presents S.catalog graph
  have boundary : S.read.Boundary W :=
    S.read.boundaryOfRow (cut := S.A.cut (dst (ρ 0))) row S.fits.copyAt
  exact S.read.fromStepsAt boundary ll ltm above order a b maps widths
    (S.catalog.stageCuts S.level) (fun {_ _} d => S.level.extensional d) rows reg step

#print axioms seven
#print axioms lowerBound
#print axioms body
end Scheme
end LTF.TOP3.Offset
