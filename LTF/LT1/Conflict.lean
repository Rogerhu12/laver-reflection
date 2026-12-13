import LTF.LT1.Path
import LTF.LT1.Transitive
import LTF.LT1.Registration
import LTF.LT1.Digits

/-! W02 and R03 are independent inputs from the L1 blueprint.
In the fixed H5 world the trial and the budget alone refute R03.
In particular the positive projections here are by contradiction.
No rank, order, interpretation of the scheme, or subsequent run
is used to obtain this contradiction. -/
namespace LTF.LT1
open Laver.Arith LTF.A.Model LTF.L1
open LTF.Endpoint (r q a)
open LTF.G.UnitPA.Coded (start selected_trial)

set_option maxRecDepth 4096

open LTF.E.Coded.PAQuery (openTrial8 table_of_check row_bound)
open LTF.D.Internal.Supply (slots)

variable {M : Type} [Ops M] [IsPA M]

/-- The old marker exists and is positive even for a nonstandard path length. -/
theorem pathPositive (ρ : Fin 8 → M) (trial : sat ρ I.Trial.atTriple.lift.lift.lift)
    (fit : le (add (ρ 0) (num 2)) (S (ρ 4))) :
    ∃ p, sat (ext p ρ) (G.UnitPA.first Endpoint.source.path) ∧ lt (num 0) p := by
  obtain ⟨σ,ok,code,count⟩ := openTrial8 ρ trial
  let L := (table_of_check σ slots ok).table.laws
  have hp := row_bound σ slots ok
  exact pathAtSlots ρ σ ok code count L hp fit

/-- Localize the incompatibility even before qualification or
representation, with no assumption on the law of the E record. -/
theorem noCover : Proof [I.Trial.atTriple.lift.lift.lift,Clock.fit start]
    (.neg (Rows.cover a)) := by
  apply I.consequence
  intro M _ _ ρ ctx cover
  have trial : sat ρ I.Trial.atTriple.lift.lift.lift := ctx _ (.head _)
  obtain ⟨bound,lo,hi⟩ := timeBounds ρ (ctx _ (.tail _ (.head _)))
  exact impossibleCover ρ cover (pathPositive ρ trial bound) (actualVisit ρ trial lo hi)

abbrev W02 := Proof r.selected (Clock.fit start)
abbrev R03 := Proof (r.qualified q) (Rows.cover a)

theorem selectedNoCover (late : W02) : Proof r.selected (.neg (Rows.cover a)) := by
  apply I.consequence
  intro M _ _ ρ ctx
  have nil : SatCtx ρ [] := by simp [SatCtx]
  exact soundCtx noCover ρ ((nil.cons (soundCtx late ρ ctx)).cons
    (soundCtx (selected_trial r) ρ ctx))

theorem conflict (late : W02) (cover : R03) :
    Proof (r.qualified q) (.neg (.eq (.num 0) (.num 0))) :=
  .negI (q := Rows.cover a) (cover.more _) (((selectedNoCover late).more q.law).more _)

private theorem expose (h : Proof R (.neg (.eq (.num 0) (.num 0)))) (p : Form 14) :
    Proof Δ p := by
  have f : Proof Δ (.neg (.eq (.num 0) (.num 0))) :=
    (A.Outer.wk (A.Outer.wk (A.Outer.wk (A.Outer.wk (A.Outer.wk (A.Outer.wk h)))))).more P
  exact .reductio (q := .eq (.num 0) (.num 0)) (.refl _) (f.more _)

theorem orderIff : Proof Δ (Top.ordered a) ↔ Proof R (.neg (.eq (.num 0) (.num 0))) :=
  ⟨necessary t01 LT3.noOrder,fun h => expose h _⟩

private theorem atCut (late : W02) (cover : R03) (p : Form 14) : Proof Δ p :=
  expose ((conflict late cover).more _) p

theorem t06 (late : W02) (cover : R03) : Proof Δ (Top.leftLimit a) :=
  atCut late cover _

theorem t07 (late : W02) (cover : R03) : Proof Δ (Top.rightLimit a) :=
  atCut late cover _

theorem t08 (late : W02) (cover : R03) : Proof Δ (Top.beyond a) :=
  atCut late cover _

theorem t09 (late : W02) (cover : R03) : Proof Δ (Top.ordered a) :=
  atCut late cover _

theorem t10 (late : W02) (cover : R03) : Proof Δ (Top.sourceRank a) :=
  atCut late cover _

theorem t11 (late : W02) (cover : R03) : Proof Δ (Top.targetRank a) :=
  atCut late cover _

end LTF.LT1
