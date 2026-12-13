import LTF.LT1.Conflict
import LTF.LW.Window

/-! Isolate the remaining length issue without invoking LW.lateTime,
which consumes T09 in its empty-image branch. The only implication
used here from LW.Window is the inhabited case LW.occupied. -/
namespace LTF.LT1
open Laver.Arith LTF.A.Model LTF.L1
open LTF.Endpoint (a r q source available)
open LTF.G.UnitPA.Coded (start number_below selected_trial)

set_option maxRecDepth 4096

private theorem budgetOfVisit :
    Proof (r.qualified q) (.imp available (Clock.fit start)) :=
  .intro (Clock.necessary (Proof.here Clock.visit (r.qualified q))).snd

/-- The hull input can hold only where there are no old points.
This is stronger than saying that it forces a visit on an old point. -/
theorem emptyOfCover (g : Geometry) (cover : R03) :
    Proof (r.qualified q) (.neg (.ex source.old)) := by
  apply I.consequence
  intro M _ _ ρ ctx inhabited
  have trial := soundCtx ((selected_trial r).more q.law) ρ ctx
  have live := soundCtx (LW.occupied cover) ρ ctx inhabited
  have fit := soundCtx budgetOfVisit ρ ctx live
  have nil : SatCtx ρ [] := by simp [SatCtx]
  exact soundCtx (noCover g) ρ ((nil.cons fit).cons trial) (soundCtx cover ρ ctx)

theorem coverIffEmpty (g : Geometry) :
    R03 ↔ Proof (r.qualified q) (.neg (.ex source.old)) := by
  refine ⟨emptyOfCover g,fun empty => ?_⟩
  apply I.consequence
  intro M _ _ ρ ctx y old
  have im := (LW.unary 1 (ext y ρ) (Rows.old a) 0).mp old
  change sat (ext y ρ) (Rows.old a) at im
  simp only [Rows.old,sat_ex,LW.binary 2,LW.peel 1,LW.peel 0] at im
  exact (soundCtx empty ρ ctx ((sat_ex ..).mpr ⟨y,(LW.imageAt ρ y).mp im⟩)).elim

/-- Under R03 the representation can always be made with the bottom
numeral. This proof is independent of the question of order. -/
theorem representedOfCover (g : Geometry) (cover : R03) : Proof (r.qualified q) a.represented := by
  apply I.consequence
  intro M _ _ ρ ctx
  have hi (x : M) : sat (ext x ρ) a.upper :=
    (LT3.unary 1 (ext x ρ) a.upper 0).mp (LT3.typed 1 (ext x ρ) 0)
  have no := soundCtx (emptyOfCover g cover) ρ ctx
  exact LW.representedOf hi (LT3.noSim ρ) ⟨LT3.bottom,fun y =>
    iff_of_false (LT3.empty ρ y) (fun h => no ((sat_ex ..).mpr ⟨y,h⟩))⟩

/-- m+2 fits in the trial. No extra time for an answer is included. -/
def reach : Form 8 :=
  .neg (.lt (Laver.Arith.next (.var 4)) (.add (.var 0) (.num 2)))

theorem oldOfReach (g : Geometry) : Proof r.selected (.imp reach (.ex source.old)) := by
  apply I.consequence
  intro M _ _ ρ ctx fit
  have bound : le (add (ρ 0) (num 2)) (S (ρ 4)) := le_of_not_lt fit
  obtain ⟨p,hp,_⟩ := pathPositive g ρ (soundCtx (selected_trial r) ρ ctx) bound
  rw [sat_ex]
  refine ⟨LT3.bottom,(source.old_spec ρ LT3.bottom).mpr ⟨p,hp,?_⟩⟩
  exact number_below (ext LT3.bottom (ext p ρ)) (.var 0) (.var 1) (num 0) rfl

theorem noReach (g : Geometry) (cover : R03) : Proof (r.qualified q) (.neg reach) :=
  .negI (q := .ex source.old) ((((oldOfReach g).more q.law).more reach).mp (.here _ _))
    ((emptyOfCover g cover).more _)

theorem budgetFromReach (law : Proof r.selected q.law) (g : Geometry) (cover : R03)
    (bound : Proof r.selected reach) : W02 := by
  have old := (oldOfReach g).mp bound
  have visits := (Proof.intro (LW.occupied cover)).mp law
  exact (Clock.necessary (visits.mp old)).snd

end LTF.LT1
