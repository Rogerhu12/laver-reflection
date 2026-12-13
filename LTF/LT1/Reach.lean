import LTF.LT1.Conflict
import LTF.LW.Window

/-! Isolate the remaining length issue without invoking LW.lateTime,
which consumes T09 in its empty-image branch. The occupied branch alone uses
LW.forceRecord. The comparison itself works before qualification. -/
namespace LTF.LT1
open Laver.Arith LTF.A.Model LTF.L1
open LTF.Endpoint (a r q source available)
open LTF.G.UnitPA.Coded (start number_below selected_trial)

set_option maxRecDepth 4096

private theorem budgetOfVisit :
    Proof r.selected (.imp available (Clock.fit start)) :=
  .intro (Clock.necessary (Proof.here Clock.visit r.selected)).snd

/-- Pointwise in PA, before inserting q.law or the representation.
If there is an old label, the raw hull forces a window, which in turn
forces the very visit excluded by transitivity. -/
theorem coverAt :
    Proof r.selected (.iff (Rows.cover a) (.neg (.ex source.old))) := by
  apply I.consequence
  intro M _ _ ρ ctx
  rw [sat_iff]
  constructor
  · intro cover inhabited
    have trial := soundCtx (selected_trial r) ρ ctx
    have live := LW.forceRecord cover (LW.pathPositive ρ ctx) ((sat_ex ..).mp inhabited)
    have fit := soundCtx budgetOfVisit ρ ctx live
    have nil : SatCtx ρ [] := by simp [SatCtx]
    exact soundCtx noCover ρ ((nil.cons fit).cons trial) cover
  · intro empty y old
    have im := (LW.unary 1 (ext y ρ) (Rows.old a) 0).mp old
    change sat (ext y ρ) (Rows.old a) at im
    simp only [Rows.old,sat_ex,LW.binary 2,LW.peel 1,LW.peel 0] at im
    exact (empty ((sat_ex ..).mpr ⟨y,(LW.imageAt ρ y).mp im⟩)).elim

theorem emptyOfCover (cover : R03) :
    Proof (r.qualified q) (.neg (.ex source.old)) :=
  (coverAt.fst.more q.law).mp cover

theorem coverIffEmpty :
    R03 ↔ Proof (r.qualified q) (.neg (.ex source.old)) :=
  ⟨emptyOfCover,fun h => (coverAt.snd.more q.law).mp h⟩

/-- Under R03 the representation can always be made with the bottom
numeral. This proof is independent of the question of order. -/
theorem representedOfCover (cover : R03) : Proof (r.qualified q) a.represented := by
  apply I.consequence
  intro M _ _ ρ ctx
  have hi (x : M) : sat (ext x ρ) a.upper :=
    (LT3.unary 1 (ext x ρ) a.upper 0).mp (LT3.typed 1 (ext x ρ) 0)
  have no := soundCtx (emptyOfCover cover) ρ ctx
  exact LW.representedOf hi (LT3.noSim ρ) ⟨LT3.bottom,fun y =>
    iff_of_false (LT3.empty ρ y) (fun h => no ((sat_ex ..).mpr ⟨y,h⟩))⟩

/-- m+2 fits in the trial. No extra time for an answer is included. -/
def reach : Form 8 :=
  .neg (.lt (Laver.Arith.next (.var 4)) (.add (.var 0) (.num 2)))

theorem oldOfReach : Proof r.selected (.imp reach (.ex source.old)) := by
  apply I.consequence
  intro M _ _ ρ ctx fit
  have bound : le (add (ρ 0) (num 2)) (S (ρ 4)) := le_of_not_lt fit
  obtain ⟨p,hp,_⟩ := pathPositive ρ (soundCtx (selected_trial r) ρ ctx) bound
  rw [sat_ex]
  refine ⟨LT3.bottom,(source.old_spec ρ LT3.bottom).mpr ⟨p,hp,?_⟩⟩
  exact number_below (ext LT3.bottom (ext p ρ)) (.var 0) (.var 1) (num 0) rfl

/-- No old transitive cover is possible as soon as m+2 fits. -/
theorem shortObstruction : Proof r.selected (.imp reach (.neg (Rows.cover a))) :=
  .intro (.negI (q := .ex source.old)
    (((oldOfReach.more reach).mp (.here _ _)).more _)
    (((coverAt.fst.more reach).more (Rows.cover a)).mp (.here _ _)))

theorem noReach (cover : R03) : Proof (r.qualified q) (.neg reach) :=
  .negI (q := Rows.cover a) (cover.more _)
    (((shortObstruction.more q.law).more reach).mp (.here _ _))

theorem budgetFromReach (law : Proof r.selected q.law) (cover : R03)
    (bound : Proof r.selected reach) : W02 := by
  have old := oldOfReach.mp bound
  have visits := (Proof.intro (LW.occupied cover)).mp law
  exact (Clock.necessary (visits.mp old)).snd

end LTF.LT1
