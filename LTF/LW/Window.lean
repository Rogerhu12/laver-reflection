import LTF.LW.Anchor
import LTF.LW.Cells
import LTF.LW.Marker
import LTF.LW.Image

/-! No change to Prefix.enough, the trial, the interpretation or
the query. All additional inputs have their original L1 contexts.
In particular T01/T09 are required under representation, without
the premise of T29. -/
namespace LTF.LW
open Laver.Arith LTF.A.Model
open LTF.Endpoint (r q a available)

set_option maxRecDepth 4096

/-- Exactly E01–03, R03 and the common choice and order in T01/T09. -/
structure Inputs : Prop where
  domain : q.Domain r.selected
  forward : q.Forward r.selected
  reverse : q.Reverse r.selected
  cover : Proof (r.qualified q) (L1.Rows.cover a)
  order : OrderData

/-- Conditional only on occupation of the old image at Q. This branch
uses R03 and the original selected trial, without any order witness. -/
theorem occupied (hull : Proof (r.qualified q) (L1.Rows.cover a)) :
    Proof (r.qualified q) (.imp (.ex Endpoint.source.old) available) := by
  apply I.consequence
  intro N _ _ ρ qual occupiedAt
  have sel : SatCtx ρ r.selected := F.Joint.Decode.pop qual
  exact forceRecord (soundCtx hull ρ qual) (pathPositive ρ sel) ((sat_ex ..).mp occupiedAt)


/-- If the image is empty, lack of a visit makes the empty row a
representation in a structure without any ordered comparison.
Project the timing bound from the resulting visit on this very trial. -/
theorem lateTime (h : Inputs) : Proof r.selected (L1.Clock.fit G.UnitPA.Coded.start) := by
  have law : Proof r.selected q.law := E.Coded.qualify r h.domain h.forward h.reverse
  apply I.consequence
  intro M _ _ ρ ctx
  have qual : SatCtx ρ (r.qualified q) := ctx.cons (soundCtx law ρ ctx)
  have ticket : sat ρ available := by
    by_cases ex : ∃ x, old ρ x
    · exact soundCtx (occupied h.cover) ρ qual ((sat_ex ..).mpr ex)
    · apply Classical.byContradiction
      intro no
      have row : ∃ w, ∀ y, Elt ρ y w ↔ old ρ y :=
        ⟨zeroLabel M,fun y => iff_of_false (emptyZero no y) (fun hy => ex ⟨y,hy⟩)⟩
      exact no (orderNeedsWindow h.order (qual.cons (represented no row)))
  have extract : Proof r.selected (.imp available L1.Clock.budget) :=
    .intro (L1.Clock.necessary (Proof.here L1.Clock.visit r.selected))
  exact ((sat_and ..).mp (soundCtx extract ρ ctx ticket)).2

/-- W04 rebuilds the witness from the two timing estimates and the
legal zero inputs at a single eigenvariable. -/
theorem visit (h : Inputs) : Proof r.selected L1.Clock.visit :=
  L1.Clock.permitted baseTime (lateTime h) cells

end LTF.LW

namespace LTF.Endpoint
open Laver.Arith

theorem window (h : LW.Inputs) : Proof r.selected available := LW.visit h

end LTF.Endpoint
