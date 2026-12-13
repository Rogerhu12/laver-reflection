import LTF.LW.Window
import LTF.LW.Cost
import LTF.LW.Obstruction
import LTF.H.FromL1

/-! W01–W04 in the original slots. No argument below supplies a
window, a budget, a read at a chosen time, or a completed Remaining. -/
namespace LTF.LW.Audit
open Laver.Arith
open LTF.A.Model (SatCtx soundCtx)
open LTF.Endpoint (r q a available Remaining)
open LTF.I.Direct (Recode independent implementation)

set_option maxRecDepth 4096

example : L1.Clock.visit = available := rfl
example : q.len = E.Coded.length := rfl
example : Proof r.selected (.eq q.len
    (Laver.Arith.next (Laver.Arith.next (.add (.var 7) (.var 6))))) :=
  L1.Clock.selectedLength r

#check (baseTime : Proof r.selected (L1.Clock.fit (.num 165)))
#check (lateTime : Inputs → Proof r.selected (L1.Clock.fit G.UnitPA.Coded.start))
#check (cells : Proof (L1.Clock.clock :: raiseCtx r.selected) (L1.Clock.bot L1.Clock.cells))
#check (visit : Inputs → Proof r.selected L1.Clock.visit)
#check (Endpoint.window : Inputs → Proof r.selected available)
#check (Remaining.window : Remaining → Proof r.selected available)

theorem certificate (h : Inputs) : Proof (r.qualified q) Endpoint.certificate :=
  Endpoint.sameRecord h.domain (Endpoint.window h)

theorem unit (h : Inputs) : a.Unit (r.qualified q) :=
  Endpoint.unitRow h.domain (Endpoint.window h)

/-- Compatibility check only. This theorem is downstream of the window.
With these literal formulas a joint solution of the listed L1 inputs
has to exclude the selected context, even without any other T fields. -/
theorem excludesSelected (h : Inputs) :
    Proof r.selected (.neg (.eq (.num 0) (.num 0))) := by
  have law : Proof r.selected q.law := E.Coded.qualify r h.domain h.forward h.reverse
  apply I.consequence
  intro M _ _ ρ ctx _
  have qual : SatCtx ρ (r.qualified q) := ctx.cons (soundCtx law ρ ctx)
  exact soundCtx (Obstruction.noRepresentation h.order) ρ qual
    (soundCtx (Obstruction.fromUnit (unit h)) ρ qual)

/-- Use the very construction supplying T01/T09 again for T28.
T29 receives the window derived here. No top sequent is assumed. -/
def assemble (c : B.UpperInput) (lo : Endpoint.FromL1.LowerInputs)
    (zf : r.ZF) (domain : q.Domain r.selected) (forward : q.Forward r.selected)
    (reverse : q.Reverse r.selected) (hull : Proof (r.qualified q) (L1.Rows.cover a))
    (trim : a.Trim (r.qualified q)) (inc : a.Inclusion (r.qualified q))
    (inv : a.Invariant (r.qualified q))
    (build : L1.Top.Construction a (a.represented :: r.qualified q))
    (decode : Proof r.selected (.imp
      (.and L1.Clock.visit (D.Internal.Supply.hide 8 6 (L1.Top.body a)))
      (r.level.inst I.Lines.Reading.height)))
    (down : r.Back) (hc : Recode independent implementation)
    (ic : Recode implementation independent) : Remaining :=
  let h : Inputs := ⟨domain,forward,reverse,hull,orderData build⟩
  { c := c
    d := lo.d
    cover := lo.cover
    beginning := lo.beginning
    one := lo.one
    endAt := lo.endAt
    logic := lo.logic
    zf := zf
    domain := domain
    forward := forward
    reverse := reverse
    window := Endpoint.window h
    trim := trim
    inc := inc
    inv := inv
    top := L1.Top.top a r q build (visit h) decode
    down := down
    mp := lo.mp
    gen := lo.gen
    hc := hc
    ic := ic }

#check (Endpoint.endpoint : Remaining → PA (.iff LaverReflection.LT LaverReflection.RFN))
#print axioms baseTime
#print axioms criterion
#print axioms occupied
#print axioms lateTime
#print axioms cells
#print axioms visit
#print axioms Endpoint.window
#print axioms certificate
#print axioms unit
#print axioms assemble
#print axioms excludesSelected

end LTF.LW.Audit
