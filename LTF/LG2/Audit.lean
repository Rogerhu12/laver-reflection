import LTF.LG2.Slice
import LTF.Endpoint.Remaining

/-! Exact consumers of G02 on the fixed reading, query and levels. -/
namespace LTF.LG2.Audit
open Laver.Arith
open LTF.Endpoint (a r q Remaining)
open LTF.F.Internal
open LTF.F.Joint.Decode (semanticCtx)
open LTF.I.Direct (Recode independent implementation)

set_option maxRecDepth 4096

example : Proof (r.qualified q) a.slice := LG2.trim
example : a.Trim (r.qualified q) := LG2.trim
example : Remaining → Proof (r.qualified q) a.slice := Remaining.trim

theorem atHeight (domain : q.Domain r.selected) (forward : q.Forward r.selected)
    (reverse : q.Reverse r.selected) (window : Proof r.selected Endpoint.available)
    (inc : a.Inclusion (r.qualified q)) (inv : a.Invariant (r.qualified q))
    (top : r.Top q a) : Proof r.selected (r.level.inst I.Lines.Reading.height) :=
  r.topOfRecord q a (E.Coded.make r) (E.Coded.time _) domain (E.Coded.decision _)
    forward reverse (Endpoint.unitRow domain window) LG2.trim Endpoint.upward inc inv top

/-- The constructor takes only the other fields. -/
def fill (c : B.UpperInput) (d : I.Coordinates)
    (cover : Proof I.Schedule.bad (.all (.ex r.plan.schedule.batch.cover)))
    (beginning : Proof (semanticCtx Endpoint.Signs.truth) (Block.beginBlock Endpoint.block))
    (one : Proof (semanticCtx Endpoint.Signs.truth) (Block.openBinder Endpoint.block))
    (endAt : Proof (semanticCtx Endpoint.Signs.truth) (Block.matrix Endpoint.block))
    (logic : r.Logical) (zf : r.ZF)
    (domain : q.Domain r.selected) (forward : q.Forward r.selected)
    (reverse : q.Reverse r.selected) (window : Proof r.selected Endpoint.available)
    (inc : a.Inclusion (r.qualified q)) (inv : a.Invariant (r.qualified q))
    (top : r.Top q a) (down : r.Back) (mp : r.Apply) (gen : r.Generalize)
    (hc : Recode independent implementation) (ic : Recode implementation independent) :
    Remaining where
  c := c
  d := d
  cover := cover
  beginning := beginning
  one := one
  endAt := endAt
  logic := logic
  zf := zf
  domain := domain
  forward := forward
  reverse := reverse
  window := window
  trim := LG2.trim
  inc := inc
  inv := inv
  top := top
  down := down
  mp := mp
  gen := gen
  hc := hc
  ic := ic

#check (LG2.trim : Proof (r.qualified q) a.slice)
#check (Remaining.trim : Remaining → a.Trim (r.qualified q))
#check atHeight
#check fill
#print axioms LG2.containsRoot
#print axioms LG2.emptyRoot
#print axioms LG2.upper
#print axioms LG2.slice
#print axioms LG2.trim
#print axioms atHeight
#print axioms fill

end LTF.LG2.Audit
