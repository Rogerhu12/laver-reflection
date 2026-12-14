import LTF.LD.Transfer
import LTF.H.FromL1

/-! D07–D09. The window and representation inputs are exactly H5's.
No proof of downward transfer or of the validity of the instance is
required from the caller. This file uses the original Endpoint.r, q, a.

The reduction of observations depends on the specific incidence in
Endpoint.Fixed. In particular, the relation called equality there is
empty. This calculation gives a descent proof for those formulas only.
It does not establish the logic, ZF or high-instance premises. -/
namespace LTF.LD
open Laver.Arith
open LTF.Endpoint (r q a Remaining)
open LTF.I.Lines (Reading)
open LTF.F.Internal
open LTF.F.Joint.Decode (semanticCtx)
open LTF.I.Direct (Recode independent implementation)

set_option maxRecDepth 4096

/-- The semantic issue is visible internally already at atomic
formulas. This test uses no entries in Neighbors. -/
theorem atomicTest (W : Endpoint.Signs.World) (spec : WorldSpec W)
    (n : Nat) (x y : LaverReflection.T) :
    Proof [] (.and (W.dom x n) (.and (.neg (W.same x x n)) (.neg (W.mem x y n)))) := by
  apply I.consequence
  intro M _ _ ρ _
  rw [A.Model.sat_and,A.Model.sat_and]
  exact ⟨spec.dom ρ x,spec.same ρ x x,spec.mem ρ x y⟩

example (f : Endpoint.Signs.Frame) :
    WorldSpec (Endpoint.Signs.quotient f Endpoint.edge) := baseSpec f

example (f : Endpoint.Signs.Frame) :
    WorldSpec (Endpoint.Signs.quotient f Endpoint.oldEdge) := oldSpec f

example (f : Endpoint.Signs.Frame) :
    WorldSpec (Endpoint.Signs.quotient f Endpoint.Signs.interior) := interiorSpec f

structure Neighbors : Prop where
  domain : q.Domain r.selected
  forward : q.Forward r.selected
  reverse : q.Reverse r.selected
  window : Proof r.selected Endpoint.available
  trim : a.Trim (r.qualified q)
  inc : a.Inclusion (r.qualified q)
  inv : a.Invariant (r.qualified q)
  top : r.Top q a

theorem atHeight (p : Neighbors) : Proof r.selected (r.level.inst Reading.height) :=
  r.topOfRecord q a (E.Coded.make r) (E.Coded.time _) p.domain (E.Coded.decision _)
    p.forward p.reverse (Endpoint.unitRow p.domain p.window) p.trim
    Endpoint.upward p.inc p.inv p.top

theorem atZero (p : Neighbors) : Proof r.selected (r.level.inst (.num 0)) :=
  G.Derivation.descend r.level Reading.height down (atHeight p)

theorem instanceLine (p : Neighbors) : Proof r.context
    (.imp (I.Lines.table r.truth).instanceE (I.Lines.valid r.truth)) :=
  r.instanceE (atHeight p) down Endpoint.FromL1.atBase

/-- Construct the actual record without projecting any field out of
an assumed record. In particular the down field has no arguments. -/
def remaining (p : Neighbors) (c : B.UpperInput) (d : I.Coordinates)
    (cover : Proof I.Schedule.bad (.all (.ex r.plan.schedule.batch.cover)))
    (beginning : Proof (semanticCtx Endpoint.Signs.truth) (Block.beginBlock Endpoint.block))
    (one : Proof (semanticCtx Endpoint.Signs.truth) (Block.openBinder Endpoint.block))
    (endAt : Proof (semanticCtx Endpoint.Signs.truth) (Block.matrix Endpoint.block))
    (logic : r.Logical) (zf : r.ZF) (mp : r.Apply) (gen : r.Generalize)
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
  domain := p.domain
  forward := p.forward
  reverse := p.reverse
  window := p.window
  trim := p.trim
  inc := p.inc
  inv := p.inv
  top := p.top
  down := down
  mp := mp
  gen := gen
  hc := hc
  ic := ic

example (p : Neighbors) (logic : r.Logical) (zf : r.ZF)
    (mp : r.Apply) (gen : r.Generalize) (rd : r.Read) : r.plan.Matrix :=
  r.readMatrix B.classify logic zf (atHeight p) down Endpoint.FromL1.atBase mp gen rd

#check (Remaining.down : Remaining → Proof r.selected (G.Derivation.backward r.level))
#check (down : Proof r.selected (.all (.imp (r.level.sub (succSub 8)) r.level)))
#check (instanceLine : Neighbors → Proof r.context
  (.imp (I.Lines.table r.truth).instanceE (I.Lines.valid r.truth)))
#check (Endpoint.endpoint : Remaining → PA (.iff LaverReflection.LT LaverReflection.RFN))
#print axioms conclusion
#print axioms scan
#print axioms invert
#print axioms iterate
#print axioms single
#print axioms offset
#print axioms fixed
#print axioms noSplice
#print axioms alignCode
#print axioms uniqueAt
#print axioms atomicTest
#print axioms baseSpec
#print axioms oldSpec
#print axioms interiorSpec
#print axioms extract
#print axioms shift
#print axioms deny
#print axioms exterior
#print axioms down
#print axioms atHeight
#print axioms atZero
#print axioms instanceLine
#print axioms remaining

end LTF.LD
