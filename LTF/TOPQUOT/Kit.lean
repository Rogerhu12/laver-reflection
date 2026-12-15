import LTF.TOPQUOT.Base
import LTF.TOPQUOT.GraphKeep
import LTF.TOPQUOT.Track

/-! All upper-level clauses use a single pair of projections. In
particular, a row representing a segment is filtered, while its
individual parameters are projected. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]
open LTF.TOP2.Branch

structure Kit (w : World M X) where
  slices : Slicing w
  rows : G.Rows w.mem
  asymm : ∀ x y, w.mem x y → ¬ w.mem y x
  power : B.Valid w.mem Merge.powerTest
  collect : Collects w.mem (Merge.pull Merge.crop)
  zero : X
  empty : ∀ x, ¬ w.mem x zero

namespace Kit
variable {w : World M X} (D : Kit w)

include D in
theorem base : Merge.Base w.mem := mergeBase D.slices D.rows D.asymm

noncomputable def outer : World M D.base.World := extWorld w D.base

theorem cuts : Slicing D.outer := extSlices D.base D.slices

theorem powers : PowerRows D.outer.mem :=
  extPower D.base D.slices D.power (D.base.collects D.collect)

noncomputable def data : Well.Data D.outer where
  rows := D.base.operations
  ext _ _ := D.base.extensional
  zero := D.base.cls D.zero
  empty := D.base.empty D.empty

abbrev Sets := Well.Part D.outer.mem

noncomputable def world : World M D.Sets := D.data.world

theorem ambient : Ambient D.world := D.data.ambient D.cuts
theorem powerRows : PowerRows D.world.mem := D.data.power D.powers

noncomputable def row (x : X) : D.Sets :=
  Well.Data.keep D.cuts (D.base.cls x)

noncomputable def point (x : X) : D.Sets := D.data.proj (D.base.cls x)

theorem holds {q : M} (wf : WF q) (e : M) :
    D.world.holds q e ↔ w.holds (mergeLanguage.code (Well.language.code q)) e :=
  (D.data.holds wf e).trans (extHolds w D.base (Well.language.formed wf) e)

theorem atName (a : M) : D.world.read a = D.point (w.read a) := rfl

theorem segment {x : X} (s : Segment w x) : Segment D.world (D.row x) :=
  D.data.segment D.cuts D.powers (extSegment D.base s)

theorem inside {x y : X} (s : Segment w y) (m : w.mem x y) :
    D.world.mem (D.row x) (D.row y) :=
  D.data.lower D.cuts ((extSegment D.base s).full D.powers) (D.base.edge m)

noncomputable def middle (h : X → X) : D.base.World → D.base.World :=
  (merged w D.base).induced h

noncomputable def shift (h : X → X) : D.Sets → D.Sets :=
  D.data.view.induced (D.middle h)

variable {h : X → X} (elem : Elementary w w h)
include elem

theorem middleElem : Elementary D.outer D.outer (D.middle h) :=
  (merged w D.base).pushes elem

theorem middleAt (x : X) : D.base.cls (h x) = D.middle h (D.base.cls x) :=
  (merged w D.base).square elem x

theorem elementary : Elementary D.world D.world (D.shift h) :=
  D.data.view.pushes (D.middleElem elem)

theorem shiftAt (x : X) : D.shift h (D.row x) = D.row (h x) := by
  change D.data.view.induced _ (Well.Data.keep D.cuts (D.base.cls x)) =
    Well.Data.keep D.cuts (D.base.cls (h x))
  rw [D.data.commutes D.cuts (D.middleElem elem),D.middleAt elem]

theorem shiftPoint (x : X) : D.shift h (D.point x) = D.point (h x) := by
  have eq := D.data.view.square (D.middleElem elem) (D.base.cls x)
  rw [← D.middleAt elem] at eq
  exact eq.symm

theorem moved {x : X} (s : Segment w x) (m : w.mem x (h x)) :
    D.world.mem (D.row x) (D.shift h (D.row x)) := by
  have mv := D.base.edge m
  rw [D.middleAt elem] at mv
  exact D.data.advance D.cuts D.powers (D.middleElem elem) (extSegment D.base s) mv

theorem graph {v e : X} (g : Graph w.mem h v e) (p : D.Sets) :
    D.world.mem p (D.row e) ↔ ∃ x, D.world.mem x (D.row v) ∧
      B.ArithGraph.Pair D.world.mem p x (D.shift h x) :=
  D.data.graphAt D.cuts (D.middleElem elem) (g.mergedGraph D.base (D.middleAt elem)) p

#print axioms holds
#print axioms graph
end Kit
end LTF.TOPQUOT
