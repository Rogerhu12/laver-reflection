import LTF.UP1.Synchronize
import LTF.UP1.Identity
import LTF.UP1.Halving
import LTF.UP1.ShrinkSync
import LTF.UP1.Exponent
import LTF.UP1.Bound
import LTF.U1.Assembly

/-! ## Proof boundaries and source budgets

Each entry gives the terminal sequent of a smaller proof and its line
budget. Shared graph operations are counted once. The three longer
constructions compose at `half`, `classify` and `shrink` below.

* P04a · `ImagePowers.derive` (560) composes the power graph and retains
  both the domain and the column recurrence.
* P04b · `ImageLive.ticket` (640) equips the image with a least return
  and auxiliary graphs, then instantiates the original ZF reduction.
* P04c · `ProjectedLength.derive` and `ReturnIndex.derive` (460) identify
  the two positive lengths using the two first hits.
* P04d · `Traversal.synchronize` and `Halving.fromBare` (520) construct
  the addition graph and apply its equation inside each image.
* P05a · `Append.extend` and `Singleton.empty` (430) implement the
  initial graph and one new ordered pair.
* P05b · `Append.base` and `Append.append` (390) supply the two translated
  recursion clauses on those graphs.
* P05c · `Add.strict` and `Add.zeroLeft` (350) give strict growth and
  the initial addition used by multiplication.
* P05d · `Multiply.byTwo` and `PowerStep.step` (660) turn doubling into
  a successor step of the power graph.
* P05e · `dyadicOne` and `Classify.fromDoubling` (540) close the base
  case and the strong induction over all endomorphisms.
* P07a · `Shrink.supply` (550) produces the live successor and minimizes
  its positive return.
* P07b · `Shrink.compareAtHalf` and `Double.monotone` (490) bound the
  doubled minimum by the doubled common index.
* P07c · `Shrink.fromSync` (300) uses the same traversal equation as P04
  to prove the required hit for the translated image.
* P09a · `Shift.derive` and `Threshold.base` (600) shift an addition
  graph and bound a live image at the end of the surviving chain.
* P09b · `Threshold.propagate` and `Threshold.derive` (410) propagate the
  bound and specialize at the first row, handling zero separately.
-/
namespace LTF.UP1
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic

def half : Rule counted halves := Halving.fromBare Traversal.synchronize

def shrink : Rule families shorter := Shrink.fromSync Traversal.synchronize

def periodInputs : OrbitInputs where
  first := UP1.first
  row := UP1.row
  identity := UP1.identity
  half := UP1.half
  classify := UP1.classify
  rowImage := UP1.rowImage
  shrink := UP1.shrink
  exponent := UP1.exponent
  bound := UP1.bound

def upper (geo : Geometry.Inputs) (digits : CodeInputs) : B.UpperInput :=
  U1.upper geo periodInputs digits

end LTF.UP1
