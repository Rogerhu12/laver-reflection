# F · One-trial witness recovery

Source snapshot `e95d18e` includes the two-parent merge `aa2914c` of
`817842b`. The quantified target is still open.

## Model layer

* `Trials.reject`, `witness`, `decideSign` use the prefix transport interface
  `splitAtEdge`. `Tasks.minimum`, `unique`, `fair`, `common` give least-coded
  stages and finite gathering. The projection of the unique stage uses choice.
* `Schedule.diagram` and `Schedule.elementary` use local task, pair,
  incompatibility and transport rules. `Signs.Diagram.sat_sub` handles
  relational variable substitution under binders.
* `Short.induce` and `Short.Numbers.total` use the short path and command
  laws. `Base.laws` supplies operations. `Bounded.transfer` uses a local
  bounded witness task. `Omega.Bottom.returnBlock` also needs the bottom
  row, target recursion laws and three graph comparison tasks.
* `readback` returns a single realization with `Hit p k as (size r)`.
  The innermost k witnesses precede the unchanged parameters. Bounds
  apply to entries. `noFailure` contradicts the failure test of this
  realization. These results concern Lean syntax and model semantics.

## Syntactic PA layer

`Internal.Batch.allPrefixes`, `Trace.Chain.inductionPA`, `Code.strong`
and `Code.minimum` use object induction. `OrderRules` requests A's
`wk`, `ltZ` and `ltSplit`. `Internal.Payload.parsed` joins the assignment
tail and matrix under common binders. `Internal.Triple.uniform` derives
the lower implication conditional on `Triple.Rules` and D's zero-input
supply. `Endpoint.reflect` exposes the argument order.

For the joint build with A at `ea922ab`, the expected definitional check is

```lean
import LTF.A.Reflection
import LTF.F.Endpoint
open Laver.Arith LTF.A.Outer
example (B : Backend) (trial : Form 5) (bound : Form 6) :
    (LTF.F.Endpoint.data shape (checked B) payload trial bound).rfn = RFN B := rfl
```

A supplies the payload with slots (z,d,a,b). The extra trial slots
are (r,length minus one,d,a,b), with z prepended for the component test.
The B checker and translation belong in the backend. The proof code d
remains universally quantified.

Open work in F includes coding the schedule and quotient, realizing the
local command and record inputs using D/E, obtaining the named matrix
from G's satisfaction, and proving the remaining concrete PA rules for
the full code range. The model results cannot fill those sequents.

## Checks

The shared ledger reports four modules built at `2bf2cbe`.
Commit `d324249` addresses the two recorded failures by generalizing
both indices of `Signs.sub` and normalizing the addition step in `Short`.
The current source tree has been inspected for proof holes. Compiler
results and dependency prints for the revised tree are pending.
`Check.lean` imports all F modules and tests empty blocks, strict entry
bounds, parameter order and nested witnesses.

```sh
lake build LTF.F.Short LTF.F.Signs LTF.F.Readback
lake build
lake env lean LTF/F/Check.lean
lake env leanchecker --verbose LT LTF
lake env leanchecker --fresh LTF.F.Check
```
