# F · One-trial witness recovery

Branch `ltf/f` includes the merge `aa2914c` of `817842b` and `ce43825` of `54319ed`. The full
coded PA argument remains open.

## Model layer

* `Trials.reject`, `witness`, `decideSign` use prefix transport.
  `Tasks.minimum`, `unique`, `fair`, `common` give least-coded stages and
  finite gathering. The projection of the unique stage uses choice.
* `Schedule.diagram` and `Schedule.elementary` require local tasks,
  incompatibilities and pair transport. `Signs.Diagram.sat_sub` handles
  variable substitution under binders.
* `Short.induce`, `Short.Numbers.total`, `Base.laws`, `Bounded.transfer`
  use short paths, commands and bounded witness tasks.
  `Trials.NumberSlot.extend` handles a fresh bounded witness.
  `Order.strong` and `Order.inside` give the two induction patterns for G.
* `Omega.Bottom.returnBlock` uses the bottom row, target recursion and
  three comparison tasks. `readback` obtains one realization with
  `Hit p k as (size r)`. Bounds apply to the k leading entries. The
  parameter tail is unchanged. `noFailure` excludes the failed realization.

## PA layer

`Internal.Batch.allPrefixes`, `Trace.Chain.inductionPA`, `Code.strong`
and `Code.minimum` use object induction. `OrderRules` requests A's
`wk`, `ltZ` and `ltSplit`. `Payload.parsed` joins the assignment
tail and the matrix under common binders. `Triple.reduce` converts
`Remaining` to `Rules`. `Triple.uniform` consumes those rules and
the zero-input supply, with b,a,d universally quantified.

The interface at I revision `5fc9649` uses `I.triple`, `I.pieces`,
`I.Trial.hasLevel` and `I.witnessBound`. The component proof binds
s,rest,t,m outside j and v. Its final slots are v,j,m,t,rest,s,z,r,i,d,a,b.
`Valuation.allNames` puts one joint assignment (numeric list z, other
names u) outside the group index. `Valuation.swap` recovers that list
without changing the other names. `Selection.items` minimizes the
candidate predicate if a candidate exists. A failed search still needs
the negative branch of the extension proof.
Group zero is for the matrix. The next b+a positions are available
to witness and parameter groups. The choice of b+a+1 does not bound
the selection stages. `Prefix.length` and `Valuation.start` use no LT.
`Joint.lean.in` tests the schedule against I’s actual
`datum`, B's `prfTE` at `d6d64f1` and D's `trial5` and `packTriple` at
`4e31da4`. The joint test requires the absent packages A, B, D and I.
`Paths.zero` and `Paths.move` derive the chain rules for arbitrary
history tables with a zero entry and local successor edges. The joint
adapter uses the real get graph. `convertedHeader` now accepts a PA
conversion, as the compiled coefficient 2 uses two successors of zero.
The joint test imports A at `4d08ff7` for `Model.completeness`.
`Decode.completeCtx` works for every model of the shared PA schemas.
`Spine.suffix` compares lists by reverse induction from a common
terminator. `Decode.tail` takes `Histories`, i.e. local reads of the
candidate suffix and the numeral histories. The two needed induction
formulas are definable by `indexInd` and `reverseInd`.
The `Decode.small` adapter opens D's 31 hidden fields in arbitrary
PA models. Its `Eligible` premise only bounds defined prefix digits
by field 23, the initial column head. `trialFields` preserves slots
31 and 32, and `cap` projects the strict bound by the same level
in field 26. Existence of the prefix digits follows from the drop
in `Histories`.

`Decode.plan` uses I's Plan directly. Its `Initial` uses pair
injectivity on D's level and its `Names` uses the very same fields.
`Marks.transfer` uses strong induction on codes in the arithmetic
domain. `Decode.rowInd` proves definability. `Decode.matrix` reads
the masks in the same u, including availability at binder endpoints.

`Joint.lower` still requires D's Coordinates and F's Extend,
Histories, Eligible, Roots and Steps for one candidate and test.
The last two concern the root sign and the local evaluation equations
on the visited cells. The prefix of u contains B, visit bits and
positive bits. Constructing those objects from D/E/G and verifying
the coded conditions and quotient are open.

## Verification

The joint review reports compilation and replay of all 12 modules at
`aa2914c`, then compilation of all 15 at `24bdb5c`. The new Extension,
Components, Prefix, Valuation, Selection, Paths, Spine and Marks
proofs, updated Check, joint test and current dependency prints await
verification.

```sh
lake build LTF.F.Short LTF.F.Signs LTF.F.Readback
lake build
lake env lean LTF/F/Check.lean
lake env leanchecker --verbose LT LTF
lake env leanchecker --fresh LTF.F.Check
```

After overlaying the indicated packages and compiling their imports, run
`lake env lean --stdin < LTF/F/Joint.lean.in`.
