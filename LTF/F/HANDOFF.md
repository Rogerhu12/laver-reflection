# F · One-trial witness recovery

Branch `ltf/f` includes the merge `aa2914c` of `817842b`. The full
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

The interface at I revision `7535413` uses `I.triple`, `I.pieces`,
`I.Trial.hasLevel` and `I.witnessBound`. The component proof binds
s,rest,t,m outside j and v. Its final slots are v,j,m,t,rest,s,z,r,i,d,a,b.
`Joint.lean.in` tests the concrete types including D's `trial5` and
`packTriple` at `4e31da4`. It is an integration test for a checkout
containing A, B, D and I. Those packages are absent from this branch.

F still needs coded conditions and quotients, the task and graph
instances with D/E, and the matrix from G's satisfaction. These must
supply actual PA proofs for the fields of `Remaining`. The model
lemmas do not instantiate those sequents.

## Verification

The joint review reports compilation and replay of all 12 modules at
`aa2914c`, then compilation of all 15 at `24bdb5c`. The new Extension
and Components proofs, updated Check, joint test and current dependency
prints await verification.

```sh
lake build LTF.F.Short LTF.F.Signs LTF.F.Readback
lake build
lake env lean LTF/F/Check.lean
lake env leanchecker --verbose LT LTF
lake env leanchecker --fresh LTF.F.Check
```

After overlaying the indicated packages and compiling their imports, run
`lake env lean --stdin < LTF/F/Joint.lean.in`.
