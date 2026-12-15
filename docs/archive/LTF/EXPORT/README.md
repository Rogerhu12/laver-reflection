# EXPORT: independent writer for the fixed period block

> Historical record from [the original development](../../README.md). See the [current proof map](../../../PROOF_MAP.md) for the completed results.

## Status and closed entry points

The closed construction and its upper-direction consumers passed the
[integration job](https://github.com/Rogerhu12/laver-reflection/actions/runs/49359160457/job/151901132481)
at `c0aab9f7f04a561ca8cf3a361ee4c0a87640ffc2`. This result covers the
upper implication. The final equivalence still needs the lower implication.

[Assembly.lean](../../../../LTF/EXPORT/Assembly.lean) supplies the construction and its final
consumers. The following names are in namespace `LTF.EXPORT`:

| Declaration | Exact result type |
| --- | --- |
| `outputConstruction` | `OutputConstruction` |
| `uniform` | `A.Period.Uniform` |
| `tape` | `A.Period.Tape TRACE.input` |
| `upper` | `Laver.Arith.PA (.imp LaverReflection.RFN LaverReflection.LT)` |

Here `A.Period.Uniform` is the original two-slot statement
`Laver.Arith.PA (.all (.all A.Period.writer))`. These four declarations have
no remaining writer, translation, bridge, recoding or upper-tape argument.
The concrete tape is `TRACE.input`.

The model-level entries `LTF.EXPORT.fixedBodyBridge` and
`LTF.EXPORT.fixedTranslation` likewise supply
`Translation.FixedBodyBridge (M := M)` and `FixedTranslation (M := M)` for
every `M` with `A.Model.Ops M` and `A.Model.IsPA M`.

## Arbitrary internal exponent and the same original instance

The model-level construction quantifies over `k u : M` in every PA model.
Thus the exponent, instance code, numeral codes, translated formula and
proof code may all be internal, nonstandard elements.

The input is the original instance certificate:

```lean
sat (ext u (ext k Fin.elim0))
  (A.Outer.instanceGraph A.Outer.fixed
    (A.Outer.single (.var 1)) (.var 0))
```

`LTF.EXPORT.checkedOutput k u` retains those exact `k` and `u` and, from
this certificate, produces:

```lean
∃ e v,
  sat (outputEnv k u e v) I.Direct.independent.translate ∧
  sat (outputEnv k u e v) I.Direct.independent.proof
```

Both predicates are the original independent predicates. The translation
is `v`, and the proof code `e` checks that translation. Their common
five-slot environment is defined in [Interface.lean](../../../../LTF/EXPORT/Interface.lean):

| Slot | Value |
| --- | --- |
| `0` | `v`, the independent translation |
| `1` | `u`, the original arithmetic instance |
| `2` | `e`, the independent proof code |
| `3` | `pair k (num 0)`, the singleton parameter list `[k]` |
| `4` | `val Fin.elim0 (A.Outer.fixed : Laver.Arith.Term 0)` |

`Translation.instanceWritten` and `Translation.instanceComparison` read the
input substitution certificate and use `Inst.cert_unique` to identify
their constructed instance with this same `u`. `Translation.written_iff`
then returns to the original five-slot translation predicate.
`FixedTranslation` supplies that predicate for every value of the proof
slot; `B.Recode.Built.out` subsequently supplies the checked proof code.

## The finite pure-ZF bridge

The fixed formula comparison is an actual `LTF.C.Hilbert.Tree`.
`Shared.Origin.forward` relates the capture-avoiding shift of
`B.sigmaHat.body` to the source graph syntax. `Shared.Fixed.comparison`
relates that syntax to `Shared.body Shared.parameter`, retaining its
natural-number guard.

Their composition is `fixedBodyTree`, whose exact type is:

```lean
Tree (imp (fromB Translation.FixedNames.natural)
  (imp (fromB Translation.FixedNames.shifted)
    (fromB (Shared.body Shared.parameter))))
```

`Shared.parameter` is the fixed fresh name `4096`. The natural-number
formula is the capture-avoiding substitution
`(B.X.natFm 0).subCA 0 Shared.parameter`.

`fixedBodyChecked` exposes the original `B.check .zf ... = true`
certificate obtained from `LTF.C.Hilbert.compile fixedBodyTree`.
`Ground.closedRows` replays the checked finite tape through the independent
construction rules. `Translation.Quote.body` identifies the structurally
quoted body code, giving the exact `Translation.FixedBodyBridge`.

The guard is discharged in the internal numeral chain:
`Translation.numeralNatural` and `Translation.naturalNumerals` derive it
from the chosen `NumeralPair`. It is therefore internal to the construction
of `fixedTranslation`, with no extra naturality premise on the closed
writer.

Finite syntax and name checks serve this fixed Tree construction.
Uniformity in the model's exponent is supplied by the internal numeral,
substitution and generation proofs below.

## Structural certificates for the fixed syntax

The fixed matrix retains its original 239 readiness statements: 75 variable
leaves, 45 numeral leaves and 119 binary nodes. Their types and the arithmetic
syntax DAG are unchanged. The original `Terms.nodeReady`, `Variable.check`
and `Numerals.check` definitions are also unchanged.

`Shared.NodeReady.ofRoom` proves all nine original node conditions from
allocator inequalities. Raw/scoped operation comparison, totality and
uniqueness scopes, the copied node's index equality, both reverse free-for
conditions and the final literal rollback are proved separately and composed.
In particular, literal rollback remains equality of formulas.

`Shared.ValueBounds.formalBound` bounds all names, including binders:
`max (r+1) (2*freshTop z t+66)` when `d ≤ z`. It is distinct from a bound
on free support. `numeralBound` is proved by induction for every numeral
syntax length. On this fixed DAG, the largest temporary name is 22 and the
common all-name bound is 4097; the actual copied names begin at 8192.
Only these small integer and DAG-name checks are evaluated at use sites.

The same structural approach supplies the 19 outside-name statements,
four complete-name bounds and 22 natural-guard relocations in `SharedFixed`.
Every original declaration signature is retained. The integration job
includes these certificates in its joint import and axiom audit.

## Internal generation and translation chain

1. `Synchronized.generated` retains the generated proof/conclusion pair
   and the numeral ticket from one trace, at the same arbitrary internal
   `k`. With `Ground.closedRows` and `Scheme.rows`, it supplies
   `Built q`, `NumeralTicket k a b`, and the exact equation

   ```lean
   q = Logical.packCode (num 0) a (num B.sigmaHat.body.code)
   ```

2. `B.Recode.numerals k` produces the independent internal numeral pair.
   `SchemeNumeralsBack.numeralLink` connects the chosen ticket's numeral
   to that pair at the same internal index. The localization, uniqueness
   and naturality proofs supply the shared value used by the fixed matrix.

3. `Translation.instanceComparison` constructs `Written` for the original
   instance `u` and compares it with the shared body. In
   [TranslationAssemble.lean](../../../../LTF/EXPORT/TranslationAssemble.lean),
   `Translation.fixedTranslation` composes the numeral link, the actual
   capture-avoiding substitution, the guarded body bridge and that
   comparison. Its result contains `Built (arrow q v)` and the original
   translation predicate on `outputEnv k u e v`.

4. [Outputs.lean](../../../../LTF/EXPORT/Outputs.lean) combines `Built q` with this implication
   through `builtMP`, obtaining `Built v`. `ofOutputs` uses `Built.out`
   and the exact slot substitution to establish `A.Period.Uniform`.
   Assembly supplies `TRACE.input` and the closed fixed translation,
   then calls `A.Period.tapeOfUniform` and `A.Period.upper`.

The underlying logical and ZF rows are supplied by
`Logical.logicalRows`, `Logical.zfAxioms`, `Ground.closedRows` and
`Scheme.rows`. Their constructors are part of the candidate's import
closure.

## Interfaces and reused library

`OutputConstruction`, `FixedTranslation` and `FixedBodyBridge` remain
named interfaces. The adapters `ofOutputs`, `tapeOfOutputs`,
`upperOfOutputs`, `outputs` and `uniformFrom` retain their explicit inputs
so their types can be checked independently. Assembly now supplies those
inputs. In particular, `Translation.fixedTranslation` is the constructor
parameterized by the body bridge; `LTF.EXPORT.fixedTranslation` supplies
that bridge and is the closed model-level entry.

The construction library under `LTF/B/Recode/` was introduced from
`ltf/b3@d8d6a52e23f127d5af602c05d02288278c36a503`. Its tape construction,
append/join, MP, generalization and internal numeral production are reused.
`TRACE.input` supplies the concrete upper tape; `TRACE.checkedInput`,
`TRACE.pureInput` and `TRACE.internalInstances` expose its checker,
purity and uniform PA-generation contracts. This EXPORT assembly consumes
the fixed period writer interface directly.

## Acceptance

[Audit.lean](../../../../LTF/EXPORT/Audit.lean) contains closed examples for the original
two-slot writer, `A.Period.Tape TRACE.input`, and
`PA (.imp LaverReflection.RFN LaverReflection.LT)`. It also checks the
five slots explicitly and requests the axioms of the final entries.

Each merged revision must pass the remote build, joint import, type checks
and axiom audit under the default budgets. The run above reports only
`propext`, `Classical.choice` and `Quot.sound` for `uniform`, `tape` and
`upper`. It skipped the final solution comparison. The independent Challenge
predicates and the final target remain unchanged.
