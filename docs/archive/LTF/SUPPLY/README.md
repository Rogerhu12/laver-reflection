# H6 schedule coverage

> Historical record from [the original development](../../README.md). See the [current proof map](../../../PROOF_MAP.md) for the completed results.

The package constructs the exact coverage sequent used by the H6 lower
assembly. The declaration in [OutputClosed.lean](../../../../LTF/SUPPLY/OutputClosed.lean) is

```lean
LTF.SUPPLY.Output.closedCover :
  Proof I.Schedule.bad (.all (.ex H6.r.plan.schedule.batch.cover))
```

The proof uses the fixed H6 reading, the original accepted input and the
same failed trial throughout each grouped test. All arithmetic indices,
source formulas, target formulas and assignments range over the supplied
model of PA.

## Construction

1. The numerical trial lemmas use an arbitrarily large first column of
   a failed trial to exclude the original arithmetic payload. The instance
   lemmas carry this exclusion to the same closed instance and its internal
   numerical prefix.
2. The translation lemmas construct actual finite arithmetic graphs.
   Their two signed readings determine the numerical values of arbitrary
   internally derived terms.
3. Translation output uniqueness gives one source truth value for each
   shared primitive Boolean leaf. Bounded comprehension and collection
   construct a common Boolean completion.
4. Strong induction on the internal target code reads every derived
   matrix. The quantifier steps use the strict bounds of their actual
   child codes and preserve the updated numerical assignment.
5. The binder argument unrolls arbitrary internal prefix length. The
   resulting arithmetic exclusion supplies the empty sign and prevents
   a first opening. The simultaneous zero path then realizes the exact
   schedule coverage formula.

The positive quantifier rules use actual selected witnesses. Negative
existential readings test the chosen numerical value through the positive
universal dual. The fixed arithmetic graph templates are interpreted
directly, and the arbitrary translation code is handled by PA induction.

## Consumers

[Audit.lean](../../../../LTF/SUPPLY/Audit.lean) checks the coverage type and the application to
`H6.Pieces.implementationLower`. The declaration
`Output.implementationLower` retains the eight inputs owned by the other
queue tasks.

| Task | Remaining fields |
| --- | --- |
| RULES | `inst`, `dist`, `subst` |
| DESCENT | `unions`, `powers`, `sep`, `repl` |
| TOP | `high` |

The exact checked revision and remote build evidence belong to the live
queue. The independent equivalence also requires the remaining queue tasks.
