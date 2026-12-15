# Independent reflection challenge

[Statement](LaverReflectionChallenge.lean) · [Solution](../Solution/LaverReflectionSolution.lean) · [Comparison settings](comparator.json)

The challenge fixes the precise type

```lean
LaverReflection.pa_equivalence :
  Laver.Arith.PA (Laver.Arith.Form.iff LaverReflection.LT LaverReflection.RFN)
```

The challenge contains a deliberate `sorry` at the requested theorem.
It is a specification compiled in isolation. The [solution](../Solution/LaverReflectionSolution.lean)
imports [`LTF.TOPQUOT.Proof`](../../LTF/TOPQUOT/Proof.lean) and supplies
the closed proof under the same name. The proof library does not import
the challenge.

The reflection sentence quantifies over an arithmetic formula code,
an assignment and a proof tape. The theory checks a single numeral
instance on each use of the embedding scheme. Conversions between
the two proof formats take place inside PA.

## What the comparison checks

The [integration workflow](../../.github/workflows/lean.yml) compares
independent exports of the challenge and solution. Its
[comparison controls](https://github.com/Rogerhu12/laver-reflection/actions/runs/49494641314)
cover the following cases.

| Candidate | Expected result |
| --- | --- |
| Matching statement and definitions | Accept |
| Weakened theorem | Reject |
| Reflection replaced by LT | Reject |
| Open challenge supplied as the proof | Reject |

For current results see the [verification guide](../../docs/WORK_LEDGER.md).
The [huge-cardinal and growth statement](../../LTF/Transfer/Statement.lean)
has separate checks in the proof library.
