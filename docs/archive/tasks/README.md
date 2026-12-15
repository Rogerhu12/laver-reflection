# One route to the reflection equivalence

> Historical record from [the original development](../README.md). See the [current proof map](../../PROOF_MAP.md) for the completed results.

The target is fixed in [the project description](../../../README.md).
All packages serve this single goal. The [proof map](../docs/PROOF_MAP.md)
connects each mathematical obligation to its consumer. The [work ledger](../docs/WORK_LEDGER.md)
records tested revisions separately from outstanding mathematical obligations.

| Task | First branch | Statement |
| --- | --- | --- |
| [A](A.md) | `ltf/a` | Truth for the fixed period formula |
| [B](B.md) | `ltf/b` | The arithmetic verification predicate |
| [C](C.md) | `ltf/c` | The fixed proof consumed by B |
| [D](D.md) | `ltf/d` | Supply of trials |
| [E](E.md) | `ltf/e` | Qualification of a two-input record |
| [F](F.md) | `ltf/f` | Recover the arithmetic witness |
| [G](G.md) | `ltf/g` | Represent one level in the next |
| [H](H.md) | `ltf/h` | Independent statement of the endpoint |
| [I](I.md) | `ltf/i` | Assemble the reflection equivalence |

## Follow-up statements

The following statements have their own acceptance tests.
Each package keeps its own directory under `LTF/`. The proof-side adapter
for H belongs under `LTF/H/`. The isolated Challenge stays outside the
library. The [ledger](../docs/WORK_LEDGER.md) gives the tested base and
distinguishes accepted code from unverified templates.

* [A2 · Uniform existence of the closed arithmetic instance](next/A.md)
* [B2 · Classify the head of a checked proof](next/B.md)
* [C2 · A checked pure ZF derivation for the geometric input](next/C.md)
* [D2 · Internal supply of all trial coordinates](next/D.md)
* [E2 · A fixed two-input record before all queries](next/E.md)
* [F2 · A live realization at every stage](next/F.md)
* [G2 · Represent the inclusion as a raw row in PA](next/G.md)
* [H2 · Formation from a successful independent substitution](next/H.md)
* [I2 · Totality of the ordinary arithmetic translation](next/I.md)

## Interfaces

* The outer proof is `Laver.Arith.PA` on a closed `Laver.Arith.Form 0`.
  The shared period sentence is `Laver.Arith.ltSentence`.
  A's `Outer.RFN` binds formula code, assignment and proof separately.
* Sequence codes use zero for nil and $2^a(2b+1)$ for a head $a$ and tail $b$.
  The two predicate slots of `Outer.Backend` are translation (arithmetic
  sentence, set sentence) and verification (proof, conclusion).
* C provides the fixed proof to B. A needs a single PA derivation for
  all $k$, including nonstandard inputs, and the truth equation for the
  fixed formula.
* D provides trials admitting zero. E, F and G handle arbitrary formula
  codes, assignments and proofs. Only the added unused variable takes
  the value zero. Both eligible cells stay strictly above the base column.
* H specifies the closed target independently. I assembles named leaves
  over the actual language. Passing a conditional assembly does not close
  the main equivalence.

[A2](next/A.md) now supplies the uniform derivation. [I2](next/I.md) supplies
standard syntactic correctness. [B2](next/B.md) provides proof classification
and [H2](next/H.md), [H3](next/H3.md) and [A3](next/A3.md) provide formation
and substitution in both directions. [H4](next/H4.md) supplies both truth
readings. [E2](next/E.md) supplies the record,
timing and decision proofs for the restriction. [G2](next/G.md) establishes
the raw row for a different, specialized query. The tasks below still need
their own checks.

* [B3 · Recode an implementation proof for the independent checker](next/B3.md)
* [A4 · Use the independent checker on the period block](next/Period.md)
* [B4 · Import a proof from the independent checker](next/FromTape.md)
* [E3 · Compare the two readings of the restriction in PA](next/E3.md)
* [G3 · Use the same two-input record at the adjacent levels](next/CommonRecord.md)
* [H5 · Assemble the grouped argument at the independent target](next/H5.md)
* [C3 · Arithmetic readout, independent of the geometric input C2](next/Readout.md)
* [I3 · Satisfaction for the ordinary translation](next/I3.md)
* [I4 · Recover checked references to earlier lines](next/References.md)

## Working conventions

Prepare a source patch against the assigned commit. Use files under
`LTF/<letter>/` and namespace `LTF.<letter>`. H owns `src/Challenge/`
separately. The branch names above identify the original submissions.
Use the tested revision in the ledger for integration. Check upstream
interfaces at their named revisions. A necessary change to a shared
definition should be proposed with the affected consumers and their tests.
Keep the default branch free of work in progress.

Check the changed target in the assigned Pro environment or use GitHub
Actions. Do not run kernel replay locally or in CI. Keep Lean builds and type
checks off the coordinator’s desktop unless the owner directs otherwise.
The integration check runs on GitHub Actions at
the exact candidate commit. Report claims and unresolved inputs in the handoff.
A statement template belongs in the isolated Challenge. The proof library must build
without placeholders or additional axioms. The permitted axioms are
`propext`, `Classical.choice`, and `Quot.sound`.

Publish original formalization work only. Keep source manuscripts,
private links, conversations, credentials and machine-specific logs out
of this public repository.
