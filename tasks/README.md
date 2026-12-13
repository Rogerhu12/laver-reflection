# One route to the reflection equivalence

The target is fixed in [the project description](../README.md).
All packages serve this single goal. The [work ledger](../docs/WORK_LEDGER.md)
records tested revisions separately from outstanding mathematical obligations.

| Task | Branch | Current statement |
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

## Working conventions

Use the assigned branch, with files under `LTF/<letter>/` and namespace
`LTF.<letter>`. H owns `src/Challenge/` separately. Check upstream
interfaces at their named revisions. A necessary change to a shared
definition should be proposed with the affected consumers and their tests.
Keep the default branch free of work in progress.

Use Lake to compile changed targets locally, then inspect types and axioms.
Report exact claims and unproved inputs in the package handoff. A statement
template belongs in the isolated Challenge. The proof library must build
without placeholders or additional axioms. The permitted axioms are
`propext`, `Classical.choice`, and `Quot.sound`.

Publish original formalization work only. Keep source manuscripts,
private links, conversations, credentials and machine-specific logs out
of this public repository.
