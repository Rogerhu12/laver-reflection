# Proof library

[`import LTF`](../LTF.lean) brings the two reflection proofs, the arithmetic
comparison and the growth bounds into scope. For just the original
reflection theorem, import `LTF.TOPQUOT.Proof`. The named solution and
the independent challenge are separate targets under [`src/`](../src/).

## Entry points

| Question | Read first | Follow the argument |
| --- | --- | --- |
| What does LT mean? | [Finite tables](../LT/Orbit.lean) | [Arithmetic formula and interpretation](../LT/LTForm.lean) |
| Where do the two implications meet? | [`TOPQUOT.proof`](TOPQUOT/Proof.lean) | [`TOPBACK.finish`](TOPBACK/Finish.lean) |
| How is the period proof generated? | [`EXPORT.upper`](EXPORT/Assembly.lean) | [`TRACE.input`](TRACE/Upper.lean) |
| How is a rejected instance ruled out? | [`TOPBACK.lower`](TOPBACK/Joint.lean) | [`Digit.paired`](DESCENT/ArithmeticJoint.lean) · [`IMPORT.lower`](IMPORT/Closed.lean) |
| How do the theories compare? | [`Transfer.Equivalence`](Transfer/Equivalence.lean) | [Choice](CHOICE/Arithmetic.lean) · [Measure](HUGE/Seed/Finish.lean) · [Collapse](HUGE/CollapseStatement.lean) |
| Why does one threshold suffice? | [`Transfer.Growth`](Transfer/Growth.lean) | [Finite witnesses](GROWTH/Witness/Result.lean) · [Small trials](GROWTH/Small/Complete.lean) |
| How do I start from a program number? | [`Transfer.Applications`](Transfer/Applications.lean) | [Substitution and translation](Transfer/Language/Complete.lean) · [Complete record](Transfer/ProgramInput.lean) |

## Finite tables and arithmetic

The [finite orbit characterization](../LT/Orbit.lean) and
[synchronized columns](../LT/Sync.lean) concern ordinary natural numbers.
The [algebraic upper bound](../LT/Upper.lean) takes explicit descent and
critical-point hypotheses. The [initial reflection construction](../LT/Reflection.lean)
is conditional on a choice of proof and truth predicates. The
[final proof](TOPQUOT/Proof.lean) fixes the predicates and supplies all
the hypotheses required by its assembly.

## Directory index

The names below are stable Lean module prefixes. To follow an individual
proof, use its imports or the [proof map](../docs/PROOF_MAP.md).

| Area | Packages |
| --- | --- |
| Arithmetic language, evaluation, proof tapes and their conversions | [A](A/), [B](B/), [H](H/), [I](I/), [Integration](Integration/), [Endpoint](Endpoint/) |
| Geometric proof and internal table construction | [C](C/), [U1](U1/), [UD1](UD1/), [UG1](UG1/), [UG2](UG2/), [UG3](UG3/), [UG4](UG4/), [UP1](UP1/) |
| Period statements and proof certificates | [PERIOD](PERIOD/), [TRACE](TRACE/), [EXPORT](EXPORT/), [IMPORT](IMPORT/), [JOIN](JOIN/) |
| Trials, query records and adjacent levels | [D](D/), [E](E/), [F](F/), [G](G/), [H6](H6/), [SUPPLY](SUPPLY/), [RULES](RULES/) |
| Lower-direction interfaces and transport | [L1](L1/), [LA2](LA2/), [LA6](LA6/), [LA7](LA7/), [LD](LD/), [LG2](LG2/), [LV](LV/), [LW](LW/), [LZ](LZ/) |
| Satisfaction, interpretation and the shared model | [TOP2](TOP2/), [TOP3](TOP3/), [TOPJOIN](TOPJOIN/), [TOPNEAR](TOPNEAR/), [TOPQUOT](TOPQUOT/), [DESCENT](DESCENT/), [TOPBACK](TOPBACK/) |
| Arithmetic transfer and growth | [CHOICE](CHOICE/), [HUGE](HUGE/), [GROWTH](GROWTH/), [Transfer](Transfer/Plan.md) |

Lake discovers all modules under `LTF.*`. The [whole-library audit](../Audit.lean)
also covers auxiliary results outside the import graph of the public entry point.
[Historical plans and drafts](../docs/archive/README.md) are kept separately.
