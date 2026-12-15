# Arithmetic transfer and the growth bound

The base theorem [TOPQUOT.proof](../TOPQUOT/Proof.lean) establishes
the reflection equivalence for the pure embedding scheme. Its
[original statement](../../src/Challenge/LaverReflectionChallenge.lean)
and [solution](../../src/Solution/LaverReflectionSolution.lean) remain separate.
This extension starts at [eabd60c3b](https://github.com/Rogerhu12/laver-reflection/commit/eabd60c3bcfbadf7c6533e43fa9df9226fd7f44b).

## Shared statement

[Interface.lean](Interface.lean) defines the common checker with choice.
For each pair of proof predicates, `EquivAr` compares provability of the
same translation of every closed arithmetic formula. The two existentially
quantified proof numbers may differ. The arithmetic graph includes the
original compressed existential blocks. New tags 13 and 14 bind unrestricted
arithmetic variables, with the usual natural-number guard in the translation.

## Division of work

| Branch | Owned files | Proof obligation |
| --- | --- | --- |
| `ltf/CHOICE` | `LTF/CHOICE/` | Eliminate choice over the finite embedding scheme for arithmetic sentences, including the forcing and lifting argument. Prove the reverse inclusion on the same proof codes. |
| `ltf/TRANSFER` | `LTF/Transfer/`, `LTF/HUGE/`, `LTF/GROWTH/` | Prove both transfers between the scheme with choice and the positive finite huge-cardinal scheme. Prove the growth bound over the pure scheme and transfer it to the huge-cardinal scheme. Assemble the final PA derivations. |

The common inputs for [the reflection theorem](../HUGE/Assembly.lean) are

- `ChoiceRemoval`, the PA equivalence between the proof predicates with and without choice on arithmetic translations.
- `Measures`, the PA equivalence between the huge-cardinal scheme and the embedding scheme with choice on those translations.

These names describe obligations. A conditional assembly theorem leaves
both inputs open. Each needs a closed derivation without extra axioms.

[Remaining.lean](Remaining.lean) is the common assembly point. There are
five mathematical inputs to the arithmetic comparison, reflection and
bounded-matrix estimate taken together. Their sizes are very different.
No fraction of the proof is inferred from this count.

| Owner | Input | Needed for |
| --- | --- | --- |
| CHOICE | `choice` | Arithmetic equivalence after removing choice |
| TRANSFER | `seed` | Derive a measure from an embedding |
| TRANSFER | `ultrapower` | Recover a rank embedding two orders below the measure |
| TRANSFER | `witness` | Bound witnesses on all trials at one proof-dependent length |
| TRANSFER | `small` | Construct sufficiently small trials under LT |

[Records.lean](../GROWTH/Records.lean) specializes the estimate to any
bounded four-slot verifier. [Machine.lean](../GROWTH/Machine.lean) encodes
register programs and full configurations as digit sequences. The
conditional program bound uses totality in the form that the output
is below the record. [Execution.lean](../GROWTH/Execution.lean) reads
the actual verifier. [Determinism.lean](../GROWTH/Determinism.lean)
compares arbitrary recordings at the same program and input, allowing
different digit bases. [Output.lean](../GROWTH/Output.lean) proves in PA
that bounding the output by the same record preserves totality and that
different records give the same output. Converting a totality proof with
an unbounded output quantifier still requires the corresponding derivation
in the source theory.

## Mathematical checks

1. Preserve the scheme of separate numeral instances. On the measure side
   prove the uniform implications from `E(n)` to `H(n)` for positive n and
   from `H(m + 2)` to `E(m)`. Check the conversion on arbitrary internal
   tapes, retaining their conclusions. See [the measure formula](../HUGE/Measure.lean)
   and [the proof checker](../HUGE/Theory.lean).
2. For elimination of choice, take the maximum order used by the finite
   proof, lift over the required finite critical sequence and prove arithmetic
   absoluteness for the actual input formula code.
3. For growth, first obtain a length uniform in the trial input. Show that the
   input survives the projection to the internal naturals and read the
   bounded witness in that same trial. Then construct a synchronized trial
   of level at most `q(k) - 1` for every sufficiently large k.
4. Preserve totality for every input. The eventual bound is on a complete
   halting record c for the given program at that very input, with
   `output < c < q(k) - 1`. The threshold may depend on the program and
   proof. Translate the proof of totality without changing the program.

The step from the individual scheme instances to the full comparison is in
[Replace.lean](../HUGE/Replace.lean). [Rows.lean](../HUGE/Rows.lean) states
the two local obligations using actual numeral and well-formedness proofs.
[Finite.lean](Finite.lean) joins finite premises and uses internal induction
on the source tape. [Decode.lean](../HUGE/Decode.lean) relates both row
tests to the same arithmetic checker interface. The mathematical proofs of
the two local obligations remain open. [Shift.lean](../HUGE/Shift.lean)
adds the two actual successor rows for the reverse implication and restores
the distinguished name zero. [Closed.lean](../HUGE/Closed.lean) records
the stronger comparison on arbitrary pure conclusions before choice
is removed. [Extract.lean](../HUGE/Extract.lean) recovers the formation
rows from the actual implication proofs.

### Two finite ZFC proofs

[Fixed.lean](../HUGE/Fixed.lean) now reduces both of the local obligations
to ordinary finite proof tapes in a checker with **no large-cardinal
scheme**. [Uniform.lean](../HUGE/Uniform.lean) defines the two formulas.
The numbers 0 and 1 in these formulas are variable names.

- `SeedProof` proves that if variable 0 is the successor of variable 1,
  then the embedding statement at 0 implies the measure statement at 0.
- `CollapseProof` proves that if there exist two successive successors
  of variable 0 with the measure statement at the second successor, then
  the embedding statement holds at the original variable.

[Transport.lean](../HUGE/Transport.lean) takes each fixed derivation into
an arbitrary PA model. [NumeralScope.lean](../HUGE/NumeralScope.lean)
handles all internal numeral lengths there. [Exchange.lean](../HUGE/Exchange.lean)
moves the two successor constraints across the existential binders.
That distinction is important. The fixed ZFC proofs are ordinary finite
objects while the proof of the scheme comparison must also work for
nonstandard orders and proofs. Neither fixed ZFC proof is supplied yet.

### Working in set models

[Pointwise.lean](../HUGE/Pointwise.lean) states the two set-theoretic
goals without proof codes. Use `Comparison.ofModels` with proofs of
`SeedStatement` and `CollapseStatement`. Both quantify over arbitrary
first-order structures satisfying the literal ZFC axioms, including
structures with nonstandard natural numbers. The two applications of
successor in the reverse direction use the same membership relation
and the conclusion uses the original input.

[Expressions.lean](../HUGE/Expressions.lean) reifies the literal formulas.
[Schema.lean](../HUGE/Schema.lean) compiles the two axiom schemes with
all their parameters. [CompleteDiagram.lean](../HUGE/CompleteDiagram.lean)
constructs a consistent diagram with fresh counterexamples to failed
universals. [TermModel.lean](../HUGE/TermModel.lean) takes the equality
quotient, with membership induced by the diagram, and proves the truth
lemma. [Completeness.lean](../HUGE/Completeness.lean) uses this structure
to turn a proof of validity into an ordinary finite tape. This reduction
does not assume the existence of a model of ZFC.

[Axioms.lean](../HUGE/Axioms.lean) reads each of the seven entries of
the original fixed axiom list. [ZF.lean](../HUGE/ZF.lean) checks their
meaning against the ordinary ZF library, including the different choices
of bound variables and the order of the conjunctions in infinity. Its
`importZF` lemma accepts ordinary ZF tapes with no extra scheme.

## Growth interface

[Threshold.lean](../GROWTH/Threshold.lean) selects the least table level from
the original bounded certificate. [Period.lean](../GROWTH/Period.lean)
relates the least level at x + 1 to the image of x under the first row,
and derives strict growth on the domain of the graph. [Target.lean](../GROWTH/Target.lean) fixes
the pointwise totality statement and the simultaneous bound for all inputs
up to k. The threshold is chosen before k. Only slots for the parameters
are substituted, keeping the input and witness free in the bounded matrix.
[Transfer.lean](../GROWTH/Transfer.lean) reduces the huge-scheme bound to the
two arithmetic comparisons and a proof of the pure-scheme bound.

[Trial.lean](../GROWTH/Trial.lean) permits the nonzero initial row used
in the short manuscript. The original reflection trial fixes that row
at one. [Assembly.lean](../GROWTH/Assembly.lean) uses the very same trial
for all smaller inputs. [Input.lean](../GROWTH/Input.lean) keeps both
distinguished slots when returning to the original parameter list.
[Evaluate.lean](../GROWTH/Evaluate.lean) preserves all prior answers
when truncating the evaluation trace at the true bit.

[Square.lean](../GROWTH/Square.lean) and [Select.lean](../GROWTH/Select.lean)
work in any model of PA. For a fixed positive b and an edge cost d, take
W at least 32, b and d. For each k at least 2 + W²b, the largest scale
N = 2^(2^m) satisfying Nb + 2 ≤ k has kd ≤ 2^N. The level q(Nb + 1)
is strictly below q(k). [Room.lean](../GROWTH/Room.lean) uses this
choice to reduce the small trial problem to a construction at these
special levels. The construction of the rows and columns is still open.

## Verification

Branch builds check compilation. Integration must additionally check joint
imports and the declaration audit. The existing comparator covers the
original pure reflection target only. New endpoints need their own checks
against independently stated formulas. The original proof queue remains
closed and its pause notice stays in effect.
