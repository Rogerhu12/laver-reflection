# Proof map

[Overview](../README.md) · [Source directories](../LTF/README.md) · [Verification](WORK_LEDGER.md)

The starting point is [`LTF.lean`](../LTF.lean). The three names below
give closed derivations in PA. No further hypotheses have to be supplied.

| Declaration | What to inspect |
| --- | --- |
| [`LTF.TOPQUOT.proof`](../LTF/TOPQUOT/Proof.lean) | The original equivalence for the pure embedding scheme |
| [`LTF.Transfer.checked`](../LTF/Transfer/Main.lean) | The four formulas for comparison, reflection and growth |
| [`LTF.Transfer.fromInputs`](../LTF/Transfer/Applications.lean) | The same conclusions with the existence of the required translations and substitutions |

## From finite tables to reflection

[`LT.LTForm`](../LT/LTForm.lean) gives the bounded test for a table,
the period sentence and its interpretation on ordinary natural numbers.
The [independent challenge](../src/Challenge/README.md) fixes the arithmetic
sentence, the embedding theory's proof predicate and the truth predicate
for existential formulas with parameters.

The two directions meet at [`TOPBACK.finish`](../LTF/TOPBACK/Finish.lean).
The proof pairs the implications in the PA calculus.

### Reflection implies LT

For an arbitrary exponent the proof builds a proof tape for the
translated period statement. Reflection then returns a witness for
the period bound. The construction must work at nonstandard exponents
in a model of PA as well.

1. [`TRACE.input`](../LTF/TRACE/Upper.lean) supplies the input for the fixed period block.
2. [`EXPORT.uniform` and `EXPORT.tape`](../LTF/EXPORT/Assembly.lean)
   produce the closed translation and the checked tape for that very instance.
3. [`EXPORT.upper`](../LTF/EXPORT/Assembly.lean) derives the implication
   from reflection to LT for the independent predicates.

### LT implies reflection

Suppose an internal proof concludes an arithmetic instance but the
instance fails the arithmetic truth test. The construction has to
read the proof and its matrix in the same interpretation, with the
original assignment.

1. [`fromCounter`](../LTF/TOPQUOT/JointDemand.lean) supplies arbitrarily
   long finite trials. [`scoredNear`](../LTF/TOPNEAR/Realized.lean) and the
   [arithmetic schedule](../LTF/DESCENT/ArithmeticTrial.lean) impose the
   geometric and arithmetic requirements on a common trial.
2. [`Coupled.choose`](../LTF/TOPQUOT/JointTrace.lean) selects both predicates.
   The [joint interpretation](../LTF/TOPQUOT/JointSupport.lean) and
   [moving names](../LTF/TOPQUOT/Front.lean) keep their assignments aligned.
3. [`Digit.paired`](../LTF/DESCENT/ArithmeticJoint.lean) supplies one
   interpretation with both the embedding data and every internal matrix.
   [`TOPQUOT.supply`](../LTF/TOPQUOT/Proof.lean) specializes it to the
   rejected input.
4. [`Receipt.reads` and `Receipt.accept`](../LTF/TOPBACK/Joint.lean)
   contradict rejection. [`IMPORT.lower`](../LTF/IMPORT/Closed.lean)
   carries the resulting implication to the independent proof predicate.

The [solution file](../src/Solution/LaverReflectionSolution.lean) gives
this derivation the exact theorem name used by the comparator.

## From embeddings to finite huge cardinals

The two axiom schemes are indexed by numerals. Replacing a line in a
proof must preserve its conclusion and the numeral on that line.
[`HUGE.Replace`](../LTF/HUGE/Replace.lean) implements this replacement.

| Step | Result | Implementation |
| --- | --- | --- |
| Remove choice on arithmetic sentences | $T_E+\mathrm{AC}$ and $T_E$ agree on arithmetic | [`CHOICE.arithmetic`](../LTF/CHOICE/Arithmetic.lean) |
| Derive a measure from an embedding | $E(n)\Rightarrow H(n)$ for $n\ge1$ | [`Standard.derivedTape`](../LTF/HUGE/Seed/Finish.lean) |
| Recover the required embedding | $H(m+2)\Rightarrow E(m)$ | [`Standard.collapseTape`](../LTF/HUGE/CollapseStatement.lean) |

[`Transfer.setSentences`](../LTF/Transfer/Equivalence.lean) uses the
last two steps to compare the two schemes with choice for every
pure set-theory conclusion. [`Transfer.arithmetic`](../LTF/Transfer/Equivalence.lean)
uses all three. The [reflection transfer](../LTF/Transfer/Use.lean)
keeps the formula code, parameters and truth predicate fixed.

## From totality proofs to bounds

The [finite witness argument](../LTF/GROWTH/Witness/Result.lean)
chooses one length that works uniformly for all the relevant trials.
The [small-trial construction](../LTF/GROWTH/Small/Complete.lean)
provides a trial below the [first-return threshold](../LTF/GROWTH/Threshold.lean).
Together they bound witnesses at every input $x\le k$ for all sufficiently
large $k$. The matrix and the program have different input layouts.

| Input | Preserved slots | Conclusion |
| --- | --- | --- |
| [Bounded matrix](../LTF/Transfer/MatrixInput.lean) | Witness, original input | Totality and $y+1 \lt q(k)$ |
| [Register program](../LTF/Transfer/ProgramInput.lean) | Output, complete record, original input | Totality, $z \lt c \lt q(k)-1$ and uniqueness of the output |

The [language proof](../LTF/Transfer/Language/Complete.lean) produces
the translation and substitution records before any proof of totality is
supplied. The [extension guide](../LTF/Transfer/Plan.md) follows the code
through the verifier and the separate formula checks.
