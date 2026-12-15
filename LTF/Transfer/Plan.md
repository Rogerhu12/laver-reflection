# Arithmetic comparison and single-threshold growth

Start with [the four PA formulas](Statement.lean). The file imports the theory,
the matrix encoding and the Laver table language. It takes a four-slot
bounded verifier as its only parameter. [Check.lean](Check.lean) uses
definitional equality to compare each formula with the corresponding
implementation. [Main.lean](Main.lean) gives the closed derivation

```lean
LTF.Transfer.checked :
  Laver.Arith.PA (LTF.Transfer.Statement.goal LTF.GROWTH.Machine.verifier)
```

## What the formulas say

1. For every closed arithmetic translation, the theory with one positive
   huge axiom per numeral and the pure embedding theory prove it under
   exactly the same conditions. Their proof codes can differ.
2. PA proves that LT is equivalent to uniform arithmetic existential
   reflection over this huge-cardinal scheme.
3. Assuming LT, a proof of totality for a bounded arithmetic matrix
   yields witnesses at every input. A single positive threshold works
   for all later levels. At level $k$ each input $x\le k$ admits a
   witness $y$ satisfying $y+1 \lt q(k)$.
4. The program version accepts a proof with two unrestricted existential
   quantifiers, for the record and then the output. At every input there
   is a halting computation. Beyond one threshold, for every $x\le k$
   some complete record $c$ at input $x$ has output $z$ with
   $z \lt c \lt q(k)-1$. All successful records for that program at $x$ have
   output $z$.

The [threshold graph](../GROWTH/Threshold.lean) defines $q(k)$ as the
least positive level whose first-row period reaches $2^k$. Its graph
is total and single-valued under LT. The first two conclusions do not
assume LT. The last two have LT inside the PA formula.

The four conclusions and the intermediate comparisons are available separately.

| Result | Declaration |
| --- | --- |
| Huge scheme and pure embedding scheme | [LTF.Transfer.arithmetic](Equivalence.lean) |
| All pure set-theory conclusions, both theories with choice | [LTF.Transfer.setSentences](Equivalence.lean) |
| Arithmetic consequences, both theories with choice | [LTF.Transfer.measures](Equivalence.lean) |
| Reflection equivalence | [LTF.Transfer.reflection_iff](Equivalence.lean) |
| Bound for all bounded matrices | [LTF.Transfer.boundedWitness](Growth.lean) |
| Full computation and unique output | [LTF.Transfer.totalProgram](Growth.lean) |

## Starting with an input

[Applications.lean](Applications.lean) derives `LTF.Transfer.fromInputs`.
It includes the statement above and lets the caller start before
substitution or translation.

* [Sentences](Inputs.lean). The [grammar](Language/Syntax.lean) checks
  variable scope and the arithmetic constructors 0 through 14. Its
  rows contain no translation. PA proves that every closed sentence
  has a unique translation and compares the three proof predicates
  on this one code. The original compressed existential block has
  its own translation clause in the reflection proof.
* [Matrices](MatrixInput.lean). Start with a bounded matrix and
  a parameter list of the right length. PA produces the substitution
  trace and translated totality sentence, preserving the witness
  and input slots. Under LT a proof in any of the three theories
  yields totality and the single-threshold witness bound.
* [Programs](ProgramInput.lean). Start with the program number alone.
  PA substitutes it above output, record and input. With LT and
  a proof in any of the three theories the result bounds the complete
  record for the original input and determines the unique output.

The [existence proofs](Language/Complete.lean) work in arbitrary
PA models, including for nonstandard codes and parameter lists.
They need neither LT nor a proof of totality.

## Five mathematical inputs

| Input | Source | Role |
| --- | --- | --- |
| Choice removal | [CHOICE.arithmetic](../CHOICE/Arithmetic.lean) | Pass between the two embedding theories on each arithmetic conclusion. |
| Measure from an embedding | [Standard.derivedTape](../HUGE/Seed/Finish.lean) | Prove $E(n)\to H(n)$ for positive $n$. |
| Embedding from a measure | [Standard.collapseTape](../HUGE/CollapseStatement.lean) | Prove $H(m+2)\to E(m)$ for the original index $m$. |
| Finite witnesses | [witness and doubleWitness](../GROWTH/Witness/Result.lean) | Choose a single trial length for all inputs, including the original two-witness program formulation. |
| Small trials | [small](../GROWTH/Small/Complete.lean) | For every sufficiently large $k$ construct a trial at a level strictly below $q(k)$ which admits input $k$. |

The [assembly](Remaining.lean) separates the first three inputs from
the last two. [Equivalence.lean](Equivalence.lean) closes the comparison.
[Growth.lean](Growth.lean) needs only the forward transfer to pass from
the huge scheme to the pure one in the totality premise. The
reverse collapse only enters the comparison and reflection equivalence.

[The two conversions](Equivalence.lean) also compare the pure
set-theory proof predicates of $T_H$ and $T_E+\mathrm{AC}$ on every
conclusion code. The proof restricts to arithmetic when it removes
the axiom of choice.

## Proof codes and indices

The [proof predicates](Interface.lean) share an arithmetic translation graph.
A closed sentence uses tags 13 and 14 for unbounded arithmetic quantifiers.
Tag 15 admits the original compressed existential block. The
[reflection transfer](Use.lean) keeps the parameters and partial truth
predicate fixed while replacing the proof predicate.

The [huge checker](../HUGE/Theory.lean) accepts an instance only
after seeing a numeral derivation with a positive index. The
[measure formula](../HUGE/Measure.lean) uses the entire powerset of
the last cardinal as the underlying space. Fineness, normality and
all the order-type requirements refer to the same ultrafilter.

The two arguments in arbitrary first-order ZFC structures give finite
derivations by [completeness](../HUGE/Completeness.lean).
The [numeral substitution](../HUGE/Transport.lean) and
[two-step shift](../HUGE/Shift.lean) are then performed in the arithmetic
model. This order matters because the source proof may use nonstandard
numeral codes. [Replace.lean](../HUGE/Replace.lean) replaces the
appropriate proof rows while keeping the conclusion fixed.

## Programs

[Machine.lean](../GROWTH/Machine.lean) encodes the instruction table
and all configurations of a deterministic register machine. The verifier
takes output, history, input and program in slots 0 through 3.
[Execution.lean](../GROWTH/Execution.lean) interprets the verifier, and
[Determinism.lean](../GROWTH/Determinism.lean) compares two histories
even if their encodings use different bases.

[ThreeSlots.lean](../GROWTH/ThreeSlots.lean) substitutes the program
above the three other slots. [Unpacked.lean](../GROWTH/Unpacked.lean)
uses the two existential quantifiers in the supplied proof of totality
directly. The inequality between the output and the record follows from
the verifier. [Domination.lean](../GROWTH/Domination.lean) expresses
every output comparison in PA itself.

## Verification

The GitHub integration build imports every module together, audits the
declarations and checks the independent original reflection challenge.
The export comparator concerns that original challenge. The extension
has its own formula checks in this directory. No kernel replay is used.
