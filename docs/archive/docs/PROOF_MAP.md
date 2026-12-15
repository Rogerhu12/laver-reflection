# Proof map

> Historical record from [the original development](../README.md). See the [current proof map](../../PROOF_MAP.md) for the completed results.

The [independent statement](../../../src/Challenge/LaverReflectionChallenge.lean)
asks for one closed PA derivation. The two directions use the same
arithmetization of the proof predicate and the same period sentence.
The [ledger](WORK_LEDGER.md) records which inputs have been checked.

## The closed derivation

Start at [LaverReflection.pa_equivalence](../../../src/Solution/LaverReflectionSolution.lean).
The direct proof is [TOPQUOT.proof](../../../LTF/TOPQUOT/Proof.lean).

1. [TOPBACK.finish](../../../LTF/TOPBACK/Finish.lean) pairs the two implications in
   the PA calculus. The upper half is [EXPORT.upper](../../../LTF/EXPORT/Assembly.lean).
   The lower half uses [IMPORT.lower](../../../LTF/IMPORT/Closed.lean) and
   [TOPBACK.lower](../../../LTF/TOPBACK/Joint.lean).
2. [TOPQUOT.supply](../../../LTF/TOPQUOT/Proof.lean) takes a rejected input in
   an arbitrary PA model. [Digit.paired](../../../LTF/DESCENT/ArithmeticJoint.lean)
   gives the common geometry and every arithmetic matrix on one model.
   Instantiation at the original indices supplies the required receipt.
3. [fromCounter](../../../LTF/TOPQUOT/JointDemand.lean) obtains arbitrarily long
   checked trials. [scoredNear](../../../LTF/TOPNEAR/Realized.lean) pays the
   geometric and logical requirements together with
   [the arithmetic schedule](../../../LTF/DESCENT/ArithmeticTrial.lean).
4. [Coupled.choose](../../../LTF/TOPQUOT/JointTrace.lean) selects both predicates
   on the same finite approximations. [jointKit](../../../LTF/TOPQUOT/JointSupport.lean)
   gives the interpretation. [commonFront](../../../LTF/TOPQUOT/Front.lean)
   carries the moving names through the two projections.
5. [Receipt.reads](../../../LTF/TOPBACK/Joint.lean) reads the checked proof using the
   rank and embedding argument. [Digit.matrix](../../../LTF/DESCENT/ArithmeticResult.lean)
   reads the bounded arithmetic matrix on the same interpretation.
   [Receipt.accept](../../../LTF/TOPBACK/Joint.lean) combines these to contradict
   rejection of the ordinary instance.

## Earlier assembly interfaces

The remaining sections document the original decomposition. The parameter
lists describe those interfaces and are not hypotheses of the closed theorem.

1. [Direct.target_iff](../../../LTF/Integration/Compare.lean) relates the
   implementation to the independent statement. The LT formulas agree
   by reduction. The reflection conversions are listed below.
2. [I.assemble](../../../LTF/I/Assembly.lean) pairs the proof that LT implies
   reflection with the proof that reflection implies LT.
3. [I.assembleAll](../../../LTF/I/Integration.lean) exposes the line cases and
   adjacent-level construction. Its three data arguments are shared
   by all 28 proof arguments. A result for a different query, trial or
   interpretation needs an explicit connection to the one used here.
4. [Reading.topOfRecord](../../../LTF/I/Integration.lean) uses six record proofs
   and six level proofs. [Reading.readMatrix](../../../LTF/I/Dispatch.lean)
   uses the resulting high-level instance together with the other proof
   cases, the descent and the readback. [Plan.lower](../../../LTF/I/Selection.lean)
   applies the finite witness argument to the supplied trials.

## Complete argument list of I.assembleAll

The first three rows specify data. The remaining rows are proof obligations.
Each group names a work package. The types use the local abbreviations in
the [source](../../../LTF/I/Integration.lean).

| Argument | Type | Group | Mathematical role |
| --- | --- | --- | --- |
| `r` | `Reading` | F, I | Choose one plan, one interpretation of proof lines and one sequence of level predicates. |
| `q` | `Query 8` | E | Choose the binary query whose record will govern every visit. |
| `a` | `Levels` | G | Choose the lower and upper domains, copy graph, raw membership edge and equivalence relation. |
| `c` | `FixedProof` | C, B | Produce a checked pure ZF tape for the fixed implication. See the two inputs below. |
| `d` | `Coordinates` | D | Derive the supply of trials admitting zero, uniformly in the internal length. |
| `extend` | `r.plan.Extend` | F | Extend a finite realization when a search succeeds and when it has no result. |
| `zero` | `r.plan.Zero` | F | Start a history for a number name at zero. |
| `move` | `r.plan.Move` | F | Advance the history of that name through one successor. |
| `tail` | `r.plan.Tail` | F | Recover the original parameter list from the same numerical history. |
| `names` | `r.plan.Names` | F | Find an eligible name at each required position of the chosen witness list. |
| `initial` | `r.plan.Initial` | F | Bound these values by the level of the previously chosen trial. |
| `checks` | `Classify` | B | Classify the head of every accepted proof into the five instruction classes. |
| `logic` | `r.Logical` | G, I | Validate the logical and equality axioms, with capture-free substitution. |
| `zf` | `r.ZF` | G | Verify the ZF axioms, including separation and replacement for internal formula codes. |
| `make` | `q.Make r.selected` | E | Choose a record before the query time and both inputs. |
| `time` | `q.Time r.selected` | E | Establish the time bounds and qualification at the answer column. |
| `domain` | `q.Domain r.selected` | E | Prove the low-input bounds, range condition and synchronized gate. |
| `decision` | `q.Decision r.selected` | E | Derive the opposite sign when the positive guard fails. |
| `forward` | `q.Forward r.selected` | E | Rule out a positive guard combined with a failed membership reading. |
| `reverse` | `q.Reverse r.selected` | E | Rule out a membership reading combined with the opposite guard. |
| `unit` | `a.Unit (r.qualified q)` | G | Represent the range of inclusion by a raw row using this record. |
| `trim` | `a.Trim (r.qualified q)` | G | Restrict a raw row to the upper domain. |
| `wf` | `a.WellFounded (r.qualified q)` | G | Show that a row belongs to the upper domain if all its members do. |
| `inc` | `a.Inclusion (r.qualified q)` | G | Transport membership in the lower domain along the copy graph in both directions. |
| `inv` | `a.Invariant (r.qualified q)` | G | Prove that changing representatives preserves the induced membership test. |
| `top` | `r.Top q a` | G | Realize the active numeral instance at level m + 3 using this representation. |
| `down` | `r.Back` | G | Descend through the levels by internal induction at the same numeral. |
| `bottom` | `r.Base` | G | Translate level zero into validity of the current proof line. |
| `mp` | `r.Apply` | G, I | Preserve validity under modus ponens using the indicated earlier results. |
| `gen` | `r.Generalize` | G, I | Preserve validity under generalization for the required assignments. |
| `read` | `r.Read` | F, I | Recover the arithmetic matrix from the interpreted final line in the original trial. |

## Inside the pure ZF tape

The argument `c` requires a closed witness of `B.UpperInput`. In the
[fixed tape](../../../LTF/Integration/FixedTape.lean) the two inputs can meet
at `Direct.withTail`. The [stage deductions](../../../LTF/C/FixedStages.lean)
give another entry point to the same obligation.

| Part | Required mathematical step | Consumer |
| --- | --- | --- |
| C, rank levels | Extract the rank restrictions, initial segments and elementary transfer from the given embedding. | [AppliedCut](../../../LTF/C/AppliedCut.lean) |
| C, product | Use the same graphs for the truncated product. Prove closure, strict descent, the critical point law and left self-distributivity. | [LocalProduct](../../../LTF/C/LocalProduct.lean) and `Direct.segmentGoal` |
| C, arithmetic | Identify a finite classical table, prove the least positive return bound and construct the actual translated arithmetic graphs. | `Checked Direct.readout` |
| B, generation | For every internal exponent k, append the numeral calculation and the single instance at k + 2. | [generator_PA](../../../LTF/B/Uniform.lean) and [Scan.generated](../../../LTF/I/Scan.lean) |
| A, reflection | Use the fixed instance and its evaluation equation to obtain the required LT sentence. | [upper_of_generated](../../../LTF/A/TruthEquation.lean) |

## Inside the finite witness argument

* [Coordinates](../../../LTF/I/Endpoint.lean) requires a PA proof of
  [dataSentence](../../../LTF/D/Emit.lean). Keep both positive cells strictly
  above the base, with the required action and separation. Zero is the
  input admitted by the trial. The original parameter list is unrestricted.
* [Decode.finish](../../../LTF/Integration/Readback.lean) specializes the argument
  to grouped tests. Its three stage sequents use one realization predicate.
  Its `Sign` input connects the translated conclusion to a marked matrix
  cell. Its `top` input already includes the result of `topOfRecord`.
  This specialization overlaps the table above.
* [Query.qualify](../../../LTF/I/Record.lean) quantifies the record outside
  all three query variables. [Levels.represent](../../../LTF/I/Adjacent.lean)
  must use that record in the same eight-slot context. The active
  numeral comes from the checked proof line. No uniform set-theoretic
  embedding axiom is available.

## Complete conversion list of Direct.target_iff

The two four-argument blocks have opposite orientations.
[Direct.transfer](../../../LTF/Integration/Compare.lean) transforms a checked tape
from p to q, then uses reflection for q to derive reflection for p.
The truth implication therefore runs in the reverse direction.

| Argument | Type | Group | Mathematical role |
| --- | --- | --- | --- |
| `hf` | `Formation independent implementation` | H | Recognize the block and assignment in the implementation. |
| `hs` | `Substitution independent implementation` | H | Keep the same closed instance code in the implementation. |
| `hc` | `Recode independent implementation` | B | Turn the independent translation and proof into an accepted implementation pair. |
| `ht` | `ReadTruth independent implementation` | H | Read back independent truth from implementation truth. |
| `ifm` | `Formation implementation independent` | A | Recognize the block and assignment in the independent syntax. |
| `isub` | `Substitution implementation independent` | A | Keep the same closed instance code in the independent trace. |
| `ic` | `Recode implementation independent` | B | Turn the implementation translation and proof into an independent pair. |
| `it` | `ReadTruth implementation independent` | H | Read back implementation truth from independent truth. |

The [translation](../../../LTF/I/Upper.lean) has a special branch for the
fixed period block. The general conversions must handle it as well as
ordinary translation. The fixed-instance variant in [A4](../tasks/next/Period.md)
would restrict one conversion to the outputs of the period generator.
It requires its own checked application to the independent endpoint.

These tables count function arguments. They do not predict proof size
or the proportion of mathematics finished.
