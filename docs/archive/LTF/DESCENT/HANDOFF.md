# DESCENT

> Historical record from [the original development](../../README.md). See the [current proof map](../../../PROOF_MAP.md) for the completed results.

The four original inputs in `LTF/H6/PieceZF.lean` are open.
The current endpoint is `LTF.DESCENT.offsetLine`. It takes `OffsetSupply`
and returns the original `Pieces.Origin (I.Instruction.zf (.var 0))`.
The package audit checks each of the four exact `Case` types separately.
There is no unconditional delivery, result on main or final comparison yet.



## D-R — one-place prefix barrier

Checked proof revisions [d090e78](https://github.com/Rogerhu12/laver-reflection/commit/d090e78ebd33cbfe856c4510066fbaa2438f15de) ([run 49407852797](https://github.com/Rogerhu12/laver-reflection/actions/runs/49407852797/job/152074780347)) and [c0b99b2](https://github.com/Rogerhu12/laver-reflection/commit/c0b99b29400352b5be31e031d1e0bdba36b5988f) ([run 49408111408](https://github.com/Rogerhu12/laver-reflection/actions/runs/49408111408/job/152075695753)). Both passed build, independent statement, joint imports and declaration/axiom audit, ledger and evidence upload. Comparator skipped; no replay. First audit: 1461 modules, 52628 safe declarations, 35745 theorems, only the three permitted axioms.

* `World.numericSlotsDef` and `appendNumeric` make the exact occupied-slot condition usable in PA induction, including internal/nonstandard prefix lengths.
* `World.prefixBarrier` and `ClosedInput.prefixBarrier`: a positive ordinary translated block with no source Accept yields an actual residual row `Binders.Prov j c (S d) q` with `S j + d = t` (PA addition). The earlier occupied slots of its environment have numeral labels, its exact wrapper is positive, but every labelled choice at the next slot makes this residual body negative. `PrefixBarrier.unlabelled` supplies an actual positive InOmega choice outside the numeral copy. This is an existential barrier, not a claim of a unique least barrier or a trace from a predetermined environment.
* `PrefixBarrier.boundedNegative` proves the same residual negative for every member of every labelled numeral, including nonstandard PA bounds.
* `Prepared.failedTrialBarrier` consumes the original Need and AtIndex, conditional TopTests and Prepared, derives the positive output from the actual checked host and keeps its ClosedInput. `Prepared.barrierAtZero` puts all earlier occupied slots and a positive next choice in the same bottom cut. Neither requires full omega coverage.

Next: exclude the one-place barrier by an actual same-trial input (e.g. a targeted arithmetic witness/payment argument for the specific residual), or find a different route to the original contradiction. Ordinary bounds within the numeral copy alone do not exclude it. Prepared/conditional TopTests realization also remains open. All four original H6 inputs remain 0/4.

## D-R — bottom-cut arithmetic boundary

Checked [ae27abc](https://github.com/Rogerhu12/laver-reflection/commit/ae27abc40e3b9ff574c88e0652e6828a532cda7f), [run 49396200981](https://github.com/Rogerhu12/laver-reflection/actions/runs/49396200981/job/152033361609). Normal build, independent statement, joint imports, declaration/axiom audit and ledger/evidence succeeded: 1461 modules, 52621 safe declarations, 35739 theorems, only propext, Classical.choice, Quot.sound. No replay; comparator skipped. Predecessor 8eba560 failed solely on an open-command syntax error, repaired here.

* `World.omegaInside` and `Prepared.inductiveAtZero` use the exact initial cut already used by `Prepared.checked`. `Prepared.omegaAtZero` puts every represented natural in that cut. `Prepared.zeroPrefix` supplies the original MatrixAt for arity zero directly from Prepared, with no independent NumberCopy input.
* `World.labelNameDef` proves the external raw-name predicate for belonging to the numeric copy is PA-definable. `World.omegaOfLocalLabels` proves that representing that predicate as a set-language test even only on the inductive cut would imply coverage of every InOmega object.
* `Prepared.positiveAtZero` takes the original ClosedInput, host, same Prepared world, original derived matrix and positive Words tuple. It locates an occupied slot already in cut zero but outside every labelled numeral. `Prepared.positiveNoLocalCopy` rules out even a local represented-label test under these same hypotheses. Thus moving down the cut alone, or applying set separation directly to the externally PA-definable label predicate, cannot supply the missing comparison.

Remaining: same-trial Prepared and conditional TopTests construction, and the single-input acceptance implication for arbitrary arity. Do not infer internal set-language representability from raw PA definability. All four original H6 cases remain 0/4.

### Further paper observation (not a Lean-checked declaration)

Full omega coverage would actually be incompatible with a World carrying NumberOps and NumberCopy and the existing PA-definable compositional satisfaction. This follows from the ordinary diagonal argument, even allowing nonstandard parameters in DP.

To see it, suppose every InOmega object is labelled. By the checked membership, injection and arithmetic graph laws, the numeral map interprets the PA domain and its arithmetic on exactly that omega. For each *standard* first-order arithmetic formula translate terms by their finite graph formulas (variables by their designated slots, standard constants by finitely iterated successor of the empty set, addition/multiplication/power by the fixed graph templates), atomic relations by equality and membership, Boolean connectives by their set-language versions, and all quantifiers by quantifiers guarded by InOmega. Allocate fresh names syntactically. This is a primitive recursive translation of finite standard formula codes, with a PA-representable graph; at every standard input PA proves its correct unique output. Structural induction using World.standard, NumberCopy and the assumed coverage gives agreement for all standard formulas with arbitrary PA parameter values. For standard finite arity the corresponding NumericEnv exists: begin with the nil environment and write the finitely many labelled values to their distinct high slots. NumericEnv fixes the occupied slots and is PA-definable; the translated formula has no other free slots. Consequently the predicate saying that a standard arithmetic formula code has a true translation at a coded arithmetic assignment is PA-definable, by existentially quantifying the translation code and such an environment and using World.readsDef. It agrees with truth for all standard formulas at all actual assignments.

DP (LTF/A/Definable.lean) permits a finite list of parameters. Write the resulting standard truth formula as T(e,a,y) with the finite parameter tuple y evaluated at its actual value. Let pack(y) code its values in the free-variable order. The diagonal lemma with free parameters gives a standard formula L(y) for which PA proves L(y) iff not T(code(L),pack(y),y). In detail, use the PA-representable diagonal substitution function on formula codes, leaving y free: apply its graph to the distinguished code variable in the formula expressing the negated T test, and substitute that formula's own standard code. Its unique standard output is the code of L. In the given PA model, at the actual parameters, truth agreement for L gives the reverse equivalence L(y) iff T(code(L),pack(y),y), a contradiction. No external well-foundedness or standardness of the PA model is needed.

This observation requires formalizing the unrestricted finite-syntax compiler and the parameterized diagonal step before being entered as a checked theorem. It does not disprove the required single-input MatrixAt or provide an H6 case.

## D-R — earlier checked arithmetic interface

* `bb685379ed0898364c848a670067a7de00b6c7db` ([49373832601](https://github.com/Rogerhu12/laver-reflection/actions/runs/49373832601)): `numberCopy`, `numericSlots_iff_bounded`, `packBelow`, `missingSlot` and local scratch reads.
* `8279579101a39011891230b59983354427f95488` ([49384149283](https://github.com/Rogerhu12/laver-reflection/actions/runs/49384149283)): length uniqueness, actual assignment layout and graphVar/claimBoth/claimImp.
* `c1634e2da5903e29b70a7796f7cc7d6c3c4a0187` ([49384612752](https://github.com/Rogerhu12/laver-reflection/actions/runs/49384612752)): `numericCoded` supplies the actual PA definability predicates. `matrixFromSlots` uses `BoundedReading.matrix`, the concrete numeric environment and the *same* positive tuple to derive `PrefixPA.Accept t c (num 0)`, conditional on the bounded local laws and NumericSlots. All three revisions passed normal build, statement, joint imports and declaration/axiom audit; comparator skipped, no replay.
* `38ca171c2f2b847f3c1d41074029c3ceebb94ce3` ([49385040878](https://github.com/Rogerhu12/laver-reflection/actions/runs/49385040878)): bounded guards and both quantifier laws, using membership in one labelled numeral, not omega surjectivity.
* `fcff75144cebf403c870e5f726042a4bc64ac656` ([49385472871](https://github.com/Rogerhu12/laver-reflection/actions/runs/49385472871)): both relation laws, zero and bottom.
* `023f67ec53ccd8a647d9b5a9ca9ace9ca79bc975` ([49385688403](https://github.com/Rogerhu12/laver-reflection/actions/runs/49385688403)): successor and all three arithmetic graph laws; `numericMatrixLaws` supplies all 13 local laws for the concrete numeric reading; `numericHit` uses those and numericCoded on the original derived matrix and actual labelled tuple.
* `6ebdaa62a3c2d91f65519c5e5aa132ee3c12d814` ([49385957930](https://github.com/Rogerhu12/laver-reflection/actions/runs/49385957930)): `matrixAtZero` closes MatrixAt for the zero-length prefix given NumberCopy; `matrixAtOfBounds` isolates the needed bound on the actual positive tuple. `ClosedInput.beyondCopy` proves that any positive matrix on the same failed input has an occupied slot outside every labelled numeral. This is not a contradiction in a larger represented omega.
All four runs passed build, independent statement, joint imports, declaration/axiom audit and ledger/evidence. Comparator skipped; no replay.

Remaining: obtain a positive tuple in the numeric copy (or a direct same-input acceptance argument), and construct Prepared and conditional TopTests for the same Need, AtIndex and unique ClosedInput. No assertion of full omega surjectivity or unbounded trial availability. MatrixSupply/offsetLine remain conditional; original cases 0/4. Keep the original signatures and default budgets.

## Handoff to D-R, 15 December 2026 (Taipei)

Continue on `integration/DESCENT`. The coordinator has stopped editing the
proofs. Confirm pickup under the public alias D-R in [issue 1](https://github.com/Rogerhu12/laver-reflection/issues/1)
and follow the [shared queue](https://github.com/Rogerhu12/laver-reflection/blob/queue/QUEUE.md).
The last checked proof revision [b70dcdc](https://github.com/Rogerhu12/laver-reflection/commit/b70dcdc223ab62cdf3a066017131c3cfa4c14918)
passed [run 49337469685](https://github.com/Rogerhu12/laver-reflection/actions/runs/49337469685)
in 38 seconds. The audit covered 1,455 modules and 52,399 safe declarations,
including 35,559 theorems. The comparator was skipped. Use branch CI for
compilation and repairs. Never run or re-enable kernel replay, including
on historical commits. Earlier run descriptions below are historical only.

* Start in `Focus.lean` with `MatrixSupply.offset`. Preserve `Need`,
  `AtIndex` and the unique `ClosedInput` at the **same** failed trial.
  Construct `Focused ρ m s t c`, including `Prepared C U`, the conditional
  top tests when the index is used, and `U.MatrixAt t c`.
* The open arithmetic step must carry the derived internal bounded
  reading at `Words t v` to an actual witness for
  `PrefixPA.Accept t c (num 0)`. Use the fixed input and record.
  No unbounded supply of trials or surjectivity onto the entire
  represented omega is available.
* One lead, **not yet imported or checked here**, is
  [6ef3e84](https://github.com/Rogerhu12/laver-reflection/commit/6ef3e84b45b529d1fb6448ffbf111b2583d702ab)
  in TOP3. Check the numeral path, order, graph and arithmetic files,
  especially `Numbers.existsAt`, `Numbers.members` and the arithmetic
  operations, against `World.presentation` in `Adapter.lean`.
  See also `SUPPLY.Output.invertMatrixExact` and `I.Translate.Internal.Reading`.
  Share exact dependencies with T1-R, T2-Q and T3-R before changing
  any common interface.
* Deliver all four original cases in
  [PieceZF](https://github.com/Rogerhu12/laver-reflection/blob/b70dcdc223ab62cdf3a066017131c3cfa4c14918/LTF/H6/PieceZF.lean#L78-L99),
  including the arbitrary internal scheme inputs at tags 7 and 8.
  Apply `Pieces.ZF.line` at H6, remove outstanding supply hypotheses and
  record the exact declaration types and green SHA. The current count
  of unconditional cases is **0/4**.

## Verified baseline

[52e4d1e](https://github.com/Rogerhu12/laver-reflection/commit/52e4d1e2fe1bc21153ce2bfbd5931a04b3cbcb58)
passed [run 49302017588](https://github.com/Rogerhu12/laver-reflection/actions/runs/49302017588).
The build, independent statement test, joint imports, declaration audit,
full replay and fresh replay passed. The comparator was skipped.

* `obstruction` proves PA negations of unrestricted validity at the
  bottom for union, power set, one separation and one replacement.
  The ambient failed trial is essential.
* `withTailPA` proves every case with a nonempty older tail.
  `oneRow` preserves arbitrary internal matrix codes, the actual host
  proof, both priors, and the singleton check.

[cb19e0a](https://github.com/Rogerhu12/laver-reflection/commit/cb19e0ae823881021ab1603b6aadd8cc1657204c)
passed [run 49310153647](https://github.com/Rogerhu12/laver-reflection/actions/runs/49310153647).
All library gates including both replays passed. The audit covered
1,306 modules with 49,579 safe declarations, including 33,528 theorems.
The final comparator was skipped.

## Adjacent readings

1. `interiorPA` shows that the occurrence is strictly behind the head
   of the full host. The proof handles both translation branches.
2. `Span.absent`, `Code.readSep`, `Code.readRepl` and `Code.closeInduction`
   use the original compiled programs. The temporary for uniqueness,
   both set names and the order of updates in the image clause are
   checked explicitly for nonstandard inputs.
3. `Adjacent.valid` constructs all four witnesses on a separate
   compositional reading. The boundary collects the double members,
   subsets and range. A lower cut using an upper parameter proves
   descent of upper subsets. For replacement, the very same internal
   matrix and assignment give functionality upstairs and an old value
   at every old input. The upper witness is reflected at the actual
   formula code.
4. `Slices.zf` proves soundness of all nine raw ZF choices using the
   well-founded quotient of the raw levels. `World.logical` handles all
   seven logical choices, including the fixed Horn catalogue.
   `Slices.sound` checks an entire internal proof by induction on
   segments, retaining both cuts used by a mixed modus ponens.
5. `Bridge.lean` returns to the original PA sequents via failure of
   the original bounded arithmetic hit. Nothing identifies a new set
   with a nonexistent old H6 name.

## Records and the largest required iterate

* `Tests` and `Records` express the collection predicates at actual
  assignment slots. Restriction keeps the higher parameter.
* `LiftEnv` constructs an upper assignment before any formula is
  specified. `Tarski` and `Shift` use the elementary shift of G's raw
  arena to bring upper witnesses back to the bottom cut. The test
  name must have a preimage only when all parameters are old.
* `Dial`, `Numeral`, `Digits`, `Value` read the two alternating numeral
  programs at every PA index, prove uniqueness and derive naturalness.
  `Packed` and `Adapter` present the very same quotient to TOP3.
* `Peak` finds a largest checked E index actually occurring, using
  induction bounded by the original proof code. `Orbit` constructs the
  critical sequence by PA induction, using TOP3's invariant.
  `Motion` uses one pair of stages and one action to validate every
  required E instance at or below that index. The language, both full
  tables and the same graph are retained at every internal width.
* `Assembly` combines the above. A ZF-only host needs no embedding.
  `recordLine` has exactly the original ZF origin as its conclusion.

[fb1f34f](https://github.com/Rogerhu12/laver-reflection/commit/fb1f34f0bb8da69978ad8f2b9353f7a8e8a29947)
passed [run 49316248791](https://github.com/Rogerhu12/laver-reflection/actions/runs/49316248791).
All library gates and both replays passed. The audit counted 1,349
modules, 50,522 safe declarations and 34,216 theorems under the three
permitted axioms. The final comparator was skipped.

## One offset system for the full tape

* `FinalLevel`, `History`, `Action` and `TopAction` read the common
  action at the actual index plus three. The raw TOP3 history and
  the compiled numeral program name the same object. An upper E
  instance transfers at its exact checked code.
* `Initial`, `Inductive` and `InitialZF` use an initial segment closed
  under membership and subsets. The segment itself is an inductive
  set. All nine raw ZF tests and the entire tape follow.
* `Travel.reflect` takes a higher witness with old parameters back to
  cut zero by PA induction through the actual internal height. Two
  one-place tests suffice at each step. `OffsetCuts` recovers the
  boundary, closure and higher separation from the same TOP3 data.
* `Repair`, `RepairWF` and `RepairOps` make the satisfaction equations
  total on raw inputs. `Repair.sameCode` proves the identity on every
  well-formed input. No proof code or checker is changed.
* `Clip`, `PartTruth` and `Part` construct the lower naming and
  satisfaction from the upper one. `Prepared.checked` now needs no
  second truth predicate and no independent embedding, tables or
  rank witnesses. `SingleTrial` keeps the original trial and the
  maximal checked E line, using the current ZF line if E is absent.

[135b58e](https://github.com/Rogerhu12/laver-reflection/commit/135b58ea9a71fd1542025320884c47963757b0ba)
passed [run 49324357125](https://github.com/Rogerhu12/laver-reflection/actions/runs/49324357125).
The statement test, build, joint imports, audit and both replays
passed. The audit covered 1,416 modules, 51,902 safe declarations and
35,144 theorems. The final comparator was skipped.

## A single closed arithmetic instance

* `ClosedInput.unique` fixes the arity, original bounded matrix,
  closed matrix and whole instance from the actual parameters.
* `ClosedInput.noAccept` uses the positive game for precisely that
  instance. An accepting numerical witness would open the original
  block in the same host.
* `PeriodInput.witness` takes the period level and table from the
  particular trial at the prescribed count. The inverse estimate
  puts the distinguished exponent within its range. It would produce
  an accepting tuple, so `ClosedInput.ordinary` forces the ordinary
  translation. No LT hypothesis or extra trial is needed.
* `World.unroll` uses PA induction on the internal prefix length.
  Each opened witness is in the represented omega and is recorded
  at its actual slot. `ClosedInput.extract` gives a derived bounded
  matrix at that tuple.
* `MatrixSupply.offset` feeds the existing `offsetLine`. Only one
  bounded comparison at the fixed closed input is still needed.
  The comparison must turn a positive reading at represented numbers
  into a positive arithmetic instance at some coded numerical tuple.

## Outstanding construction

`MatrixSupply` remains open. For the same `Need`, `AtIndex` and `ClosedInput`,
construct the TOP3 system and the single upper reading with the raw
label agreement, old default name, local and moving tests of `Prepared`.
Prove the rank tests if E occurs. Supply the bounded comparison
`World.MatrixAt` on that same interpretation. No identification of
its entire omega with the ambient PA model has been assumed.
The maximal index is internal and does not provide the rank data.
A single trial has the prescribed count. It does not entail unbounded
trial availability.

`LTF/TOP3/Leaf.lean` is the unchanged shared dependency from
`56b7eb952cd0`. The raw checker and Horn register lemmas under
`LTF/RULES` are unchanged dependencies from `eec5a1a12624`.
The raw instance inversion, full matrix dependencies and definability
proof in TOP3 and TOP2 are unchanged from `dd447365a05b`.
The offset system and rank construction are unchanged from
`390eef2dbd15`. The trial, inverse, positive game and arithmetic budget
dependencies are unchanged from `30f4c19eee40`. Package tests use `lake build LTF.DESCENT.Audit` and joint remote CI.

## D-R — 15 December 2026 (Taipei)

Checked `82e657878c0b86aa514fe98cfa597019ac62fa3e`, [run 49362255674](https://github.com/Rogerhu12/laver-reflection/actions/runs/49362255674): build, independent statement, joint import and declaration/axiom audit passed; comparator skipped; no replay. In `Focus.lean`, `World.packDigits`/`packValues` pack the actual occupied slots in newest-first source order, with `Drops z t 0`. `BoundedReading.matrix` uses only bounded-matrix laws and coded predicates for the original derived Horn row, not the unbounded binder or answer invariant. These are not `MatrixAt` yet.

Four unchanged TOP3 dependencies (NumeralPath, NumeralOrder, NumeralGraph, NumeralArithmetic) reused from `6ef3e84b45b529d1fb6448ffbf111b2583d702ab` at `c54c4e16d8b311386b1a86cc4353dce7226cece0`. Candidate `39da62fc27ab02051ce2a0d39ea13ac30ee1f749`, [run 49362858244](https://github.com/Rogerhu12/laver-reflection/actions/runs/49362858244), adds same-world digit alignment, awaiting CI as of this entry.

Next: define concrete bounded Reading via actual occupied-slot alignment; prove Coded and local laws on this World. A bounded quantifier over a known numeral needs only Numbers.members. Words alone gives membership in the represented omega, not numeric labels: still obtain a positive tuple in the numeric copy for the same input and trial, without full omega cover. Construct Prepared and conditional TopTests for that trial. H6 cases remain 0/4. Current workflow only; no kernel replay.
