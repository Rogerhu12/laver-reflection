# TOP-2: language and both satisfaction relations

Owner: T2-Q. Work branch: `integration/TOP-2`. Task: T13–T17. Status: DOING.

## Inputs and checks

Read baseline `c28bca64892ab7a1ceb7cb9462b22888b868ab88`, root README,
live queue, `tasks/next/H6.md`, `tasks/next/L1.md`, the original Top
consumer, and the H6 rank and table obstructions. Queue claim:
`28bf2ed1ca4b6da1459caa40718bf0b8791e421d`.

First candidate: `c70f2a6f7d05ba3df1f64d82cd06d45dabcf3c54`, submitted to
Actions run `49268481857`. Its build completed with one error in `Update.exchange_of_rows`: a rewrite
did not reduce a lambda. The proof is now an explicit equivalence chain.
Language, LanguageRows, LanguageRank and Table compiled in that run. The
full package audit and replay did not run, and no checked delivery is claimed.
Compilation and replay use GitHub Actions only. The independent Challenge,
comparator, default proof budgets, and audit/replay gates are unchanged.

The old concrete H6 representation cannot supply positive-width full
satisfaction sets or the required rank levels. The new generic lemmas use
an arbitrary ambient relation and the actual rank equations. No fixed-k
or standard-width restriction is substituted for the internal width.

## Construction now drafted

`Language` and `FullTable` decode the full original tests. Language is
constructed inside a genuine limit rank by one literal separation matrix.
Its internal induction uses the appropriate separated set, without an
external syntax recursion. Rank comparison derives source-level membership
in the target from their actual histories, ordered indices, separation
and foundation.

`fullTableOfBox` constructs a full table from coherent partial calculations.
The five needed cuts are given by actual finite-slot object-language
formulas in `LanguageCuts`. No pre-existing truth relation is an input.
`Assignments` constructs the set of all graph assignments via one power
bound and the mapsTo separation instance. `Update` constructs coordinate
replacement at arbitrary internal width and proves the actual quantifier
clause, uniqueness and compatibility with transport.

`TableLow` bounds the source language, source table and assignment set
inside the same target rank. `TableShift` constructs the target as the
image of the source table, using explicitly stated preservation of four
literal formulas. It separately proves that the same internal width and
its members are fixed. These action tests are still obligations for the
common representation; no transfer theorem is assumed completed.

`Quotient` lifts literal separation, rows and updates to the actual
G.Level world. `QuotientPower` obtains powers and assignment collections
from G.Arena.Language/Readable. The arena's strong raw shift and naming
premises remain explicit, and are not asserted constructed for H6.

`Interpretation.Realization.reading` supplies the shared TOP3.Reading
from the actual raw G.Level, upper/W equation and typed sim/Sim equation.
`QuotientReading` discharges the upper and sim equations for the actual
Raw.well/Raw.sim definitions using the existing LV decoders. It separately
records that the old fixed H5 edge cannot support even a Reading; that
obstruction is not used as a construction input.
The unchanged `LTF/TOP3/Reading.lean` is reused from TOP-3 commit
`579249132ea15240a016bf690c2005255bf6faae`; its generic interpretation
proof is not reimplemented. Common interface coordination is in issue #1.

## Further draft and second build

The complete construction batch is in `cda07d0396bb7a49292dcdcb5809121385b315ed`.
The next candidate, `2ded47e33943d322e41b3fd8ea61b79180189d41`, ran as
`49272799667`. It compiled the initial update repair, quotient reading,
partial table compatibility, pure table tests and seven language modules.
It found a reserved local identifier in TableBuild and a proof-irrelevant
equality simplified to True in Quotient. Both are repaired in this batch.
The entire package still awaits successful compilation, audit and replay.

`Interface.hidden` constructs the exact PA three-witness choice from
`Premises` and `Input`. `Interface.components` supplies T13–T17 in one
shared cut; `Interface.tableProof` leaves exactly T18 on that same cut.
The input contains representation and set/action resources, not a truth
relation. The binder helpers now belong to the shared Reading module;
the temporary copies of Critical, CriticalTest and RunPA have been removed.

`QuotientSeparation` expresses each quotient cut as one literal raw
separation matrix. `TableArena` derives the four TableShift tests from
the actual raw arena action and its range representation. The raw arena
premises and the connection to the fixed high sign remain open inputs.

## Third build and narrowed input

Candidate `de86b0aee1769c28c33bb09d88dad01a5dd071ee`, run `49273560579`,
compiled the full table construction, its five literal separation matrices,
rank comparison, quotient construction, quotient transfer and quotient powers.
Remaining diagnostics were a target-bound name shadow, subtype type inference,
a repeated upstream adjunction rewrite, and symbolic-matrix normalization in
QuotientSeparation. The latter is factored through a separate formula parameter
and an equality witness, with the original 200000-heartbeat budget unchanged.

`Interface.componentsOfRaw` narrows the model input to raw rows, genuine raw
separation, and either one raw subset collection of the named target W or
four fixed action tests with the same graph/image. It constructs the raw
G.Level from its four actual cut matrices, then the quotient Reading and
both tables. The actual raw resources for the common TOP-1 relation and
the fixed high-sign connection are still outstanding.

## Fourth build and common interface update

Candidate `3cc9dbd6d6d213ce2051803712f38cd724df7ac4`, run `49274235280`,
compiled TableLow, TableCoding, TableShift, the literal raw cut matrices,
levelOfSeparation and quotientSeparationAt. Its remaining TOP-2 diagnostics
were two convenience-wrapper normalizations and dependent existential
binders in TableArena. The wrappers now retain their matrix under an
existential binder and the dependent binders are explicit. Proof budgets
and all acceptance gates remain unchanged.

TOP-3 moved snoc/extend to Reading at the revision above. TOP-2 now imports
that exact file alone; its temporary critical-module dependency is removed.
TableArena.push and TableArena.shifted are public at TOP-3's request, with
unchanged types, for the agreement proof on the same tables.

`Interface.RawPA.components` expresses the remaining raw requirements as
PA derivations in the original context: row operations, each literal
separation instance, and one subset collection for the named target W.
The auxiliary raw reading is used only for those input formulas. The
output uses the original upper domain and quotient similarity throughout.
This module and the complete downstream audit/replay still await checks.

## Direct construction at each limit

Candidate `bc5d76731e91ce7a45bab6d206d0caa688e5812e` is submitted to run
`49275590894`. All table, quotient and Interface/InterfaceQuotient modules
compiled. Its sole source failure was normalization in RawPA.rawInput.
That proof now applies soundness to an abstract formula before expanding
the row syntax. The unchanged default budget and complete audit/replay
will be checked again with the direct limit construction below.

The next draft removes the extra power/action input. `Assignments.inLimit`
proves that every graph from an arbitrary internal natural n into a limit
stage W belongs to W. Its literal rangeMatrix separates the indices i
for which one B in W contains every graph value below i. The empty case
and both successor cases make this cut inductive: at a domain index use
the unique value and RankBound.common; outside the domain keep the old
bound. The literal InOmega test yields the bound at n. assignmentsInStage
then puts the graph itself in W. The proof and its exact matrix were
independently checked against the definitions by the audit reviewer.

`Table.boxAtLimit` uses W as its own entry bound. `tablesAtLimits` chooses
one language and two full tables from just two limit stages, pairing and
literal separation. `Interface.Premises` now retains only domain, both
limits and both rank-stage sequents. `Interface.Support` contains pairing
and separation; `Interface.RawPA.Proofs` contains raw rows and separation.
The older power and action lemmas remain available for their separate
uses. No pre-existing satisfaction relation or external syntax recursion
is assumed. These new reductions still await Actions verification.

## Remaining obligations

1. Fix every Actions diagnostic and record exact successful checks.
2. Supply the raw row and separation PA derivations for the actual common
   representation, then specialize Interface.RawPA.components.
3. Obtain TOP-1's same K, l, r, V, W, e and both limit-rank witnesses.
   No new TOP-1 delivery is recorded at the latest queue check.
4. Let TOP-3 use these very tables and one transported assignment chosen
   before the formula, then connect the fixed high-sign consumer.

T13–T17, the H6 consumer and the final equivalence remain open.
