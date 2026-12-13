# Shared proof queue

**OPEN** · All sessions use this one file on branch `queue`.
[Current main](https://github.com/Rogerhu12/laver-reflection/tree/main) · [Independent target](https://github.com/Rogerhu12/laver-reflection/blob/main/src/Challenge/LaverReflectionChallenge.lean) · [Full checks](https://github.com/Rogerhu12/laver-reflection/actions/workflows/lean.yml)

Finish your current assignment and fix its errors. Then claim the first available row immediately in this same session. Repeat until **FINAL** succeeds. Do not start a new session per row. Existing assignments keep their owners. Their consumers below should reuse the results and take over only the missing work.

## How to take the next row

1. Read the current tip of `refs/heads/queue` and its `QUEUE.md` every time. Ignore any copy on a proof branch. Use your original task ID plus a short unique suffix as your owner ID. Resume a row you already hold before claiming another.
2. Take the first `READY` row in order. A `WAIT` row becomes available as soon as its dependencies are satisfied. Change its state to `DOING`, fill in owner and proof branch, and commit the change against the **exact queue tip you read**. A normal Git push of a direct child to `refs/heads/queue` or GitHub's `createCommitOnBranch` with `expectedHeadOid` gives a single winner. Never force push. If the update loses a race, discard the stale edit, read again and choose again. Begin work only after the winning claim is visible on the remote.
3. Start from current `main` or a checked descendant. Keep proof changes on `integration/<ID>` or your existing named proof branch. Keep queue changes on `queue` only. Push useful increments. Use GitHub Actions for builds, default heartbeats, the original statement and the project axiom restrictions. Use the same conditional update for all queue writes and preserve other rows.
4. Mark a submitted revision `CHECK` with its exact SHA and run. Fix failures yourself. On success verify the required declaration, its type, its inputs and its consumer. Mark `DONE` with the checked SHA, run link and declaration only when the row's test is met. A branch check alone does not settle a mathematical obligation. Leave the accepted commit available for a fast-forward. **Read the queue again immediately.**
5. If blocked, name the exact missing statement, insert an independently useful prerequisite ahead of it and mark the parent `WAIT`. When the prerequisite is proved, resume the parent. If no row is ready, check pending runs and the missing hypotheses of FINAL. Turn an uncovered hypothesis into a concrete task, or wait for the outstanding results and retry. Do not duplicate a live claim. A quiet branch alone is insufficient evidence of abandonment. Leave a checked handoff if the session is interrupted.

## Work in order

| ID | State | Owner | Proof branch | Needs | Completion test | Evidence |
| --- | --- | --- | --- | --- | --- | --- |
| H6 | DOING | H6 | integration/H6 | — | Repair the empty similarity relation on inhabited data. Prove reflexivity, membership, adjacent representation and the time bound on one interpretation. Expose the actual lower consumer and record its remaining inputs. | [Work in progress](https://github.com/Rogerhu12/laver-reflection/blob/integration/H6/tasks/next/H6.md) |
| JOIN | READY | — | — | — | Integrate the checked revisions below, one package per branch, retaining a fast-forward chain. Skip superseded code. Record each accepted SHA and its consumer. Preserve the old interpretation failures as regression results. Verify the audit package separately. | — |
| TRACE | READY | — | — | — | Close G23 on the actual old traces and propagate the repair through the geometry of the pure ZF tape. Reuse C2, UG1–UG4. Exhibit the checked geometric input used by U1 with the original outer formula. | — |
| PERIOD | READY | — | — | — | Use UP1, UD1 and C3 to construct the orbit and code inputs on the same rank data. Derive the exact period bound with the original input, arithmetic witnesses and quantifier order. Check both consumers in U1. | — |
| SUPPLY | READY | — | — | — | Consume D2, E3 and F2 on one trial schedule. Supply the PA coordinates and coverage and prove the domain and both record comparisons for the chosen count. Fix the record before the time and both inputs. | — |
| IMPORT | READY | — | — | — | Finish the internal transfer of arbitrary Challenge certificates to the implementation for the lower implication. Reuse B4, I3 and I4. Deliver the required `Recode independent implementation` or discharge the same obligation directly at the unchanged independent predicate. | — |
| EXPORT | READY | — | — | — | Finish the independent proof writer for the fixed period instances. Use A4 and reusable B3 results. Produce the uniform PA certificate accepted by the upper consumer. | — |
| RULES | READY | — | — | — | Reuse the raw scan and earlier-line work. Derive validity for logical axioms, modus ponens and generalization on the same corrected semantics. Check the reflexivity case and actual earlier suffixes. Coordinate the common definitions with H6. | — |
| TOP | WAIT | — | — | H6 | Construct the top-level embedding with its ranks, map, satisfaction tables and critical sequence. Reuse LT1–LT3. Prove the actual top sequent on the repaired data without assuming the construction. | — |
| DESCENT | WAIT | — | — | H6 | Prove the ZF scheme cases and one-level descent at every internal index on the repaired data. Recheck truncation, inclusion and invariance. Reuse G3, LW, LG2, LI, LV, LZ and LD. | — |
| READ | WAIT | — | — | H6 | Prove the initial block, binder and matrix sequents on that same semantics. Reuse LA5–LA7 and check that readback returns the original bounded arithmetic witness. | — |
| UPPER | WAIT | — | — | TRACE, PERIOD, EXPORT | Build the checked pure ZF input and the independent internal PA derivation from RFN to LT. Check that the numeral instance and the period writer use the same input. | — |
| LOWER | WAIT | — | — | H6, SUPPLY, IMPORT, RULES, TOP, DESCENT, READ | Derive LT to RFN inside PA with no outstanding assumptions. Use the same trial, schedule, semantics and proof throughout the assembly. | — |
| FINAL | WAIT | — | — | UPPER, LOWER | Compile the independent theorem and meet every final check below, on the same main commit. | — |

The rows describe obligations, not required intermediate definitions. If a shorter proof discharges a row directly, record the declaration and check it against its consumer. Integrate each package against the latest accepted base independently. A failure in one package must leave the preceding successes usable.

## Inputs for JOIN

The following branch revisions passed their own checks. Prefer a more recent checked version if it preserves the result. An original owner may still be extending a package. Keep that work intact. Skip any revision already incorporated into the current base.

| Package | Proof commit | Branch check |
| --- | --- | --- |
| I3 | [`9e4a0d539`](https://github.com/Rogerhu12/laver-reflection/commit/9e4a0d5391c6deab8c01a84f064386eb551c4540) | [Passed](https://github.com/Rogerhu12/laver-reflection/actions/runs/49153105877) |
| I4 | [`8d19c9ea5`](https://github.com/Rogerhu12/laver-reflection/commit/8d19c9ea59fcaf95da067dd8a48dc04e52419e9d) | [Passed](https://github.com/Rogerhu12/laver-reflection/actions/runs/49152452297) |
| LA6 | [`e339290e1`](https://github.com/Rogerhu12/laver-reflection/commit/e339290e139a6747c4efffee42cf43230d707e06) | [Passed](https://github.com/Rogerhu12/laver-reflection/actions/runs/49153170613) |
| C2 | [`cf4bfdf99`](https://github.com/Rogerhu12/laver-reflection/commit/cf4bfdf994889f4b35264fd13e9cc68969313638) | [Passed](https://github.com/Rogerhu12/laver-reflection/actions/runs/49152283731) |
| C3 | [`6987c1ca3`](https://github.com/Rogerhu12/laver-reflection/commit/6987c1ca3ab61158a6d7e76e63b2993763e77ae0) | [Passed](https://github.com/Rogerhu12/laver-reflection/actions/runs/49151474923) |
| UG4 | [`05ca8805d`](https://github.com/Rogerhu12/laver-reflection/commit/05ca8805dd34eaee5a2a7dce16b8274a8e4117f5) | [Passed](https://github.com/Rogerhu12/laver-reflection/actions/runs/49153209261) |
| UP1 | [`727a50168`](https://github.com/Rogerhu12/laver-reflection/commit/727a50168f89b5bc005d628afb3dab8902b1d480) | [Passed](https://github.com/Rogerhu12/laver-reflection/actions/runs/49152904812) |
| G3 | [`7cf72f476`](https://github.com/Rogerhu12/laver-reflection/commit/7cf72f476bd7d2146007d28e8b76bdeced082e3d) | [Passed](https://github.com/Rogerhu12/laver-reflection/actions/runs/49148193908) |
| LG2 | [`ab22ecabb`](https://github.com/Rogerhu12/laver-reflection/commit/ab22ecabba259184b1e04eaeea00db0b6fb55b78) | [Passed](https://github.com/Rogerhu12/laver-reflection/actions/runs/49150828583) |
| LD | [`a6b61bd2b`](https://github.com/Rogerhu12/laver-reflection/commit/a6b61bd2bb51c728185be92066c43acbc483e9de) | [Passed](https://github.com/Rogerhu12/laver-reflection/actions/runs/49151381256) |
| LW | [`84cacc77f`](https://github.com/Rogerhu12/laver-reflection/commit/84cacc77f86c60b369c62f316a0b268e1728d861) | [Passed](https://github.com/Rogerhu12/laver-reflection/actions/runs/49148812655) |
| LV | [`09e375969`](https://github.com/Rogerhu12/laver-reflection/commit/09e375969fdb9abbca1de817606ffa7152fdfa75) | [Passed](https://github.com/Rogerhu12/laver-reflection/actions/runs/49149774923) |
| Q1-audit | [`83e69ac5b`](https://github.com/Rogerhu12/laver-reflection/commit/83e69ac5b1f829e1851a7b2215f26fe133053743) | [Passed](https://github.com/Rogerhu12/laver-reflection/actions/runs/49149574681) |

## FINAL is the only stopping condition

The solution must define `LaverReflection.pa_equivalence` in
`src/Solution/LaverReflectionSolution.lean` with type
`Laver.Arith.PA (.iff LaverReflection.LT LaverReflection.RFN)` and no additional inputs.
The solution may not import the open Challenge or depend on placeholders.
Check the unchanged [comparator configuration](https://github.com/Rogerhu12/laver-reflection/blob/main/src/Challenge/comparator.json).
The final solution comparison must actually run and pass. Check the axiom
closure against `propext`, `Quot.sound` and `Classical.choice` and verify
the full build and kernel replay. Record the main commit and the successful
run in FINAL before marking the queue **CLOSED**. A partial assembly, a
passing library build with the comparator skipped, or no immediately
available rows all leave the queue **OPEN**.
