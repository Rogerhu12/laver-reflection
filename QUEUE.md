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
| H6 | DOING | H6 | integration/H6 | — | First check the application from the repaired lower inputs to the independent endpoint. Repair the empty similarity relation on inhabited data. Prove reflexivity, membership, adjacent representation and the time bound on one interpretation. Expose the actual lower consumer and record its remaining inputs. | [Work in progress](https://github.com/Rogerhu12/laver-reflection/blob/integration/H6/tasks/next/H6.md) |
| JOIN | READY | — | — | — | Integrate the checked revisions below, one package per branch, retaining a fast-forward chain. Skip superseded code. Record each accepted SHA and its consumer. Preserve the old interpretation failures as regression results. Verify the audit package separately. Keep work that only diagnoses an obsolete interpretation as a regression, not a proof of its replacement. | — |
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

## Work back from the theorem

Use the [checked assembly](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/A/PeriodAudit.lean#L69) to keep the root type fixed. Prove the application from the proposed children **before** spending time on a new decomposition. Record the checked parent declaration, each missing child and the shared data in the corresponding row. When a child is false, replace the broken intermediate statement and recheck the parent. Keep the original Challenge fixed.

| Parent | Inputs the queue must actually deliver |
| --- | --- |
| FINAL | Pair the two closed PA implications from [UPPER](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/A/Period.lean#L146) and [LOWER](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/A/Period.lean#L161). The type is fixed even if the internal reading changes. |
| UPPER | [U1.upper](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/U1/Assembly.lean#L9) consumes TRACE and PERIOD to produce one `c : B.UpperInput`. EXPORT supplies [the tape for that same c](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/A/PeriodReduction.lean#L49). |
| LOWER | IMPORT supplies `Recode independent implementation`. The other child is `PA (.imp ltSentence I.reflection)`. Check the [current lower consumer](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/H/FromL1.lean#L68) again when the interpretation changes. |
| Repaired lower consumer | H6 fixes one reading and checks the new assembly first. SUPPLY gives `d, cover` and the record. READ gives `beginning, one, endAt`. RULES gives `logic, mp, gen`. DESCENT gives `zf, down`. TOP supplies `top`. H6 supplies `bottom`. Verify the exact types on the same schedule. |

### Blueprint index

These rows index [U1](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md) and [L1](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md) at [a checked revision](https://github.com/Rogerhu12/laver-reflection/actions/runs/49154179043).
They are part of their parent assignments. **Claim only the parent row.**
A row can be an adapter, a regression, or a reusable theorem. Do not count the rows as a completion percentage. “Unverified here” means that this index has no accepted proof recorded yet. Search existing commits before writing a proof. For each result, replace the evidence cell with the declaration and checked revision, or link to the replacement lemma and the checked new parent.

<details>
<summary>U1 · 66 numbered rows and 3 subordinate checks</summary>

| Blueprint | Parent task | Statement in the original blueprint | Consumer | Evidence or next check |
| --- | --- | --- | --- | --- |
| [U1.G23a](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L31) | TRACE | `bound : Tree (all 60 (ex 65 (over 60 65)))`, `adjoin : Tree (all 60 (all 61 (ex 65 (add 60 61 65))))` | `Geometry.Inputs` | [Regression only · bound and adjoin](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/U1/Adjunction.lean#L20) |
| [U1.G23b](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L32) | TRACE | `unchanged : Rule enlarged (imp (Guard.old 3) (Guard.old 74))` | `Geometry.Inputs` | [Regression only · unchanged](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/U1/Contamination.lean#L66) |
| [U1.G23c](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L33) | TRACE | `construct : Tree (Height.block locals witness)`, `excluded : Rule witness (neg (edge R 74 T))`, `regression : Checked failure.closed` | `Geometry.Inputs` | [Regression only · regression](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/U1/Obstruction.lean#L103) |
| [U1.G01](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L72) | TRACE | `copy : Copy` | `Geometry.Inputs` | Unverified here |
| [U1.G02](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L73) | TRACE | `limit : Rule seed limits` | `Geometry.Inputs` | Unverified here |
| [U1.G03](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L74) | TRACE | `levelsAt : Rule (conj seed limits) (Height.block [30,91] layered)` | `Geometry.Inputs` | Unverified here |
| [U1.G04](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L75) | TRACE | `maps : Rule layered (Height.block [92,53] restricted)` | `Geometry.Inputs` | Unverified here |
| [U1.G05](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L76) | TRACE | `includeLevels : Rule restricted inclusion` | `Geometry.Inputs` | Unverified here |
| [U1.G06](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L77) | TRACE | `restrictMap : Rule restricted elementarity` | `Geometry.Inputs` | Unverified here |
| [U1.G07](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L78) | TRACE | `exitCut : Rule restricted (escapes 53)` | `Geometry.Inputs` | Unverified here |
| [U1.G08](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L79) | TRACE | `pool : Rule frame (ex Height.pool poolData)` | `Geometry.Inputs` | Unverified here |
| [U1.G09](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L80) | TRACE | `carrier : Rule poolData (Height.block [Stage.carrier,H,A,I,g] carrierData)` | `Geometry.Inputs` | Unverified here |
| [U1.G10](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L81) | TRACE | `unit : Rule carrierData (elt I)` | `Geometry.Inputs` | Unverified here |
| [U1.G11](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L82) | TRACE | `generator : Rule carrierData (elt g)` | `Geometry.Inputs` | Unverified here |
| [U1.G12](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L83) | TRACE | `cover : Rule carrierData Stage.covered` | `Geometry.Inputs` | Unverified here |
| [U1.G13](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L84) | TRACE | `table : Rule carrierData (ex Stage.table products)` | `Geometry.Inputs` | Unverified here |
| [U1.G14](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L85) | TRACE | `closure : Rule products onCarrier` | `Geometry.Inputs` | Unverified here |
| [U1.G15](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L86) | TRACE | `single : Rule products deterministic` | `Geometry.Inputs` | Unverified here |
| [U1.G16](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L87) | TRACE | `total : Rule ready Stage.total` | `Geometry.Inputs` | Unverified here |
| [U1.G17](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L88) | TRACE | `units : Rule ready Stage.units` | `Geometry.Inputs` | Unverified here |
| [U1.G18](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L89) | TRACE | `readings : Rule ready Distribution.readings` | `Geometry.Inputs` | Unverified here |
| [U1.G19](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L90) | TRACE | `family : Rule ready (Stage.allColumns ticket)` | `Geometry.Inputs` | Unverified here |
| [U1.G20](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L91) | TRACE | `chooseG : Rule ready (ex R (ex segments selected))` | `Geometry.Inputs` | Unverified here |
| [U1.G21](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L92) | TRACE | `record : Rule ticket Height.record` | `Geometry.Inputs` | Unverified here |
| [U1.G22](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L93) | TRACE | `cleanStep : Rule ticket Guard.guarded` | `Geometry.Inputs` | Unverified here |
| [U1.G23](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L94) | TRACE | `dirtyStep : Rule ticket Guard.dirty` | `Geometry.Inputs` | Obstructed on old traces. Replace the faulty intermediate statement. |
| [U1.G24](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L95) | TRACE | `interpolate : Rule ticket request` | `Geometry.Inputs` | Unverified here |
| [U1.G25](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L96) | TRACE | `fill : Rule interpolationBody Height.filled` | `Geometry.Inputs` | Unverified here |
| [U1.G26](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L97) | TRACE | `agree : Rule interpolationBody Height.compatible` | `Geometry.Inputs` | Unverified here |
| [U1.G27](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L98) | TRACE | `left : Rule selected (Height.block [Right.L,Orbit.Q,X] leftGraphs)` | `Geometry.Inputs` | Unverified here |
| [U1.G28](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L99) | TRACE | `row : Rule leftGraphs Stage.row` | `Geometry.Inputs` | Unverified here |
| [U1.G29](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L100) | TRACE | `bounded : Rule leftGraphs Orbit.bounded` | `Geometry.Inputs` | Unverified here |
| [U1.G30](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L101) | TRACE | `realized : Rule leftGraphs Orbit.realized` | `Geometry.Inputs` | Unverified here |
| [U1.G31](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L102) | TRACE | `boundTrans : Rule leftGraphs (transitive A)` | `Geometry.Inputs` | Unverified here |
| [U1.G32](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L103) | TRACE | `right : Rule leftGraphs (Height.block [Right.U,Right.P] powers)` | `Geometry.Inputs` | Unverified here |
| [U1.G33](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L104) | TRACE | `start : Rule powers Right.start` | `Geometry.Inputs` | Unverified here |
| [U1.G34](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L105) | TRACE | `below : Rule powers Right.below` | `Geometry.Inputs` | Unverified here |
| [U1.G35](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L106) | TRACE | `points : Rule powers Right.points` | `Geometry.Inputs` | Unverified here |
| [U1.G36](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L107) | TRACE | `endpoints : Rule powers Stage.endpoints` | `Geometry.Inputs` | Unverified here |
| [U1.G37](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L108) | TRACE | `diagonalFree : Rule carrierData Right.diagonalFree` | `Geometry.Inputs` | Unverified here |
| [U1.G38](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L109) | TRACE | `cutRows : Rule powers (ex Diagonal.cuts system)` | `Geometry.Inputs` | Unverified here |
| [U1.G39](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L110) | TRACE | `action : Rule system Diagonal.action` | `Geometry.Inputs` | Unverified here |
| [U1.G40](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L111) | TRACE | `restrictDiagonal : Rule system Diagonal.restricts` | `Geometry.Inputs` | Unverified here |
| [U1.G41](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L112) | TRACE | `common : Rule system Diagonal.common` | `Geometry.Inputs` | Unverified here |
| [U1.G42](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L113) | TRACE | `transport : Rule system Diagonal.transport` | `Geometry.Inputs` | Unverified here |
| [U1.P01](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L127) | PERIOD | `first : Rule orbit (ex 70 (conj orbit length))` | `Arithmetic.OrbitInputs` | Unverified here |
| [U1.P02](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L128) | PERIOD | `row : Rule (conj orbit length) (ex 71 counted)` | `Arithmetic.OrbitInputs` | Unverified here |
| [U1.P03](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L129) | PERIOD | `identity : Rule counted initial` | `Arithmetic.OrbitInputs` | Unverified here |
| [U1.P04](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L130) | PERIOD | `half : Rule counted halves` | `Arithmetic.OrbitInputs` | Unverified here |
| [U1.P05](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L131) | PERIOD | `classify : Rule families classified` | `Arithmetic.OrbitInputs` | Unverified here |
| [U1.P06](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L132) | PERIOD | `rowImage : Rule families (all 115 firstRow)` | `Arithmetic.OrbitInputs` | Unverified here |
| [U1.P07](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L133) | PERIOD | `shrink : Rule families shorter` | `Arithmetic.OrbitInputs` | Unverified here |
| [U1.P08](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L134) | PERIOD | `exponent : Rule measured (ex 1 (conj measured level))` | `Arithmetic.OrbitInputs` | Unverified here |
| [U1.P09](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L135) | PERIOD | `bound : Rule (conj measured level) (ex 72 sized)` | `Arithmetic.OrbitInputs` | Unverified here |
| [U1.D01](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L149) | PERIOD | `totality : Rule sized total` | `Arithmetic.CodeInputs` | Unverified here |
| [U1.D02](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L150) | PERIOD | `increment : Rule sized next` | `Arithmetic.CodeInputs` | Unverified here |
| [U1.D03](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L151) | PERIOD | `distributivity : Rule sized ld` | `Arithmetic.CodeInputs` | Unverified here |
| [U1.D04](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L152) | PERIOD | `noZero : Rule sized safeRow` | `Arithmetic.CodeInputs` | Unverified here |
| [U1.D05](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L153) | PERIOD | `addition : Tree addLaw` | `Arithmetic.CodeInputs` | Unverified here |
| [U1.D06](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L154) | PERIOD | `multiplication : Rule addLaw mulLaw` | `Arithmetic.CodeInputs` | Unverified here |
| [U1.D07](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L155) | PERIOD | `exponentiation : Rule mulLaw powLaw` | `Arithmetic.CodeInputs` | Unverified here |
| [U1.D08](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L156) | PERIOD | `digits : Rule arithmetic (ex 2 packed)` | `Arithmetic.CodeInputs` | Unverified here |
| [U1.D09](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L157) | PERIOD | `uniqueDigit : Rule packed decode` | `Arithmetic.CodeInputs` | Unverified here |
| [U1.D10](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L158) | PERIOD | `smallCode : Rule packed Witness.smallCode` | `Arithmetic.CodeInputs` | Unverified here |
| [U1.D11](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L159) | PERIOD | `cells : Rule packed Witness.cells` | `Arithmetic.CodeInputs` | Unverified here |
| [U1.D12](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L160) | PERIOD | `generator : Rule packed Witness.generator` | `Arithmetic.CodeInputs` | Unverified here |
| [U1.D13](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L161) | PERIOD | `distrib : Rule packed Witness.distrib` | `Arithmetic.CodeInputs` | Unverified here |
| [U1.D14](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L162) | PERIOD | `large : Rule sized Witness.large` | `Arithmetic.CodeInputs` | Unverified here |
| [U1.D15](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/U1.md#L163) | PERIOD | `noEarly : Rule exactCode Witness.noEarly` | `Arithmetic.CodeInputs` | Unverified here |

</details>

<details>
<summary>L1 · 86 numbered rows and 3 subordinate checks</summary>

| Blueprint | Parent task | Statement in the original blueprint | Consumer | Evidence or next check |
| --- | --- | --- | --- | --- |
| [L1.W00](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L32) | H6 | `S ⊢ .iff (.ex Clock.clock) Clock.minimum` | `Clock.visit` | Recheck adapter |
| [L1.W01](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L33) | H6 | `S ⊢ Clock.fit (.num 165)` | `Clock.visit` | Unverified here |
| [L1.W02](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L34) | H6 | `S ⊢ Clock.fit G.UnitPA.Coded.start` | `Clock.visit` | Unverified here |
| [L1.W03](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L35) | H6 | `Clock.clock :: ↑S ⊢ Clock.bot Clock.cells` | `Clock.visit` | Unverified here |
| [L1.W04](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L36) | H6 | `S ⊢ Clock.visit` | `Clock.visit` | Recheck adapter |
| [L1.E01](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L37) | SUPPLY | `q.timed S ⊢ q.inputs` | `E.Coded.qualify` | Unverified here |
| [L1.E02](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L38) | SUPPLY | `q.guard :: q.ready S ⊢ .neg (.neg q.read)` | `E.Coded.qualify` | Unverified here |
| [L1.E03](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L39) | SUPPLY | `q.read :: q.ready S ⊢ .neg q.opposite` | `E.Coded.qualify` | Unverified here |
| [L1.E04](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L40) | SUPPLY | `S ⊢ q.law` | `E.Coded.qualify` | [Conditional · qualify](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/E/Make.lean#L40) |
| [L1.E05](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L41) | SUPPLY | `S ⊢ .ex q.record` | `E.Coded.qualify` | [Reuse · make](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/E/Make.lean#L30) |
| [L1.E06](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L42) | SUPPLY | `q.queryCtx S ⊢ .and q.limits q.qualified` | `E.Coded.qualify` | [Reuse · time](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/E/Time.lean#L42) |
| [L1.E07](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L43) | SUPPLY | `q.ready S ⊢ .imp (.neg q.guard) q.opposite` | `E.Coded.qualify` | [Reuse · decision](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/E/RestrictionQuery.lean#L110) |
| [L1.G01](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L44) | H6 | `Q ⊢ a.unitRow` | `Levels.represent` | [Conditional · unitRow](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/Endpoint/Rows.lean#L240) |
| [L1.G02](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L45) | H6 | `Q ⊢ a.slice` | `Levels.represent` | Unverified here |
| [L1.R01](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L57) | H6 | `Q ⊢ Rows.high a` | `Rows.wf` | [Old interpretation · upper](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/L1/Fixed.lean#L38) |
| [L1.R02](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L58) | H6 | `Q ⊢ Rows.low a` | `Rows.inc` | Unverified here |
| [L1.R03](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L59) | H6 | `Q ⊢ Rows.cover a` | `Rows.inc` | Unverified here |
| [L1.R04](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L60) | H6 | `Q ⊢ Rows.cut a` | `Rows.inc` | Unverified here |
| [L1.R05](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L61) | H6 | `Q ⊢ Rows.closed a` | `Rows.inv` | Unverified here |
| [L1.R06](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L62) | H6 | `Q ⊢ Rows.mirror a` | `Rows.inv` | Unverified here |
| [L1.R07](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L63) | H6 | `Q ⊢ Rows.compose a` | `Rows.inv` | Unverified here |
| [L1.R08](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L64) | H6 | `Q ⊢ Rows.matchEdge a` | `Rows.inv` | [Old interpretation · matching](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/L1/Fixed.lean#L112) |
| [L1.Z01](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L74) | DESCENT | `directLane :: P ⊢ checked` | `ZFStep.zf` | Unverified here |
| [L1.Z02](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L75) | DESCENT | `fixedLane :: P ⊢ checked` | `ZFStep.zf` | Unverified here |
| [L1.Z03](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L76) | DESCENT | `P ⊢ .neg spliceLane` | `ZFStep.zf` | Recheck adapter |
| [L1.Z04](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L77) | DESCENT | `J ⊢ checked` | `ZFStep.zf` | Recheck adapter |
| [L1.Z05](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L78) | DESCENT | `literal .ext :: A ⊢ Y` | `ZFStep.zf` | Unverified here |
| [L1.Z06](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L79) | DESCENT | `literal .empty :: A ⊢ Y` | `ZFStep.zf` | Unverified here |
| [L1.Z07](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L80) | DESCENT | `literal .pair :: A ⊢ Y` | `ZFStep.zf` | Unverified here |
| [L1.Z08](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L81) | DESCENT | `literal .union :: A ⊢ Y` | `ZFStep.zf` | Unverified here |
| [L1.Z09](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L82) | DESCENT | `literal .power :: A ⊢ Y` | `ZFStep.zf` | Unverified here |
| [L1.Z10](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L83) | DESCENT | `literal .infinity :: A ⊢ Y` | `ZFStep.zf` | Unverified here |
| [L1.Z11](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L84) | DESCENT | `literal .foundation :: A ⊢ Y` | `ZFStep.zf` | Unverified here |
| [L1.Z12](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L85) | DESCENT | `O₇ ⊢ beforeClose r` | `ZFStep.zf` | Unverified here |
| [L1.Z13](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L86) | DESCENT | `O₇ ⊢ .imp (beforeClose r) Y.lift.lift` | `ZFStep.zf` | Unverified here |
| [L1.Z14](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L87) | DESCENT | `O₈ ⊢ beforeClose r` | `ZFStep.zf` | Unverified here |
| [L1.Z15](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L88) | DESCENT | `O₈ ⊢ .imp (beforeClose r) Y.lift.lift` | `ZFStep.zf` | Unverified here |
| [L1.Z16](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L89) | DESCENT | `codedBody 7 sepA :: A ⊢ Y` | `ZFStep.zf` | Recheck adapter |
| [L1.Z17](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L90) | DESCENT | `codedBody 8 replA :: A ⊢ Y` | `ZFStep.zf` | Recheck adapter |
| [L1.T01](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L102) | TOP | `R ⊢ hide 8 6 P` | `Top.top` | Unverified here |
| [L1.T02](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L103) | TOP | `Δ ⊢ domain a` | `Top.top` | Unverified here |
| [L1.T03](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L104) | TOP | `Δ ⊢ Rows.un 6 a.raw 1` | `Top.top` | Unverified here |
| [L1.T04](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L105) | TOP | `Δ ⊢ name a` | `Top.top` | Unverified here |
| [L1.T05](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L106) | TOP | `Δ ⊢ natK a` | `Top.top` | Unverified here |
| [L1.T06](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L107) | TOP | `Δ ⊢ leftLimit a` | `Top.top` | Unverified here |
| [L1.T07](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L108) | TOP | `Δ ⊢ rightLimit a` | `Top.top` | Unverified here |
| [L1.T08](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L109) | TOP | `Δ ⊢ beyond a` | `Top.top` | Unverified here |
| [L1.T09](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L110) | TOP | `Δ ⊢ ordered a` | `Top.top` | Old order ruled out by LW. Require an inhabited replacement. |
| [L1.T10](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L111) | TOP | `Δ ⊢ sourceRank a` | `Top.top` | Unverified here |
| [L1.T11](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L112) | TOP | `Δ ⊢ targetRank a` | `Top.top` | Unverified here |
| [L1.T12](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L113) | TOP | `Δ ⊢ functionGraph a` | `Top.top` | Unverified here |
| [L1.T13](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L114) | TOP | `Θ ⊢ hide 15 3 T` | `Top.top` | Unverified here |
| [L1.T14](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L115) | TOP | `Ξ ⊢ typedTables a` | `Top.top` | Unverified here |
| [L1.T15](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L116) | TOP | `Ξ ⊢ syntaxSet a` | `Top.top` | Unverified here |
| [L1.T16](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L117) | TOP | `Ξ ⊢ sourceTable a` | `Top.top` | Unverified here |
| [L1.T17](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L118) | TOP | `Ξ ⊢ targetTable a` | `Top.top` | Unverified here |
| [L1.T18](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L119) | TOP | `Ξ ⊢ agrees a` | `Top.top` | Unverified here |
| [L1.T19](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L120) | TOP | `Δ ⊢ transfer a` | `Top.top` | Recheck adapter |
| [L1.T20](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L121) | TOP | `Δ ⊢ hide 14 4 F` | `Top.top` | Unverified here |
| [L1.T21](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L122) | TOP | `Ω ⊢ typedRun a` | `Top.top` | Unverified here |
| [L1.T22](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L123) | TOP | `Ω ⊢ successor a` | `Top.top` | Unverified here |
| [L1.T23](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L124) | TOP | `Ω ⊢ sequenceGraph a` | `Top.top` | Unverified here |
| [L1.T24](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L125) | TOP | `Ω ⊢ zeroIndex a` | `Top.top` | Unverified here |
| [L1.T25](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L126) | TOP | `Ω ⊢ initialEntry a` | `Top.top` | Unverified here |
| [L1.T26](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L127) | TOP | `Ω ⊢ moved a` | `Top.top` | Unverified here |
| [L1.T27](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L128) | TOP | `Ω ⊢ iteration a` | `Top.top` | Unverified here |
| [L1.T28](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L129) | TOP | `R ⊢ hide 8 6 (body a)` | `Top.top` | Recheck adapter |
| [L1.T29](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L130) | TOP | `S ⊢ .imp (.and Clock.visit (hide 8 6 (body a))) (L.inst H)` | `Top.top` | Unverified here |
| [L1.D01](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L140) | DESCENT | `J ⊢ .ex checked` | `Back.down` | Recheck adapter |
| [L1.D02a](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L141) | DESCENT | `Back.direct :: K ⊢ equation` | `Back.down` | Unverified here |
| [L1.D02b](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L146) | DESCENT | `Back.horn :: K ⊢ equation` | `Back.down` | Recheck adapter |
| [L1.D02c](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L147) | DESCENT | `K ⊢ .neg Back.spliced` | `Back.down` | Recheck adapter |
| [L1.D02](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L148) | DESCENT | `K ⊢ equation` | `Back.down` | Recheck adapter |
| [L1.D03](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L149) | DESCENT | `D ⊢ .imp (.neg L.lift) (.ex b)` | `Back.down` | Unverified here |
| [L1.D04](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L150) | DESCENT | `b :: ↑D ⊢ (.ex (advance b)).lift` | `Back.down` | Unverified here |
| [L1.D05](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L151) | DESCENT | `D ⊢ .imp (.ex (advance b)) (.neg (L⁺.lift))` | `Back.down` | Unverified here |
| [L1.D06](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L152) | DESCENT | `.neg I :: ↑S ⊢ .imp L⁺ L` | `Back.down` | [Old interpretation · exterior](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/L1/Fixed.lean#L116) |
| [L1.D07](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L153) | TOP | `S ⊢ L.inst H` | `L1.selected` | [Conditional · selected](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/L1/Assembly.lean#L64) |
| [L1.D08](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L154) | DESCENT | `S ⊢ L.inst (.num 0)` | `L1.atZero` | [Conditional · atZero](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/L1/Assembly.lean#L73) |
| [L1.D09](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L155) | DESCENT | `C ⊢ .imp (table r.truth).instanceE V` | `L1.instanceLine` | [Conditional · instanceLine](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/L1/Assembly.lean#L77) |
| [L1.A01](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L163) | H6 | `S ⊢ .imp (L.inst (.num 0)) V.lift` | `r.Base` | [Old interpretation · atBase](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/H/FromL1.lean#L43) |
| [L1.A02](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L164) | RULES | `C ⊢ .imp (table r.truth).logic V` | `r.readMatrix` | Unverified here |
| [L1.A03](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L165) | RULES | `C ⊢ .imp (table r.truth).mp V` | `r.readMatrix` | Unverified here |
| [L1.A04](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L166) | RULES | `C ⊢ .imp (table r.truth).gen V` | `r.readMatrix` | Unverified here |
| [L1.A05](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L167) | READ | `F₉ ⊢ Block.beginBlock D` | `Decode.readBlock` | Unverified here |
| [L1.A06](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L168) | READ | `F₉ ⊢ Block.openBinder D` | `Decode.readBlock` | Unverified here |
| [L1.A07](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L169) | READ | `F₉ ⊢ Block.matrix D` | `Decode.readBlock` | [Old interpretation · endAt](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/LA7/Matrix.lean#L80) |
| [L1.A08](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L170) | READ | `interpreted r.truth :: r.plan.localCtx ⊢ I.matrixOK` | `r.plan.Matrix` | [Conditional · grouped](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/L1/Assembly.lean#L88) |
| [L1.A09](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/tasks/next/L1.md#L171) | RULES | `[] ⊢ .imp (.ex (B.prfAt (.var 1) (.var 0) : Form 8)) heads` | `r.readMatrix` | [Reuse · classify](https://github.com/Rogerhu12/laver-reflection/blob/ef2e17d6de956c62d16886c3f075df1cf9267165/LTF/B/Classify.lean#L143) |

</details>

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
