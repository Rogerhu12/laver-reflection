# R1 review · Which proof conversion reaches H5?

**Use A4 + B4 for the grouped H5 proof if the proof inputs can be factored.** The public implementation lower proof on `integration/H5` already has exactly A4's input type. Keep the fixed reading, restriction and levels. Supply the fixed ZF input, its period conversion and the general import into B. The B4 implementation below uses a separate ZF certificate for the embedding comparison. **If the current `Remaining → …` application must stay literally unchanged, use B3 + B4.** Its last field still asks for the general export. Direct Challenge leaves remain a cheaper candidate for the isolated equivalence, but do not supply H5's implementation lower output.

This is a source review of [R1](https://github.com/Rogerhu12/laver-reflection/blob/42f03ca6f137f596122628cba15a422d2a54e14d/tasks/next/R1.md) against [H5's acceptance test](H5.md), [Period](Period.md), [B3](B3.md) and [FromTape](FromTape.md). The estimate covers remaining work on proof codes and their consumers. The target throughout is `Laver.Arith.PA (.iff LaverReflection.LT LaverReflection.RFN)`. The examples below are static checks of declaration types across branches. No joint Lean run or new axiom audit is claimed.

## Source snapshots

| Ref | Revision and evidence |
| --- | --- |
| `main` | [72f3222](https://github.com/Rogerhu12/laver-reflection/tree/72f3222e727069dfc3764bfd8c9087fee8c08db6) adds seven L1 modules and its task note to the old base. The source slices used by R1 are unchanged. |
| `integration/R1` | [42f03ca](https://github.com/Rogerhu12/laver-reflection/tree/42f03ca6f137f596122628cba15a422d2a54e14d) prices the earlier [5ef4d3f](https://github.com/Rogerhu12/laver-reflection/tree/5ef4d3f7671bd1678d7670826f85a89d0ab8bed8) plus A4. |
| `ltf/a4` | [aa3553f · Period](https://github.com/Rogerhu12/laver-reflection/blob/aa3553fb7db303382c4c91d55280bc705c6cd241/LTF/A/Period.lean#L146-L176) exposes both directions separately. |
| `ltf/b3` | [d8d6a52 · Scheme](https://github.com/Rogerhu12/laver-reflection/blob/d8d6a52e23f127d5af602c05d02288278c36a503/LTF/B/Recode/Scheme.lean#L73-L96) exposes a conditional export. |
| `ltf/b4` | At the old base `5ef4d3f`. The separate [integration/B4 · fc325f9](https://github.com/Rogerhu12/laver-reflection/blob/fc325f9ca1e48d3e11ac847b4b658200dac7c0a5/LTF/B/FromTape/Recode.lean#L108-L151) contains the actual import work evaluated here. |
| `integration/h5` | [6bf23b4 · Remaining](https://github.com/Rogerhu12/laver-reflection/blob/6bf23b470f8fda93ab96ebad0519c010e22390a7/LTF/Endpoint/Remaining.lean#L20-L72) has a private lower proof taking the whole record. |
| `integration/H5` | [4397132 · FromL1](https://github.com/Rogerhu12/laver-reflection/blob/439713261d6b0f3fc536683ae440041a958dc946/LTF/H/FromL1.lean#L52-L112) shares the four Endpoint blobs with lowercase h5 and adds the public lower proof, L1 specialization and OldRows. Branch case matters. |

## What can actually be applied

Write `C = I.Direct.independent` and `J = I.Direct.implementation`. [Compare](../../LTF/Integration/Compare.lean#L529-L625) takes `hc : Recode C J` in position 3 and `ic : Recode J C` in position 7. The other six arguments are supplied in Remaining lines 71–72. Replaying a C tape in J lets J reflection imply C reflection. Thus **hc serves LT → RFN**, and **ic serves RFN → LT**. Recode preserves `b,a,u` and can change both the proof and the set sentence. Under the two existentials, `newRow` selects slots 0,3,1,5,6 from `(v,e,q,u,d,a,b)`.

The following are alternative consumer tests in the scope of `LTF`, with `I.Direct` open. The first is the application already displayed in FromL1 lines 106–109. The second would import both FromL1 and A.Period.

```lean
-- o : L1.Fixed.Obligations, h : Endpoint.FromL1.LowerInputs
-- c : B.UpperInput, hc : Recode independent implementation
-- ic : Recode implementation independent
Endpoint.endpoint (Endpoint.FromL1.remaining o h c hc ic)

-- t : A.Period.Tape c
show Laver.Arith.PA (.iff LaverReflection.LT LaverReflection.RFN) from
  .pair (A.Period.lower (Endpoint.FromL1.lower (L1.Fixed.leaves o) h) hc)
        (A.Period.upper c t)
```

The second expression has the target **without constructing Remaining**. The current public endpoint cannot be applied with `t` in the `ic` slot. Exporting the private lower function unchanged would still require ic to build its argument. FromL1.lower avoids that dependency.

**Minimal integration proposal.** Keep a single public endpoint and the first 20 fields. Replace only the last field by `period : A.Period.Tape c`. In Remaining's defining module, its existing private `lower h` would still use just the lower fields. The entire endpoint body after introducing h can then be `.pair (A.Period.lower (lower h) h.hc) (A.Period.upper h.c h.period)`. This avoids a dependency cycle since FromL1 and L1.Fixed already import Remaining. The public FromL1.lower expression above is the downstream test. Adjust L1.Fixed.fill, FromL1.remaining and the tests in Endpoint/Audit, L1/Audit and FromL1. Keep an independent two-converter type test for all six existing comparison arguments. This changes a proof input, so it requires an interface decision by H5. The independent sentence and all 18 lower roles stay fixed. This review changes none of those files.

### Count at the actual boundary

* [Remaining](https://github.com/Rogerhu12/laver-reflection/blob/439713261d6b0f3fc536683ae440041a958dc946/LTF/Endpoint/Remaining.lean#L20-L64) has **21 fields**. One is data `c : B.UpperInput`, 18 are lower PA roles and two are recodings. The 18 consist of d and cover, three block sequents, logic/zf/mp/gen, domain/forward/reverse, window, trim/inc/inv/top and down. Relative to R1's 22 lower roles, cover takes the place of three stage inputs, window feeds unitRow, and upward and bottom are internal. No mathematical proof of cover or window follows from this counting change.
* In [L1.Assembly](../../LTF/L1/Assembly.lean#L16-L71), `p : L1.Leaves Endpoint.r Endpoint.q Endpoint.a` supplies the ten lower roles outside FromL1.LowerInputs, via projections and `L1.zf/visit/inc/inv/top/down`. The eight remaining lower roles are d, cover, beginning, one, endAt, logic, mp and gen. At [L1.Fixed](https://github.com/Rogerhu12/laver-reflection/blob/439713261d6b0f3fc536683ae440041a958dc946/LTF/L1/Fixed.lean#L127-L221), `o` has 19 fields. `leaves o` restores row, upper, matchEdge and outer to build the 23-field p. The two fields `o.cover` (old transitive cover) and `h.cover` (stage coverage) have different types. Count 19 + 8 lower inputs at this refinement, replacing the 18 coarser ones.
* [Fixed](https://github.com/Rogerhu12/laver-reflection/blob/439713261d6b0f3fc536683ae440041a958dc946/LTF/Endpoint/Fixed.lean#L261-L287) fixes `test = linked extra block`, `r = reading candidate test Signs.truth Signs.level`, `q = E.Coded.restriction` and one a. FromL1 uses `readBlock candidate extra block …`, then `readMatrix B.classify`, then the same plan with `Stages.merge`, grouped histories and names. Passing `test` in the extra argument would link twice. [Rows](https://github.com/Rogerhu12/laver-reflection/blob/439713261d6b0f3fc536683ae440041a958dc946/LTF/Endpoint/Rows.lean#L18-L41) gives length `b+a+2` and **window implies timing**. [L1.Clock](../../LTF/L1/Clock.lean#L13-L75) bounds the active height by a suffix of d. In [Clock.criterion](https://github.com/Rogerhu12/laver-reflection/blob/439713261d6b0f3fc536683ae440041a958dc946/LTF/L1/Clock.lean#L114-L168) timing requires `b+a+2 ≥ max(323,m+322)` before the cell legality and range checks. The suffix bound alone does not furnish that inequality. Equal query lengths also do not identify G2's query with q.

## Which gaps survived the new branches?

### General import into B, common to both H5 choices

[FromTape.Recode](https://github.com/Rogerhu12/laver-reflection/blob/fc325f9ca1e48d3e11ac847b4b658200dac7c0a5/LTF/B/FromTape/Recode.lean#L37-L151) gives an exact replacement for the variable `hc` in either application above.

```lean
-- open LTF.B.FromTape, inside LTF
-- c : B.UpperInput, f : B.Fm, tZF : B.Tape
-- code : f.code = Body.witnessCode
-- checked : B.check .zf tZF (.imp Body.natural (.imp Body.witnesses f)) = true
-- cmp : ∀ (M : Type) [A.Model.Ops M] [A.Model.IsPA M], Comparison M
show I.Direct.Recode I.Direct.independent I.Direct.implementation from
  of_witnesses c code checked cmp
```

Here `tZF` is an additional fixed certificate. Its implication has a different conclusion from `c.correct`. There are three work families beyond c at this interface, counting the code identification with its certificate.

1. **One fixed ZF implication.** [EmbeddingTail](https://github.com/Rogerhu12/laver-reflection/blob/fc325f9ca1e48d3e11ac847b4b658200dac7c0a5/LTF/B/FromTape/EmbeddingTail.lean#L37-L67) already separates the natural guard. The remaining witness implication goes from B's embedding witnesses to the independent ones, in B's calculus. This direction matters for R1's membership example. B's `firstMoved` includes `a ∈ l`. The independent critical clause omits that conjunct. **B4 may discard it** when deriving the independent body. Recovering it from the range of the sequence and its zero entry belongs to the reverse implication needed for B3 or a period writer using B's fixed premise. Compare [B/Embedding](../../LTF/B/Embedding.lean#L158-L177) with [Compare](../../LTF/Integration/Compare.lean#L386-L397). One must also move the omega witness and compare the other templates.
2. **Atomic and bounded roots.** [PropositionalRows](https://github.com/Rogerhu12/laver-reflection/blob/fc325f9ca1e48d3e11ac847b4b658200dac7c0a5/LTF/B/FromTape/PropositionalRows.lean#L14-L33) asks for `Pad.Both f v` at depth zero for tags 6, 7, 11, 12, for **every** matching formed Horn output v. These are two object-language implications. Antecedents reverse the direction at tag 8. The comparison requires a depth-indexed induction through term subgraphs, both matrix scopes and bounded guards. `Translate.ordinary_formed` supplies an output, while `ordinary_PA` leaves the proof out of its conclusion.
3. **Non-bottom positive prefix.** For the given root and one-shorter block at depth one, prove [Natural.Move](https://github.com/Rogerhu12/laver-reflection/blob/fc325f9ca1e48d3e11ac847b4b658200dac7c0a5/LTF/B/FromTape/GuardLift.lean#L66-L84) for each formed matching child. Its witnesses include raw safe substitutions, freshness in opposite directions and a guarded implication between the opened children. `Move.opened` and `Opened.close` then transport the binder. The helper fields of Comparison are sufficient model-uniform conditions. The output of `of_witnesses` is the required empty-context Recode sequent.

[Dispatch.fixed_PA](https://github.com/Rogerhu12/laver-reflection/blob/fc325f9ca1e48d3e11ac847b4b658200dac7c0a5/LTF/B/FromTape/Dispatch.lean#L84-L132) realizes R1's proposed shortcut on recognized **u**, including when b differs from the fixed block. On the complementary branch, [Replay.import_proof](https://github.com/Rogerhu12/laver-reflection/blob/fc325f9ca1e48d3e11ac847b4b658200dac7c0a5/LTF/B/FromTape/Replay.lean#L90-L116) builds a valid raw scan retaining the old conclusion. `matching` needs a checked extension proving the implication to the new conclusion and then uses MP. This explains why the tape replay and the translation output alone leave hc open. Only one B output arm is needed.

### Upper direction and the stronger export

For `F(k,u) = instanceGraph fixed (single k) u` on the implementation side, let `D_C(u)` mean a pair of independent translation and proof witnesses for u. [Period.Tape](https://github.com/Rogerhu12/laver-reflection/blob/aa3553fb7db303382c4c91d55280bc705c6cd241/LTF/A/Period.lean#L15-L33) asks for the curried empty-context sequent

```text
(u,q,d,k)    packet_c(k,d,q), F(k,u), J.translate(u,q) ⊢ D_C(u)
(v,e,u,q,d,k)    row = (v,u,e,[k],fixed)
```

For fixed c, R1's reduction to `U = PA ⊢ ∀ k u, F(k,u) → D_C(u)` works in both directions. From U weaken by the packet and translation premises. Conversely use [generator_PA](../../LTF/B/Uniform.lean#L78-L86) to choose d,q after k, project emitted and apply [translateOutput](../../LTF/I/Upper.lean#L274-L279) to the given u. Apply Tape c and eliminate d,q. This proof uses neither uniqueness nor a standard-model restriction. The stronger ic would also suffice by specializing with `shape_sigma`, `Scan.verified c` and the same instance. U offers no ordinary-instance output for ic. Keep `c` explicit throughout. `I.FixedProof` alone hides it in Nonempty.

* **Shared writer.** [Frame](https://github.com/Rogerhu12/laver-reflection/blob/d8d6a52e23f127d5af602c05d02288278c36a503/LTF/B/Recode/Frame.lean#L33-L95) (declaration `B.Recode.Built`) retains a well-formedness row above any requested height. `Built.out` produces an actual proof number. [Internal](https://github.com/Rogerhu12/laver-reflection/blob/d8d6a52e23f127d5af602c05d02288278c36a503/LTF/B/Recode/Internal.lean#L46-L90) has mpProduced, genProduced and readProduced. [Numerals](https://github.com/Rogerhu12/laver-reflection/blob/d8d6a52e23f127d5af602c05d02288278c36a503/LTF/B/Recode/Numerals.lean#L80-L127) builds both numeral rows at one internal index. This supersedes R1's proposed first MP experiment. `B.Recode.applyScheme` still needs a SchemeEquation and an implication tape. The writer needs a checked fixed ZF import, the scheme at k+2, the actual translation trace for the substituted u and a derivation of that trace's conclusion for arbitrary internal k. A pair of numeral rows alone proves no theorem.
* **Full export.** [icOfLinks](https://github.com/Rogerhu12/laver-reflection/blob/d8d6a52e23f127d5af602c05d02288278c36a503/LTF/B/Recode/Scheme.lean#L73-L93) has five inputs. `OriginRows` covers all raw axiom origins. `SchemeLink` asks for independent E to B's packed E at the same index. `LogicalRows` covers five fixed-plan patterns. `SpecialRows` and `ProgramRows` target the two translations. Each requires a new translated v and either literal equality with q or a built proof of q → v. U supplies a proof of v on recognized instances. It does **not** by its type provide the stronger `TargetRow` link. To use U directly split on recognized u **before** applying the ordinary compiler, or supply the extra implication by a checked weakening construction. The three source arms [raw, fixed and splice](../../LTF/B/Predicate.lean#L17-L22) are all relevant off the recognized branch.
* **Lower line access.** A B3 output `Built q` cannot stand in for an earlier checked suffix of the same B tape. [I4](References.md) needs the MP antecedent and implication sharing a formula and the Gen premise with its binder, all at smaller suffixes. [ReferenceSpecial](https://github.com/Rogerhu12/laver-reflection/blob/d4f6e48d2c0fae86af75dbe2daeaec0c61a9580f/LTF/I/ReferenceSpecial.lean#L40-L85) gives fixed and splice decompositions. The joined suffix and direct-scan cases must still feed `r.Apply` and `r.Generalize`. [I3's induction](https://github.com/Rogerhu12/laver-reflection/blob/b61324999e79a8e0ee9fc523e1dcf54992ba1150/LTF/I/OrdinaryInduction.lean#L107-L117) needs a stable invariant for each program clause. It does not itself establish the sign of the matrix.

## Why direct leaves miss H5, and how much can still be shared

The proof-side [Compare](../../LTF/Integration/Compare.lean#L3-L481) text at lines 3–481 agrees line for line with [Challenge](../../src/Challenge/LaverReflectionChallenge.lean#L129-L607) lines 129–607. A downstream proof can use the former. A small variant of R1's direct interface preserves the existing arithmetic shape, instantiation and payload.

```lean
-- Proposed definitions with LTF, I.Direct and F.Internal in scope
def mixed : Parts :=
  { implementation with translate := independent.translate, proof := independent.proof }
def trialsC : Triple :=
  { I.datum with checked := .ex (.ex (.and mixed.inst (.and mixed.translate mixed.proof))) }
```

By [Triple](../../LTF/F/Three.lean#L24-L41) and [the payload slots](../../LTF/I/Payload.lean#L10-L19), `trialsC.rfn` unfolds to `mixed.sentence`. To pass from that reflection to the target use `transfer independent mixed` with H.formation, H.substitution and H.readTruth. Its Recode has a short proof in any PA model. Take e = d and v = q. Then `newRow` reads exactly the original five entries, so the two original conjuncts suffice by `sat_sub`. No extensional equality of independently translated set formulas is involved. This proves the **interface reduction** on paper. It leaves the following costs.

* **Acceptance changes.** [Finite.uniform](../../LTF/F/Finite.lean#L27-L81) still needs length, gather, values and read on the new triple. Its supply, failed trials, hit and final data can be kept. The accepted formula in both contexts changes. A proof in `I.Schedule.bad` cannot simply be weakened to that context.
* **Index the original digits.** [Source.read_exact](https://github.com/Rogerhu12/laver-reflection/blob/fc325f9ca1e48d3e11ac847b4b658200dac7c0a5/LTF/B/FromTape/Source.lean#L141-L158) preserves `d = pair B (pair l c)` and gives Checked and a seen tag 5 at q. Its result forgets the last-index equation and some bounds. Induction proving validity of **every** seen theorem suffices for this root. Retain the stronger hypotheses from the definition if position or size bounds are needed. [SourceRows](https://github.com/Rogerhu12/laver-reflection/blob/fc325f9ca1e48d3e11ac847b4b658200dac7c0a5/LTF/B/FromTape/SourceRows.lean#L99-L187) supplies the syntax cases and definable induction. An invariant depending on the address can instead use strong induction on i with all earlier digits, as in PropositionalRows.matrix. Prove the five theorem cases with the earlier WF certificate, the same index m for the scheme and earlier indices for MP and Gen.
* **Change the formula reader.** [Translate.read_actual](https://github.com/Rogerhu12/laver-reflection/blob/fc325f9ca1e48d3e11ac847b4b658200dac7c0a5/LTF/B/FromTape/TranslateDecode.lean#L91-L119) keeps the full rule. Its weaker Checked projection drops output equations, for example [ValRow](https://github.com/Rogerhu12/laver-reflection/blob/fc325f9ca1e48d3e11ac847b4b658200dac7c0a5/LTF/B/FromTape/TranslateRows.lean#L14-L36) has no output f. Use Actual to interpret values, matrix and block with guards. In [Fixed](https://github.com/Rogerhu12/laver-reflection/blob/439713261d6b0f3fc536683ae440041a958dc946/LTF/Endpoint/Fixed.lean#L214-L266), `Signs.above` reads B suffixes, `level` uses B validity, `binds` adds 3 and `residual` explicitly calls the Horn program at tags 4 and 5. The independent rules use names starting at depth h and tags 0,1,2. Retype the selection, line validity, level and three block proofs. The sign comparison also needs the actual arithmetic graphs, including existential versus universal recursion steps. [Difference.different](https://github.com/Rogerhu12/laver-reflection/blob/fc325f9ca1e48d3e11ac847b4b658200dac7c0a5/LTF/B/FromTape/Difference.lean#L207-L217) exhibits two different outputs on one input. It makes no uniqueness claim.

Consequently `Finite.reflection trialsC` supplies `LT → mixed.sentence`. H5 consumes `LT → I.reflection`, and [I.Lines.valid](../../LTF/I/Lines.lean#L33-L49) still quantifies over checked B suffixes. To recover the implementation implication by transfer from mixed reflection one would need a proof conversion **from J into mixed**, with the same translation and proof burden as exporting to C. The shortcut at `Recode independent mixed` does not point that way. Building a second lower proof would also lose the advertised saving.

## Recount and current estimate

I recomputed all 12 groups of intervals at the end of R1 using its column-zero theorem rule and the actual main and A4 texts. Each pair agrees. The common S1–S5 total is 1,171 / 998 (source / theorem lines), M1–M3 give 785 / 730, X+Y give 177 / 162, K gives 101 / 100 and X+N give 262 / 251. These are historical slices with different consumers. They exclude the newly available branch work.

| Route | Recounted R1 reuse, source / theorem | Original estimate | Estimated lines still to write | Fit to H5 |
| --- | ---: | ---: | ---: | --- |
| B3 + B4 | 2,133 / 1,890 | 10,400–26,300 | **8,600–22,200** | Supplies both converter types when their conditions are met |
| A4 + B4 | 2,057 / 1,828 | 8,800–21,900 | **6,900–18,000** | Uses public grouped lower, needs a different upper input |
| Direct | 1,433 / 1,249 | 5,400–13,000 | **4,900–12,200** | Independent target only, leaves implementation lower unpriced |

### Branch code available for reuse

Here each entry counts complete Lean files at the pins above, including comments, definitions, local examples and checks. The second count uses the same narrower theorem rule as R1. These are inventories of relevant source, **not** additional lines of certified proofs or quantities subtracted from forecasts. Do not sum subsets into their parents.

| File set | Files | Physical / theorem lines | Consumer |
| --- | ---: | ---: | --- |
| `LTF/B/Recode/*.lean` | 19 | 2,057 / 1,360 | Conditional B3 |
| Of those, Digits, Rows, Frame, Place, Internal, Numerals, Scheme | 7 | 806 / 511 | Writer operations reusable on all routes, with their imports |
| `LTF/B/FromTape/*.lean` | 47 | 5,903 / 3,758 | B4 including comparisons, tests and special cases |
| Of those, Source, SourceRows, SourceStable, TranslateRows, TranslateDecode | 5 | 816 / 494 | Candidate direct reader primitives |
| `LTF/Endpoint/*.lean` plus `LTF/H/{FromL1,OldRows}.lean` | 6 | 990 / 336 | Fixed H5 data and consumers, including Audit |
| [I3](https://github.com/Rogerhu12/laver-reflection/tree/b61324999e79a8e0ee9fc523e1dcf54992ba1150/LTF/I) OrdinaryInduction and [I4](https://github.com/Rogerhu12/laver-reflection/tree/d4f6e48d2c0fae86af75dbe2daeaec0c61a9580f/LTF/I) ReferenceFamily, ReferenceHorn, ReferenceSpecial, ReferenceWidth | 5 | 742 / 552 | Partial implementation lower support |

To reproduce the inventories, list the specified paths in the pinned tree, read each blob, trim trailing whitespace at EOF and count physical lines. Within each file count a line starting with `theorem ` or `private theorem ` and its following nonblank indented lines up to the next break. Proof-producing defs are outside the narrower count. The two occurrences of 2,057 refer to different file sets.

### Cost assumptions

One unit is 100 new physical Lean lines. I re-estimated outstanding tasks after the branch reductions. For scale, the five head-classifier modules of R1 occupy 793 lines, B4's TranslateFire 284, its two propositional modules 299 and its Absence and Replace 525. A low estimate shares structural inductions and existing certificate constructors. A high estimate separates scope, polarity and rule families. Include adapters and their tests. Exclude branch imports, common C geometry and arithmetic readout, D supply, the model construction, realization, record and adjacent-level mathematics. A failure of the fixed timing or interpretation assumptions could force changes outside this budget.

| Increment | Units | Basis for the range |
| --- | ---: | --- |
| All routes, W+Z+P | 31–77 | 3–8 to complete rule writers after MP, Gen and numeral rows, 10–25 for the fixed ZF import, 18–44 for substituted translation, the two successors and E, and the arithmetic proof to the emitted conclusion. Count shared fixed work once. |
| Implementation lower, I+T | 19–49 | 10–25 for the direct scan, actual joined references and axiom inversions after I4. 9–24 for scoped ordinary semantics, fixed branch and sign after I3. |
| B4 residual, F+O | 18–51 | 5–15 for witness transport, 8–22 for term graphs and atomic/bounded comparison, 5–14 for guarded prefix opening and induction. Existing raw import and ordinary output construction receive no new charge. |
| Extra B3, R+Q | 17–43 | 9–23 for arbitrary origin replay, non-ground plan leaves and the scheme bridge beyond the shared fixed work. 8–20 for ordinary output and checked implication in the reverse calculus. Reuse the recognized-u writer. |
| Direct only, D+J+L | 17–42 | 4–10 for changed contexts including H5's B-specific formulas beyond R1's 432-line surface, 5–13 for indexed proof rules after Source.read_exact, 8–19 for full translation reading. |
| Final connection | 1–2 or 1–3 | 1–2 for existing double conversion including integration checks. 1–3 for a period assembly or the mixed transfer. |

The three sums in table order are `31–77 + 19–49 + 18–51 + 17–43 + 1–2`, `31–77 + 19–49 + 18–51 + 1–3`, and `31–77 + 17–42 + 1–3`. Each endpoint of a range uses one consistent sharing scenario. These are planning estimates with substantial overlap. The ordering for H5 rests primarily on which obligations disappear. A4 avoids exporting arbitrary tapes, while direct leaves give up the requested implementation lower. The immediate test is a joint import of `LTF.H.FromL1`, `LTF.A.Period` and `LTF.B.FromTape.Recode`, using the expression above with `hc := of_witnesses c code checked cmp` and `t : A.Period.Tape c`. Check the final type and the three-axiom whitelist. The first substantive proof to price next is a checked comparison of the addition graphs under natural guards. It tests the largest uncertain part of both the period construction and the ordinary comparison.
