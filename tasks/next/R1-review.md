# R1 review · Which proof conversion reaches H5?

**Use A4 + B4 for the grouped H5 proof if the proof inputs can be factored.** The public implementation lower proof in capital-H5 already has exactly A4's input type. Keep the fixed reading, restriction and levels. Supply one checked ZF witness, its period conversion and the general import into B. **If the current `Remaining → …` application must stay literally unchanged, use B3 + B4.** Its last field still asks for the general export. Direct Challenge leaves remain a cheaper candidate for the isolated equivalence, but do not supply H5's implementation lower output.

This is a source review of [R1](https://github.com/Rogerhu12/laver-reflection/blob/42f03ca6f137f596122628cba15a422d2a54e14d/tasks/next/R1.md) against [H5's acceptance test](H5.md), [Period](Period.md), [B3](B3.md) and [FromTape](FromTape.md). All estimates concern new proof-code work. The target throughout is `Laver.Arith.PA (.iff LaverReflection.LT LaverReflection.RFN)`. The examples below are static checks of declaration types across branches. No joint Lean run or new axiom audit is claimed.

## Source snapshots

| Ref | Revision and evidence |
| --- | --- |
| `main` | [72f3222](https://github.com/Rogerhu12/laver-reflection/tree/72f3222e727069dfc3764bfd8c9087fee8c08db6) adds seven L1 modules and its task note to the old base. The source slices used by R1 are unchanged. |
| `integration/R1` | [42f03ca](https://github.com/Rogerhu12/laver-reflection/tree/42f03ca6f137f596122628cba15a422d2a54e14d) prices the earlier [5ef4d3f](https://github.com/Rogerhu12/laver-reflection/tree/5ef4d3f7671bd1678d7670826f85a89d0ab8bed8) plus A4. |
| `ltf/a4` | [aa3553f · Period](https://github.com/Rogerhu12/laver-reflection/blob/aa3553fb7db303382c4c91d55280bc705c6cd241/LTF/A/Period.lean#L146-L176) exposes both directions separately. |
| `ltf/b3` | [a4fcc21 · Zero](https://github.com/Rogerhu12/laver-reflection/blob/a4fcc21546847b6dabe458df9bff3f5ffc9a9e1a/LTF/B/Recode/Zero.lean#L130-L141) exposes a conditional export. |
| `ltf/b4` | At the old base `5ef4d3f`. The separate [integration/B4 · fc325f9](https://github.com/Rogerhu12/laver-reflection/blob/fc325f9ca1e48d3e11ac847b4b658200dac7c0a5/LTF/B/FromTape/Recode.lean#L108-L151) contains the actual import work evaluated here. |
| `integration/h5` | [9e4db1c · Remaining](https://github.com/Rogerhu12/laver-reflection/blob/9e4db1ccbcfc26a3a5c508523dd6b6e26027bd74/LTF/Endpoint/Remaining.lean#L20-L72) has a private lower proof taking the whole record. |
| `integration/H5` | [52a8b93 · FromL1](https://github.com/Rogerhu12/laver-reflection/blob/52a8b935fc6da4f61bea993f1185da2a732f2783/LTF/H/FromL1.lean#L43-L90) has the four identical Endpoint blobs plus the public L1 specialization on the L1 base. Branch case matters. |

## What can actually be applied

Write `C = I.Direct.independent` and `J = I.Direct.implementation`. [Compare](../../LTF/Integration/Compare.lean#L529-L625) takes `hc : Recode C J` in position 3 and `ic : Recode J C` in position 7. The other six arguments are supplied in Remaining lines 71–72. Replaying a C tape in J lets J reflection imply C reflection. Thus **hc serves LT → RFN**, and **ic serves RFN → LT**. Recode fixes `b,a,u` and can change both the proof and the set sentence. Under the two existentials, `newRow` selects slots 0,3,1,5,6 from `(v,e,q,u,d,a,b)`.

The following are alternative consumer tests in the scope of `LTF`, with `I.Direct` open and `F1` below expanded as `Endpoint.FromL1`. The first is the application already displayed in FromL1 lines 113–116. The second would import both FromL1 and A.Period.

```lean
-- p : Endpoint.FromL1.Leaves, h : Endpoint.FromL1.LowerInputs
-- c : B.UpperInput, hc : Recode independent implementation
-- ic : Recode implementation independent
Endpoint.endpoint (Endpoint.FromL1.remaining p h c hc ic)

-- t : A.Period.Tape c
show Laver.Arith.PA (.iff LaverReflection.LT LaverReflection.RFN) from
  .pair (A.Period.lower (Endpoint.FromL1.lower p h) hc)
        (A.Period.upper c t)
```

The second expression has the target **without constructing Remaining**. The current public endpoint cannot be applied with `t` in the `ic` slot. Even an exported function taking all of Remaining to obtain the implementation lower would still require ic at the call site. FromL1.lower avoids that cycle. It needs neither a tape nor a conversion. To keep one public endpoint in an A4 implementation, factor the common lower data internally and choose the period arm at assembly. This would change the inputs and the call at Remaining lines 40–41, 70–72, FromL1.remaining and both conversion tests in Endpoint/Audit and FromL1. Keep the existing two-converter test for the six comparison arguments. Do not publish a second endpoint or change the independent sentence. This review changes none of those files.

### Count at the actual boundary

* [Remaining](https://github.com/Rogerhu12/laver-reflection/blob/52a8b935fc6da4f61bea993f1185da2a732f2783/LTF/Endpoint/Remaining.lean#L20-L64) has **21 fields**. One is data `c : B.UpperInput`, 18 are lower PA roles and two are recodings. The 18 consist of d and cover, three block sequents, logic/zf/mp/gen, domain/forward/reverse, window, trim/inc/inv/top and down. Relative to R1's 22 lower roles, cover takes the place of three stage inputs, window feeds unitRow, and upward and bottom are internal. No mathematical proof of cover or window follows from this counting change.
* In [L1.Assembly](../../LTF/L1/Assembly.lean#L16-L71), `p : L1.Leaves Endpoint.r Endpoint.q Endpoint.a` supplies the ten lower roles outside FromL1.LowerInputs, via projections and `L1.zf/visit/inc/inv/top/down`. The eight remaining lower roles are d, cover, beginning, one, endAt, logic, mp and gen. The 23 fields of p are a sufficient refinement with additional subproofs. In particular p still contains row and upper, even though H5 supplies unitRow and upward. Do not add 23 to 18 or count the six L1 conclusions as proved without p.
* [Fixed](https://github.com/Rogerhu12/laver-reflection/blob/52a8b935fc6da4f61bea993f1185da2a732f2783/LTF/Endpoint/Fixed.lean#L261-L287) fixes `test = linked extra block`, `r = reading candidate test Signs.truth Signs.level`, `q = E.Coded.restriction` and one a. FromL1 uses `readBlock candidate extra block …`, then `readMatrix B.classify`, then the same plan with `Stages.merge`, grouped histories and names. Passing `test` in the extra argument would link twice. [Rows](https://github.com/Rogerhu12/laver-reflection/blob/52a8b935fc6da4f61bea993f1185da2a732f2783/LTF/Endpoint/Rows.lean#L18-L41) gives length `b+a+2` and **window implies timing**. [L1.Clock](../../LTF/L1/Clock.lean#L13-L75) bounds the active height by a suffix of d. Those facts alone do not give a permitted time at this length. Equal query lengths also do not identify G2's query with q.
