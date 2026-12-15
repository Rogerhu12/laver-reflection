# B3 handoff

> Historical record from [the original development](../../../README.md). See the [current proof map](../../../../PROOF_MAP.md) for the completed results.

Base 5ef4d3f. The requested argument is `ic` in
`LTF.I.Direct.target_iff`, in the implementation to independent direction.
The conversion is conditional. No checker or target was changed.

* `Recode.hornElim` uses comprehension in any PA model.
  `fromPrfAt` handles the ordinary, fixed and splice certificates.
  Splicing opens all fourteen witnesses, reads the two outer records,
  checks the middle scan and applies MP twice.
* `mpProduced` and `genProduced` target PA sentences. The proof witnesses
  use the independent rule and positional digits. The height of the
  formation row can exceed any requested name. `readProduced` supplies a
  new proof number and preserves the old conclusion.
* `stableFixed` reduces the fixed rules to ordinary verification,
  `SchemeRows` and `LogicalRows`. The two ground starts and the rigid
  constants use standard syntax via the ordinary input. The other
  clauses use internal codes and a two-clause numeral program.
* `icOfSteps` has the exact requested conclusion under the raw PA step,
  those two row inputs, `SpecialRows` and `ProgramRows`. The last two
  must supply an independent translation of the same closed instance
  and either the same formula code or a tape proving the forward
  implication. No reverse implication is used. Under the new binders,
  `newRow` selects positions 0,3,1,5,6 for v,u,e,a,b.
* `iterClosed` and `iterBack` run on the actual graph of iteration in PA.
  `rawStepPA` reduces a full scan to one successful row over a saved
  earlier suffix. `History.drop` tracks an internal number of tail steps.
* `icOfAxioms` further reduces this raw step to `OriginRows`.
  Relative references use the earlier suffix table, and `wfPositive`
  rules out the padding value at an inference premise. The zero-length
  fold uses a separating table covering the first successor.
* `numeralRowsPA` constructs both independent numeral rows for the
  same arbitrary internal index. `applyScheme` appends the rule for this
  one index and applies MP using the two formations in the implication
  tape. The independent `exS x (andS a b)` puts two additional negations
  inside the quantifier compared with `B.pack`.
* `icOfLinks` therefore needs five remaining inputs. `OriginRows` must
  replay accepted ordinary axiom origins. `SchemeLink` must give a proof
  from the independent scheme instance to the source formula at the same
  index. `LogicalRows` must realize the five logical leaf patterns.
  `SpecialRows` and `ProgramRows` are the two final translation steps
  described above. Standard evaluation cannot supply these inputs.
  No unconditional `ic` or reflection claim is made.

The branch build checks all these modules. The last import is
`LTF.B.Recode.Scheme`. This is a conditional reduction of the requested sequent.
