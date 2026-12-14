# TOP-2: original-context T13–T17 handoff

Owner T2-Q. Primary branch integration/TOP-2. The complete owned table package is checked at the exact revision below.
This primary merge preserves its proof sources and all prior draft notes.

## Exact joint interface

Import LTF.TOP2.LanguageMergeTop. In LTF.TOP2.Branch.Merge, for
r : I.Lines.Reading and q : I.Query 8, set:

- a = levelsAt = Branch.levels actual (fixedTerms 4).
- actual = display [] [] [] [].
- P = Fixed.batch actual fixedTerms.
- R = a.represented :: r.qualified q.
- Δ = Original.namesAt r q = P :: Top.raised R 6.
- Θ = Interface.widths a Δ = Top.width a :: raiseCtx Δ.
- Ξ = Interface.selected a Δ = Interface.cut a :: Top.raised Θ 3.

Original.tables r q : Interface.Components a Δ has no other inputs.
Original.T13 gives Proof Θ (hide 15 3 (Interface.cut a)).
Original.T14, T15, T16, T17 give Proof Ξ of Top.typedTables a,
Top.syntaxSet a, Top.sourceTable a, Top.targetTable a respectively.

These are the original represented/qualified contexts. Merge.namesAt
without Original is the separate retained-failure context and is not
being substituted for Δ.

## Witnesses and quantifiers

The same F, S₀, S₁ are bound jointly after n for every internal natural
width. The final PA slots are S₁=0, S₀=1, F=2, n=3. The six first-cut
slots before width are e,W,V,r′,l,K in positions 0–5.

fixedTerms = Picks.fill [1,2,3,4,5] (pull Common.clauses.body)
  (fun _ => .num 0).
The five labels precede insertion of numerical history K. The graph
remains the original fifth counter-selected term e. A diagonal witness
used to establish existential root truth never replaces that term.
Graphhood alone supplies neither movement nor agreement.

On a live branch the same program supplies the rank histories and
seven literal separation cuts. Without Late, the unchanged literal
atomic probes yield one empty class; language_empty and the actual
empty-table laws supply the triple. This case does not supply T06.
No altered program, width, domain or additional premise is introduced
into the original table sequents.

## Consumer and remaining owners

Original.top r q first agreement run window decode : r.Top q a
applies the unchanged Top.top. Its remaining inputs are exactly:

- first : FirstTwelve a (r.qualified q) P. T01 is choice at R;
  T02/06–07/10–11 are Interface.Premises; T03–05/08–09/12 are at Δ.
- agreement : Proof Ξ (Top.agrees a), T18 on these same tables.
- run : Top.RunProof a Δ, T20–T27.
- window : Proof r.selected Clock.visit.
- decode : Proof r.selected
    (.imp (.and Clock.visit (hide 8 6 (Top.body a)))
      (r.level.inst I.Lines.Reading.height)), T29.

Top.elementaryPart and Top.realize supply T19 and T28 in that consumer.
Merge.originalTop also accepts an arbitrary first cut on the same
Merge output with those same remaining inputs. onOriginal uses only
the original T01–12 fields, without assuming retained failure.

The separate retained route Merge.build supplies T01–17 on its stated
retained context and leaves agreement, run and readback into
TrialLower.High explicit. It does not discharge the actual High or
the seven other lower inputs. TOP-1, TOP-3, DESCENT, RULES and FINAL
are not claimed delivered by this package.

## Dependency and validation boundaries

All source edits belong to LTF/TOP2. Outside it, the full validation
tree is byte-for-byte accepted owner revision
cafe4213b06d40937b00b0eaeeaade3fbbb8eef8. This primary merge adopts the
owner's TOP3 dependency unchanged and retains all 33 primary draft notes. Those notes are not accepted proof inputs.

Required gates: default build, independent statement, exact all-module
joint imports, declaration/axiom audit. Only propext, Classical.choice
and Quot.sound are allowed. No kernel replay. The final comparator
is required for FINAL and cannot be claimed passed if skipped.

## Accepted exact evidence

Primary proof revision: 6d73f36cfee13f2e522765eca5950d36f94085aa.
[Run 49394792931](https://github.com/Rogerhu12/laver-reflection/actions/runs/49394792931/job/152028326266),
[artifact 16814136040](https://github.com/Rogerhu12/laver-reflection/actions/runs/49394792931/artifacts/16814136040).
Default build, independent statement, exact all-module joint imports and
declaration/axiom audit all passed: 2213 modules, 266323 source lines,
61939 safe declarations, 42301 theorems. The archived actual ledger and
printed Original.T13–T17/top declaration types were inspected.
Only propext, Classical.choice, Quot.sound. No replay; actual final
comparator SKIPPED. This establishes the owned TOP-2 package, not FINAL.

The identical Lean sources first passed on Full revision
f0d5a249642a2439460440e0f9b9669d6bc594cf, run49393841264,
artifact16810043478. The primary merge preserves all33 draft notes and
accepted owner cafe4213 dependencies outside TOP2. COORD has incorporated
the package in integration revision9d7808a4ce2fdf8dc6fa6f87b2a0a51aebd7a1e4.

T1-R's checked IdleRepresentation obstruction confirms the boundary:
represented alone does not force Late or supply T09. The original table
proofs handle the idle branch directly; FirstTwelve remains an explicit
input to Original.top. The retained consumer preserves its retained
antecedent, as required by COORD. These are separate consumer contexts.

Historical records remain in HISTORY.md and Git history; they do not
override the exact interface or current no-replay rule.

## Rules last read

Main root README and tasks README remain at the current no-replay rules;
queue ownership and retained-trial High were read before delivery.
Native terminal remains unavailable; scoped small-text repository
operations preserved all other owners' files and branch history.
