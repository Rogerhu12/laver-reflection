# ZF lines at the fixed H5 reading

All Lean statements here use the same `Endpoint.r`, `Endpoint.q` and
`Endpoint.a`. In particular `r.truth` is `Endpoint.Signs.truth`.
No test or level is redefined. The input files are [L1/ZF](../L1/ZF.lean)
and [Endpoint/Fixed](../Endpoint/Fixed.lean).

This analysis concerns H5. The later [H6 route](https://github.com/Rogerhu12/laver-reflection/blob/integration/H6/tasks/next/H6.md)
uses a different interpretation and a different count. The proofs of
`scan`, `horn`, `checkedAt` and the logical frame operations are uniform
in the reading. The signs below concern only H5.

## Result in PA

The suffix at Z01–Z04 retains the actual source and conclusion.
For the ordinary scan see [Direct](Direct.lean). For a forced Horn
head see [Horn](Horn.lean). The terminal MP argument is `ZFStep.exclude`.
The proof `checkedAt` uses all three lanes.

Under the prescribed interpretation the seven fixed axioms have
the following signs **at every choice of the six local parameters**.

| Row | Axiom | Sign | Derivation in the original literal context |
|---|---|---|---|
| Z05 | Extensionality | false | `notExt` |
| Z06 | Empty set | true | `emptySet` |
| Z07 | Pairing | true | `pairing` |
| Z08 | Union | true | `unionSet` |
| Z09 | Power set | false | `notPower` |
| Z10 | Infinity | false | `notInfinity` |
| Z11 | Foundation | true | `foundation` |

[Literal](Literal.lean) proves both directions of this calculation.
[Open](Open.lean) gives Z12–Z17 for arbitrary internal codes. It retains
the graphs of well-formedness, generation and closure at the indicated
slots. In particular the name shadowed inside the uniqueness test in
`replA` is unchanged.

### Why this happens

Every nonempty row of `Signs.interior` contains 1, and row 1 is empty.
At a numerical edge this follows from the strict order. The record
branch admits the numerical label under its cut. In the outside branch
a nonconstant visit would give the very record excluded by that branch.
A constant visit is independent of this input, whose new label meets
the range condition. The interior bound admits the new label as well.
See [Isolated](Isolated.lean) and [NoPairs](NoPairs.lean).

The outer doubleton of a Kuratowski pair has as members only the two
inner doubletons, both of which have a member. The outer doubleton
must contain 1, a contradiction. Thus `Raw.sim Signs.interior` is empty.
Both equality and membership in `Signs.bottom` use that comparison.
Restricting a domain just to remove label 0 would leave this problem.

The default 1 is well founded. The empty valuation therefore qualifies.
At challenge bound one a positive universal must answer 0, which is
also well founded. A negative universal always supplies an actual
negative child. Induction on a literal formula now forces exactly its
Boolean value with both atoms false and every binder erased.

For the converse, [Boolean](Boolean.lean) constructs a coherent sign
table up to any internal code bound by definable induction in PA.
[Assignments](Assignments.lean) bounds a family of valuation codes
closed under every requested update, including one outside the original
support. [Diagrams](Diagrams.lean) forms visited and positive masks on
the resulting rectangle, with no stray entries. A negative universal
can use label 0. [Signs](Signs.lean) checks these masks against H5 itself.
This construction handles nonstandard codes as well.

In separation, both sides of the defining equivalence are false, whatever
the sign of the matrix. In replacement the image condition is false for
the same reason, so the consequent already holds regardless of uniqueness.
[Schemes](Schemes.lean) reads the actual arithmetic programs, including
every transition of `closeA`. A transition either retains its input or
wraps it in a universal. A definable induction builds a table closed under
both possibilities through the required internal index. No enumeration
of the external formulas is used in either scheme.

## Consequences for the consumer

[Pointwise](Pointwise.lean) proves in PA that truth of the checked
conclusion is equivalent to the conjunction of three exclusions, all
under the original frame. Its `atConsumer` lifts this equivalence to the
original seven slots and the exact formula requested by `Remaining.zf`.
[Criterion](Criterion.lean) proves
`exactCriterion` and [Audit](Audit.lean) checks the consumer. The requested `r.ZF` is
equivalent to PA excluding the three actual source/conclusion pairs
in `ZFStep.frame r`. The frame retains the accepted proof, trial,
group tests, suffix, prior and checked conclusion. None of these
three exclusions has been assumed as an independent input.

[Terminal](Terminal.lean) proves that the checker accepts each singleton,
and that the line has its full prior at **any internal offset** at which
it is the oldest line of the same proof. Consequently the prior and the
checker alone cannot yield an exclusion. [Padding](Padding.lean) and
[Recover](Recover.lean) supply the two parts of [Transfer](Transfer.lean),
which proves `onExample`. For any ordinary finite checked proof of an
actual translated instance, put one such unused singleton at the oldest
end. A proof of `r.ZF` would force a bounded witness for *every* trial
with the corresponding grouped tests and prefix count. This last
statement about padding is used only for counterexamples.

## Conditional obstruction for the full context

The following standard-number argument is separate from the Lean
derivations above. It uses the single-count test from the
[parallel logical-line analysis](https://github.com/Rogerhu12/laver-reflection/blob/integration/LA2/LTF/LA2/Obstruction.md)
and the ZF padding theorem here. The hypothesis is existence of one
trial at a specified count. The argument does not infer failure of the
contextual sequent just from a false literal.

Write $[v] = 2^v$ for the one-entry list code. Fix a bounded formula
$D(x,v)$ saying that $x$ bounds an accepting computation certifying
a trial of [D.Checker](../D/Checker.lean) at count $v+2^v+1$ with first
field $s$ at most $x$. This can be chosen before the block is coded.
A verifier guesses the trial fields and checks the finite table, digit,
orbit, edge, window and path tests. The loops have finite bounds and
existential witnesses can be supplied as part of the certificate.
Encode a register computation by its length, radix and digit tables
bounded by $x$. To check a digit $a$ at time $j$, use
$T=r^{j+1}q+r^ja+w$, $a<r$, $w<r^j$ and $q,w\le T$ with $r>1$.
The initial conditions, transition tests and accepting state are bounded.
Increasing $x$ accommodates any particular successful computation.

Use one free parameter and the block
$\exists x\,((x=x)\land D(x,v))$. Let $b$ be its code, set $v=b$,
$a=[b]$ and $i=b+a+1$. Assume there is a trial at count $i$, and choose
one with least first field $s$. The instance is true by a sufficiently
large certificate. No witness is below $s$ since it would certify a
trial with a smaller first field. By [A.Apply](../A/Apply.lean) the
payload uses a list $[x,b]$, so this is exactly failure of `I.datum.hit`.

The closed block has one existential and uses the ordinary branch of
[I.Translate](../I/Translate.lean). Take the recursive derivation of
[I.Total](../I/Total.lean). The translated sentence has a finite ZF
proof. For a fixed witnessing computation use finite ordinals for its
entries. The natural test for each fixed numeral follows by finitely
many instances of the base and successor clauses. For addition,
multiplication and exponentiation form the finite graph up to the
second operand. Its entries satisfy the recursion, and induction
through those finitely many indices forces the same values in any
candidate graph. This proves both value existence and uniqueness.
Each bounded quantifier now reduces to its finitely many instances
by the membership description of that particular ordinal. This gives
the bounded matrix proof by induction, including the negative cases.
The localization equalities identify the temporary arguments, and
fresh names allow the instantiations in the Hilbert calculus.
Lift this proof to the extended theory and append any one of the
three singletons using `preserve`.

Take $z=[0,b]$ and auxiliary data $[B,p,q,[0,0]]$. The history
$[0,1,\ldots,b]$ witnesses the only parameter. The leading zero
qualifies since the left cell has $0\le\mathrm{base}<p_{\rm left}
<a_{\rm left}\le f_{\rm left}<t$ in [D.Window](../D/Window.lean).
Use the finite evaluation tree of the matrix at $z$ for the visited
mask $p$ and its true nodes for $q$. Include the child at the bound
as well as the smaller children for `Cells.ready`. Choose $B$ above
all involved codes and evaluation witnesses. The root is visited
with a negative sign.

The path has value 0 at both indices. There is no entry to trigger
`extra` in the final empty list. The terminal sign is false since
`binds` requires a one-step drop from this list for our trial.
For retention there is just one possible parent, with the remaining
child depth zero. A successful child would have to read the closed
matrix at depth one. By uniqueness of the instance and inversion of
the Horn constructors, its first conjunct is the translation of
$x=x$. A positive conjunction forces this conjunct, and the two
positive existentials of the translated relation force an atomic
equality at actual assigned values. This contradicts empty comparison.
These inversions use only marked subformulas of the same diagram,
even at challenge bound zero. Hence retention holds vacuously.
This verifies the tests in `exampleCtx`, including the same count and
the same proof code. The resulting failure of the bound contradicts
`onExample` for each of the three choices of oldest line.

The hypothesis follows, for instance, from ordinary LT together with
the coordinates premise in H5. Apply `I.trials` to that premise, use
standard soundness and specialize the supply at count $i$.
[Supply.trial5_eval](../D/Supply.lean) removes the three unused slots.
The formal results `Terminal.trialAt` and `Terminal.refute` isolate
the supply and the full example test. The specific construction of
the example in between is a mathematical argument outside Lean.
Existence of the specified trial has not been proved here. This obstruction concerns the auxiliary reading and does not
refute the independent reflection equivalence.
