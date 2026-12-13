# A02 and the terminal equality row

The data are those in [Endpoint.Fixed](../Endpoint/Fixed.lean).
The logical sequent in [L1](../../tasks/next/L1.md) remains open.
The truth test fails even at a checked logical singleton.
Its induction premise holds on any tape ending in that singleton.
To get a counterexample to A02 one must also realize the original
arithmetic context. The argument below gives a **conditional**
standard counterexample. It needs a trial at one specified standard
index. The trial construction and this standard argument have not
been formalized in this directory.

## Why reflexivity fails

Write $R$ for `Signs.interior` with any fixed frame. Every $x R y$
requires `cellBelow` on $x$, hence $x$ is a pair. The raw label 0 is
well founded by `Raw.well` and cannot belong to any singleton. A witness
to `Raw.sim` at $(0,0)$ includes just such a singleton via `Raw.reads`.
The default label $1=\beta(0)$ is well founded too. It has no members
since it is too short for a record, has no smaller numerical label and
fails the positive descriptor shape.

In any PA model and for any internal variable $j$, internal induction
gives a zero-filled assignment long enough for $j$. Every value is 0
or 1. For this admissible assignment a positive sign for $x_j=x_j$
forces a visited root whose atomic equation gives `Raw.sim` at $(0,0)$.
Only the challenge bound zero is used.

Take an oldest line $t$ consisting of reflexivity at variable 0.
A checked suffix smaller than $t$ would be nonempty. On the same tape
its drop index is then at most the one for $t$, so its code is at
least $t$. Thus `prior` holds and `valid` fails. The three hypotheses
in `r.plan.localCtx` are still needed.

## Scope of the PA tests

[Catalogue.source](Catalogue.lean) retains both the logical
annotation and the original conclusion in all lanes of `B.prfAt`.
[Scan.sameClaim](AllLanes.lean) expresses the shared conclusion in PA.
The fixed catalogue uses verified constant tapes or emitted leaves.
Only the former can contribute an equality axiom. A splice ends in MP.

[Guards.replacement](Guards.lean) keeps the formation run, the
capture test and the substituted code at the same argument triple.
`Guards.specialization` also allows the compiler's identity instance.
`Guards.directDistribution` extracts the zero free-variable test
in the direct lane. The separate fixed constructor records the
occurrence condition on its template. These are checker facts.
They do not assert semantic invariance under a change of assignment.

[Scan.counterAt](AllLanes.lean) derives the original logical head
and negated validity at **every** active reflexivity row in PA.
`Scan.readDiagonal` supplies the positive line rule for this one
constructor whenever a reading has a uniform diagonal proof.
[rejectsAll](Diagonal.lean) refutes that premise for the fixed H5 data.

## A conditional counterexample to the full context

Use standard numbers in the rest of this note. Write $[v]$ for the
one-entry assignment code and $i(v)=v+[v]+1$. Choose a bounded
arithmetic formula $D(x,v)$ for a certificate of a trial at count
$i(v)$ and level $s\le x$. Here is a convention for choosing it.

1. On input $v$ and a tuple, check the eight-field trial realization
   and the hidden fields of [D.Checker](../D/Checker.lean) with count
   term $v+2^v+1$. Enumerate positive existential witnesses for digit,
   action and window checks in parallel for the required finite loops.
   Use a finite accepting computation, outputting the level $s$.
2. Bound the tuple code, run length, radix and tableau code by $x$.
   A register program uses zero, successor, decrement with zero test
   and jumps. At each time read the state and registers as successive
   digits of the tableau. Read digit $a$ at $j$ of $T$ in radix $r>1$
   by $a<r$ and $T=r^{j+1}q+r^ja+w$ with $w<r^j$ and $q,w\le T$.
   Initial, transition and final checks are bounded. Include $s\le x$
   separately so that the program does not depend on $x$.
   Every accepting tableau gives a trial. Conversely, for any trial
   its finite run and fields fit some sufficiently large $x$.

Take one existential binder with matrix $M(x,v)=(x=x)\land D(x,v)$.
Let $b$ be this open block's code, take $v=b$, $a=[b]$ and $i=b+a+1$.
The code is supplied as an ordinary free parameter after choosing
the formula. No fixed-point lemma is needed.

**Hypothesis.** There exists a trial of [D.Checker](../D/Checker.lean)
at count $i$ (length $i+1$). Choose one with least level $s$.
This hypothesis has no assertion about proofs or logical lines.
The closed instance is true, yet there is no witness $x<s$.
Indeed [A.Apply](../A/Apply.lean) gives the full assignment
$[x,b]$ for this one-binder payload and the original witness bound
at position zero requires $x<s$. Hence `I.datum.hit` fails.

### A checked tape

The block has one existential, so closing the parameter cannot give
a fixed period block with two existentials. In [I.Translate](../I/Translate.lean)
use the ordinary derivation obtained recursively from the term,
matrix and block clauses as in [I.Total](../I/Total.lean). In ZF
this particular closed translation has a finite proof. To see this,
choose a finite certificate $x$. Use the corresponding finite ordinal
as the outer witness. At depth $d$ a variable of index $j$ reads name
$3+d-1-j$. Localizations bind the placeholders 0, 1 and 2 by equality
to the high variables. The other template variables are local.

Each term has a unique value on finite ordinal inputs. For each
recursive arithmetic graph in [B.Translate](../B/Translate.lean),
form the finite set of ordered pairs of indices and successive
values. The start and step equations give the entries in order, and
the single-valuedness clause forces uniqueness. Apply this first to
addition, then multiplication and exponentiation. The natural number
predicate on each numeral follows by the base and successor instances.
Membership below each evaluated bound is the finite disjunction of
its predecessors. Thus the bounded truth table can be proved node
by node, including false subformulas by negation. This uses only
ordinary finite first-order ZF derivations with equality. Use fresh
variables for instantiation and abstraction as required by
[B.Theory](../B/Theory.lean).

Lift the proof into the extended theory and append the unused
singleton $t$ on the older side with `B.check_append`. All references
inside the original proof keep their distances. The resulting $d$
passes `I.datum.accepted` with the same closed instance and output.
Only this standard certificate needs such a tape.

### The grouped tests

Take $z=[0,b]$ and $u=[B,p,q,[0,0]]$ in list notation. Only here
$p,q$ denote masks. Use these choices in [F.Group](../F/Group.lean).

* The layout uses suffix $a$ after one drop and common length 1.
  For the only parameter position use the history $[0,1,\ldots,b]$.
  The only leading witness to qualify is zero. Slot 23 is positive
  by the strict inequality for the left cell in the valid window.
* Mark in $p$ precisely the finite tree evaluating the original matrix
  at $z$. For every bounded quantifier of bound $n$, include all
  children $0,\ldots,n$, as required by `Cells.ready`. Mark in $q$
  precisely its true nodes. Repeated nodes agree by arithmetic
  evaluation. Choose $B$ greater than the formula and assignment
  codes, term values and finite evaluation witnesses needed in the
  tree. This satisfies [Cells.table](../F/Cells.lean) and marks the
  root visited. The root sign is false because $0<s$.
* At the terminal path entry the assigned name list is the empty
  code 0. The antecedent extracting a name from it in `extra` never
  holds. The same empty entry satisfies the initial path requirement.
  The selected sign at that entry would require dropping one element
  from the empty list by `binds`, using the chosen trial in `onNames`.
  Thus it too is false, as required by `Block.compatible`.

The retention clause uses a stronger fact than failure of one
reflexive atom. Every nonempty interior row contains $1$.
Indeed, one can replace the left element by $\beta(0)$ in both the
interior bound and the record cut. At a numerical edge use $0<v$
from $u<v$. In the remaining branch with a non-record target, the
E lookup would imply the record equation. Consequently the visit
must be the constant visit, whose query label is unused. Its range
condition persists by `number_below`. See also the parallel argument in
[LA34](https://github.com/Rogerhu12/laver-reflection/blob/855eb65402a4f83a55de81faa925fdfde1b5445f/LTF/LA34/Collapse.lean).
A Kuratowski pair would itself contain $1$, whereas each of its two
possible members has a member and $1$ has none. Thus no `Raw.reads`
and no `Raw.sim` is possible.

In [Chase.keep](../F/Chase.lean), the only possible parent has
$k=0$ and $e=0$. Any successful child would give a residual block
with zero binders left at depth 1. Uniqueness of the closed instance
preserves the outer conjunction and its left equality. Inverting
the Horn heads gives the matrix case, then conjunction (tag 9), then
the translated equality (tag 6) in the left conjunct. The chosen
trial is among those quantified by `onNames`. At this trial positive
conjunction forces both positive children. Positive existential,
expanded as negated universal of a negation, forces a witness even
at challenge bound zero. The equality translation therefore forces
a positive equality of two assigned values. Each value exists by
list access with default 1 and the empty similarity relation precludes
this sign. Thus no successful child exists and retention holds.

These tests give both the numerical list and the existential group
test using the same $z,u$. In `Triple.finalAt`, the only further
requirements are the count, trial and failure already verified.
The selection minimum is absent from `Batch.cover`. Together with
the padded tape and its terminal prior this gives precisely the
seven-slot context, the logical head and the failure of validity.

The conditional conclusion concerns this particular reading and
schedule. It gives no refutation of the independent equivalence.
Changing only the assignment default or discarding raw label 0
would leave the obstruction to ordered pairs in place.
