# H · Independent equivalence statement

The sole requested theorem is **open**. This directory contains the problem
and tests of its interface. It supplies no proof of the equivalence.

## Public interface

The original base was `817842b`. Upstream `54319ed` supplies the missing
package index for clean builds. The statement at `73c6c48` is a 612-line, 28,390-byte
module with only `public import Init`. Its type, in fully qualified notation, is

```lean
LaverReflection.pa_equivalence :
  Laver.Arith.PA
    (Laver.Arith.Form.iff LaverReflection.LT LaverReflection.RFN)
```

The equivalence is inside first-order syntax. The undischarged proof is
the only placeholder. The small theorem `succSub._proof_1` proves the
nonzero size needed for variable zero. It is a dependency, never a target.
There are no definition holes. The comparator permits only `propext`,
`Quot.sound` and `Classical.choice`.

Build the standalone module with the repository toolchain.

```sh
lake build LaverReflectionChallenge
lake env lean src/Challenge/LaverReflectionChallenge.lean
lake env lean --stdin <<'LEAN'
import LaverReflectionChallenge
#check LaverReflection.pa_equivalence
#print axioms Laver.Arith.PA
#print axioms LaverReflection.LT
#print axioms LaverReflection.RFN
#print axioms LaverReflection.pa_equivalence
LEAN
```

On Lean 4.34.1 the two sentence definitions had no axioms. PA used
`propext`. The marked target used `propext` and `sorryAx`, as expected.
The module also compiled under 4.35.0-rc3. The local 4.34.1 default build
passed all 21 jobs after syncing `54319ed`. Module replay passed on
4.34.1, and fresh replay passed on 4.35.0-rc3. Never import the Challenge in a
proof module. Its copy of the arithmetic syntax deliberately shares public
names with the proof library.

## What a solution can reuse

Use `LaverReflectionSolution` with the theorem name and type above. Import
`LT.PA` and `LT.LTForm` on the proof side. Supply the formula definitions
starting at `namespace LaverReflection` in a proof-side module, without the
open theorem. The temporary candidate in `test_comparator.py` exercises
exactly this arrangement. Keep those names and definitions in the public
statement. A different definition behind the same name is checked too.

* The original independent `LaverReflection.Derives` and related types at
  `62c0bd4` were separate inductives. The current statement mirrors the
  kernel declarations of `Laver.Arith.Proof` and `Laver.Arith.PA`. A
  comparison against a proof using the actual library passed for the
  matching control below. This required preserving the distinct term case
  splits generated in the two original files and the nonzero witness for
  `succSub`. The local matcher option affects generation of auxiliary code
  for `Term.sub`. It does not add any logical rule or comparator exemption.
* The old `mismatch` asked for four bounded witnesses at every positive
  shift j below the threshold. They specified a pair of columns b and t
  with t congruent to b+j modulo d and distinct row values. In the shared
  certificate the corresponding subtree is just the negation of
  `cell d c 1 j 0`. Extensional agreement on valid tables does not identify
  these syntax trees. The present LT uses the latter subtree with the same
  digit order, brackets, size bound and binders as the shared sentence.
  In the proof-side fixture, `example : LT = Laver.Arith.ltSentence := by rfl`
  compiled. No PA proof converting cyclic certificates is needed anymore.
  Keep the exported LT name even though the proof can use definitional equality.

## The remaining RFN interface

I compiled the syntax check below against A at `4d08ff7` and reviewed the
same scope test at `2d18566`. I's `reflection` is
`LTF.A.Outer.RFN fixedBackend`. At `9ad56cb` it used `LTF.B.scanForm`.
At `5fc9649` it uses `LTF.B.prfTE` with the same fixed-instance translation
dispatch. B at `9141f25` includes the generic scan, schematic checks and
splicing for the same B tape number. The syntax check is independent of
the choice of these two backend fields. Further work is needed even if
all inputs to I's assembly are provided.

| Part | Independent sentence | Existing proof-side construction |
| --- | --- | --- |
| Scope test | ∃ u, a successful substitution, including slot lookup through the actual assignment | ∃ l, length a = l **and** b is formed at arity l |
| Truth | Digit tape with every bounded child evaluated and k witnesses dropped to recover the parameter suffix | A's own arithmetic evaluation and list predicates |
| Translation | Substitute the numerals first, then use one translation for every block, naming the first bound slot 0 | I sends fixed instances to B's packed unary wrapper. Its ordinary translation reserves names 0, 1, 2 for templates |
| Proof code | Base, length and digits, with separate rows for syntax, substitution, closure and numerals, then Hilbert inferences | B checks a list of annotated lines with backward references. Raw proof numbers need not agree |
| Pure axioms | Explicit rank and satisfaction formulas. Closure of separation and replacement binds every possible parameter below the chosen bound | B uses its own named-variable templates and closes only free names |

In particular there is a mismatch **for every backend**, before translation
and verification are even inspected. I compiled the following check in a
disposable file under Lean 4.34.1 with `import LTF.A.Reflection` and the
proof-side formula builders described above. The three lemmas each used
only `propext`. The test distinguishes syntactic equality from provable
equivalence.

```lean
/-- The first branch of the antecedent after b, a, d opens with ∃ followed
by ∃ on this side and ∃ followed by a conjunction on the other. -/
def nestedShape : Form 0 → Bool
  | .all (.all (.all (.imp (.neg (.imp (.neg (.all (.neg (.neg (.all _))))) _)) _))) => true
  | _ => false

theorem distinct (B : LTF.A.Outer.Backend) : RFN ≠ LTF.A.Outer.RFN B := by
  intro h
  have hh := congrArg nestedShape h
  change true = false at hh
  contradiction

set_option maxHeartbeats 2000000 in
theorem firstReturn : LT = ltSentence := by rfl

theorem bridge {R : Form 0} (h : PA (.iff ltSentence R)) (b : PA (.iff R RFN)) :
    PA (.iff LT RFN) := by
  rw [firstReturn]
  have lift {p : Form 0} (d : PA p) (q : Form 0) : Proof [q] p :=
    d.weak (fun _ he => by cases he)
  exact .pair
    (.intro (.mp (lift b.fst _) (.mp (lift h.fst _) (.hyp (List.Mem.head _)))))
    (.intro (.mp (lift h.snd _) (.mp (lift b.snd _) (.hyp (List.Mem.head _)))))
```

The second input to `bridge`, with `R := LTF.I.reflection`, is **open**.
One sufficient route is a PA proof of the truth comparison on well-formed
inputs, plus both conversions of accepted instances. A conversion may
produce a new proof code for the translated conclusion. Requiring equality
at the same proof number would conflate different encodings. The comparisons
must work uniformly at internal codes. Agreement evaluated over the standard
natural numbers would not discharge the PA obligation.

## Comparator regression tests

With Lean 4.35.0-rc3 and working bubblewrap, run the following in a trusted
checkout. Temporary candidates are built separately and discarded.

```sh
python3 src/Challenge/test_comparator.py --control
```

For the local run the host denied creation of the network socket required
by bubblewrap. I used the official export mode with fresh local builds.
Only the matching control additionally disabled the sandbox for its kernel
replay. This is a local compatibility check and gives no assurance about
untrusted submissions.

```sh
python3 src/Challenge/test_comparator.py --exports --control --trusted-local-control
```

The actual comparator exits were as follows. The script checks the specific
diagnostic so a compilation failure cannot pass as a rejection.

| Challenge | Candidate | Exit | Observed result |
| --- | --- | --- | --- |
| Original | PA derivation of (LT ∧ RFN) → RFN | 1 | Theorem statement mismatch at `LaverReflection.pa_equivalence` |
| Original | Original theorem text with RFN redefined as LT, proved by reflexivity | 1 | Constant mismatch at `LaverReflection.RFN` |
| Weak control only | Same projection on both sides, using the shared PA library for the proof | 0 | Default Lean kernel accepted the proof |

The projection discards one implication and gives the other its conclusion
as an extra premise. As a propositional schema it holds even when LT is true
and RFN is false. This explains the strict weakening without assuming anything
about whether PA settles the actual target. No proof of the original theorem
was submitted for positive comparison.
