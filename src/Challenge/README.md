# Independent target

The only requested theorem is `LaverReflection.pa_equivalence`. Its open
proof is isolated in [the challenge](LaverReflectionChallenge.lean).
The proof library may not import it. The goal asks for a derivation in
the object theory with no extra inputs.

The right side uses three universal binders for a formula code, an
assignment and a proof tape. The numeral scheme checks one instance
at a time. The use of a possibly different tape format in a candidate
requires justification **inside PA**.

Run `lake build LaverReflectionChallenge` on the repository toolchain.
On Linux with bubblewrap and Lean 4.35.0-rc3 available, run
`python3 src/Challenge/test_comparator.py --control` to test the
[configuration](comparator.json). All candidates live in a temporary
directory. Each negative test requires the specific diagnostic.

| Fixture | Expected result |
| --- | --- |
| Replace the equivalence by the projection from a conjunction | Reject the theorem type |
| Keep the theorem type and redefine reflection to mean LT | Reject the substituted constant |
| Use the same projection on both sides of a separate control | Accept the control |

The control tests the comparator and the common arithmetic language.
The actual solution remains open. When it exists the integration job
compares it directly against the original challenge.
