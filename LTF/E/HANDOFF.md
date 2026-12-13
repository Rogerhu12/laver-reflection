# LTF E

This package currently works over standard finite tables in Lean 4.34.1.
It supplies no PA derivation yet. Use `h = B H + 1` for the first time above
the base. `Slots.push j v x` acts by j and extends to v. The product of
two slot families permits simultaneous binding of two inputs.

- `Test.wide` transfers from a source prefix with arbitrary final entry below
  the target start. `Test.edge` specializes to the original column.
- `command_test` and `instance_clash` handle fresh parameters chosen after
  the row, with eligibility expressed inside the body.

The first batch builds with `lake build LTF.E.Tests`. Run
`lake env lean LTF/E/Check.lean` for types and dependency checks.
- `Run.map`, `compress`, `abstraction` use the actual base and m+1 edges.
  The old context must be covariant and its conflict with the body must
  hold on every m-edge run. Neither a global bound on the final column
  image nor an earlier representative of the fresh tuple is needed.
- `Slots.backOrder` and `Slots.futuresOrder` derive the full comparison
  from one-slot dominance and the cell cut law. `Slots.replaceRowAfter`
  covers a later action sending the original cut to s.
- `bridgeForward` and `bridgeReverse` supply the transformed chains, row
  identities and strict bounds, including a rank-one return edge.
  These two facts alone are geometric, not assertions about truth.

Build with `lake build LTF.E.Check`. The permitted dependencies are
propext, Classical.choice and Quot.sound. Record tests and qualification
are being connected to these results.
