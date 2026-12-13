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
All four checked declarations use only propext, Classical.choice and
Quot.sound. Compression, records and qualification are still in progress.
