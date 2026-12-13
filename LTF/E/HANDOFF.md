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

## Binary queries

`Source.Valid` records an old pair of prefixes, a row P, an old
parameter tuple and a cut. `Read M L b N G d x y T` searches for a
new chain and applies G on it. It handles the in-range case.
`read_move`, `read_back`, `read_fixed_after` and `read_mono` prove
covariance, descent, invisibility in future slots and input monotonicity.
No read correctness condition occurs in the definition.

`forward_clash` rules out a guard and refusal of its reading.
`read_conflict_at` rules out a reading and the rejected guard. It uses
`Reverse.walkAt`, a path with eight checked comparisons at rank one,
and needs a separate `WalkCloses` proof for the particular guard.
`Signs.Evaluation.dual` gives the uniform depth bound for a command
evaluation tree, conditional on its atomic checks. `Signs.Links.dual`
and `Signs.Links.cross` are finite inference rules, with actual link
commands still to be furnished.

## Finite qualification

`Horizon.qualify` and `sync_full` derive both stored bit conditions and
the cell witness. `Two.walkCloses` discharges the comparison path for a
pair of monotone, complementary guard signs. `Window.fromRead` and
`Window.fromRefusal` give double and single rejection, respectively,
after compressing the synchronized segment. The cut for SlotOrder is the
last coordinate of a cell. All coordinates through that cut must be fixed.

`fixed_record` constructs a record before quantifying over k, x and y.
Its finite biconditional compares the raw reading on the extended pair
at answerIndex with the formula on the synchronized pair at k+1. It
requires the formula to be decided on that pair. `Horizon.query` handles
partial signs by ruling out opposite observations. The ordinary slot,
test, comparison, bound and eligibility hypotheses are explicit.
`Atom.rules` builds the guard laws for decided atoms without a reader
hypothesis. The corresponding targets built with Lean 4.34.1.
