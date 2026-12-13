# Package C

The external model implication builds against the shared LT library. The
fixed derivation in first-order ZF remains open.

* `LTF.C.World.eGraph_iff` connects two set graphs at a finite ordinal to
  an elementary map and a critical sequence. `World.test_iff` checks elementarity
  via synchronized binary relations in an ambient limit level.
* `World.Frame.interpolate` reflects a short right factor, transports its
  graph and proves strict target descent. `World.Frame.distrib` allows a
  different interpolant for each pair queried.
* `World.Frame.algebra` supplies all fields of `Laver.Descending`.
  `World.Valid.transfer` and `World.Witness.right_survives` compute the
  critical points, including the case where the next point leaves the domain.
* `World.upper_model W k` has type
  `W.EGraph (k+2) → ∃ n, 1 ≤ n ∧ 2^k ≤ Laver.period n`.
  `World.upper_cert` gives the encoded table and `World.upper_sigma_eval`
  gives the standard interpretation of `Laver.Arith.sigma`.

The parameter `W : LTF.C.World U` includes external well-foundedness and
separation and replacement for ambient Lean predicates and functions.
Both formula trees and natural numbers are external. C still owes B the
fixed syntactic ZF proof, including internal induction and the arithmetic
translation. No universal embedding axiom is used.

Lean 4.34.1. Run `lake build` and `lake env lean LTF/C/Audit.lean`.
Both passed. The audited model theorems use only `propext`,
`Classical.choice` and `Quot.sound`.
