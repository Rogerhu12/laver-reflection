# D2 · Internal supply of trial coordinates

Import `LTF.D.InternalTrial`. All four theorems have no premises.
The types below use `Laver.Arith.PA` and `LTF.D.Internal.Supply`.

| Theorem | Type |
| --- | --- |
| `LTF.D.coordinates` | `PA Supply.dataSentence` |
| `LTF.D.supply` | `PA Supply.supply` |
| `LTF.D.supplyWindow` | `PA Supply.supply3` with one unused slot |
| `LTF.D.supplyTriple` | `PA Supply.supply5` for the three-input consumer |

The closed implication binds LT and the length inside arithmetic.
For length k+1, H=k+6. The first jump samples B at i+(H+1)2^i.
P fixes the interval below B_(H+1) and carries C_j to C_(j+4)
for positive j in range. The two bands use C₁,C₂ and C₅,C₆.
The target block stores C_(9+4i) through i=k+1. The last two
base readings supply the admission-of-zero test. The final steps
are `Internal.Exact.blocksProof` and `Internal.Coordinates.blockData`.

Actions [49148311401](https://github.com/Rogerhu12/laver-reflection/actions/runs/49148311401)
passed at ada1cf0b80 on Lean 4.34.1 with 611 Lake jobs, including
Check and Consumer. The reports for coordinates, supply and
supplyTriple contain only propext and Quot.sound. The separate
external LT_trial also uses Classical.choice. Consumer checks
LTF.I.Coordinates and PA LTF.I.datum.supply. This revision adds
the supplyWindow projection and the direct Trial.toTriple test.
The branch workflow builds Check as a module. It does not run
standalone `lake env lean LTF/D/Check.lean` or integration replay.
