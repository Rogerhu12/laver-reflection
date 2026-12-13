# D2 · Arithmetic construction of the target columns

At 495117c, Actions 49142671337 passed the branch build on Lean
4.34.1 (599 Lake jobs, including LTF.D.Check). The new PA results
below through the first jump reported only propext and Quot.sound.
The workflow does not separately run lake env lean LTF/D/Check.lean.

* Internal.Step.leastPeriodProof and compositionProof handle active
  rows and composition. Internal.Exact.mapProof, transProof,
  imageProof and powerProof derive the corresponding PA implications
  under LT. The table levels are derived by levelsProof.
* Internal.Exact.suffixProof : PA suffixSentence translates the
  orbit from an arbitrary cut, fixing all smaller digits.
  Internal.Exact.jumpProof : PA jumpSentence builds the separated
  first column on any sufficiently long internal orbit.
* This increment adds adjacency induction and collection of the
  target columns at radix s^(H+1). Rung j represents column j+1.
  The index 8+4i therefore selects column 9+4i.

The external LT_trial is independent. The remaining PA goal is
Supply.dataSentence via Coordinates.blockData. The collected targets,
the fixed row and the two bands still need to be assembled.
