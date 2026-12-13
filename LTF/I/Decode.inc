/- Further specialization to F's trial histories. This test preserves
the original assignment and imposes no standardness restriction. -/
namespace LTF.I.Histories
open Laver.Arith
open F.Joint

theorem fromTests (item : Form 5) (test : Form 8) (c : FixedProof) (d : Coordinates)
    (extend : (Decode.plan item test).Extend)
    (history : Decode.Histories item test) (eligible : Decode.Eligible item test)
    (roots : Decode.Roots item test) (steps : Decode.Steps item test) : target :=
  assemble (Decode.plan item test) c d extend (zero item test) (move item test)
    (Decode.tail item test history) (Decode.matrix item test roots steps)
    (Decode.names item test history eligible) (Decode.initial item test)

end LTF.I.Histories
