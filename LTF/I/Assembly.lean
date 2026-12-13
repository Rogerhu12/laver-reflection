import LTF.I.Endpoint
import LTF.I.Scan

/-! Conditional derivation for a single closed formula. Each argument
after the schedule describes a local proof obligation. The schedule is
only a choice of intermediate PA formulas for witness recovery. -/
namespace LTF.I
open Laver.Arith

theorem fixedUpper (c : FixedProof) (cut : TwoDrops) (bd : MatrixTruth)
    (sub : SubstituteFixed) (scan : CertifiedScan) :
    PA (.imp reflection ltSentence) :=
  scanUpper Translate.ordinary c (symbolic cut bd) sub scan

theorem assemble (s : Schedule)
    (c : FixedProof) (cut : TwoDrops) (bd : MatrixTruth)
    (sub : SubstituteFixed) (scan : CertifiedScan) (d : Coordinates)
    (len : s.Length) (one : s.Items) (nil : s.Start) (step : s.Extend)
    (readList : s.ReadList) (small : s.Small) (zero : s.Zero)
    (down : s.Down) (move : s.Move) (tail : s.Tail) (matrix : s.Matrix) :
    PA (.iff ltSentence (A.Outer.RFN ⟨translation Translate.ordinary, B.scanForm⟩)) :=
  .pair (s.lower d len one nil step readList small zero down move tail matrix)
    (fixedUpper c cut bd sub scan)

end LTF.I
