import LTF.F.Visits

/-! Conditional integration checks on the pinned selection interface. -/
namespace LTF.F.Live
open Laver.Arith LTF.F.Internal LTF.F.Joint LTF.F.Joint.Decode

example : Form 8 := fixedRun

example : Proof I.Schedule.bad (Stages.live I.datum fixedRun) := fixedLive

example (test : Form 8)
    (no : Proof I.Schedule.bad (Stages.missed (offer test) (run test) (groups test))) :
    (groupPlan (offer test) test).Extend :=
  Decode.extend (offer test) (groups test) (run test) (live test) (selected test) no

theorem assemble (test : Form 8) (d : I.Coordinates)
    (no : Proof I.Schedule.bad (Stages.missed (offer test) (run test) (groups test)))
    (satF : Form 7) (levelF : Form 9) (h : Sign (offer test) test satF)
    (check : I.Lines.Classify)
    (log : (reading (offer test) test satF levelF).Logical)
    (zf : (reading (offer test) test satF levelF).ZF)
    (top : Proof (reading (offer test) test satF levelF).selected (levelF.inst I.Lines.Reading.height))
    (down : (reading (offer test) test satF levelF).Back)
    (base : (reading (offer test) test satF levelF).Base)
    (mp : (reading (offer test) test satF levelF).Apply)
    (gen : (reading (offer test) test satF levelF).Generalize) :
    PA (.imp ltSentence I.reflection) :=
  Decode.finish (offer test) test d (run test) (live test) (selected test) no
    satF levelF h check log zf top down base mp gen

#check fixedRun
#check fixedLive
#check live
#check checks
#check selected
#check assemble
#print axioms fixedLive
#print axioms live
#print axioms checks
#print axioms selected
#print axioms assemble

end LTF.F.Live
