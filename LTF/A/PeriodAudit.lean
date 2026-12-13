import LTF.A.PeriodReduction
import LTF.H.FromL1
import Lean

/-! Consumer checks for the fixed period construction. -/
namespace LTF.A.Period.Audit
open Laver.Arith (PA Proof ltSentence)
open Outer (bin fixed single instanceGraph)
open I.Direct (independent implementation Recode)

-- The internal exponent is in slot 3 after opening u. Neither d nor q
-- is required to survive as the independent proof or translation.
example (c : B.UpperInput)
    (h : Proof [] (.imp (I.Scan.packet c).lift
      (.imp (instanceGraph fixed (single (.var 3)) (.var 0))
        (.imp (bin I.fixedBackend.translate (.var 0) (.var 1))
          (.ex (.ex (.and (independent.translate.sub row) (independent.proof.sub row)))))))) :
    PA (.imp LaverReflection.RFN LaverReflection.LT) :=
  Period.upper c h

example : PA (.imp ltSentence I.reflection) → Recode independent implementation →
    PA (.imp LaverReflection.LT LaverReflection.RFN) :=
  Period.lower

example (p : I.Plan) (d : I.Coordinates)
    (extend : p.Extend) (zero : p.Zero) (move : p.Move) (tail : p.Tail)
    (matrix : p.Matrix) (names : p.Names) (initial : p.Initial)
    (hc : Recode independent implementation) (c : B.UpperInput) (t : Tape c) :
    PA (.iff LaverReflection.LT LaverReflection.RFN) :=
  Period.assemble p d extend zero move tail matrix names initial hc c t

-- Use exactly the grouped lower output type, without reconstructing a Plan.
example (impl : PA (.imp ltSentence I.reflection))
    (hc : Recode independent implementation) (c : B.UpperInput) (t : Tape c) :
    PA (.iff LaverReflection.LT LaverReflection.RFN) :=
  .pair (Period.lower impl hc) (Period.upper c t)

example (c : B.UpperInput) : Tape c ↔
    PA (.all (.all (.imp (instanceGraph fixed (single (.var 1)) (.var 0))
      (.ex (.ex (.and (independent.translate.sub writerRow)
        (independent.proof.sub writerRow))))))) :=
  tape_iff_uniform c

example (c : B.UpperInput) (ic : Recode implementation independent) :
    PA (.imp LaverReflection.RFN LaverReflection.LT) :=
  Period.upper c (tapeOfRecode c ic)

#print axioms Period.upper
#print axioms Period.lower
#print axioms Period.assemble
#print axioms tape_iff_uniform
#print axioms tapeOfRecode

example (c : B.UpperInput) :
    Recode implementation independent ↔ Tape c ∧ Ordinary :=
  recode_iff c

example (c : B.UpperInput) (hc : Recode independent implementation)
    (t : Tape c) (rest : Ordinary) :
    PA (.iff I.reflection LaverReflection.RFN) :=
  I.Direct.compare H.formation H.substitution hc H.readTruth
    Direct.formation Direct.substitution ((recode_iff c).mpr ⟨t,rest⟩) H.readTruthRev

#print axioms onRecognized
#print axioms recode_iff

-- Both routes below use main's actual H5 lower inputs and the same c.
open Endpoint.FromL1 (LowerInputs)

theorem grouped (o : L1.Fixed.Obligations) (h : LowerInputs)
    (hc : Recode independent implementation) (c : B.UpperInput) (t : Tape c) :
    PA (.iff LaverReflection.LT LaverReflection.RFN) :=
  .pair (Period.lower (Endpoint.FromL1.lower (L1.Fixed.leaves o) h) hc)
    (Period.upper c t)

example (o : L1.Fixed.Obligations) (h : LowerInputs)
    (hc : Recode independent implementation) (c : B.UpperInput)
    (t : Tape c) (rest : Ordinary) :
    PA (.iff LaverReflection.LT LaverReflection.RFN) :=
  Endpoint.endpoint (Endpoint.FromL1.remaining o h c hc ((recode_iff c).mpr ⟨t,rest⟩))

#print axioms grouped

end LTF.A.Period.Audit

/-! Root Audit imports a fixed module list. Check the A4 proofs here,
including private helpers and the grouped H5 application above. -/
open Lean in
run_cmd do
  let env ← getEnv
  let packages := #[`LTF.A.Period, `LTF.A.PeriodReduction]
  let mut seen := 0
  let mut targets := #[`LTF.A.Period.Audit.grouped]
  for modName in env.allImportedModuleNames, md in env.header.moduleData do
    unless packages.contains modName do continue
    seen := seen + 1
    for decl in md.constNames do
      targets := targets.push decl
  if seen != packages.size then throwError "Incomplete A4 imports"
  let mut used : NameSet := {}
  for decl in targets do
    let some info := env.find? decl | throwError "Missing A4 declaration {decl}"
    if info.isUnsafe then continue
    for axName in (← collectAxioms decl) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains axName do
        throwError "Unexpected axiom {axName} in A4 via {decl}"
      used := used.insert axName
  logInfo m!"A4 checked {seen} modules and the H5 application. Axioms {used.toList}"
