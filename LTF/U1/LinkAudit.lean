import LTF.U1.Link
import LTF.U1.Audit
import Lean

/-! The fixed root audit at the U1 base predates these modules.
Check all U1 imports here, including the adapter and the failure test. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  let mut used : NameSet := {}
  for modName in env.allImportedModuleNames, md in env.header.moduleData do
    unless (`LTF.U1).isPrefixOf modName do continue
    modules := modules + 1
    for decl in md.constNames do
      let some info := env.find? decl | throwError "Missing declaration {decl} in {modName}"
      if info.isUnsafe then continue
      checked := checked + 1
      for axName in (← collectAxioms decl) do
        unless #[`propext, `Classical.choice, `Quot.sound].contains axName do
          throwError "Unexpected axiom {axName} in {modName} via {decl}"
        used := used.insert axName
  if checked == 0 then throwError "No U1 declarations were checked"
  logInfo m!"U1 checked {modules} imports and {checked} safe declarations. Axioms {used.toList}"
