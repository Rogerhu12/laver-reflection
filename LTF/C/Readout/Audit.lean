import LTF.C.Readout.Consumer
import Lean

/-! The baseline root audit imports only the early Readout modules.
Check every safe declaration of the C3 dependency graph, including
the private helpers used to build the pure ZF tapes. -/

open Lean in
run_cmd do
  let env ← getEnv
  let mut nModules : Nat := 0
  let mut nDecls : Nat := 0
  let mut nTheorems : Nat := 0
  let mut reported : NameSet := {}
  for modName in env.allImportedModuleNames, md in env.header.moduleData do
    unless (`LTF.C.Readout).isPrefixOf modName do continue
    nModules := nModules + 1
    for decl in md.constNames do
      let some info := env.find? decl | throwError "Missing declaration {decl} in {modName}"
      if info.isUnsafe then continue
      nDecls := nDecls + 1
      if info.isTheorem then nTheorems := nTheorems + 1
      for axName in (← collectAxioms decl) do
        unless #[`propext, `Classical.choice, `Quot.sound].contains axName do
          throwError "Unexpected axiom {axName} in {modName} via {decl}"
        reported := reported.insert axName
  if nModules == 0 || nTheorems == 0 then throwError "No C3 declarations checked"
  logInfo m!"C3 checked {nModules} imported Readout modules, {nDecls} safe declarations, {nTheorems} theorems. Axioms {reported.toList}"
