import LTF.EXPORT.Audit
import LTF.IMPORT.Audit
import LT.Audit
import LTF.A.Audit
import LTF.A.PeriodAudit
import LTF.B.Audit
import LTF.C.Audit
import LTF.C.Readout.Audit
import LTF.D.Audit
import LTF.DESCENT.Audit
import LTF.E.Audit
import LTF.Endpoint.Audit
import LTF.F.Audit
import LTF.G.Audit
import LTF.H.Audit
import LTF.H6.Audit
import LTF.I.Audit
import LTF.Integration.Audit
import LTF.JOIN.Audit
import LTF.L1.Audit
import LTF.LA6.Audit
import LTF.LA7.Audit
import LTF.LD.Audit
import LTF.LG2.Audit
import LTF.LV.Audit
import LTF.LW.Audit
import LTF.U1.Audit
import LTF.U1.LinkAudit
import LTF.UG4.Audit
import LTF.UP1.Audit
import LTF.UD1.Audit
import LTF.PERIOD.Audit
import LTF.SUPPLY.Audit
import LTF.TOP2.Audit
import LTF
import Lean

/- The package audits check the selected interfaces. Check the entire Git
   inventory here, including private and generated safe declarations. -/
open Lean in
run_cmd do
  let git ← IO.Process.output {
    cmd := "git"
    args := #["ls-files", "-z", "--", "LT.lean", "LTF.lean", "LT/*.lean", "LTF/*.lean"] }
  unless git.exitCode == 0 do throwError "Cannot list project modules: {git.stderr}"
  let mut expected : NameSet := {}
  let mut total : Nat := 0
  for path in git.stdout.splitOn "\x00" do
    if path.isEmpty then continue
    let parts := (path.dropEnd 5).toString.splitOn "/"
    let modName := parts.foldl Name.str Name.anonymous
    if expected.contains modName then throwError "Duplicate Git module {modName}"
    expected := expected.insert modName
    total := total + 1
  -- Count the exact Git inventory and require the public proof modules.
  for required in [`LT, `LTF, `LTF.TOPQUOT.Proof, `LTF.Transfer.Main,
      `LTF.Transfer.Applications] do
    unless expected.contains required do throwError "Missing proof module {required}"
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut nModules : Nat := 0
  let mut nDecls : Nat := 0
  let mut nTheorems : Nat := 0
  let mut reported : NameSet := {}
  for modName in env.allImportedModuleNames, md in env.header.moduleData do
    unless (`LT).isPrefixOf modName || (`LTF).isPrefixOf modName do continue
    unless expected.contains modName do throwError "Untracked project import {modName}"
    if seen.contains modName then throwError "Duplicate project import {modName}"
    seen := seen.insert modName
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
  for modName in expected.toList do
    unless seen.contains modName do throwError "Missing project import {modName}"
  if nModules != total || nTheorems == 0 then throwError "Incomplete project audit"
  if let some path ← IO.getEnv "LT_AUDIT_REPORT" then
    let names := seen.toList.map fun name => name.toString
    IO.FS.writeFile path (String.intercalate "\n" names ++ "\n")
  logInfo m!"Checked {nModules} modules, {nDecls} safe declarations, {nTheorems} theorems. Axioms {reported.toList}"
