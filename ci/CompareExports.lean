import Lake.Check.Axioms
import Lake.Check.Compare

/-!
Lake 4.35.0-rc3, src/lake/Lake/CLI/Check.lean, verifyMatch.verifyCompare.
Use the two public checks on exports of the already compiled modules.
The project forbids the separate kernel pass in verifyMatch.
-/

private def readExport (path : String) : IO LeanExport.ExportedEnv := do
  LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk path .read)

def main (args : List String) : IO Unit := do
  let [challengeFile, solutionFile] := args
    | throw <| IO.userError "expected challenge and solution exports"
  let challenge ← readExport challengeFile
  let solution ← readExport solutionFile
  let targets := #[`LaverReflection.pa_equivalence]
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let primitive := #[`Nat.add, `Nat.sub, `Nat.mul, `Nat.pow, `Nat.gcd, `Nat.div, `Nat.mod,
    `Nat.beq, `Nat.ble, `Nat.land, `Nat.lor, `Nat.xor, `Nat.shiftLeft, `Nat.shiftRight,
    `String.ofList, `Char.ofNat, `List, `eagerReduce, `Nat, `String, `String.mk,
    `Char, `optParam, `autoParam, `semiOutParam, `outParam]
  IO.ofExcept <| Lake.Check.compareAt challenge solution (targets ++ allowed) #[] primitive
  IO.ofExcept <| Lake.Check.checkAxioms solution targets #[] allowed
  IO.println "Lake.Check accepted the statement, its dependencies and the proof axioms."
