import Lean
import LTF.C.Hilbert

/-! Small kernel-checked pieces of a finite syntactic equality.
Each command below emits one ordinary definition or theorem. It does
not change elaboration or kernel limits and does not evaluate native
code to obtain a proof. -/
namespace LTF.C.AlignmentPieces
open Lean
open LTF.C.Hilbert

def first : Formula → Formula
  | .neg p => p
  | .all _ p => p
  | .imp p _ => p
  | p => p

def second : Formula → Formula
  | .imp _ q => q
  | p => p

theorem combine {a b c d : Formula} (f : Formula → Formula → Formula)
    (left : a = b) (right : c = d) : f a c = f b d := by
  cases left
  cases right
  rfl

private def sameName (name : TSyntax `ident) : TSyntax `ident :=
  mkIdent (name.getId.appendAfter "_same")

macro "alignment_root " name:ident "(" left:term ")" "(" right:term ")" : command =>
  `(command| private noncomputable def $name : LTF.C.Hilbert.Formula × LTF.C.Hilbert.Formula :=
      ($left,$right))

macro "alignment_part " name:ident parent:ident path:str : command => do
  let mut left ← `(($parent).1)
  let mut right ← `(($parent).2)
  for step in path.getString.toList do
    if step == '0' then
      left ← `(LTF.C.AlignmentPieces.first $left)
      right ← `(LTF.C.AlignmentPieces.first $right)
    else if step == '1' then
      left ← `(LTF.C.AlignmentPieces.second $left)
      right ← `(LTF.C.AlignmentPieces.second $right)
    else
      Macro.throwError "an alignment path uses only 0 and 1"
  `(command| private noncomputable def $name : LTF.C.Hilbert.Formula × LTF.C.Hilbert.Formula :=
      ($left,$right))

macro "alignment_leaf " name:ident : command => do
  let proof := sameName name
  `(command| private theorem $proof : ($name).1 = ($name).2 := rfl)

private def unaryCommand (name : TSyntax `ident) (kind : String)
    (child : TSyntax `ident) : MacroM (TSyntax `command) := do
  let proof := sameName name
  let hp := sameName child
  let left ← `(($child).1)
  let right ← `(($child).2)
  let fn ← match kind with
    | "neg" => `(LTF.C.Hilbert.Formula.neg)
    | "all" => `(LTF.C.Hilbert.Formula.all 0)
    | "ex" => `(LTF.C.Hilbert.Formula.ex 0)
    | _ => Macro.throwError "unknown unary alignment constructor"
  `(command| private theorem $proof : ($name).1 = ($name).2 := by
      change $fn $left = $fn $right
      exact congrArg $fn $hp)

macro "alignment_lift " name:ident kind:str child:ident : command => do
  let output ← unaryCommand name kind.getString child
  pure output

private def binaryCommand (name : TSyntax `ident) (kind : String)
    (first second : TSyntax `ident) : MacroM (TSyntax `command) := do
  let proof := sameName name
  let hp := sameName first
  let hq := sameName second
  let a ← `(($first).1)
  let b ← `(($first).2)
  let c ← `(($second).1)
  let d ← `(($second).2)
  if kind == "allImp" then
    `(command| private theorem $proof : ($name).1 = ($name).2 := by
        change LTF.C.Hilbert.Formula.all 0 (LTF.C.Hilbert.Formula.imp $a $c) =
          LTF.C.Hilbert.Formula.all 0 (LTF.C.Hilbert.Formula.imp $b $d)
        exact congrArg (LTF.C.Hilbert.Formula.all 0)
          (LTF.C.AlignmentPieces.combine LTF.C.Hilbert.Formula.imp $hp $hq))
  else
    let fn ← match kind with
      | "imp" => `(LTF.C.Hilbert.Formula.imp)
      | "conj" => `(LTF.C.Hilbert.Formula.conj)
      | "iff" => `(LTF.C.Hilbert.Formula.iff)
      | _ => Macro.throwError "unknown binary alignment constructor"
    `(command| private theorem $proof : ($name).1 = ($name).2 := by
        change $fn $a $c = $fn $b $d
        exact LTF.C.AlignmentPieces.combine $fn $hp $hq)

macro "alignment_join " name:ident kind:str first:ident second:ident : command => do
  let output ← binaryCommand name kind.getString first second
  pure output

#print axioms combine
end LTF.C.AlignmentPieces
