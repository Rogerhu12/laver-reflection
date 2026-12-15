import LTF.GROWTH.Threshold
import LTF.Transfer.Compose

/-! Growth at a single first-return threshold. The witness slot is 0,
the original input is slot 1, and all remaining slots are parameters.
Evaluation must check the original matrix on these entries. -/
namespace LTF.GROWTH
open Laver.Arith (Form PA)
open LaverReflection
open LTF.Transfer

local infix:50 " ≺ₐ " => less
local infixr:40 " ⋏ " => both
local infixr:30 " ⟹ " => arr

/-- Substitute the parameter list without touching x or y. -/
def binds (s p a r : T) : F :=
  trace substRule 3 [a,N 2,p,r] ⋏ eqn s (node 13 (N 0) (node 14 (N 0) r))

/-- Read the final true bit from the same evaluator as the reflection
statement. Substitution keeps this two-slot test independent of depth. -/
def matrixValue : Form 2 := trace evalRule 2 [slot 1,slot 0,N 1] 2

def evaluated (p a x y : T) : F :=
  atPair matrixValue p (cons y (cons x a))

def total (p a : T) : F := each fun x => someF fun y => evaluated p a x y

/-- S y < t expresses y < t - 1 even when the right side is zero. -/
def eventual (p a : T) : F :=
  someF fun k₀ => N 0 ≺ₐ k₀ ⋏ (each fun k => no (k ≺ₐ k₀) ⟹
    someF fun t => qAt k t ⋏ (everyLt (inc k) fun x =>
      someF fun y => inc y ≺ₐ t ⋏ evaluated p a x y))

def witnesses (s : T) : F :=
  each fun p => each fun a => each fun r =>
    binds s p a r ⟹ total p a ⋏ eventual p a

/-- The arithmetic code and translation are outside both proof predicates.
A proof number is existentially quantified only in the antecedent. -/
def consequence (B : T → F) (P : Prf) : Form 0 :=
  .imp LaverReflection.LT ((each fun s => each fun q =>
    arGraph s q ⟹ prov P q ⟹ B s) 0)

def Bound := consequence witnesses

end LTF.GROWTH
