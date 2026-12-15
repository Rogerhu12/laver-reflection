import LTF.HUGE.Theory
import LTF.A.Matrix
import LT.LTForm

/-! Public statement for the five inputs. This file does not import
the transfer proofs, any trial construction, or the derivation of the
program bound. The parameter of `goal` is instantiated with the
bounded four-slot register-machine verifier in the final theorem. -/
namespace LTF.Transfer.Statement
open Laver.Arith (BForm Form matrix)
open LaverReflection
open LTF.HUGE (prfHuge)

local infix:50 " ≐ " => eqn
local infix:50 " ≺ₐ " => less
local infixr:40 " ⋏ " => both
local infixr:30 " ⟹ " => arr

/-- Both proof numbers refer to the same set-theoretic sentence q. -/
def same : Form 0 :=
  (each fun a => each fun q => arGraph a q ⟹
    iffF (someF fun d => prfHuge d q) (someF fun d => prfTE d q)) 0

/-- Apply the original truth predicate to the original arguments. -/
def soundness : Form 0 :=
  (each fun b => each fun a => each fun d =>
    formSigma b a ⋏ (two fun u q =>
      instanceGraph b a u ⋏ translate u q ⋏ prfHuge d q) ⟹ truth b a) 0

def useTwo (p : Form 2) (x y : T) : F :=
  fun n => p.sub (Fin.cases (y n) (fun _ => x n))

def reached : Form 2 := .ex matrix.toForm

def least (k t : T) : F :=
  useTwo (.and reached ((everyLt (slot 1) fun i =>
    no (useTwo reached (slot 0) i)) 2)) k t

def holdsAt (p a x y : T) : F :=
  useTwo (trace evalRule 2 [slot 1,slot 0,N 1] 2) p (cons y (cons x a))

/-- For every original bounded matrix and parameter tuple, require
totality on every input, then a single threshold for all later inputs. -/
def witness : Form 0 := .imp LaverReflection.LT
  ((each fun s => each fun q => arGraph s q ⟹ (someF fun d => prfHuge d q) ⟹
    each fun p => each fun a => each fun r =>
      trace substRule 3 [a,N 2,p,r] ⋏ s ≐ node 13 (N 0) (node 14 (N 0) r) ⟹
        (each fun x => someF fun y => holdsAt p a x y) ⋏
        (someF fun k₀ => N 0 ≺ₐ k₀ ⋏ (each fun k => no (k ≺ₐ k₀) ⟹
          someF fun t => least k t ⋏ (everyLt (inc k) fun x =>
            someF fun y => inc y ≺ₐ t ⋏ holdsAt p a x y)))) 0)

def run (v : BForm 4) (e x c z : T) : F :=
  fun n => v.toForm.sub (Fin.cases (z n) (Fin.cases (c n)
    (Fin.cases (x n) (fun _ => e n))))

/-- The proof of totality has two unrestricted existential quantifiers.
The conclusion bounds the whole record and identifies the output of
every other successful record for the same program and input. -/
def program (v : BForm 4) : Form 0 := .imp LaverReflection.LT
  ((each fun s => each fun q => arGraph s q ⟹ (someF fun d => prfHuge d q) ⟹
    each fun e => each fun r =>
      trace substRule 3 [cons e (N 0),N 3,N (A.encodeBd v).code,r] ⋏
        s ≐ node 13 (N 0) (node 14 (N 0) (node 14 (N 0) r)) ⟹
        (each fun x => someF fun c => someF fun z => run v e x c z) ⋏
        (someF fun k₀ => N 0 ≺ₐ k₀ ⋏ (each fun k => no (k ≺ₐ k₀) ⟹
          someF fun t => least k t ⋏ (everyLt (inc k) fun x =>
            someF fun c => someF fun z => inc c ≺ₐ t ⋏ z ≺ₐ c ⋏ run v e x c z ⋏
              (each fun d => each fun w => run v e x d w ⟹ w ≐ z))))) 0)

def goal (v : BForm 4) : Form 0 :=
  .and same (.and (.iff LaverReflection.LT soundness) (.and witness (program v)))

end LTF.Transfer.Statement
