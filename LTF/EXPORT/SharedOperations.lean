import LTF.B.FromTape.IteratePowLow
import LTF.EXPORT.SchemeBodyNatural
import LTF.UD1.IterLaws

/-! The arithmetic comparison leaves are actual pure-ZF Hilbert trees.
A closed alpha comparison relocates all three free argument names at once;
no unproved rule for changing an implementation proof is used. -/
namespace LTF.EXPORT.Shared.Operations
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LTF.B.FromTape
open LTF.B.FromTape.Body.Witness.Index (indices sound)
open LTF.EXPORT.SchemeBody (Arrow follow)

inductive Kind where
  | plus | times | power
  deriving DecidableEq

def source : Kind → Formula
  | .plus => Iterate.Low.raw
  | .times => Iterate.MulLow.raw
  | .power => Iterate.PowLow.raw

def target : Kind → Formula
  | .plus => Iterate.Low.target
  | .times => Iterate.MulLow.target
  | .power => Iterate.PowLow.target

structure Comparison (guard raw formal natural : Formula) where
  forward : Arrow guard (imp raw formal)
  reverse : Arrow guard (imp formal raw)
  output : Arrow guard (imp raw natural)

def canonical (k : Kind) :
    Comparison Iterate.Low.guard (source k) (target k) (Iterate.Low.strong 2) :=
  match k with
  | .plus => ⟨Iterate.Low.forward,Iterate.Low.reverse,Iterate.Low.natural⟩
  | .times => ⟨Iterate.MulLow.forward,Iterate.MulLow.reverse,Iterate.MulLow.natural⟩
  | .power => ⟨Iterate.PowLow.forward,Iterate.PowLow.reverse,Iterate.PowLow.natural⟩

def close3 (x y z : Nat) (p : Formula) : Formula := all x (all y (all z p))

/-- The certificate compares the closed formulas, including every binder
in every nested graph. The result keeps the requested open conclusion. -/
def place3 {p q : Formula} (x y z : Nat) (d : Tree p)
    (names : indices id (close3 0 1 2 p) = indices id (close3 x y z q)) : Tree q := by
  have a : Tree (close3 0 1 2 p) :=
    Tree.generalize 0 (Tree.generalize 1 (Tree.generalize 2 d))
  have b : Tree (close3 x y z q) := Tree.mp (sound names) a
  exact b.specSelf.specSelf.specSelf

structure Names (k : Kind) (x y z : Nat) (guard raw formal natural : Formula) : Prop where
  forward : indices id (close3 0 1 2 (imp Iterate.Low.guard (imp (source k) (target k)))) =
    indices id (close3 x y z (imp guard (imp raw formal)))
  reverse : indices id (close3 0 1 2 (imp Iterate.Low.guard (imp (target k) (source k)))) =
    indices id (close3 x y z (imp guard (imp formal raw)))
  output : indices id (close3 0 1 2 (imp Iterate.Low.guard
      (imp (source k) (Iterate.Low.strong 2)))) =
    indices id (close3 x y z (imp guard (imp raw natural)))

def relocate (k : Kind) (x y z : Nat) {guard raw formal natural : Formula}
    (names : Names k x y z guard raw formal natural) :
    Comparison guard raw formal natural where
  forward := place3 x y z (canonical k).forward names.forward
  reverse := place3 x y z (canonical k).reverse names.reverse
  output := place3 x y z (canonical k).output names.output

def rawNatural : Formula := fromB (GraphTemplate.natZ 0 1)
def formalNatural : Formula := Iterate.Low.strong 0

private def rawToOriginal : Arrow rawNatural SchemeBody.Natural.original := sound rfl
private def originalToRaw : Arrow SchemeBody.Natural.original rawNatural := sound rfl
private def formalToStrong : Arrow SchemeBody.Natural.formal formalNatural := sound rfl
private def strongToFormal : Arrow formalNatural SchemeBody.Natural.formal := sound rfl

def naturalForward : Arrow rawNatural formalNatural :=
  follow rawToOriginal (follow SchemeBody.Natural.towardsFormal formalToStrong)

def naturalReverse : Arrow formalNatural rawNatural :=
  follow strongToFormal (follow SchemeBody.Natural.towardsOriginal originalToRaw)

def place1 {p q : Formula} (x : Nat) (d : Tree p)
    (names : indices id (all 0 p) = indices id (all x q)) : Tree q :=
  (Tree.mp (sound names) (Tree.generalize 0 d)).specSelf

/-- Full internal existence and uniqueness laws, already proved by the
finite ZF recursion construction. They are available to bounded quantifiers. -/
def operation : Kind → LTF.B.ArithGraph.Ternary
  | .plus => LTF.B.ArithGraph.addition
  | .times => LTF.B.ArithGraph.multiplication
  | .power => LTF.B.ArithGraph.exponentiation

def law (k : Kind) : Tree (LTF.U1.Arithmetic.graphLaw (operation k)) :=
  match k with
  | .plus => LTF.UD1.addition
  | .times => Tree.mp LTF.UD1.multiplication LTF.UD1.addition
  | .power => Tree.mp LTF.UD1.exponentiation
      (Tree.mp LTF.UD1.multiplication LTF.UD1.addition)

#check canonical
#check place3
#check relocate
#check naturalForward
#check naturalReverse
#check law
#print axioms canonical
#print axioms relocate
#print axioms naturalForward
#print axioms naturalReverse
#print axioms law
end LTF.EXPORT.Shared.Operations
