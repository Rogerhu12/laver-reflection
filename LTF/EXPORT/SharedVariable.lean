import LTF.EXPORT.SharedBinary
import LTF.B.FromTape.IndexRename

/-! Variable terms have their actual environment value. Natural-number
transport is proved once at two canonical names and then relocated by
a closed syntactic comparison, including the capture-avoiding guards. -/
namespace LTF.EXPORT.Shared.Variable
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Contexts
open LTF.B.FromTape.Body.Witness.Index (indices sound)

abbrev N := Environment.natural

private theorem naturalChange (x y : Nat) (safe : (N x).allowed x y = true) :
    indices id ((N x).change x y) = indices id (N y) :=
  (LTF.B.FromTape.Body.Witness.Index.changeSafe (N x) x y id safe).trans
    (LTF.B.FromTape.Body.Witness.Index.naturalIndices x y
      (B.Fm.setAt id x (id y)) id (by simp [B.Fm.setAt]))

private def canonicalNatural : Tree (imp (N 0) (imp (eq 0 1) (N 1))) := by
  have n : Seq [eq 0 1,N 0] (N 0) := Seq.top.weak
  have e : Seq [eq 0 1,N 0] (eq 0 1) := Seq.top
  have moved : Seq [eq 0 1,N 0] ((N 0).change 0 1) :=
    eqMove e n (by decide)
  have same : Tree (imp ((N 0).change 0 1) (N 1)) :=
    sound (naturalChange 0 1 (by decide))
  exact ((Seq.mp.liftTree same).mp moved).intro.intro.proof

private def canonicalTotal : Tree (imp (N 0) (ex 1 (conj (N 1) (eq 0 1)))) := by
  have n : Seq [N 0] (N 0) := Seq.top
  have same : Tree (imp (N 0) ((N 1).change 1 0)) :=
    sound ((naturalChange 1 0 (by decide)).symm)
  have moved : Seq [N 0] ((N 1).change 1 0) := (Seq.mp.liftTree same).mp n
  have data : Seq [N 0] ((conj (N 1) (eq 0 1)).change 1 0) := by
    simpa only [conj,change,↓reduceIte] using
      moved.pair (Seq.ax (.refl 0) : Seq [N 0] (eq 0 0))
  exact (Atoms.witnessAt 1 0 data (by decide)).intro.proof

private def canonicalUnique : Tree (imp (conj (eq 0 1) (eq 0 2)) (eq 2 1)) := by
  have h : Seq [conj (eq 0 1) (eq 0 2)] (conj (eq 0 1) (eq 0 2)) := Seq.top
  have e : Seq [conj (eq 0 1) (eq 0 2)] (eq 1 2) := by
    simpa [Formula.change] using
      eqMove (x := 0) (y := 1) (p := eq 0 2) h.first h.second rfl
  exact (Atoms.flipEquality e).intro.proof

def close2 (x y : Nat) (p : Formula) := all x (all y p)

def place2 {p q : Formula} (x y : Nat) (d : Tree p)
    (names : indices id (close2 0 1 p) = indices id (close2 x y q)) : Tree q := by
  have a : Tree (close2 0 1 p) := Tree.generalize 0 (Tree.generalize 1 d)
  have b : Tree (close2 x y q) := Tree.mp (sound names) a
  exact b.specSelf.specSelf

structure Names (a z w : Nat) : Prop where
  natural : indices id (close2 0 1 (imp (N 0) (imp (eq 0 1) (N 1)))) =
    indices id (close2 a z (imp (N a) (imp (eq a z) (N z))))
  total : indices id (all 0 (imp (N 0) (ex 1 (conj (N 1) (eq 0 1))))) =
    indices id (all a (imp (N a) (ex z (conj (N z) (eq a z)))))
  unique : indices id (Operations.close3 0 1 2
      (imp (conj (eq 0 1) (eq 0 2)) (eq 2 1))) =
    indices id (Operations.close3 a z w
      (imp (conj (eq a z) ((eq a z).change z w)) (eq w z)))


def check (a z w : Nat) : Bool :=
  decide (
    indices id (close2 0 1 (imp (N 0) (imp (eq 0 1) (N 1)))) =
      indices id (close2 a z (imp (N a) (imp (eq a z) (N z)))) ∧
    indices id (all 0 (imp (N 0) (ex 1 (conj (N 1) (eq 0 1))))) =
      indices id (all a (imp (N a) (ex z (conj (N z) (eq a z))))) ∧
    indices id (Operations.close3 0 1 2
      (imp (conj (eq 0 1) (eq 0 2)) (eq 2 1))) =
      indices id (Operations.close3 a z w
        (imp (conj (eq a z) ((eq a z).change z w)) (eq w z))))

def namesOfCheck {a z w : Nat} (h : check a z w = true) : Names a z w := by
  obtain ⟨n,t,u⟩ := of_decide_eq_true h
  exact ⟨n,t,u⟩

def natural {c : Formula} (a z w : Nat) (names : Names a z w)
    (input : Tree (imp c (N a))) : Under c (eq a z) (N z) := by
  have h : Seq [eq a z,c] (eq a z) := Seq.top
  have context : Seq [eq a z,c] c := Seq.top.weak
  have n : Seq [eq a z,c] (N a) := (Seq.mp.liftTree input).mp context
  have rule := place2 a z canonicalNatural names.natural
  exact (((Seq.mp.liftTree rule).mp n).mp h).intro.intro.proof

def total {c : Formula} (a z w : Nat) (names : Names a z w)
    (input : Tree (imp c (N a))) : Tree (imp c (ex z (conj (N z) (eq a z)))) := by
  have original : Tree (all 0 (imp (N 0) (ex 1 (conj (N 1) (eq 0 1))))) :=
    Tree.generalize 0 canonicalTotal
  have renamed : Tree (all a (imp (N a) (ex z (conj (N z) (eq a z))))) :=
    (sound names.total).mp original
  have context : Seq [c] c := Seq.top
  exact ((Seq.mp.liftTree renamed.specSelf).mp
    ((Seq.mp.liftTree input).mp context)).intro.proof

def unique (c : Formula) (a z w : Nat) (names : Names a z w) :
    Under c (conj (eq a z) ((eq a z).change z w)) (eq w z) :=
  Under.weaken (Operations.place3 a z w canonicalUnique names.unique) c

def comparison (c : Formula) (a z : Nat) : Both c (eq a z) (eq z a) := by
  have h : Seq [eq a z,c] (eq a z) := Seq.top
  have k : Seq [eq z a,c] (eq z a) := Seq.top
  exact ⟨(Atoms.flipEquality h).intro.intro.proof,
    (Atoms.flipEquality k).intro.intro.proof⟩

#print axioms canonicalNatural
#print axioms canonicalTotal
#print axioms canonicalUnique
#print axioms natural
#print axioms total
#print axioms unique
end LTF.EXPORT.Shared.Variable
