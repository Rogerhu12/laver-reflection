import LTF.TOPQUOT.Kit
import LTF.TOPQUOT.OfTrial

/-! Interface between the trial's bottom labels and arithmetic
in the final world. A label need not be an external numeral. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]

namespace Table
variable (D : Table M)

def doubleName (x y p : M) := ∀ u, D.R u p ↔ D.E u x ∨ D.E u y

def opName (x y p : M) :=
  ∃ u v, D.doubleName x x u ∧ D.doubleName x y v ∧ D.doubleName u v p

def triple (i j z a : M) := ∃ p, D.opName i j p ∧ D.opName p z a

structure Operation (b : M) (f : M → M → M) : Prop where
  closed : ∀ i j, D.R i b → D.R j b → D.R (f i j) b
  respects : ∀ i j k l, D.R i b → D.R j b → D.E i k → D.E j l → D.E (f i j) (f k l)
  graph : ∃ g, (∀ i j, D.R i b → D.R j b → ∃ a, D.R a g ∧ D.triple i j (f i j) a) ∧
    (∀ a, D.R a g → ∃ i j, D.R i b ∧ D.R j b ∧ D.triple i j (f i j) a)

structure Arithmetic (D : Table M) where
  block : M
  zero : M
  succ : M → M
  add : M → M → M
  mul : M → M → M
  pow : M → M → M
  start : D.R zero block
  empty : ∀ u, ¬ D.R u zero
  next : ∀ i, D.R i block → D.R (succ i) block
  row : ∀ i, D.R i block → ∀ u, D.R u (succ i) ↔ D.R u i ∨ D.E u i
  down : ∀ i j, D.R i block → D.R j i → D.R j block
  compare : ∀ i j, D.R i block → D.R j block → D.E i j ∨ D.R i j ∨ D.R j i
  plus : D.Operation block add
  times : D.Operation block mul
  power : D.Operation block pow
  addZero : ∀ i, D.R i block → D.E (add i zero) i
  mulZero : ∀ i, D.R i block → D.E (mul i zero) zero
  powZero : ∀ i, D.R i block → D.E (pow i zero) (succ zero)
  addSucc : ∀ i j, D.R i block → D.R j block → D.E (add i (succ j)) (succ (add i j))
  mulSucc : ∀ i j, D.R i block → D.R j block → D.E (mul i (succ j)) (add (mul i j) i)
  powSucc : ∀ i j, D.R i block → D.R j block → D.E (pow i (succ j)) (mul (pow i j) i)

end Table

namespace Kit
open LTF.B.ArithGraph (InOmega AddGraph MulGraph PowGraph)
variable {D : Table M} (L : Kit D.raw) (A : D.Arithmetic)

noncomputable def label (i : M) := L.point (D.cls i)

def Digit (i : M) :=
  D.R i A.block ∧ G.W L.outer.mem (L.base.cls (D.cls i)) ∧ InOmega L.world.mem (L.label i)

structure Calculation {D : Table M} (L : Kit D.raw) (A : D.Arithmetic) : Prop where
  cover : ∀ x, InOmega L.world.mem x → ∃ i, L.Digit A i ∧ L.label i = x
  down : ∀ i j, L.Digit A i → D.R j i → L.Digit A j
  equal : ∀ i j, L.Digit A i → L.Digit A j → (L.label i = L.label j ↔ D.E i j)
  less : ∀ i j, L.Digit A i → L.Digit A j → (L.world.mem (L.label i) (L.label j) ↔ D.R i j)
  zero : L.Digit A A.zero
  empty : G.EmptyAt L.world.mem (L.label A.zero)
  succ : ∀ i, L.Digit A i → L.Digit A (A.succ i)
  next : ∀ i, L.Digit A i → G.Next L.world.mem (L.label i) (L.label (A.succ i))
  add : ∀ i j, L.Digit A i → L.Digit A j → L.Digit A (A.add i j) ∧
    ∀ x, AddGraph L.world.mem (L.label i) (L.label j) x ↔ x = L.label (A.add i j)
  mul : ∀ i j, L.Digit A i → L.Digit A j → L.Digit A (A.mul i j) ∧
    ∀ x, MulGraph L.world.mem (L.label i) (L.label j) x ↔ x = L.label (A.mul i j)
  pow : ∀ i j, L.Digit A i → L.Digit A j → L.Digit A (A.pow i j) ∧
    ∀ x, PowGraph L.world.mem (L.label i) (L.label j) x ↔ x = L.label (A.pow i j)

end Kit
end LTF.TOPQUOT
