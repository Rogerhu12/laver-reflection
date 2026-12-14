import LTF.TOP3.SquareTable

/-! Positive and negative atom tests are read on their respective
ranks. In particular, the negative test is the full prefix rejection
of the displayed relation. -/
namespace LTF.TOP3.Command.Env.Square
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation)
open Binary (entry entryDef hit miss Displays closed query rep bothSigns)
variable {M : Type} [Ops M] [IsPA M] {s t h H l i j u v a x y d b n X r k q e z : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Finite P b}
  {E A : Relation P (S (num 0))} {c : Chain T h H l X}

variable {α : Alphabet L p E A}

variable (g : Command.Good L (edit p d) (α.table d) v d)
include g

theorem eqRep (h : lt (equal x y) d) :
    Rep L (query p d x y E) (Pos v (equal x y)) := by
  intro i j z f
  have t : Active L (slots p d) (depth (equal x y)) i j z := by
    rw [depthEq,numeral 0]; exact f
  exact (g.atLeaf h (leaf (k := 0) (by decide) x y) t).trans
    (α.eqTable.trans (hit.symm.trans (rep p d x y 0 α.eqDisplay f)))

theorem memRep (h : lt (LTF.H.pack 1 [x,y]) d) :
    Rep L (query p d x y A) (Pos v (LTF.H.pack 1 [x,y])) := by
  intro i j z f
  have t : Active L (slots p d) (depth (LTF.H.pack 1 [x,y])) i j z := by
    rw [depthMem,numeral 0]; exact f
  exact (g.atLeaf h (leaf (k := 1) (by decide) x y) t).trans
    (α.memTable.trans (hit.symm.trans (rep p d x y 1 α.memDisplay f)))

variable (hd : lt d H)
include hd

theorem eqSigns (h : lt (equal x y) d)
    (w : Point L (slots p d)) (f : At d b w.arg x i) (t : At d b w.arg y j) :
    ((tests L (slots p d) v hd (equal x y)).pos w ↔ E.holds (i,j) w.col) ∧
    ((tests L (slots p d) v hd (equal x y)).neg w ↔ E.deny.holds (i,j) w.col) :=
  bothSigns g hd h (by rw [← numeral 0]; exact depthEq x y) (eqRep g h) w f t

theorem memSigns (h : lt (LTF.H.pack 1 [x,y]) d)
    (w : Point L (slots p d)) (f : At d b w.arg x i) (t : At d b w.arg y j) :
    ((tests L (slots p d) v hd (LTF.H.pack 1 [x,y])).pos w ↔ A.holds (i,j) w.col) ∧
    ((tests L (slots p d) v hd (LTF.H.pack 1 [x,y])).neg w ↔ A.deny.holds (i,j) w.col) :=
  bothSigns g hd h (by rw [← numeral 0]; exact depthMem x y) (memRep g h) w f t

theorem readEq : ReadsPair p (tests L (slots p d) v hd) 0 E := by
  intro x y h w i j f t
  have a := eqSigns g hd h w f t
  exact ⟨a.1.mp,a.2.mp⟩

theorem readMem : ReadsPair p (tests L (slots p d) v hd) 1 A := by
  intro x y h w i j f t
  have a := memSigns g hd h w f t
  exact ⟨a.1.mp,a.2.mp⟩

#print axioms eqSigns
#print axioms memSigns
end LTF.TOP3.Command.Env.Square
