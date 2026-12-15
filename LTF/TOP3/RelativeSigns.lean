import LTF.TOP3.RelativeTable
import LTF.TOP3.RelativeLowerLaw
import LTF.TOP3.RelationApply

/-! The two signed readings of each atom in the actual table.
The calculation of the replacement axiom uses the source formula
code and the two outer introductions, all within the original row. -/
namespace LTF.TOP3.Command.Env
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Down lowEq lowMem eqRead memRead)
open Heredity (Rows)
variable {M : Type} [Ops M] [IsPA M] {s t h H l i j u v a x y d b n X : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Finite P b}
  {raw : M → M → M → Prop}

namespace Binary

theorem bothSigns {atom : M → M → Prop} {q : M}
    (g : Command.Good L (edit p d) atom v d) (hd : lt d H) (h : lt q d)
    (height : depth q = S (num 0))
    {A : Relation P (S (num 0))} (r : Rep L (query p d x y A) (Pos v q))
    (w : Point L (slots p d)) (f : At d b w.arg x i) (t : At d b w.arg y j) :
    ((tests L (slots p d) v hd q).pos w ↔ A.holds (i,j) w.col) ∧
    ((tests L (slots p d) v hd q).neg w ↔ A.deny.holds (i,j) w.col) := by
  have hi := affordable hd h
  rw [height] at hi
  have m := succ_le_of_lt hi
  have neg : Rep L (query p d x y A).deny (Neg v q) := by
    apply (r.deny m).change
    rintro _ ⟨k,u,z,rfl,e⟩
    have a : Active L (slots p d) (S (depth q)) k u z := by rw [height]; exact e
    rw [g.neg h a,height]
  obtain ⟨k,row,col⟩ := w.src
  rw [g.pos hd h w row col,g.negative hd h w row col,r.test (le_of_lt hi) w row col,
      neg.test m w row col]
  exact ⟨queryAt (p := p) (C := w.col) w.valid f t,
    queryNo (p := p) (w.front.cut m) w.valid f t⟩

variable {c : Chain T h H l X}

theorem comparison (c : Chain T h H l X) (p : Finite P b)
    (R : Rows P raw) (down : Down P raw) (hi : lt (S (num 0)) H) :
    AtomicComparison c.series (lowEq R down) where
  level := le_of_lt hi
  read := ⟨eqRead c.series P raw,Relative.eqReadDef c p R,fun f _ =>
    Relative.equalHere R down f.2.1⟩
  self e o := Relative.lowRefl R down (e.start.cut (le_of_lt hi)) o
  symm _ _ _ q := Relative.lowSymm R down q
  equal := by
    intro C D x y u z e a b c d p q t k
    exact Relative.lowSubstitute R down hi e a b c d p q t k

theorem conflict (L : Series T h H l) (R : Rows P raw) (down : Down P raw)
    (hi : lt (S (num 0)) H) : Conflict L (lowEq R down) (lowMem R down) := by
  intro C D x y u z e a b c d p q t k
  exact Relative.lowMember R down hi e a b c d p q t k

section
variable (g : Command.Good L (edit p d) (table L P raw d b) v d)
  (hd : lt d H) (R : Rows P raw) (down : Down P raw)
include g hd

theorem readEq : ReadsPair p (tests L (slots p d) v hd) 0 (lowEq R down) := by
  intro x y h w i j f t
  have a := bothSigns g hd h (by rw [← numeral 0]; exact depthEq x y)
    (eqRep g R down h) w f t
  exact ⟨a.1.mp,a.2.mp⟩

theorem readMem : ReadsPair p (tests L (slots p d) v hd) 1 (lowMem R down) := by
  intro x y h w i j f t
  have a := bothSigns g hd h (by rw [← numeral 0]; exact depthMem x y)
    (memRep g R down h) w f t
  exact ⟨a.1.mp,a.2.mp⟩

end

theorem paid
    (g : Command.Good c.series (edit p d) (table c.series P raw d b) v d)
    (hd : lt d H) (R : Rows P raw) (down : Down P raw) (hi : lt (S (num 0)) H)
    (f : Logic d (Test.top (Point.frame c.series (slots p d)))
      (tests c.series (slots p d) v hd) (edit p d).under)
    (o : M) (h : lt (arrow (equal x y) (arrow a u)) d) (wf : WF a)
    (ok : Safe x y a) (k : Subst x y a u) :
    Command.Valid (Test.top (Point.frame c.series (slots p d))) (tests c.series (slots p d) v hd)
      (Wire.price (arrow (equal x y) (arrow a u)) o) (arrow (equal x y) (arrow a u)) := by
  intro w z e bad
  exact replacementLine (comparison c p R down hi) (Comparison.traceable g hd) f
    (readEq g hd R down) (readMem g hd R down) (conflict c.series R down hi) o h wf
    (negativeAt g hd (lookup g) (argL (argR h)) (argR (argR h)) wf ok k) e bad

#print axioms bothSigns
#print axioms comparison
#print axioms paid
end Binary
end LTF.TOP3.Command.Env
