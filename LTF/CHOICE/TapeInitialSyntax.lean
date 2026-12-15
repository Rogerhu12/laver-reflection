import LTF.CHOICE.TapeShiftElementary
import LTF.CHOICE.CollapseRankUp
import LTF.CHOICE.NaturalAbsolute

namespace LTF.CHOICE.Through
open G TOP2 Collapse
open LTF.H6.Atomic (Tagged Node Rule)
open LTF.H6.FiniteGraph (Maps)
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {i : X → Y}
  (I : Initial r s i) (A : Base r) (B : Base s) {n F p x y V U t : X} {k : Nat}

include I

theorem numeral (h : LTF.B.IsNum r k x) : LTF.B.IsNum s k (i x) := by
  induction k generalizing x with
  | zero => exact Arithmetic.sendEmpty I h
  | succ k ih =>
    obtain ⟨a,q,e⟩ := h
    exact ⟨i a,ih q,Arithmetic.sendNext I e⟩

theorem tagUp (h : Tagged r k p x) : Tagged s k (i p) (i x) := by
  obtain ⟨a,g,o⟩ := h
  exact ⟨i a,numeral I g,I.pair_up o⟩

theorem nodeUp (h : Node r k p x y) : Node s k (i p) (i x) (i y) := by
  obtain ⟨a,o,g⟩ := h
  exact ⟨i a,I.pair_up o,tagUp I g⟩

theorem downGenerated (g : Generated s (i n) (i F)) : Generated r n F := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro x y p ⟨a,b,h⟩
    exact (I.edge _ _).mpr (g.1 _ _ _ ⟨(I.edge _ _).mp a,(I.edge _ _).mp b,
      h.imp (nodeUp I) (nodeUp I)⟩)
  · rintro x p ⟨m,h⟩
    exact (I.edge _ _).mpr (g.2.1 _ _ ⟨(I.edge _ _).mp m,tagUp I h⟩)
  · rintro x y p ⟨m,l,h⟩
    exact (I.edge _ _).mpr (g.2.2.1 _ _ _ ⟨(I.edge _ _).mp m,(I.edge _ _).mp l,nodeUp I h⟩)
  rintro x y p ⟨m,l,h⟩
  exact (I.edge _ _).mpr (g.2.2.2 _ _ _ ⟨(I.edge _ _).mp m,(I.edge _ _).mp l,nodeUp I h⟩)

omit I in
theorem numeralEq {u v : Y} (B : Base s) (a : LTF.B.IsNum s k u)
    (b : LTF.B.IsNum s k v) : u = v := by
  induction k generalizing u v with
  | zero => exact B.ext u v fun z => iff_of_false (a z) (b z)
  | succ k ih =>
    obtain ⟨x,g,l⟩ := a
    obtain ⟨y,h,t⟩ := b
    rw [ih g h] at l
    exact B.ext u v fun z => (l z).trans (t z).symm

include A B
theorem tagDown {u : Y} (h : Tagged s k u (i x)) :
    ∃ p, i p = u ∧ Tagged r k p x := by
  obtain ⟨z,cut⟩ := A.sep (fun y => ¬ y = y) (.neg (.eq .root .root)) x
  let K := Numerals.ofExists (r := r) ⟨z,fun y m => ((cut y).mp m).2 rfl⟩
    (TOP3.Critical.adjoin A.rows)
  have d := TOP3.Enumerate.numeral K k
  obtain ⟨p,e⟩ := A.rows.op (K.num k) x
  obtain ⟨a,b,o⟩ := h
  rw [← numeralEq B (numeral I d) b] at o
  exact ⟨p,B.toSets.pairEq (I.pair_up e) o,K.num k,d,e⟩

theorem nodeDown {u : Y} (h : Node s k u (i x) (i y)) :
    ∃ p, i p = u ∧ Node r k p x y := by
  obtain ⟨z,g,o⟩ := h
  obtain ⟨a,e⟩ := A.rows.op x y
  rw [B.toSets.pairEq g (I.pair_up e)] at o
  obtain ⟨p,l,t⟩ := tagDown I A B o
  exact ⟨p,l,a,e,t⟩

#print axioms nodeDown
end LTF.CHOICE.Through
