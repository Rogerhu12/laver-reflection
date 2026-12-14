import LTF.TOP3.RelativeAddress

/-! Address predicates for membership and a difference witness.
A difference needs one more coordinate than membership. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Grades Original)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {g : M → M} {R : Rows P raw}

namespace Assembly
variable {U V : M → Prop} {A B : Relation P r} {X : M}

def Member (L : Series T h H l) (raw : M → M → M → Prop)
    (U : M → Prop) (z : M) :=
  ∃ i j x y u a, z = addr i j (pair x y) ∧ Coord L i j (num 0) u ∧
    raw u a y ∧ U (addr i j (pair x a))

theorem Reads.member (d : Reads L A U) (R : Rows P raw) :
    Reads L (through R A) (Member L raw U) := by
  intro i j x y a b
  constructor
  · rintro ⟨i',j',x',y',u,w,e,co,k,t⟩
    obtain ⟨rfl,rfl,f⟩ := addr_inj e
    obtain ⟨rfl,rfl⟩ := pair_inj f
    obtain ⟨_,rfl⟩ := co
    exact ⟨w,k,(d a ⟨a.1,a.2.1,a.2.2.1,R.member b.2.2.2 k⟩).mp t⟩
  rintro ⟨w,k,t⟩
  exact ⟨_,_,_,_,_,w,rfl,⟨a.2.1.small,rfl⟩,k,
    (d a ⟨a.1,a.2.1,a.2.2.1,R.member b.2.2.2 k⟩).mpr t⟩

def Missing (L : Series T h H l) (P : Slots T h M) (r : M) (U : M → Prop)
    (i j x y : M) :=
  ∃ u w, Coord L i j (num 0) u ∧ P.ok u w ∧ U (addr i j (pair w x)) ∧
    Denied L (box P) (S r) U (addr i j (pair w y))

theorem Reads.missing (d : Reads L A U) (k : le (S r) H)
    (a : Active L P (S r) i j x) (b : Active L P (S r) i j y) :
    Missing L P r U i j x y ↔ miss A (image T j (L.col i)) x y := by
  have low := le_of_lt (lt_succ_self r)
  have t (w : M) (o : P.ok (T.action j (L.col i (num 0))) w) :
      Active L P (S r) i j w := ⟨a.1,a.2.1,a.2.2.1,o⟩
  constructor
  · rintro ⟨_,w,⟨_,rfl⟩,o,yes,no⟩
    exact ⟨w,o,(d ((t w o).cut k low) (a.cut k low)).mp yes,
      (d.deny k (t w o) b).mp no⟩
  rintro ⟨w,o,yes,no⟩
  exact ⟨_,w,⟨a.2.1.small,rfl⟩,o,(d ((t w o).cut k low) (a.cut k low)).mpr yes,
    (d.deny k (t w o) b).mpr no⟩

def Difference (L : Series T h H l) (P : Slots T h M) (r : M)
    (U : M → Prop) (z : M) :=
  ∃ i j x y, z = addr i j (pair x y) ∧
    (Missing L P r U i j x y ∨ Missing L P r U i j y x)

theorem Reads.diff (d : Reads L A U) (k : le (S r) H) :
    Reads L (differs A) (Difference L P r U) := by
  intro i j x y a b
  have e := or_congr (d.missing k a b) (d.missing k b a)
  constructor
  · rintro ⟨i',j',x',y',w,t⟩
    obtain ⟨rfl,rfl,f⟩ := addr_inj w
    obtain ⟨rfl,rfl⟩ := pair_inj f
    exact e.mp t
  exact fun t => ⟨_,_,_,_,rfl,e.mpr t⟩

def StepBits (L : Series T h H l) (P : Slots T h M) (raw : M → M → M → Prop)
    (k : M) (U : M → Prop) :=
  Denied L (box P) (S (S (add k k))) (Difference L P (add k k) (Member L raw U))

theorem advance {A : Relation P (add k k)} (d : Reads L A U) (R : Rows P raw)
    (hi : le (S (S (add k k))) H) :
    Reads L (same (through R A)) (StepBits L P raw k U) :=
  ((d.member R).diff (le_trans (le_of_lt (lt_succ_self _)) hi)).deny hi

#print axioms advance
end Assembly
end LTF.TOP3.Command.Relative
