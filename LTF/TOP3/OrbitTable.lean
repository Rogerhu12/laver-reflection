import LTF.TOP3.OrbitRep
import LTF.TOP3.CommandHeight

/-! A single bit table for the two commands at each internal code. The
positive arrow excludes a positive antecedent and a rejected consequent
at a reachable address. Its own rejection reads one more coordinate. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l r i j x a b c v d : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {e : Edit P} {atom : M → M → Prop}

def Pos (v c z : M) := mark v (pair c (num 0)) z
def Neg (v c z : M) := mark v (pair c (num 1)) z

def ReadPos (L : Series T h H l) (e : Edit P) (atom : M → M → Prop) (v c r z : M) :=
  (∃ a, c = opposite a ∧ Neg v a z) ∨
  (∃ a b, c = arrow a b ∧ Denied L P r (fun y => Pos v a y ∧ Neg v b y) z) ∨
  (∃ x a u, c = quant x a ∧ S u = r ∧
    Denied L P r (Projected L e u x (Neg v a)) z) ∨
  (¬ Height.Nonleaf c ∧ atom c z)

def Written (L : Series T h H l) (e : Edit P) (atom : M → M → Prop) (v c r : M) :=
  Closed L P r (Pos v c) ∧
    (∀ z, Admits L P r z → (Pos v c z ↔ ReadPos L e atom v c r z)) ∧
    (∀ z, Admits L P (S r) z → (Neg v c z ↔ Denied L P (S r) (Pos v c) z))

def Good (L : Series T h H l) (e : Edit P) (atom : M → M → Prop) (v d : M) :=
  ∀ c, lt c d → Written L e atom v c (depth c)

theorem oppRead (L : Series T h H l) (e : Edit P) (atom : M → M → Prop) (v a r z : M) :
    ReadPos L e atom v (opposite a) r z ↔ Neg v a z := by
  refine ⟨?_,fun h => .inl ⟨a,rfl,h⟩⟩
  rintro (⟨b,f,h⟩|⟨_,_,f,_⟩|⟨_,_,_,f,_⟩|⟨no,_⟩)
  · rwa [show a = b from (pair_inj (pair_inj f).2).1]
  · exact ((show (2 : Nat) ≠ 3 by decide) (num_inj.mp (pair_inj f).1)).elim
  · exact ((show (2 : Nat) ≠ 4 by decide) (num_inj.mp (pair_inj f).1)).elim
  exact (no (.inl ⟨_,rfl⟩)).elim

theorem arrowRead (L : Series T h H l) (e : Edit P) (atom : M → M → Prop) (v a b r z : M) :
    ReadPos L e atom v (arrow a b) r z ↔
      Denied L P r (fun y => Pos v a y ∧ Neg v b y) z := by
  refine ⟨?_,fun h => .inr (.inl ⟨a,b,rfl,h⟩)⟩
  rintro (⟨_,f,_⟩|⟨p,q,f,h⟩|⟨_,_,_,f,_⟩|⟨no,_⟩)
  · exact ((show (3 : Nat) ≠ 2 by decide) (num_inj.mp (pair_inj f).1)).elim
  · rwa [show a = p from (pair_inj (pair_inj f).2).1,
      show b = q from (pair_inj (pair_inj (pair_inj f).2).2).1]
  · exact ((show (3 : Nat) ≠ 4 by decide) (num_inj.mp (pair_inj f).1)).elim
  exact (no (.inr (.inl ⟨_,_,rfl⟩))).elim

theorem quantRead (L : Series T h H l) (e : Edit P) (atom : M → M → Prop) (v x a r z : M) :
    ReadPos L e atom v (quant x a) (S r) z ↔
      Denied L P (S r) (Projected L e r x (Neg v a)) z := by
  refine ⟨?_,fun h => .inr (.inr (.inl ⟨x,a,r,rfl,rfl,h⟩))⟩
  rintro (⟨_,f,_⟩|⟨_,_,f,_⟩|⟨p,q,u,f,k,h⟩|⟨no,_⟩)
  · exact ((show (4 : Nat) ≠ 2 by decide) (num_inj.mp (pair_inj f).1)).elim
  · exact ((show (4 : Nat) ≠ 3 by decide) (num_inj.mp (pair_inj f).1)).elim
  · obtain rfl := succ_inj k
    rwa [show x = p from (pair_inj (pair_inj f).2).1,
      show a = q from (pair_inj (pair_inj (pair_inj f).2).2).1]
  exact (no (.inr (.inr ⟨_,_,rfl⟩))).elim

theorem leafRead (L : Series T h H l) (e : Edit P) (atom : M → M → Prop)
    (v r z : M) (n : ¬ Height.Nonleaf c) :
    ReadPos L e atom v c r z ↔ atom c z := by
  refine ⟨?_,fun h => .inr (.inr (.inr ⟨n,h⟩))⟩
  rintro (⟨a,f,_⟩|⟨a,b,f,_⟩|⟨x,a,_,f,_⟩|⟨_,h⟩)
  · exact (n (.inl ⟨a,f⟩)).elim
  · exact (n (.inr (.inl ⟨a,b,f⟩))).elim
  · exact (n (.inr (.inr ⟨x,a,f⟩))).elim
  exact h

theorem affordable (hd : lt d H) (hc : lt c d) : lt (depth c) H :=
  lt_of_le_of_lt (le_trans (depthLow c) (succ_le_of_lt hc)) hd

namespace Good
variable (g : Good L e atom v d)
include g

theorem rep (hd : lt d H) (hc : lt c d) :
    Rep L (hull L P (le_of_lt (affordable hd hc)) (Pos v c)) (Pos v c) :=
  (g _ hc).1.rep _

theorem repNeg (hd : lt d H) (hc : lt c d) :
    Rep L (hull L P (le_of_lt (affordable hd hc)) (Pos v c)).deny (Neg v c) :=
  Rep.change (Rep.deny (g.rep hd hc) (succ_le_of_lt (affordable hd hc))) (g _ hc).2.2

theorem neg (hc : lt c d) (f : Active L P (S (depth c)) i j x) :
    Neg v c (addr i j x) ↔ Denied L P (S (depth c)) (Pos v c) (addr i j x) :=
  (g _ hc).2.2 _ ⟨_,_,_,rfl,f⟩

theorem atOpp (hc : lt (opposite a) d) (f : Active L P (depth (opposite a)) i j x) :
    Pos v (opposite a) (addr i j x) ↔ Neg v a (addr i j x) :=
  ((g _ hc).2.1 _ ⟨_,_,_,rfl,f⟩).trans (oppRead ..)

theorem atArrow (hc : lt (arrow a b) d) (f : Active L P (depth (arrow a b)) i j x) :
    Pos v (arrow a b) (addr i j x) ↔
      Denied L P (depth (arrow a b)) (fun z => Pos v a z ∧ Neg v b z) (addr i j x) :=
  ((g _ hc).2.1 _ ⟨_,_,_,rfl,f⟩).trans (arrowRead ..)

theorem atQuant {y : M} (hc : lt (quant y a) d) (f : Active L P (depth (quant y a)) i j x) :
    Pos v (quant y a) (addr i j x) ↔
      Denied L P (depth (quant y a)) (Projected L e (S (depth a)) y (Neg v a)) (addr i j x) := by
  rw [(g _ hc).2.1 _ ⟨_,_,_,rfl,f⟩,depthAll]
  exact quantRead ..

theorem atLeaf (hc : lt c d) (n : ¬ Height.Nonleaf c) (f : Active L P (depth c) i j x) :
    Pos v c (addr i j x) ↔ atom c (addr i j x) :=
  ((g _ hc).2.1 _ ⟨_,_,_,rfl,f⟩).trans (leafRead _ _ _ _ _ _ n)

end Good
#print axioms Good.repNeg
end LTF.TOP3.Command
