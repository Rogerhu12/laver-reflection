import LTF.TOP2.BranchClause

/-!
# Quotient of the atomic observations

The equality checks on a certificate only ask about in-range addresses.
They imply a setoid on all PA names in the chosen branch. Membership
is congruent in both coordinates, so every occurrence of the fixed set
templates uses the same quotient. The left and right laws are separate
three-address checks.
-/
namespace LTF.TOP2.Branch
open Laver.Arith LTF.A.Model
variable {M : Type} [Ops M]

structure Equalities (k : M) (u : M → Prop) : Prop where
  refl : ∀ x, lt (atom 0 x x) k → u (atom 0 x x)
  symm : ∀ x y, lt (atom 0 x y) k → lt (atom 0 y x) k →
    u (atom 0 x y) → u (atom 0 y x)
  trans : ∀ x y z, lt (atom 0 x y) k → lt (atom 0 y z) k → lt (atom 0 x z) k →
    u (atom 0 x y) → u (atom 0 y z) → u (atom 0 x z)
  left : ∀ x y z, lt (atom 0 x y) k → lt (atom 1 x z) k → lt (atom 1 y z) k →
    u (atom 0 x y) → u (atom 1 x z) → u (atom 1 y z)
  right : ∀ x y z, lt (atom 0 x y) k → lt (atom 1 z x) k → lt (atom 1 z y) k →
    u (atom 0 x y) → u (atom 1 z x) → u (atom 1 z y)

variable [IsPA M] {v : M → Prop}
namespace Equalities
variable (T : Traced v Equalities)
include T

theorem reflAt (x : M) : v (atom 0 x x) := by
  obtain ⟨_,_,q,h,a⟩ := T.one (atom 0 x x)
  exact a.mpr (q.refl x h)

theorem symmAt {x y : M} (e : v (atom 0 x y)) : v (atom 0 y x) := by
  obtain ⟨_,_,q,h,g,a,b⟩ := T.two (atom 0 x y) (atom 0 y x)
  exact b.mpr (q.symm x y h g (a.mp e))

theorem transAt {x y z : M} (e : v (atom 0 x y)) (d : v (atom 0 y z)) :
    v (atom 0 x z) := by
  obtain ⟨_,_,q,h,g,l,a,b,c⟩ := T.three (atom 0 x y) (atom 0 y z) (atom 0 x z)
  exact c.mpr (q.trans x y z h g l (a.mp e) (b.mp d))

theorem leftAt {x y z : M} (e : v (atom 0 x y)) (d : v (atom 1 x z)) :
    v (atom 1 y z) := by
  obtain ⟨_,_,q,h,g,l,a,b,c⟩ := T.three (atom 0 x y) (atom 1 x z) (atom 1 y z)
  exact c.mpr (q.left x y z h g l (a.mp e) (b.mp d))

theorem rightAt {x y z : M} (e : v (atom 0 x y)) (d : v (atom 1 z x)) :
    v (atom 1 z y) := by
  obtain ⟨_,_,q,h,g,l,a,b,c⟩ := T.three (atom 0 x y) (atom 1 z x) (atom 1 z y)
  exact c.mpr (q.right x y z h g l (a.mp e) (b.mp d))

def labels : Setoid M where
  r x y := v (atom 0 x y)
  iseqv := ⟨reflAt T,fun {x y} h => symmAt T h,fun {x y z} h => transAt T h⟩

abbrev World := _root_.Quotient (labels T)

def obj (x : M) : World T := _root_.Quotient.mk (labels T) x

def mem (X Y : World T) :=
  ∃ x y, obj T x = X ∧ obj T y = Y ∧ v (atom 1 x y)

theorem atoms : Atoms v (obj T) (mem T) where
  onto X := _root_.Quotient.inductionOn X (fun x => ⟨x,rfl⟩)
  eq _ _ := ⟨fun h => _root_.Quotient.sound h,fun h => _root_.Quotient.exact h⟩
  mem x y := by
    constructor
    · exact fun h => ⟨x,y,rfl,rfl,h⟩
    · rintro ⟨a,b,e,g,h⟩
      have ax : v (atom 0 a x) := _root_.Quotient.exact e
      have by' : v (atom 0 b y) := _root_.Quotient.exact g
      exact rightAt T by' (leftAt T ax h)

end Equalities

#print axioms Equalities.atoms
end LTF.TOP2.Branch
