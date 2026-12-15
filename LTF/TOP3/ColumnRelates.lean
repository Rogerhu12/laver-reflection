import LTF.TOP3.ColumnBind
import LTF.TOP3.OrbitTable

/-! The positive and negative bits are related on their own ranks.
Preserving rank under renaming permits a single bound check for
the two corresponding row actions. -/
namespace LTF.TOP3.Command
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l r i j k q a x y : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {R : M → M → Prop} {U V U' V' : M → Prop}

open LTF.LA2.Checker
variable {E : Edit P} {atom : M → M → Prop} {v d b a' b' : M}

def Relates (L : Series T h H l) (P : Slots T h M) (v : M)
    (R : M → M → Prop) (a b : M) :=
  depth a = depth b ∧ Matches L P (depth a) R (Pos v a) (Pos v b)

theorem Relates.restrict {Q : M → M → Prop} (m : Relates L P v R a b)
    (h : ∀ e f, Q e f → R e f) : Relates L P v Q a b :=
  ⟨m.1,fun _ _ _ _ f g z => m.2 _ _ _ _ f g (h _ _ z)⟩

namespace Relates
variable (g : Good L E atom v d) (hd : lt d H) (p : Portable P R)
include g hd p

theorem negative (f : lt a d) (k : lt b d) (m : Relates L P v R a b) :
    Matches L P (S (depth a)) R (Neg v a) (Neg v b) := by
  have l := succ_le_of_lt (affordable hd f)
  have q := m.2.weaken l (le_of_lt (lt_succ_self _))
  apply (q.denied l p).same
  · exact fun h => g.neg f h
  · intro i j x h
    rw [m.1] at h ⊢
    exact g.neg k h

theorem flip (f : lt (opposite a) d) (k : lt (opposite b) d)
    (m : Relates L P v R a b) : Relates L P v R (opposite a) (opposite b) := by
  have e : depth (opposite a) = depth (opposite b) := by rw [depthNeg,depthNeg,m.1]
  have q := negative g hd p (lt_trans (Height.negSmall _) f)
    (lt_trans (Height.negSmall _) k) m
  rw [← depthNeg] at q
  refine ⟨e,q.same (fun h => g.atOpp f h) ?_⟩
  intro i j x h
  rw [e] at h
  exact g.atOpp k h

theorem imply (f : lt (arrow a b) d) (k : lt (arrow a' b') d)
    (m : Relates L P v R a a') (n : Relates L P v R b b') :
    Relates L P v R (arrow a b) (arrow a' b') := by
  have e : depth (arrow a b) = depth (arrow a' b') := by rw [depthImp,depthImp,m.1,n.1]
  have q := negative g hd p (lt_trans (Height.right ..) f)
    (lt_trans (Height.right ..) k) n
  have l := le_of_lt (affordable hd f)
  have u : le (depth a) (depth (arrow a b)) := by
    rw [depthImp]
    exact le_trans (le_add_right _ _) (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _)))
  have w : le (S (depth b)) (depth (arrow a b)) := by
    rw [depthImp]
    exact Wire.succMono (le_trans (le_add_left _ _) (le_of_lt (lt_succ_self _)))
  have hit := ((m.2.weaken l u).both (q.weaken l w)).denied l p
  refine ⟨e,hit.same (fun h => g.atArrow f h) ?_⟩
  intro i j x h
  rw [e] at h ⊢
  exact g.atArrow k h

theorem quantify (f : lt (quant x a) d) (k : lt (quant x b) d) (z : depth a = depth b)
    (m : Matches L P (S (depth a)) R
      (Projected L E (S (depth a)) x (Neg v a))
      (Projected L E (S (depth a)) x (Neg v b))) :
    Relates L P v R (quant x a) (quant x b) := by
  have e : depth (quant x a) = depth (quant x b) := by rw [depthAll,depthAll,z]
  have l := le_of_lt (affordable hd f)
  have u : le (S (depth a)) (depth (quant x a)) := by
    rw [depthAll]
    exact le_of_lt (lt_succ_self _)
  have hit := (m.weaken l u).denied l p
  refine ⟨e,hit.same (fun h => g.atQuant f h) ?_⟩
  intro i j y h
  rw [e] at h ⊢
  rw [z]
  exact g.atQuant k h

end Relates

#print axioms Relates.negative
#print axioms Relates.imply
#print axioms Relates.quantify
end LTF.TOP3.Command
