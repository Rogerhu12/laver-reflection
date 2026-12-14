import LTF.TOP3.MatrixAligned
import LTF.TOP3.MatrixFacing
import LTF.TOP3.ColumnInduction

/-! The assignment relation used for a change of one variable can
be many-to-one. Equality of the structural ranks is proved directly
from the two children, without an injective matching of labels. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

open Env (Off Rename slots edit)
open LTF.TOP3.Run (Quiet replaceAt ren)
variable {raw : M → M → M → Prop} {p : Env.Finite P b} {C : Chain T h H l X}
  {Y : M → M → Prop} {z r : M}


theorem Corresponds.restrict (t : Corresponds L P K R B v F a u)
    (m : ∀ i j, Y i j → F i j) : Corresponds L P K R B v Y a u :=
  ⟨t.1,fun x h i j w z l r s => t.2.1 x h i j w z l r (m w z s),
    fun x h i j w z l r s => t.2.2 x h i j w z l r (m w z s)⟩

theorem twinArrow (g : Lines L e atom K R B v d)
    (hi : le (add R (S (S (Syntax.peak d)))) H)
    (f : lt (arrow a u) d) (k : lt (arrow x y) d)
    (l : Corresponds L P K R B v F a x) (r : Corresponds L P K R B v F u y) :
    Corresponds L P K R B v F (arrow a u) (arrow x y) := by
  refine pairArrow g f k (wideOf hi f) ?_ l r
  have h := Rank.arrowAt a u
  rw [l.1.1,l.1.2,r.1.1,r.1.2] at h
  exact ⟨h.1.unique (Rank.arrowAt x y).1,h.2.unique (Rank.arrowAt x y).2⟩

variable (g : Lines L (edit p d) (atomAt L raw U d b) K R B v d)
  (hi : le (add R (S (S (Syntax.peak d)))) H)
include g hi

theorem twinEqual (f : lt (equal x y) d) (k : lt (equal i j) d)
    (move : Portable (slots p d) F)
    (l : Env.Correspond d b F x i) (r : Env.Correspond d b F y j) :
    Corresponds L (slots p d) K R B v F (equal x y) (equal i j) := by
  refine pairLeaf g f k (wideOf hi f) move (notNode (by decide : 0 < 2) _ _)
    (notNode (by decide : 0 < 2) _ _) ?_
  intro t _ a h w z _ _ s
  unfold atomAt
  refine Iff.trans (or_iff_left ?_) (Iff.trans ?_ (or_iff_left ?_).symm)
  · exact Env.Binary.miss (by decide : (1 : Nat) ≠ 0)
  · exact inspectPair (l w z s) (r w z s)
  exact Env.Binary.miss (by decide : (1 : Nat) ≠ 0)

theorem twinMember (f : lt (LTF.H.pack 1 [x,y]) d) (k : lt (LTF.H.pack 1 [i,j]) d)
    (move : Portable (slots p d) F)
    (l : Env.Correspond d b F x i) (r : Env.Correspond d b F y j) :
    Corresponds L (slots p d) K R B v F (LTF.H.pack 1 [x,y]) (LTF.H.pack 1 [i,j]) := by
  refine pairLeaf g f k (wideOf hi f) move (notNode (by decide : 1 < 2) _ _)
    (notNode (by decide : 1 < 2) _ _) ?_
  intro t _ a h w z _ _ s
  unfold atomAt
  refine Iff.trans (or_iff_right ?_) (Iff.trans ?_ (or_iff_right ?_).symm)
  · exact Env.Binary.miss (by decide : (0 : Nat) ≠ 1)
  · exact inspectPair (l w z s) (r w z s)
  exact Env.Binary.miss (by decide : (0 : Nat) ≠ 1)

theorem twinOff (f : lt (quant i a) d)
    (m : Corresponds L (slots p d) K R B v (Off d b x) a a) :
    Corresponds L (slots p d) K R B v (Off d b x) (quant i a) (quant i a) := by
  refine pairBind g f f (wideOf hi f) (Env.carryOff p d x) rfl ?_
  intro z live
  exact Env.projectOff (varLow f) (m.2.2 z live)

theorem twinShadow (f : lt (quant x a) d) :
    Corresponds L (slots p d) K R B v (Off d b x) (quant x a) (quant x a) := by
  refine pairBind g f f (wideOf hi f) (Env.carryOff p d x) rfl ?_
  intro z _
  exact Env.shadow L p _ _ _

theorem twinRename (f : lt (quant i a) d) (k : lt (quant i u) d)
    (nx : i ≠ x) (ny : i ≠ y)
    (m : Corresponds L (slots p d) K R B v (Rename d b x y) a u) :
    Corresponds L (slots p d) K R B v (Rename d b x y) (quant i a) (quant i u) := by
  refine pairBind g f k (wideOf hi f) (Env.carryRename p d x y) m.1.2 ?_
  intro z live
  exact Env.projectRename (varLow f) nx ny (m.2.2 z live)

#print axioms twinArrow
#print axioms twinRename
end LTF.TOP3.Command.Age.Matrix
