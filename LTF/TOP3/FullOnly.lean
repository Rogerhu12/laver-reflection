import LTF.TOP3.FullSeparate
import LTF.TOP3.FullFresh

/-! With a common alphabet, two distinguished answers exclude
the positive uniqueness clause after sixteen steps. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X e a a₀ x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}

open LTF.TOP3.Command.Heredity.Unique
variable {c : Chain T h H l X} {hi : lt d H}
  {w u o w' : Assign c g p d}
  {A : Prefix (Env.slots (finite g p) d) r}


variable (tbl : Certified c g p v d) (logic : Legal c g p v hi)
include tbl logic

theorem fullCollision (l : le (S (S (num 0))) H) (ok : WF a)
    (low : lt (uniqueCode a (extra a)) d) :
    Closes (num 16) ((disagreement (contains g p) l (verdict c g p v hi a).pos).both
      (verdict c g p v hi (uniqueCode a (extra a))).pos) := by
  have l₁ := (exLow low).2
  have l₂ := (conjLow l₁).2
  have small := (exLow l₂).1
  have l₃ := (exLow l₂).2
  have l₄ := (conjLow l₃).2
  apply everyEdit (n := 13) logic low
  · intro w u e t
    exact transfer e t
  apply rightOnly (n := 10) logic l₁
  apply everyEdit (n := 7) logic l₂
  · intro w u e t
    refine editOther (f := verdict c g p v hi) (extraNe a) small ?_ e t
    intro o z do₁ ch dz y
    exact fullOff tbl hi (conjLow l₁).1 ok (i := extra a)
      (le_add_right ..) do₁ ch dz y
  apply rightOnly (n := 4) logic l₃
  rintro w u step ⟨⟨o,h,test⟩,yes⟩
  obtain ⟨_,r,_⟩ := ((Env.edit (finite g p) d).changes c.series (num 1)).lift step trivial h
  exact notBoth l tbl logic small l₄ r ⟨⟨w,Unique.reverse h,yes⟩,test⟩

#print axioms fullCollision
end LTF.TOP3.Command.Heredity.Expiry