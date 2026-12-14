import LTF.TOP3.SquareSigns

/-! Pointwise agreement is read at a specific time and row. A move
may saturate later coordinates of the column. Only rank one must
remain available to carry the synchronization. -/
namespace LTF.TOP3.Command.Env.Square
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation)
open Binary (entry entryDef hit miss Displays closed query rep bothSigns)
variable {M : Type} [Ops M] [IsPA M] {s t h H l i j u v a x y d b n X r k q e z : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {p : Finite P b}
  {E A : Relation P (S (num 0))} {c : Chain T h H l X}

variable {α : Alphabet L p E A}


def Sync (α : Alphabet L p E A) (d i j e z : M) :=
  ∀ n x y, At d b e n x → At d b z n y → α.eq i j x y

theorem syncDef (α : Alphabet L p E A) (d : M) : Definable₄ (Sync α d) := by
  unfold Definable₄ Sync
  repeat' first
    | apply dpAt
    | apply app₄ α.eqDef
    | apply dp_all
    | apply dp_imp
    | apply dt_var

namespace Sync

theorem reverse (m : Sync α d i j e z) (hj : Row T h j)
    (f : Front s h (S (num 0)) (image T j (L.col i)))
    (a : Good P d b (T.action j (L.col i (num 0))) e)
    (c : Good P d b (T.action j (L.col i (num 0))) z) : Sync α d i j z e := by
  intro n x y k l
  exact (α.eqDisplay hj).mpr (α.symm f (a.ok l) (c.ok k)
    ((α.eqDisplay hj).mp (m n y x l k)))

theorem act (m : Sync α d i j e z) (hj : Row T h j)
    (f : Front s h (S (num 0)) (image T j (L.col i)))
    (a : Good P d b (T.action j (L.col i (num 0))) e)
    (c : Good P d b (T.action j (L.col i (num 0))) z)
    (hq : Row T h q) (comp : Compose T q j k)
    (sm : lt (T.action q (image T j (L.col i) (S (num 0)))) s) :
    Sync α d i k ((slots p d).push q e) ((slots p d).push q z) := by
  intro n x y l r
  obtain ⟨_,_,u,hu,gu⟩ := ((acts p d q e).2 n x).mp l
  obtain ⟨_,_,v,hv,gv⟩ := ((acts p d q z).2 n y).mp r
  apply (α.eqDisplay (comp.row hq hj)).mpr
  rw [comp.image_eq]
  have t := E.move (x := (u,v)) f ⟨a.ok hu,c.ok hv⟩ hq sm
    ((α.eqDisplay hj).mp (m n u v hu hv))
  subst x y
  exact t

theorem update (m : Sync α d i j e z) (hj : Row T h j)
    (f : Front s h (S (num 0)) (image T j (L.col i)))
    (l : lt x d) (a : Good P d b (T.action j (L.col i (num 0))) u)
    (c : Good P d b (T.action j (L.col i (num 0))) z)
    (off : Off d b x e u) :
    ∃ w, Good P d b (T.action j (L.col i (num 0))) w ∧
      Off d b x z w ∧ Sync α d i j u w := by
  obtain ⟨y,k⟩ := a.get l
  obtain ⟨w,g,t,h⟩ := install p c l (a.ok k)
  refine ⟨w,g,t,?_⟩
  intro n r v f' g'
  by_cases u : n = x
  · subst n
    rw [a.unique f' k,g.unique g' h]
    exact (α.eqDisplay hj).mpr (α.self f (a.ok k))
  exact m n r v ((off n u r).mpr f') ((t n u v).mpr g')

theorem shifted {F : Relation P (S (num 0))} {B : M → M → M → M → Prop}
    (m : Sync α d i j e z) (hj : Row T h j)
    (f : Front s h (S (num 0)) (image T j (L.col i)))
    (a : Good P d b (T.action j (L.col i (num 0))) e)
    (c : Good P d b (T.action j (L.col i (num 0))) z)
    (showing : Displays L F B) (congr : Congruent E F)
    (t : ∃ u v, At d b e x u ∧ At d b e y v ∧ B i j u v) :
    ∃ u v, At d b z x u ∧ At d b z y v ∧ B i j u v := by
  obtain ⟨u,v,w,g,q⟩ := t
  obtain ⟨u',w'⟩ := c.get w.1
  obtain ⟨v',g'⟩ := c.get g.1
  exact ⟨u',v',w',g',(showing hj).mpr
    (congr f (a.ok w) (a.ok g) (c.ok w') (c.ok g')
      ((α.eqDisplay hj).mp (m _ _ _ w w'))
      ((α.eqDisplay hj).mp (m _ _ _ g g')) ((showing hj).mp q))⟩

end Sync

#print axioms Sync.act
#print axioms Sync.update
#print axioms Sync.shifted
end LTF.TOP3.Command.Env.Square
