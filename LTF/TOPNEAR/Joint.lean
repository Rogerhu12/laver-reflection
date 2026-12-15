import LTF.TOPJOIN.EventCode
import LTF.TOPJOIN.Neighbor

/-! The same price protects the image, its Tarski record and both
directions of the graph. All indices refer to the same pinned site. -/
namespace LTF.TOPJOIN.Joint
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {w o y₀ last : Site c.series (finite g p) d}
  {hi : lt d H} {R : Apparatus c.series g p D f}
  {N : Neighbor c g p d k v hi} {B : Test (fieldFrame c.series (finite g p) d)}

noncomputable def post (R : Apparatus c.series g p D f)
    (N : Neighbor c g p d k v hi) (i : M) :
    Test (fieldFrame c.series (finite g p) d) where
  holds w := Paired f i w ∧ N.post i w ∧ GraphEvent v hi f i w
  stable t e :=
    ⟨fun x h => (e.1 x h).later t,(N.post _).stable t e.2.1,e.2.2.later t⟩
  cov t e :=
    ⟨fun x h => (e.1 x h).move R.drive (restrictedLocal g p) t,
      (N.post _).cov t e.2.1,e.2.2.move R.drive t⟩

theorem written (R : Apparatus c.series g p D f) (N : Neighbor c g p d k v hi)
    (tbl : Certified c g p v d) (room : le (fresh k) d) :
    Indexed (post R N) k := by
  have a : Written (fun i w => N.post i w) k := N.written
  have b := graphWritten tbl hi room f
  exact (pairedDef (chain := c) (finite g p) d k f).both (a.both b)

theorem keep (R : Apparatus c.series g p D f) (N : Neighbor c g p d k v hi)
    (room : le (fresh k) d) (small : lt i k) (pending : Pending i j) :
    Keeps (post R N i) j := by
  intro w o edit stamp
  refine ⟨?_,N.protectedAt small pending edit stamp.2.1,
    stamp.2.2.keep small room pending edit⟩
  rintro x rfl
  exact (stamp.1 x rfl).keep edit pending

theorem matched (t : ∀ j, lt j i → post R N j w) : Matched f i w :=
  fun x low => (t _ low).1 x rfl

theorem freeAt (h : ∃ x, i = pair (num 1) x ∨ i = pair (num 5) x)
    (free : ∀ x, CoreSlot i x → Keeps B x) : Keeps B i :=
  free _ (.inl ⟨rfl,h⟩)

theorem shifted (r : lt (shift x) k) (room : le (fresh k) d)
    (free : Keeps B (shift x)) (path : Pinned.Step (add (num 4) n) w last)
    (ok : B w) (R : Apparatus c.series g p D f) :
    ∃ y z, Pinned.Step n y z ∧ B y ∧ Mates f x y := by
  have budget := add_le_add_right (numeralLe (M := M) (by decide : 3 ≤ 4)) n
  obtain ⟨y,s,_⟩ := Frame.cut (F := fieldFrame c.series (finite g p) d) path budget
  have low := lt_trans (freshAbove _) (lt_of_lt_of_le (freshIncreases r) room)
  exact placeImage R.drive low free s ok

#print axioms written
#print axioms keep
end LTF.TOPJOIN.Joint
