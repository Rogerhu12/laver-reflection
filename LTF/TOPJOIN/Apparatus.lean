import LTF.TOPJOIN.Levels
import LTF.TOPJOIN.Image
import LTF.TOPJOIN.Schedule

/-! The fixed initial data precede pricing. Every later assignment
uses a single simultaneous image of these three stored names. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}

structure Apparatus (L : Series T h H l) (g : Graded P raw rank s)
    (p : Env.Finite P b) (D f : M) where
  drive : Drive L (num 3) f
  limit : le (stage D 20) l
  pos : lt (num 1) h
  start : M
  left : M
  record : M
  source : Graph.Cut g p (height L (num 0)) (height L (num 3)) start
  domain : Graph.Cut g p (floorAt L D 4) (floorAt L D 7) left
  margin : Graph.Margin T h (floorAt L D 4) f (floorAt L D 13) (floorAt L D 15)
  saved : Represents g p (floorAt L D 15)
    (Graph.Payload g p (floorAt L D 4) f (floorAt L D 13) (floorAt L D 15)) record

theorem prepare (g : Graded P raw rank s) (p : Env.Finite P b)
    (drive : Drive L (num 3) f) (pos : lt (num 1) h) (top : le (stage D 20) l) :
    Nonempty (Apparatus L g p D f) := by
  have bound {a : Nat} (m : a ≤ 20) := le_trans (stageLe D m) top
  have three : le (num 3) l := le_trans (le_add_left ..) (bound (by decide : 3 ≤ 20))
  obtain ⟨x,c⟩ := cutAt L g p (num 0) (by rw [zero_add]; exact three)
  rw [zero_add] at c
  have target : le (add (stage D 4) (num 3)) l := by
    rw [stageStep]
    exact bound (by decide)
  obtain ⟨y,m⟩ := cutAt L g p (stage D 4) target
  rw [stageStep] at m
  have hi : T.action f (floorAt L D 4) = floorAt L D 7 := by
    have eq := drive.track _ target _ (zero_le _)
    rw [stageStep] at eq
    exact eq
  have margin : Graph.Margin T h (floorAt L D 4) f (floorAt L D 13) (floorAt L D 15) := by
    have base := L.front _ (bound (by decide : 4 ≤ 20))
    refine ⟨drive.row,base.start,base.bound (zero_le _),?_,?_,?_⟩
    · rw [hi,plusSixEq]
      exact strideAt L D 7 6 (bound (by decide))
    · rw [plusTwoEq]
      exact strideAt L D 13 2 (bound (by decide))
    exact lt_of_le_of_lt (succ_le_of_lt
      (higher L (stageLt D (by decide : 15 < 20)) top)) ((L.front _ top).bound (zero_le _))
  obtain ⟨e,graph⟩ := Graph.store g p margin
  exact ⟨⟨drive,top,pos,x,y,e,c,m,margin,graph⟩⟩

namespace Apparatus
variable (R : Apparatus L g p D f)
include R

theorem stageLimit {a : Nat} (ha : a ≤ 20) : le (stage D a) l :=
  le_trans (stageLe D ha) R.limit

theorem rootLimit : le (num 3) l :=
  le_trans (le_add_left ..) (R.stageLimit (by decide : 3 ≤ 20))

theorem above : lt (num 3) (stage D 20) :=
  lt_of_le_of_lt (le_add_left ..) (stageLt D (by decide : 3 < 20))

theorem sourceOld : (slots g p).ok (floorAt L D 20) R.start :=
  (slots g p).extend R.source.1 (highLe L (le_of_lt R.above) R.limit)
    ((L.front _ R.limit).bound (zero_le _))

theorem domainOld : (slots g p).ok (floorAt L D 20) R.left :=
  (slots g p).extend R.domain.1 (highLe L (stageLe D (by decide : 7 ≤ 20)) R.limit)
    ((L.front _ R.limit).bound (zero_le _))

theorem recordLevel : le (S (floorAt L D 15)) (floorAt L D 20) :=
  succ_le_of_lt (higher L (stageLt D (by decide : 15 < 20)) R.limit)

theorem recordOld : (slots g p).ok (floorAt L D 20) R.record :=
  (slots g p).extend R.saved.1 R.recordLevel ((L.front _ R.limit).bound (zero_le _))

end Apparatus
#print axioms prepare
end LTF.TOPJOIN
