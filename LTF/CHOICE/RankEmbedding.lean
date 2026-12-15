import LTF.CHOICE.Vaught
import LTF.CHOICE.CollapseTransfer
import LTF.CHOICE.TapeLimit

/-! Passing from an actual internal embedding witness to an elementary
map between the two sets of rank-initial objects. -/
namespace LTF.CHOICE
open A.Model G TOP3.Separator
variable {M X Y : Type} [Ops M] [IsPA M] {r : X → X → Prop}
  {s : Y → Y → Prop} {i : X → Y}

theorem Elementary.asTV (h : Elementary r s i) (x : X) :
    Collapse.TVMap r s i :=
  ⟨fun u v => (h.eq u v).mpr,h.mem,h.tv x⟩

structure RankEmbedding (D : TapeModel.Data M X r) (l t V W f : X) : Prop where
  src : Limit r l
  tgt : Limit r t
  higher : r l t
  large : r D.omega l
  left : RankStage r l V
  right : RankStage r t W
  elementary : Internal.Elementary r (TOP2.internalForms r) D.omega f V W

namespace RankEmbedding
variable {D : TapeModel.Data M X r} {l t V W f : X} (E : RankEmbedding D l t V W f)

include E in
theorem maps : MapsTo r f V W := E.elementary.1

include E in
theorem tables : TOP3.Enumerate.Tables r f V W := by
  intro n hn
  obtain ⟨F,S,T,a,b,c,d⟩ := E.elementary.2 n ((D.natural n).mpr hn)
  exact ⟨F,S,T,a,b,c,(TOP2.agreement_iff ..).mp d⟩

noncomputable def move (x : Obj r V) : Obj r W :=
  ⟨Classical.choose (E.maps.2.1 x.val x.property),E.maps.2.2 _ _
    (Classical.choose_spec (E.maps.2.1 x.val x.property)).1⟩

theorem graph (x : Obj r V) : Reads r f x.val (E.move x).val :=
  (Classical.choose_spec (E.maps.2.1 x.val x.property)).1

theorem read (x : Obj r V) {y : X} : Reads r f x.val y ↔ (E.move x).val = y :=
  ⟨fun h => Collapse.single E.maps (E.graph x) h,fun h => h ▸ E.graph x⟩

theorem preserves : Elementary (Inside r V) (Inside r W) E.move := by
  let K := Numerals.ofExists D.empty (TOP3.Critical.adjoin D.base.rows)
  intro a p
  exact TOP3.Enumerate.instanceAt K ((TOP2.mapsTo_iff ..).mp E.maps)
    E.tables a (fun j => E.move (a j)) (fun j => E.graph (a j)) p

theorem map : Collapse.TVMap (Inside r V) (Inside r W) E.move :=
  E.preserves.asTV ⟨D.omega,D.ordinalBelow E.src.1 E.left E.large⟩

include E in
theorem source : TOP2.RankBound r V := D.bound E.src E.left
include E in
theorem target : TOP2.RankBound r W := D.bound E.tgt E.right

theorem ordinal (a : Obj r V) (ord : Ordinal r a.val) : Ordinal r (E.move a).val := by
  let v := fun _ : Nat => a
  have p := E.preserves v (B.EmbeddingFormula.ordinal (0 : Fin 1)).body
  rw [TOP2.holds_ordinal,TOP2.holds_ordinal] at p
  exact (absOrd E.target.closed _).mp (p.mp ((absOrd E.source.closed a).mpr ord))

#print axioms map
end RankEmbedding
end LTF.CHOICE
