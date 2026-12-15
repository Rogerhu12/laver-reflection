import LTF.HUGE.Set.Coding
import LTF.HUGE.Set.Embedding
import LTF.HUGE.Set.Measure

/-! At standard formula instances use the actual internal agreement
witness of the embedding. The map on subtypes is only an external
view of the single internal graph e. -/
namespace LTF.HUGE.Standard.Seed
open G CHOICE TOP3.Separator
open B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop} {V W e : X}
variable {a b c d f g i j k l m n p q s t u v w x y z : X}

structure Boundary (r : X → X → Prop) (V : X) : Prop where
  bound : TOP2.RankBound r V
  sets : ZFC r
  level : ∃ l, Limit r l ∧ RankStage r l V

namespace Boundary
variable (A : Boundary r V)
include A in
theorem down (h : r a V) (k : r b a) : r b V :=
  A.bound.closed a h b k

theorem ordinal (Z : ZFC r) (ol : Ordinal r l) (st : RankStage r l V)
    (m : r a l) : r a V := by
  let R := Z.base l
  rw [R.stageEq ol st, R.memStage ol, R.rankOrdinal (ol.down m)]
  exact m
end Boundary

structure Shift (r : X → X → Prop) (V W e : X) : Prop where
  src : Boundary r V
  tgt : Boundary r W
  maps : MapsTo r e V W
  tables : TOP3.Enumerate.Tables r e V W

namespace Shift
variable (E : Shift r V W e)

theorem ofInternal (Z : ZFC r) (hl : Limit r l) (hm : Limit r m)
    (v : RankStage r l V) (u : RankStage r m W)
    (omega : ∀ n, r n w ↔ InOmega r n)
    (h : Internal.Elementary r (TOP2.internalForms r) w e V W) : Shift r V W e := by
  refine ⟨⟨TOP2.rankBound hl (stageOf v),Z,l,hl,v⟩,⟨TOP2.rankBound hm (stageOf u),Z,m,hm,u⟩,h.1,?_⟩
  intro n hn
  obtain ⟨F,S,T,a,b,c,d⟩ := h.2 n ((omega n).mpr hn)
  exact ⟨F,S,T,a,b,c,(TOP2.agreement_iff ..).mp d⟩

noncomputable def move (x : Obj r V) : Obj r W :=
  ⟨Classical.choose (E.maps.2.1 x.val x.property),E.maps.2.2 _ _
    (Classical.choose_spec (E.maps.2.1 x.val x.property)).1⟩

theorem graph (x : Obj r V) : Reads r e x.val (E.move x).val :=
  (Classical.choose_spec (E.maps.2.1 x.val x.property)).1

theorem read (x : Obj r V) : Reads r e x.val y ↔ (E.move x).val = y :=
  ⟨fun h => Collapse.single E.maps (E.graph x) h,fun h => h ▸ E.graph x⟩

theorem preserves : CHOICE.Elementary (Inside r V) (Inside r W) E.move := by
  let K := Numerals.ofExists (E.src.sets.ground V).empty
    (TOP3.Critical.adjoin (E.src.sets.base V).rows)
  intro a p
  exact TOP3.Enumerate.instanceAt K ((TOP2.mapsTo_iff ..).mp E.maps)
    E.tables a (fun j => E.move (a j)) (fun j => E.graph (a j)) p

theorem tv : UseTV (Inside r W) E.move := by
  obtain ⟨x,h⟩ := (E.src.sets.ground V).empty
  exact E.preserves.tv ⟨x,E.src.bound.empty x h⟩

include E
theorem dom (h : Reads r e a b) : r a V := Collapse.inDomain E.maps h
theorem ran (h : Reads r e a b) : r b W := E.maps.2.2 _ _ h
theorem unique (h : Reads r e a b) (k : Reads r e a c) : b = c :=
  Collapse.single E.maps h k
theorem total (m : r a V) : ∃ b, Reads r e a b :=
  ⟨_,E.graph ⟨a,m⟩⟩

theorem edge (h : Reads r e a b) (k : Reads r e c d) : r a c ↔ r b d := by
  rw [← (E.read ⟨a,E.dom h⟩).mp h,← (E.read ⟨c,E.dom k⟩).mp k]
  exact E.preserves.mem ⟨a,E.dom h⟩ ⟨c,E.dom k⟩

theorem inj (h : Reads r e a b) (k : Reads r e c b) : a = c := by
  have q : E.move ⟨a,E.dom h⟩ = E.move ⟨c,E.dom k⟩ :=
    Subtype.ext (((E.read ⟨a,E.dom h⟩).mp h).trans ((E.read ⟨c,E.dom k⟩).mp k).symm)
  exact congrArg Subtype.val ((E.preserves.eq _ _).mpr q)

#print axioms tv
#print axioms edge
end Shift
end LTF.HUGE.Standard.Seed
