import LTF.CHOICE.FirstPoint
import LTF.CHOICE.TapeRank

namespace LTF.CHOICE.RankEmbedding
open G TOP3.Separator TOP2.RangeCut.Transitive
variable {X : Type} {r : X → X → Prop} {A : X}

theorem stageOutside (h : TOP2.RankBound r A) (a V : Obj r A)
    (stage : RankStage (Inside r A) a V) : RankStage r a.val V.val := by
  obtain ⟨D,H,step,rows,total,last,law⟩ := stage
  have up : ∀ i j : Obj r A,
      Reads (Inside r A) H i j ↔ Reads r H.val i.val j.val :=
    fun i j => inside_entry h.closed H i j
  have args {i j} (e : Reads r H.val i j) : r i A ∧ r j A :=
    TapeModel.Data.readsBelow h.closed (f := H) e
  refine ⟨D.val,H.val,Arithmetic.sendNext (inclusion h.closed) step,?_,?_,
    (up _ _).mp last,?_⟩
  · intro p m
    let q : Obj r A := ⟨p,h.closed _ H.property _ m⟩
    obtain ⟨x,y,mx,code⟩ := rows q m
    exact ⟨x.val,y.val,mx,(inside_pair h.closed q x y).mp code⟩
  · intro x m
    let i : Obj r A := ⟨x,h.closed _ D.property _ m⟩
    obtain ⟨y,e,u⟩ := total i m
    refine ⟨y.val,(up i y).mp e,?_⟩
    intro z g
    let j : Obj r A := ⟨z,(args g).2⟩
    exact congrArg Subtype.val (u j ((up i j).mpr g))
  intro i B e x
  let I : Obj r A := ⟨i,(args e).1⟩
  let U : Obj r A := ⟨B,(args e).2⟩
  have rule := law I U ((up I U).mpr e)
  constructor
  · intro m
    let z : Obj r A := ⟨x,h.closed _ U.property _ m⟩
    obtain ⟨j,T,k,g,d⟩ := (rule z).mp m
    exact ⟨j.val,T.val,k,(up j T).mp g,(TapeModel.Data.subInside h.closed z T).mp d⟩
  rintro ⟨j,T,k,g,d⟩
  let J : Obj r A := ⟨j,(args g).1⟩
  let Z : Obj r A := ⟨T,(args g).2⟩
  let z : Obj r A := ⟨x,h.containSubset Z.property d⟩
  exact (rule z).mpr ⟨J,Z,k,(up J Z).mpr g,(TapeModel.Data.subInside h.closed z Z).mpr d⟩

open A.Model
variable {M : Type} [Ops M] [IsPA M] {D : TapeModel.Data M X r}
  {l t V W f : X} (E : RankEmbedding D l t V W f)

theorem sendsStage (a U : Obj r V) (stage : RankStage r a.val U.val) :
    RankStage r (E.move a).val (E.move U).val := by
  have h : RankStage (Inside r V) a U := D.rankInside E.src E.left a U stage
  let v := fun i : Nat => if i = 0 then a else U
  have k := E.preserves v (B.EmbeddingFormula.rankStage (0 : Fin 2) 1).body
  rw [H6.Rank.stageAt,H6.Rank.stageAt] at k
  exact stageOutside E.target _ _ (Scheme.stageIff.mp (k.mp (Scheme.stageIff.mpr h)))

theorem level (a : Obj r V) (ord : Ordinal r a.val) (low : r a.val l) :
    Reads r f (D.base.stage a.val) (D.base.stage (E.move a).val) := by
  let U : Obj r V := ⟨D.base.stage a.val,D.rankBelow E.src.1 E.left low (D.base.stageAt ord)⟩
  have k := E.sendsStage a U (D.base.stageAt ord)
  exact (E.read U).mpr (D.base.stageEq (E.ordinal a ord) k)

theorem reads (g x y : Obj r V) :
    Reads r g.val x.val y.val ↔ Reads r (E.move g).val (E.move x).val (E.move y).val :=
  (inside_entry E.source.closed g x y).symm.trans
    ((E.map.readsAt g x y).trans (inside_entry E.target.closed _ _ _))

theorem mapsTo (g x y : Obj r V) :
    MapsTo r g.val x.val y.val ↔ MapsTo r (E.move g).val (E.move x).val (E.move y).val := by
  have inV : MapsTo (Inside r V) g x y ↔ MapsTo r g.val x.val y.val := by
    rw [TOP2.mapsTo_iff,TOP2.mapsTo_iff]
    exact inside_maps E.source.closed g x y
  refine inV.symm.trans ((E.map.mapsAt g x y).trans ?_)
  rw [TOP2.mapsTo_iff,TOP2.mapsTo_iff]
  exact inside_maps E.target.closed _ _ _

#print axioms sendsStage
end LTF.CHOICE.RankEmbedding
