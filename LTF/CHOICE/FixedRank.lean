import LTF.CHOICE.Scope
import LTF.CHOICE.StageOutside

/-! The least ground rank containing a non-fixed subset cannot lie below
the first moved ordinal. The test used to take the minimum only refers
to the two set graphs, never to an outside map on the model. -/
namespace LTF.CHOICE.RankEmbedding
open G TOP3.Separator A.Model
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
  {D : TapeModel.Data M X r} {l t V W f : X} (E : RankEmbedding D l t V W f)

theorem sendsSub (x y : Obj r V) (p : Sub r x.val y.val) :
    Sub r (E.move x).val (E.move y).val := by
  intro z m
  apply Classical.byContradiction
  intro n
  let u : Obj r W := ⟨z,E.target.closed _ (E.move x).property _ m⟩
  obtain ⟨b,h,g⟩ := E.map.tv
    (fun b => Inside r W b (E.move x) ∧ ¬ Inside r W b (E.move y))
    (.both (.mem .root (.param x)) (.neg (.mem .root (.param y)))) ⟨u,m,n⟩
  exact g ((E.map.edge b y).mp (p _ ((E.map.edge b x).mpr h)))

include E in
theorem fixesSubset (x y : Obj r V) (sub : Sub r x.val y.val)
    (fy : Reads r f y.val y.val) (fixed : ∀ z, r z y.val → Reads r f z z) :
    Reads r f x.val x.val := by
  apply (E.read x).mpr
  have below := E.sendsSub x y sub
  rw [(E.read y).mp fy] at below
  have test (z : X) (m : r z y.val) : r z x.val ↔ r z (E.move x).val := by
    let u : Obj r V := ⟨z,E.source.closed _ y.property _ m⟩
    have h : r z x.val ↔ r (E.move u).val (E.move x).val := E.map.edge u x
    rwa [(E.read u).mp (fixed z m)] at h
  exact D.base.ext _ _ fun z =>
    ⟨fun h => (test z (below _ h)).mpr h,fun h => (test z (sub _ h)).mp h⟩

namespace First
variable {E} {a : Obj r V} (d : E.First a)
include d

theorem stageFixed {b : X} (k : r b a.val) :
    Reads r f (D.base.stage b) (D.base.stage b) := by
  have bl := E.src.1.1 _ d.below b k
  let i : Obj r V := ⟨b,D.ordinalBelow E.src.1 E.left bl⟩
  have h := E.level i (d.ord.down k) bl
  rwa [(E.read i).mp (d.fixed b k)] at h

theorem smallFixed (x : X) (m : r x (D.base.stage a.val)) : Reads r f x x := by
  let Bad := fun b => ∃ Y u, D.base.stage b = Y ∧ Sub r u Y ∧ ¬ Reads r f u u
  have test : TypedPure r id Bad := by
    unfold Bad
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (D.base.stageDef (.wk (.wk .root)) (.wk .top))
      (.both (Base.subPure .top (.wk .top)) (.neg (TypedPure.reads (.param f) .top .top)))
  apply Classical.byContradiction
  intro no
  obtain ⟨q,hq,g⟩ := (D.base.stageFormula a.val x).mp m
  obtain ⟨b,k,⟨_,z,rfl,h,u⟩,min⟩ :=
    D.base.toSets.least test d.ord.1 ⟨q,hq,_,x,rfl,g,no⟩
  have bl := E.src.1.1 _ d.below b k
  let y : Obj r V :=
    ⟨D.base.stage b,D.rankBelow E.src.1 E.left bl (D.base.stageAt (d.ord.down k))⟩
  let v : Obj r V := ⟨z,E.source.containSubset y.property h⟩
  apply u
  apply E.fixesSubset v y h (d.stageFixed k)
  intro c l
  apply Classical.byContradiction
  intro n
  obtain ⟨i,j,s⟩ := (D.base.stageFormula b c).mp l
  exact min i j ⟨_,c,rfl,s,n⟩

#print axioms smallFixed
end First
end LTF.CHOICE.RankEmbedding
