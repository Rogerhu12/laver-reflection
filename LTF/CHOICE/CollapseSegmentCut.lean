import LTF.CHOICE.CollapseUpper
import LTF.CHOICE.CollapseEmbedding

/-! Every ambient subset of a set in a rank segment is again
in that segment. This supplies the slice hypothesis used by the
two-factor argument. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {i : X → Y} {d V : Y}

def SegmentAt (r : X → X → Prop) (s : Y → Y → Prop) (i : X → Y) (d : Y) :=
  Initial r s i ∧ ∃ V, RankStage s d V ∧ ∀ y, s y V ↔ ∃ x, i x = y

theorem stageSub (h : RankStage s d V) {x y : Y} (m : s x V) (sub : Sub s y x) :
    s y V := by
  obtain ⟨F,f⟩ := levels h
  obtain ⟨j,A,mj,e,t⟩ := (f.rule _ _ f.atEnd _).mp m
  exact (f.rule _ _ f.atEnd _).mpr ⟨j,A,mj,e,fun z mz => t z (sub z mz)⟩

theorem SegmentAt.cut (h : SegmentAt r s i d) (S : Sets s) (q : Y) :
    Slice r (fun z => s (i z) q) := by
  obtain ⟨I,V,v,range⟩ := h
  intro a
  obtain ⟨b,m⟩ := S.sep (fun y => s y q) (.mem .root (.param q)) (i a)
  have mb := stageSub v ((range _).mpr ⟨a,rfl⟩) (y := b) (fun z e => ((m z).mp e).1)
  obtain ⟨u,rfl⟩ := (range _).mp mb
  refine ⟨u,?_⟩
  intro x
  exact (I.edge x u).trans ((m (i x)).trans (and_congr (I.edge x a).symm Iff.rfl))

theorem SegmentAt.low (h : SegmentAt r s i d) (ord : Ordinal s d)
    (S : Sets s) {a : Y} (ma : s a d) : ∃ x, i x = a := by
  obtain ⟨_,V,v,k⟩ := h
  obtain ⟨_,f⟩ := levels v
  exact (k a).mp (f.ordinalMem S ord ma)

end LTF.CHOICE.Collapse
