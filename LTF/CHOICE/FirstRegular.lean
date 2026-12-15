import LTF.CHOICE.ImageBound

/-! A putative cofinal function with small domain would be carried
to a function bounded by the old critical ordinal. Its boundedness
reflects to the original graph. -/
namespace LTF.CHOICE.RankEmbedding
open G TOP3.Separator A.Model
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
  {D : TapeModel.Data M X r} {l t V W f : X} {E : RankEmbedding D l t V W f}

namespace First
variable {a : Obj r V} (d : E.First a)
include d

theorem strong (x : X) (k : r x (D.base.stage a.val)) :
    Collapse.RegularOn r x a.val := by
  have av := D.rankBelow E.src.1 E.left d.below (D.base.stageAt d.ord)
  let u : Obj r V := ⟨x,E.source.closed _ av _ k⟩
  intro g h
  let G' : Obj r V := ⟨g,TOP2.assignmentsInStage E.src (Scheme.stageIff.mpr E.left)
    u.property a.property ((TOP2.mapsTo_iff ..).mp h)⟩
  apply (boundInside E.source.closed G' a).mp
  apply (E.map.boundedAt G' a).mpr
  apply (boundInside E.target.closed _ _).mpr
  refine ⟨a.val,d.above,?_⟩
  intro i y m
  have j := Collapse.inDomain ((E.mapsTo G' u a).mp h) m
  rw [(E.read u).mp (d.smallFixed x k)] at j
  obtain ⟨z,e,_⟩ := h.2.1 i j
  have hy := h.2.2 i z e
  let I : Obj r V := ⟨i,E.source.closed x u.property i j⟩
  let Z : Obj r V := ⟨z,E.source.closed _ a.property _ hy⟩
  have v := (E.reads G' I Z).mp e
  have ik := D.base.stageClosed d.ord _ k i j
  rw [(E.read I).mp (d.smallFixed i ik),(E.read Z).mp (d.fixed z hy)] at v
  exact Collapse.single ((E.mapsTo G' u a).mp h) v m ▸ hy

end First

variable (E : RankEmbedding D l t V W f)

theorem carriesStrong (a : Obj r V) (ord : Ordinal r a.val) (low : r a.val l)
    (strong : ∀ x, r x (D.base.stage a.val) → Collapse.RegularOn r x a.val) :
    ∀ x, r x (D.base.stage (E.move a).val) → Collapse.RegularOn r x (E.move a).val := by
  let U : Obj r V := ⟨D.base.stage a.val,D.rankBelow E.src.1 E.left low (D.base.stageAt ord)⟩
  have sends := (E.read U).mp (E.level a ord low)
  have left : ∀ x, Inside r V x U → Collapse.RegularOn (Inside r V) x a :=
    fun x m => (regularInside E.src E.left x a).mpr (strong x.val m)
  have right := (E.map.regularAbove U a).mp left
  intro x m
  rw [← sends] at m
  let y : Obj r W := ⟨x,E.target.closed _ (E.move U).property _ m⟩
  exact (regularInside E.tgt E.right y (E.move a)).mp (right y m)

theorem carriesLimit (a : Obj r V) (lim : Limit r a.val) : Limit r (E.move a).val := by
  have p := E.preserves (fun _ => a) (B.EmbeddingFormula.limit (0 : Fin 1)).body
  rw [TOP2.holds_limit,TOP2.holds_limit] at p
  have g : Limit (Inside r W) (E.move a) :=
    p.mp (TapeModel.Data.limitInside E.source.closed a lim)
  refine ⟨E.ordinal a lim.1,fun e => g.2.1 (fun z => e z.val),?_⟩
  intro x m
  obtain ⟨y,k,l⟩ := g.2.2 ⟨x,E.target.closed _ (E.move a).property _ m⟩ m
  exact ⟨y.val,k,l⟩

#print axioms First.strong
#print axioms carriesStrong
end LTF.CHOICE.RankEmbedding
