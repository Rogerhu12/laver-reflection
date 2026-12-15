import LTF.CHOICE.TapeElementaryInside
import LTF.CHOICE.TapeBaseSegment
import LTF.CHOICE.NaturalAbsolute

namespace LTF.CHOICE.TapeModel.Data
open LTF.A.Model LTF.DESCENT LTF.H6 LTF.RULES
open LTF.G (Reads MapsTo OP)
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
variable (D : Data M X r)

open G Henkin.ZFData
open TOP2.RangeCut (Point Inside)
open TOP2.RangeCut.Transitive (inside_entry inside_maps inside_pair inside_double)
variable {l a b V W x y : X}

variable (A : X) (x₀ : Point r A)

theorem absoluteNatural (lim : Limit r l) (stage : RankStage r l A)
    (reg : ∀ x, r x A → Collapse.RegularOn r x l) (large : r D.omega l) (i : Point r A) :
    Arithmetic.Natural (D.world A x₀).mem i ↔ Arithmetic.Natural r i.val := by
  have cl := (D.bound lim stage).closed
  have J : Initial (D.world A x₀).mem r Subtype.val :=
    ⟨fun _ _ => Subtype.ext,fun _ _ => Iff.rfl,fun y z e => ⟨⟨z,cl _ y.property _ e⟩,rfl⟩⟩
  obtain ⟨t,h⟩ := D.infSegment A x₀ lim stage large
  constructor
  · exact Arithmetic.sendNatural J (D.baseSegment A x₀ lim stage reg large) D.base h
  intro n
  obtain ⟨j,k,e⟩ := Arithmetic.pullNatural J h n
  exact (Subtype.ext e : j = i) ▸ k

theorem downEmbeds (lim : Limit r l) (stage : RankStage r l A)
    (reg : ∀ x, r x A → Collapse.RegularOn r x l) (large : r D.omega l)
    (m : Point r A) (h : Scheme.Below r l m.val) :
    Scheme.Embeds (D.world A x₀).mem m := by
  obtain ⟨n,o,a,b,nums,left,right,oa,ab,bl,V,W,f,src,tgt,elem,crit⟩ := h
  have cl := (D.bound lim stage).closed
  have al := lim.1.1 _ bl _ ab
  let I : Point r A := ⟨a,D.ordinalBelow lim.1 stage al⟩
  let J : Point r A := ⟨b,D.ordinalBelow lim.1 stage bl⟩
  let O : Point r A := ⟨o,cl _ I.property _ oa⟩
  let U : Point r A := ⟨V,D.rankBelow lim.1 stage al src⟩
  let T : Point r A := ⟨W,D.rankBelow lim.1 stage bl tgt⟩
  let F : Point r A := ⟨f,TOP2.assignmentsInStage lim (Scheme.stageIff.mpr stage)
    U.property T.property ((TOP2.mapsTo_iff ..).mp elem.1)⟩
  have num : ∀ i, r i O.val → B.ArithGraph.InOmega r i :=
    fun i t => (D.natural i).mp ((D.isNumber i).mpr ((nums i).mp t))
  have natural := D.absoluteNatural A x₀ lim stage reg large
  exact ⟨(natural m).mpr n,O,I,J,fun i => (nums i.val).trans (natural i).symm,
    limitInside cl I left,limitInside cl J right,oa,ab,U,T,F,
    D.rankInside lim stage I U src,D.rankInside lim stage J T tgt,
    elementaryInside lim stage O F U T num (D.bound left src) elem,
    criticalInside lim stage F I m crit⟩

#print axioms downEmbeds
end LTF.CHOICE.TapeModel.Data
