import LTF.CHOICE.TapeDownBase

namespace LTF.CHOICE.TapeModel.Data
open LTF.A.Model LTF.DESCENT LTF.H6 LTF.RULES
open LTF.G (Reads MapsTo OP)
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
variable (D : Data M X r)

open G Henkin.ZFData
open TOP2.RangeCut (Point Inside)
open TOP2.RangeCut.Transitive (inside_entry inside_maps inside_pair inside_double)
variable {l a b V W x y : X}

variable {A : X}

theorem limitInside (cl : Closed r A) (x : Point r A) (h : Limit r x.val) :
    Limit (Inside r A) x := by
  refine ⟨⟨fun y g z k => h.1.1 y.val g z.val k,
    fun y g z k u m => h.1.2.1 y.val g z.val k u.val m,?_⟩,?_,?_⟩
  · intro y z g k
    exact (h.1.2.2 y.val z.val g k).imp Subtype.ext id
  · exact fun e => h.2.1 (fun z m => e ⟨z,cl _ x.property _ m⟩ m)
  intro y m
  obtain ⟨z,k,e⟩ := h.2.2 y.val m
  exact ⟨⟨z,cl _ x.property _ k⟩,k,e⟩

theorem nextInside (x y : Point r A) (h : Next r x.val y.val) :
    Next (Inside r A) x y :=
  fun z => (h z.val).trans (or_congr Iff.rfl ⟨Subtype.ext,congrArg Subtype.val⟩)

theorem readsBelow (cl : Closed r A) {f : Point r A} (h : Reads r f.val x y) :
    r x A ∧ r y A := by
  obtain ⟨p,m,k⟩ := h
  exact TOP2.RangeCut.Transitive.components cl (cl _ f.property _ m) k

include D in
theorem rankInside (lim : Limit r l) (stage : RankStage r l A)
    (a V : Point r A) (h : RankStage r a.val V.val) :
    RankStage (Inside r A) a V := by
  have outer := Scheme.stageIff.mpr stage
  have b := TOP2.rankBound lim outer
  obtain ⟨t,H,s,pairs,total,top,law⟩ := h
  let T : Point r A := ⟨t,b.successor _ a.property t s⟩
  have low : r H A := by
    obtain ⟨u,n⟩ := TOP3.Critical.adjoin D.base.rows V.val V.val
    obtain ⟨P,B,k,box,subset⟩ := TOP2.pairBoundInStage lim outer T.property
      (b.successor _ V.property u n)
    apply b.closed B k H
    apply subset
    intro p m
    obtain ⟨i,y,u,v⟩ := pairs p m
    have e : Reads r H i y := ⟨p,m,v⟩
    refine box i y u ?_ p v
    rcases (s i).mp u with small | eq
    · exact (n y).mpr (.inl ((law _ _ top y).mpr ⟨i,y,small,e,fun _ g => g⟩))
    subst i
    obtain ⟨z,_,d⟩ := total a.val u
    exact (n y).mpr (.inr ((d y e).trans (d V.val top).symm))
  let G' : Point r A := ⟨H,low⟩
  have cl := b.closed
  refine ⟨T,G',nextInside _ _ s,?_,?_,(inside_entry cl G' a V).mpr top,?_⟩
  · intro p m
    obtain ⟨i,y,u,v⟩ := pairs p.val m
    obtain ⟨g,k⟩ := TOP2.RangeCut.Transitive.components cl p.property v
    exact ⟨⟨i,g⟩,⟨y,k⟩,u,(inside_pair cl p ⟨i,g⟩ ⟨y,k⟩).mpr v⟩
  · intro i m
    obtain ⟨y,u,v⟩ := total i.val m
    let Y : Point r A := ⟨y,(readsBelow cl (f := G') u).2⟩
    exact ⟨Y,(inside_entry cl G' i Y).mpr u,fun z k =>
      Subtype.ext (v z.val ((inside_entry cl G' i z).mp k))⟩
  intro i U g x
  have e := (inside_entry cl G' i U).mp g
  apply (law i.val U.val e x.val).trans
  constructor
  · rintro ⟨j,Y,m,h,v⟩
    let J : Point r A := ⟨j,cl _ i.property _ m⟩
    let Z : Point r A := ⟨Y,(readsBelow cl (f := G') h).2⟩
    exact ⟨J,Z,m,(inside_entry cl G' J Z).mpr h,(subInside cl x Z).mpr v⟩
  rintro ⟨j,Y,m,h,v⟩
  exact ⟨j.val,Y.val,m,(inside_entry cl G' j Y).mp h,(subInside cl x Y).mp v⟩

#print axioms rankInside
end LTF.CHOICE.TapeModel.Data
