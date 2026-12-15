import LTF.CHOICE.TapeRankInside

namespace LTF.CHOICE.TapeModel.Data
open LTF.A.Model LTF.DESCENT LTF.H6 LTF.RULES
open LTF.G (Reads MapsTo OP)
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
variable (D : Data M X r)

open G Henkin.ZFData
open TOP2.RangeCut (Point Inside)
open TOP2.RangeCut.Transitive (inside_entry inside_maps inside_pair inside_double)
variable {l a b V W x y : X}

open TOP2 (Language Generated FullTable)
open TOP2.RangeCut.Transitive (inside_tag inside_node inside_partial)
variable {A : X}

theorem generatedDown (cl : Closed r A) (n F : Point r A) (g : Generated r n.val F.val) :
    Generated (Inside r A) n F :=
  ⟨fun i j p e => g.1 i.val j.val p.val ⟨e.1,e.2.1,e.2.2.imp
      (inside_node cl 0 p i j).mp (inside_node cl 1 p i j).mp⟩,
    fun a p e => g.2.1 a.val p.val ⟨e.1,(inside_tag cl 2 p a).mp e.2⟩,
    fun a b p e => g.2.2.1 a.val b.val p.val
      ⟨e.1,e.2.1,(inside_node cl 3 p a b).mp e.2.2⟩,
    fun i a p e => g.2.2.2 i.val a.val p.val
      ⟨e.1,e.2.1,(inside_node cl 4 p i a).mp e.2.2⟩⟩

theorem generatedUp (b : TOP2.RankBound r A) (n F : Point r A)
    (g : Generated (Inside r A) n F) : Generated r n.val F.val := by
  have cl := b.closed
  refine ⟨?_,?_,?_,?_⟩
  · rintro i j p ⟨m,h,t⟩
    let I : Point r A := ⟨i,cl _ n.property _ m⟩
    let J : Point r A := ⟨j,cl _ n.property _ h⟩
    have low : r p A := t.elim (fun v => b.node I.property J.property v)
      (fun v => b.node I.property J.property v)
    let P : Point r A := ⟨p,low⟩
    exact g.1 I J P ⟨m,h,t.imp (inside_node cl 0 P I J).mpr (inside_node cl 1 P I J).mpr⟩
  · rintro a p ⟨m,h⟩
    let U : Point r A := ⟨a,cl _ F.property _ m⟩
    let P : Point r A := ⟨p,b.tagged U.property h⟩
    exact g.2.1 U P ⟨m,(inside_tag cl 2 P U).mpr h⟩
  · rintro a d p ⟨m,h,t⟩
    let U : Point r A := ⟨a,cl _ F.property _ m⟩
    let V : Point r A := ⟨d,cl _ F.property _ h⟩
    let P : Point r A := ⟨p,b.node U.property V.property t⟩
    exact g.2.2.1 U V P ⟨m,h,(inside_node cl 3 P U V).mpr t⟩
  rintro i a p ⟨m,h,t⟩
  let I : Point r A := ⟨i,cl _ n.property _ m⟩
  let U : Point r A := ⟨a,cl _ F.property _ h⟩
  let P : Point r A := ⟨p,b.node I.property U.property t⟩
  exact g.2.2.2 I U P ⟨m,h,(inside_node cl 4 P I U).mpr t⟩

theorem languageDown (b : TOP2.RankBound r A) (n F : Point r A)
    (h : Language r n.val F.val) : Language (Inside r A) n F :=
  ⟨generatedDown b.closed n F h.1,fun U g p => h.2 U.val (generatedUp b n U g) p.val⟩

theorem tableDown (lim : Limit r l) (stage : RankStage r l A) (n V F S : Point r A)
    (g : Language (Inside r A) n F) (h : FullTable r n.val V.val F.val S.val) :
    FullTable (Inside r A) n V F S := by
  have outer := Scheme.stageIff.mpr stage
  have cl := (TOP2.rankBound lim outer).closed
  have low := fun t => TOP2.assignmentsInStage (s := t) lim outer n.property V.property
  have part := (inside_partial cl n V F F S low).mpr h.partialCalc
  refine part.complete g.1 ?_ (fun _ m => m)
  intro w m
  obtain ⟨p,s,a,u,k⟩ := h.1 w.val m
  let P : Point r A := ⟨p,cl _ F.property _ a⟩
  let T : Point r A := ⟨s,low _ u⟩
  exact ⟨P,T,a,(inside_maps cl T n V).mpr u,(inside_pair cl w P T).mpr k⟩

#print axioms tableDown
end LTF.CHOICE.TapeModel.Data
