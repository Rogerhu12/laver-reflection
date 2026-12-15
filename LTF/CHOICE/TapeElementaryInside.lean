import LTF.CHOICE.TapeLanguageInside

namespace LTF.CHOICE.TapeModel.Data
open LTF.A.Model LTF.DESCENT LTF.H6 LTF.RULES
open LTF.G (Reads MapsTo OP)
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
variable (D : Data M X r)

open G Henkin.ZFData
open TOP2.RangeCut (Point Inside)
open TOP2.RangeCut.Transitive (inside_entry inside_maps inside_pair inside_double)
variable {l a b V W x y : X}

open G.Internal (Agreement Elementary)
open TOP2 (internalForms)
variable {A : X}

theorem mapsInside (cl : Closed r A) (s n V : Point r A) :
    MapsTo (Inside r A) s n V ↔ MapsTo r s.val n.val V.val := by
  rw [TOP2.mapsTo_iff,TOP2.mapsTo_iff]
  exact inside_maps cl s n V

theorem agreeInside (lim : Limit r l) (stage : RankStage r l A)
    (f n V W F S T : Point r A)
    (h : Agreement r f.val n.val V.val W.val F.val S.val T.val) :
    Agreement (Inside r A) f n V W F S T := by
  have outer := Scheme.stageIff.mpr stage
  have cl := (TOP2.rankBound lim outer).closed
  intro s g
  obtain ⟨t,u,d,k⟩ := h s.val ((mapsInside cl s n V).mp g)
  let U : Point r A := ⟨t,TOP2.assignmentsInStage lim outer n.property W.property
    ((TOP2.mapsTo_iff ..).mp u)⟩
  refine ⟨U,(mapsInside cl U n W).mpr u,?_,?_⟩
  · intro i m
    obtain ⟨x,y,a,b,e⟩ := d i.val m
    let X' : Point r A := ⟨x,(readsBelow cl (f := s) a).2⟩
    let Y : Point r A := ⟨y,(readsBelow cl (f := U) b).2⟩
    exact ⟨X',Y,(inside_entry cl s i X').mpr a,(inside_entry cl U i Y).mpr b,
      (inside_entry cl f X' Y).mpr e⟩
  intro p m
  exact (inside_entry cl S p s).trans ((k p.val m).trans (inside_entry cl T p U).symm)

theorem elementaryInside (lim : Limit r l) (stage : RankStage r l A)
    (omega f V W : Point r A) (numbers : ∀ i, r i omega.val → B.ArithGraph.InOmega r i)
    (lower : TOP2.RankBound r V.val)
    (h : Elementary r (internalForms r) omega.val f.val V.val W.val) :
    Elementary (Inside r A) (internalForms (Inside r A)) omega f V W := by
  have outer := Scheme.stageIff.mpr stage
  have bound := TOP2.rankBound lim outer
  refine ⟨(mapsInside bound.closed f V W).mpr h.1,?_⟩
  intro n m
  obtain ⟨F,S,T,g,u,v,t⟩ := h.2 n.val m
  change TOP2.Language r n.val F at g
  change TOP2.FullTable r n.val V.val F S at u
  change TOP2.FullTable r n.val W.val F T at v
  let K : Point r A := ⟨F,g.inStage (lower.generated (numbers _ m)) bound V.property⟩
  let L : Point r A := ⟨S,u.1.inStage lim outer n.property V.property K.property⟩
  let R : Point r A := ⟨T,v.1.inStage lim outer n.property W.property K.property⟩
  have d := languageDown bound n K g
  exact ⟨K,L,R,d,tableDown lim stage n V K L d u,tableDown lim stage n W K R d v,
    agreeInside lim stage f n V W K L R t⟩

theorem ordinalInside (a : Point r A) (h : Ordinal r a.val) : Ordinal (Inside r A) a :=
  ⟨fun y g z k => h.1 y.val g z.val k,
    fun y g z k u m => h.2.1 y.val g z.val k u.val m,
    fun y z g k => (h.2.2 y.val z.val g k).imp Subtype.ext id⟩

theorem criticalInside (lim : Limit r l) (stage : RankStage r l A)
    (f a m : Point r A) (h : Scheme.Critical r f.val a.val m.val) :
    Scheme.Critical (Inside r A) f a m := by
  have outer := Scheme.stageIff.mpr stage
  have b := TOP2.rankBound lim outer
  have cl := b.closed
  obtain ⟨N,u,step,graph,⟨o,x,z,e,ord,bad,fix⟩,orbit⟩ := h
  let J : Point r A := ⟨N,b.successor _ m.property _ step⟩
  let U : Point r A := ⟨u,TOP2.assignmentsInStage lim outer J.property a.property
    ((TOP2.mapsTo_iff ..).mp graph)⟩
  let O : Point r A := ⟨o,b.empty _ z⟩
  let X' : Point r A := ⟨x,(readsBelow cl (f := U) e).2⟩
  refine ⟨J,U,nextInside m J step,(mapsInside cl U J a).mpr graph,
    ⟨O,X',fun t => z t.val,(inside_entry cl U O X').mpr e,ordinalInside X' ord,
      fun t => bad ((inside_entry cl f X' X').mp t),
      fun i h => (inside_entry cl f i i).mpr (fix i.val h)⟩,?_⟩
  intro i h
  obtain ⟨j,p,q,l,k,d,v⟩ := orbit i.val h
  let I : Point r A := ⟨j,b.successor _ i.property _ l⟩
  let P : Point r A := ⟨p,(readsBelow cl (f := U) k).2⟩
  let Q : Point r A := ⟨q,(readsBelow cl (f := U) d).2⟩
  exact ⟨I,P,Q,nextInside i I l,(inside_entry cl U i P).mpr k,
    (inside_entry cl U I Q).mpr d,(inside_entry cl f P Q).mpr v⟩

#print axioms elementaryInside
#print axioms criticalInside
end LTF.CHOICE.TapeModel.Data
