import LTF.CHOICE.TapeShiftCodes

namespace LTF.CHOICE.Shift
open G TOP2
open TOP2.RangeCut (Inside Point)
open TOP2.RangeCut.Transitive (inside_entry inside_maps inside_pair inside_partial components)
open LTF.H6.Atomic (Tagged Node)
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
variable {A C l k ω e : X}

open TapeModel.Data (mapsInside tableDown languageDown)
variable {h : Point r A → Point r C} {V : Point r A}

namespace Bridge
variable (d : Bridge r A C l k ω e h V)
include d

theorem alphabet (n F : Point r A) (hn : r n.val ω) (g : Language r n.val F.val) :
    (h F).val = F.val := by
  have nat := (d.nums _).mp hn
  have low := g.inStage (d.large.generated nat) d.tgt (h V).property
  let J : Point r C := ⟨F.val,low⟩
  have moved := (language d.lift n F).mp (languageDown d.src n F g)
  have other : Language (Inside r C) (h n) J := by
    apply languageDown d.tgt
    rw [d.fix n hn]
    exact g
  apply d.base.ext
  intro p
  constructor
  · intro m
    let P : Point r C := ⟨p,d.tgt.closed _ (h F).property _ m⟩
    exact (moved.same other P).mp m
  intro m
  let P : Point r C := ⟨p,d.tgt.closed _ J.property _ m⟩
  exact (moved.same other P).mpr m

theorem shift (n F S : Point r A) (hn : r n.val ω) (g : Language r n.val F.val)
    (src : FullTable r n.val V.val F.val S.val) :
    FullTable r n.val (h V).val F.val (h S).val := by
  have localLanguage := languageDown d.src n F g
  have localTable := tableDown d.left d.source n V F S localLanguage src
  have moved := (table d.lift n V F S).mp localTable
  have lang : Language r (h n).val (h F).val := by
    rwa [d.fix n hn,d.alphabet n F hn g]
  have out := tableUp d.right d.target (h n) (h V) (h F) (h S) lang moved
  rwa [d.fix n hn,d.alphabet n F hn g] at out

theorem agreement (n F S : Point r A) (hn : r n.val ω) (g : Language r n.val F.val) :
    Internal.Agreement r e n.val V.val (h V).val F.val S.val (h S).val := by
  intro s m
  have src := Scheme.stageIff.mpr d.source
  let t : Point r A := ⟨s,assignmentsInStage d.left src n.property V.property
    ((mapsTo_iff ..).mp m)⟩
  have u := (d.moves t n V).mp m
  rw [d.fix n hn] at u
  refine ⟨(h t).val,u,?_,?_⟩
  · intro i l
    obtain ⟨x,a,_⟩ := m.2.1 i l
    have low := m.2.2 _ _ a
    let I : Point r A := ⟨i,d.src.closed _ n.property _ l⟩
    let X' : Point r A := ⟨x,d.src.closed _ V.property _ low⟩
    have k := (d.reads t I X').mp a
    have eq : (h I).val = i := d.slots hn i l I.property
    rw [eq] at k
    exact ⟨x,(h X').val,a,k,d.act X' low⟩
  intro p m
  let P : Point r A := ⟨p,d.src.closed _ F.property _ m⟩
  have k := d.reads S P t
  have eq : (h P).val = p := d.codes hn g p m P.property
  rw [eq] at k
  exact k

theorem internal : Internal.Elementary r (internalForms r) ω e V.val (h V).val := by
  refine ⟨d.map,?_⟩
  intro n m
  have nat := (d.nums _).mp m
  obtain ⟨F,g⟩ := languageOfComprehension (d.small.generated nat) d.base.sep
  obtain ⟨S,u⟩ := fullTableOfPowers g (fun {_ _} => d.base.ext _ _)
    d.base.rows d.base.power d.base.sep V.val
  let N : Point r A := ⟨n,d.src.natural nat⟩
  let K : Point r A := ⟨F,g.inStage (d.small.generated nat) d.src V.property⟩
  let T : Point r A := ⟨S,u.1.inStage d.left (Scheme.stageIff.mpr d.source)
    N.property V.property K.property⟩
  exact ⟨F,S,(h T).val,g,u,d.shift N K T m g u,d.agreement N K T m g⟩

#print axioms internal
end Bridge
end LTF.CHOICE.Shift
