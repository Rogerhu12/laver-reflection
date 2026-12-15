import LTF.CHOICE.TapeViewCodes

namespace LTF.CHOICE.Through
open G TOP2 Collapse
open LTF.H6.Atomic (Tagged Node)
variable {X Y Z : Type} {r : X → X → Prop} {s : Y → Y → Prop} {t : Z → Z → Prop}
  {i : X → Z} {j : Y → Z} {h : X → Y} {ω a b e : Z} {V : X}

namespace View
variable (d : View r s t i j h ω a b e V)
include d

theorem agreement {n F : X} (hn : t (i n) ω) (g : Language t (i n) (i F)) (S : X) :
    Internal.Agreement t e (i n) (i V) (j (h V)) (i F) (i S) (j (h S)) := by
  intro u m
  have low := d.small.limit.1.1 ω d.low _ hn
  obtain ⟨u,rfl⟩ := recover d.I d.base d.small low d.source m
  have M := mapBack d.I m
  have k := oldMap d.J ((Shift.maps d.lift u n V).mp M)
  rw [d.fix n hn] at k
  refine ⟨_,k,?_,?_⟩
  · intro z l
    obtain ⟨v,q,rfl⟩ := (initialTrace d.I _ _).mp l
    obtain ⟨x,a,_⟩ := M.2.1 v q
    have r := d.J.read_up ((Shift.entry d.lift u v x).mp a)
    rw [d.slots hn _ l v rfl] at r
    exact ⟨_,_,d.I.read_up a,r,d.act x (M.2.2 _ _ a)⟩
  intro p l
  obtain ⟨x,q,rfl⟩ := (initialTrace d.I _ _).mp l
  have r := (oldRead d.I).symm.trans ((Shift.entry d.lift S x u).trans (oldRead d.J))
  rwa [d.codes hn g _ l x rfl] at r

theorem internal {c : Z} (lim : Limit t c) (m : t c a) :
    Internal.Elementary t (internalForms t) ω e (i V) (j (h V)) := by
  refine ⟨d.map,?_⟩
  intro n hn
  have nat := (d.nums _).mp hn
  obtain ⟨n,rfl⟩ := d.I.down _ _ (d.src.natural nat)
  have small := (rankBound lim (Scheme.stageIff.mpr (d.base.stageAt lim.1))).generated nat
  obtain ⟨F,g⟩ := d.base.hasLanguage small
  have sub : t (d.base.stage c) (i V) := by
    rw [d.source]
    exact d.base.stageStep m
  obtain ⟨F,rfl⟩ := d.I.down _ _ (g.inStage small d.src sub)
  obtain ⟨S,u⟩ := d.left.hasTruth (downLanguage d.I d.left d.base g) V
  have low := d.small.limit.1.1 ω d.low _ hn
  have high : t (j (h n)) b := by
    rw [d.fix n hn]
    exact d.large.limit.1.1 a d.high _ low
  have y := upTable d.J d.right d.base d.large high d.target
    ((Shift.table d.lift n V F S).mp u)
  rw [d.fix n hn,d.alphabet hn g] at y
  exact ⟨_,_,_,g,upTable d.I d.left d.base d.small low d.source u,y,d.agreement hn g S⟩

#print axioms internal
end View
end LTF.CHOICE.Through
