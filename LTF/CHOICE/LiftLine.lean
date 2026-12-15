import LTF.CHOICE.LiftPatch

/-! The local interface at a stage at which the size name is the
canonical check name of an old ordinal. -/
namespace LTF.CHOICE.Lift.Iteration.Segment
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s d k l e j b pool β : X}
  {B : Segment D A levels f t L} {N : Network P}
  {F : B.Frame N s} {i : Sites r D.tail} {S : Base r}

structure Line (F : B.Frame N s) (i : Sites r D.tail) (S : Base r)
    (d k l pool : X) : Prop where
  params : Params A r i.val ((F.side i).checkName S d) k l
  names : ∀ u, Reads r levels i.val u ↔ u = pool

namespace Line
variable (a : Line F i S d k l pool)
include a

theorem usable {v : X} : D.names f i.val v ↔ Usable S (F.side i) d k l pool v :=
  B.recipe.label (F.reports i) a.params a.names

theorem old (lim : ∀ {H : (F.side i).Cond → Prop} (C : (F.side i).Context H),
      Collapse.Regular C.mem (C.check S d)) (empty : ∀ z, ¬ r z e) (p : L.Cond)
    (n : X) (h : Stock.Default r e p.val i.val n) : Usable S (F.side i) d k l pool n := by
  rcases h with m|⟨eq,_⟩
  · exact a.usable.mp (((B.good p).2.2 _ _ i.property m).2)
  subst n
  refine ⟨fun z m => (empty z m).elim,?_⟩
  intro H C
  have no (x : C.Universe) (m : C.mem x (C.eval e)) : False := by
    obtain ⟨_,_,_,⟨z,k,_⟩,_⟩ := (C.entries _ _).mp m
    exact empty z k
  refine ⟨fun x m => (no x m).elim,?_,?_⟩
  · rintro _ _ _ ⟨y,m,_⟩ _
    exact (no y m).elim
  intro _ _
  have hit : ∃ x, C.mem x (C.check S d) := Classical.byContradiction
    (fun n => (lim C).limit.2.1 (fun x m => n ⟨x,m⟩))
  obtain ⟨x,m⟩ := hit
  refine ⟨x,m,?_⟩
  rintro _ _ _ ⟨_,y,m',_⟩
  exact (no y m').elim

theorem patchGood (limits : ∀ c, r c D.direct → Limit r c) (p : L.Cond)
    {m y : X} (u : Usable S (F.side i) d k l pool m) (h : Patch r i.val m p.val y) :
    D.Good t f y := by
  refine ⟨⟨_,(B.head p).property,h.extra (B.extra p) i.property (B.geo.apart (B.head p))⟩,
    fun c l => h.bounded ((B.good p).2.1 c l) (limits c l),?_⟩
  intro j n l k
  by_cases b : j = i.val
  · subst j
    rw [h.one k]
    exact ⟨F.all _ i.property,a.usable.mpr u⟩
  exact (B.good p).2.2 j n l ((h.other b).mp k)

end Line
#print axioms Line.patchGood
end LTF.CHOICE.Lift.Iteration.Segment
