import LTF.CHOICE.LiftRiseModel

/-! For one additional coordinate there are no further support
constraints. An arbitrary bounded legal name can be attached to
any smaller prefix. -/
namespace LTF.CHOICE.Lift.Iteration.Segment
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s u μ : X}
  {B : Segment D A levels f t L} {N : Network P} {S : Base r}
  {a b : Sites r D.tail}
namespace Frame
variable (F : B.Frame N s) (limits : ∀ c, r c D.direct → Limit r c)
  {d k l pool ν : X}

structure RowAt (F : B.Frame N s) (a : Sites r D.tail) (d k l pool : X) : Prop where
  params : Params A r a.val d k l
  names : ∀ x, Reads r levels a.val x ↔ x = pool

namespace RowAt
variable {F} (v : F.RowAt a d k l pool)
include v

theorem label (n : X) : D.names f a.val n ↔ Eligible (F.side a) d k l pool n :=
  B.recipe.label (F.reports a) v.params v.names

theorem old (x : L.Cond) (n : X) (h : Reads r x.val a.val n) :
    Eligible (F.side a) d k l pool n :=
  (v.label n).mp (((B.good x).2.2 _ _ a.property h).2)

theorem write (p : (F.side a).Cond) (n : X) (h : Eligible (F.side a) d k l pool n) :
    ∃ x : L.Cond, (F.atCut limits a).down x = p ∧ Reads r x.val a.val n := by
  let x := F.padAt limits a p
  obtain ⟨y,o⟩ := patch B.sets a.val n x.val
  have good : D.Good t f y := by
    refine ⟨⟨_,(B.head x).property,o.extra (B.extra x) a.property (B.geo.apart (B.head x))⟩,
      fun c l => o.bounded ((B.good x).2.1 c l) (limits c l),?_⟩
    intro j m l k
    by_cases b : j = a.val
    · subst j
      rw [o.one k]
      exact ⟨F.all _ a.property,(v.label _).mpr h⟩
    exact (B.good x).2.2 j m l ((o.other b).mp k)
  let q : L.Cond := ⟨y,(B.last.1 _).mpr good⟩
  refine ⟨q,Subtype.ext ((F.toFamily.trimmed a q).unique B.sets ?_),o.hit B.sets⟩
  exact o.trim B.sets ((F.rest a).self a.property p)

theorem atEnd (next : Next r a.val t) :
    Final (F.atCut limits a) d k l pool a.val where
  one x := (B.extra x).2.2 _ a.property
  old := v.old
  add := v.write limits
  splice x p _ := ((F.starter limits).swapped a x p).2 _ a.property (B.sets.irrefl _)
  order := by
    intro x y
    constructor
    · intro m
      exact ⟨(F.atCut limits a).mono m,((F.orderRead x y).mp m).2 a⟩
    rintro ⟨m,k⟩
    have z := (F.prefixOrder a x y).mp m
    refine (F.orderRead _ _).mpr ⟨z.1,?_⟩
    intro j
    rcases (next _).mp (F.all _ j.property) with e|e
    · exact z.2 j e
    have eq : j = a := Subtype.ext e
    subst j
    intro H C
    exact k C

end RowAt
end Frame
#print axioms Frame.RowAt.atEnd
end LTF.CHOICE.Lift.Iteration.Segment
