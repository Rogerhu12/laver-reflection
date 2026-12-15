import LTF.CHOICE.LiftSingle

/-! The same successor computation inside a longer iteration. -/
namespace LTF.CHOICE.Lift.Iteration.Segment
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s u μ : X}
  {B : Segment D A levels f t L} {N : Network P} {S : Base r}
  {a b : Sites r D.tail}
namespace Frame
variable (F : B.Frame N s) (limits : ∀ c, r c D.direct → Limit r c)
  {d k l pool ν : X}

namespace RowAt
variable {F} (v : F.RowAt a d k l pool)
include v

theorem before (next : Next r a.val b.val) (ab : r a.val b.val) :
    Final (F.between limits ab) d k l pool a.val where
  one x := ((F.rest b).extra x).2.2 _ a.property
  old x := v.old (F.padAt limits b x)
  add := by
    intro p n h
    obtain ⟨x,k,m⟩ := v.write limits p n h
    exact ⟨F.toFamily.cut b x,(F.trimTwice limits ab x).trans k,
      (F.toFamily.trimmed b x).read.mpr ⟨ab,m⟩⟩
  splice := by
    intro x p _ n
    let z := (F.starter limits).swap a (F.padAt limits b x) p
    apply ((F.toFamily.trimmed b z).read (k := a.val) (n := n)).trans
    apply (and_iff_right ab).trans
    exact ((F.starter limits).swapped a (F.padAt limits b x) p).2 _ a.property (B.sets.irrefl _) n
  order := by
    intro x y
    let h := F.starter limits
    have order := F.prefixOrder b (h.pad b x) (h.pad b y)
    rw [h.cutPad,h.cutPad] at order
    constructor
    · intro m
      exact ⟨(F.between limits ab).mono m,(order.mp m).2 a ab⟩
    rintro ⟨m,k⟩
    have z := (F.prefixOrder a (F.padAt limits b x) (F.padAt limits b y)).mp m
    refine order.mpr ⟨z.1,?_⟩
    intro j l
    rcases (next _).mp l with e|e
    · exact z.2 j e
    have eq : j = a := Subtype.ext e
    subst j
    intro H C
    exact k C

end RowAt
end Frame
#print axioms Frame.RowAt.before
end LTF.CHOICE.Lift.Iteration.Segment
