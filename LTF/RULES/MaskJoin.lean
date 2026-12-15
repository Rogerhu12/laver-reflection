import LTF.H6.Coherence

/-! The ordinary merge, retaining its exact support equations. -/
namespace LTF.RULES.MaskJoin
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
  {D : M → Prop} {W : Choice.Choices M} {b p s u v a d c e : M} {P : Prop}

private theorem assertions
    (positive : mark a c e ↔ mark p c e ∨ mark u c e)
    (negative : mark d c e ↔ mark s c e ∨ mark v c e)
    (left : mark p c e ∨ mark s c e → Free.Asserts p s c e P)
    (right : mark u c e ∨ mark v c e → Free.Asserts u v c e P) :
    Free.Asserts a d c e P := by
  constructor
  · intro yes
    exact (positive.mp yes).elim
      (fun h => (left (.inl h)).1 h) (fun h => (right (.inl h)).1 h)
  · intro no
    exact (negative.mp no).elim
      (fun h => (left (.inr h)).2 h) (fun h => (right (.inr h)).2 h)

theorem merge (f : Free.Mask D W b p s) (g : Free.Mask D W b u v) :
    ∃ a d, Free.Mask D W b a d ∧
      Free.Includes p s a d ∧ Free.Includes u v a d ∧
      (∀ c e, mark a c e ↔ mark p c e ∨ mark u c e) ∧
      (∀ c e, mark d c e ↔ mark s c e ∨ mark v c e) := by
  obtain ⟨a,positive⟩ := Join.combine p u
  obtain ⟨d,negative⟩ := Join.combine s v
  have left : Free.Includes p s a d :=
    ⟨fun _ _ h => (positive ..).mpr (.inl h),
      fun _ _ h => (negative ..).mpr (.inl h)⟩
  have right : Free.Includes u v a d :=
    ⟨fun _ _ h => (positive ..).mpr (.inr h),
      fun _ _ h => (negative ..).mpr (.inr h)⟩
  refine ⟨a,d,?_,left,right,positive,negative⟩
  intro c e own
  refine ⟨?_,?_,?_⟩
  · rcases own with yes | no
    · exact ((positive c e).mp yes).elim
        (fun h => f.leaf c e (.inl h)) (fun h => g.leaf c e (.inl h))
    · exact ((negative c e).mp no).elim
        (fun h => f.leaf c e (.inr h)) (fun h => g.leaf c e (.inr h))
  · intro i j x y hx hy
    constructor
    · intro eq
      exact assertions (positive c e) (negative c e)
        (fun h => ((f c e h).2.1 i j x y hx hy).1 eq)
        (fun h => ((g c e h).2.1 i j x y hx hy).1 eq)
    · intro eq
      exact assertions (positive c e) (negative c e)
        (fun h => ((f c e h).2.1 i j x y hx hy).2 eq)
        (fun h => ((g c e h).2.1 i j x y hx hy).2 eq)
  · intro i y eq
    constructor
    · intro yes x hx dx
      rcases (positive c e).mp yes with hit | hit
      · obtain ⟨z,next,body⟩ := ((f c e (.inl hit)).2.2 i y eq).1 hit x hx dx
        exact ⟨z,next,body.mono left⟩
      · obtain ⟨z,next,body⟩ := ((g c e (.inl hit)).2.2 i y eq).1 hit x hx dx
        exact ⟨z,next,body.mono right⟩
    · intro no
      rcases (negative c e).mp no with hit | hit
      · obtain ⟨x,dx,hx,z,next,body⟩ := ((f c e (.inr hit)).2.2 i y eq).2 hit
        exact ⟨x,dx,hx,z,next,body.mono left⟩
      · obtain ⟨x,dx,hx,z,next,body⟩ := ((g c e (.inr hit)).2.2 i y eq).2 hit
        exact ⟨x,dx,hx,z,next,body.mono right⟩

#print axioms merge
end LTF.RULES.MaskJoin
