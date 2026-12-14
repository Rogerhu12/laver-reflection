import LTF.RULES.SelfInner

/-! Structural operations for masks whose binder bodies use the
self-instantiation-compatible forcing. These operations do not use
separation or completion at any assignment. -/
namespace LTF.RULES.SelfInner
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Choices)
open Free (Includes)
variable {M : Type} [Ops M] [IsPA M]
  {D : M → Prop} {W : Choices M}
  {b p s u v a d c e t : M} {P : Prop}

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

theorem merge (f : Mask D W b p s) (g : Mask D W b u v) :
    ∃ a d, Mask D W b a d ∧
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


theorem Row.keep (row : Row D W b p s c e) (more : Includes p s t u)
    (left : mark t c e → mark p c e) (right : mark u c e → mark s c e) :
    Row D W b t u c e := by
  obtain ⟨leaf,atms,bind⟩ := row
  refine ⟨leaf,?_,?_⟩
  · intro i j x y hx hy
    have a := atms i j x y hx hy
    constructor
    · intro eq
      exact ⟨fun m => (a.1 eq).1 (left m),fun m => (a.1 eq).2 (right m)⟩
    · intro eq
      exact ⟨fun m => (a.2 eq).1 (left m),fun m => (a.2 eq).2 (right m)⟩
  · intro i y eq
    constructor
    · intro pos x hx dx
      obtain ⟨v,n,r⟩ := (bind i y eq).1 (left pos) x hx dx
      exact ⟨v,n,r.mono more⟩
    · intro neg
      obtain ⟨x,dx,hx,v,n,r⟩ := (bind i y eq).2 (right neg)
      exact ⟨x,dx,hx,v,n,r.mono more⟩

theorem appendPos (f : Mask D W b p s)
    (fresh : ∀ t, Includes p s t s → Row D W b t s c e) :
    ∃ t, Mask D W b t s ∧ mark t c e := by
  obtain ⟨j,hj⟩ := Diagonal.singleton c e
  obtain ⟨t,ht⟩ := Join.combine p j
  have more : Includes p s t s := ⟨fun _ _ h => (ht ..).mpr (.inl h),fun _ _ h => h⟩
  refine ⟨t,?_,(ht ..).mpr (.inr ((hj ..).mpr ⟨rfl,rfl⟩))⟩
  intro a v hit
  by_cases g : mark j a v
  · obtain ⟨rfl,rfl⟩ := (hj ..).mp g
    exact fresh t more
  have l : mark t a v → mark p a v := fun k => ((ht ..).mp k).resolve_right g
  exact (f a v (hit.imp_left l)).keep more l id

theorem appendNeg (f : Mask D W b p s)
    (fresh : ∀ u, Includes p s p u → Row D W b p u c e) :
    ∃ u, Mask D W b p u ∧ mark u c e := by
  obtain ⟨j,hj⟩ := Diagonal.singleton c e
  obtain ⟨u,hu⟩ := Join.combine s j
  have more : Includes p s p u := ⟨fun _ _ h => h,fun _ _ h => (hu ..).mpr (.inl h)⟩
  refine ⟨u,?_,(hu ..).mpr (.inr ((hj ..).mpr ⟨rfl,rfl⟩))⟩
  intro a v hit
  by_cases g : mark j a v
  · obtain ⟨rfl,rfl⟩ := (hj ..).mp g
    exact fresh u more
  have r : mark u a v → mark s a v := fun k => ((hu ..).mp k).resolve_right g
  exact (f a v (hit.imp_right r)).keep more id r

/-- Only the actual binder equation remains to be proved at an all-node. -/
theorem allRow {i y : M}
    (yes : mark p (atom 4 i y) e → ∀ x, (lt x b ∨ W i y e x) → D x →
      ∃ v, Choice.Next e i x v ∧ Forces p s y v True)
    (no : mark s (atom 4 i y) e → ∃ x, D x ∧ W i y e x ∧
      ∃ v, Choice.Next e i x v ∧ Forces p s y v False) :
    Row D W b p s (atom 4 i y) e := by
  refine ⟨⟨i,y,.inr (.inr rfl)⟩,?_,?_⟩
  · intro a d x z _ _
    constructor
    · intro eq
      have bad : 4 = 0 := num_inj.mp (pair_inj eq).1
      omega
    · intro eq
      have bad : 4 = 1 := num_inj.mp (pair_inj eq).1
      omega
  · intro j z eq
    have names := pair_inj (pair_inj eq).2
    obtain rfl := names.1
    obtain rfl := (pair_inj names.2).1
    exact ⟨yes,no⟩


#print axioms merge
#print axioms appendPos
#print axioms appendNeg
#print axioms allRow
end LTF.RULES.SelfInner
