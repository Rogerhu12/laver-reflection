import LTF.H6.Coherence

/-! Insert a single leaf decision while retaining the asserted children
of every previously decided universal. -/
namespace LTF.H6.Free
open LTF.A.Model
open Diagonal (atom)
open Choice (Choices)
variable {M : Type} [Ops M] {D : M → Prop} {W : Choices M}
variable {b p s c e t u : M}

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

variable [IsPA M]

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

theorem negativeAll {i y x v : M} (dx : D x) (wx : W i y e x)
    (hv : Choice.Next e i x v) (h : Negative D W y v) :
    Negative D W (atom 4 i y) e := by
  intro b
  obtain ⟨p,s,f,bad⟩ := h b
  have safe : ¬ mark p (atom 4 i y) e := by
    intro pos
    obtain ⟨u,n,k⟩ := ((f _ _ (.inl pos)).2.2 i y rfl).1 pos x (.inr wx) dx
    obtain rfl := Choice.nextUnique hv n
    obtain ⟨t,g⟩ := complete f (S y) v
    exact (bad t g).mp ((k t g).mpr trivial)
  have fresh : ∀ u, Includes p s p u → Row D W b p u (atom 4 i y) e := by
    intro u more
    exact allRow (fun z => (safe z).elim) (fun _ => ⟨x,dx,wx,v,hv,bad.mono more⟩)
  obtain ⟨u,g,hit⟩ := appendNeg f fresh
  exact ⟨p,u,g,byNegative hit⟩

#print axioms appendPos
#print axioms appendNeg
#print axioms negativeAll
end LTF.H6.Free