import LTF.CHOICE.Scope
import LTF.CHOICE.LiftMove

/-! If the projected extension has an injection between two ground
sets, so does the larger extension. Separation rebuilds the graph
with the larger context's own check names as endpoints. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P Q : Poset r} {π : Projection P.order Q.order} {H : Q.Cond → Prop}
  {S : Base r} {cut : X}

theorem injection (S : Base r) (e : Stored π cut) (C : Q.Context H)
    (B : P.Context (π.project H)) {v : B.Universe}
    (h : Injects B.mem v (B.check S b) (B.check S c)) :
    ∃ f, Injects C.mem f (C.check S b) (C.check S c) := by
  obtain ⟨u,g⟩ := move S e C B v b c
  have dp : Formula C.mem (Reads C.mem u) := by
    intro Δ instScope x y hx hy
    exact TypedPure.reads (.param u) hx hy
  have total (z : C.Universe) (m : C.mem z (C.check S b)) :
      ∃ y, C.mem y (C.check S c) ∧ Reads C.mem u z y := by
    obtain ⟨x,mx,rfl⟩ := (C.checkTrace S b z).mp m
    obtain ⟨w,k,_⟩ := h.1.2.1 _ (((B.initial S).edge _ _).mp mx)
    obtain ⟨y,my,rfl⟩ := (B.checkTrace S c w).mp (h.1.2.2 _ _ k)
    exact ⟨_,((C.initial S).edge _ _).mp my,(g x y mx my).mpr k⟩
  have one (z : C.Universe) (m : C.mem z (C.check S b)) (u' v' : C.Universe)
      (l : C.mem u' (C.check S c)) (k : C.mem v' (C.check S c))
      (a : Reads C.mem u z u') (d : Reads C.mem u z v') : u' = v' := by
    obtain ⟨x,mx,rfl⟩ := (C.checkTrace S b z).mp m
    obtain ⟨i,mi,rfl⟩ := (C.checkTrace S c u').mp l
    obtain ⟨j,mj,rfl⟩ := (C.checkTrace S c v').mp k
    exact congrArg (C.check S) (B.checkInject S i j
      (Collapse.single h.1 ((g x i mx mi).mp a) ((g x j mx mj).mp d)))
  obtain ⟨f,t,l⟩ := (Poset.sets C S.toSets).collect dp total one
  refine ⟨f,t,?_⟩
  intro x y z a d
  obtain ⟨mx,mz,a'⟩ := (l x z).mp a
  obtain ⟨my,_,d'⟩ := (l y z).mp d
  obtain ⟨i,mi,rfl⟩ := (C.checkTrace S b x).mp mx
  obtain ⟨j,mj,rfl⟩ := (C.checkTrace S b y).mp my
  obtain ⟨k,mk,rfl⟩ := (C.checkTrace S c z).mp mz
  exact congrArg (C.check S) (B.checkInject S i j
    (h.2 _ _ _ ((g i k mi mk).mp a') ((g j k mj mk).mp d')))

def Counted (S : Base r) (P : Poset r) (b β : X) :=
  ∀ {G : P.Cond → Prop} (B : P.Context G),
    ∃ c f, r c β ∧ Injects B.mem f (B.check S b) (B.check S c)

theorem Counted.above {β d : X} {D : Network P}
    (h : Counted S P b β) (a : Route D i π) (C : Q.Context H)
    (large : ∀ x, r x β → C.mem (C.check S x) (C.eval d)) :
    ∃ z f, C.mem z (C.eval d) ∧ Injects C.mem f (C.check S b) z := by
  obtain ⟨cut,e⟩ := a.stored S.toSets
  let B : P.Context (π.project H) := ⟨S.rows,S.sep,groundProject C.gen S.sep e⟩
  obtain ⟨c,v,l,g⟩ := h B
  obtain ⟨f,k⟩ := injection S e C B g
  exact ⟨_,f,large c l,k⟩

#print axioms injection
#print axioms Counted.above
end LTF.CHOICE.Lift
