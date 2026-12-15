import LTF.CHOICE.TapeStep

namespace LTF.CHOICE.Collapse
open G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {k m : X → Y} {δ d U L : X} {B : Base r} {F : Base s}
  {P : LTF.CHOICE.Poset r} {Q : LTF.CHOICE.Poset s} {H : P.Cond → Prop} {K : Q.Cond → Prop}

theorem Restricted.lift (g : Restricted r s k m) (F : Base s)
    (I : Initial r s k) (e : Elementary r s m) (C : P.Context H) (D : Q.Context K)
    {j h : C.Universe → D.Universe} (J : Initial C.mem D.mem j)
    (old : ∀ x, j (C.eval x) = D.eval (k x)) (new : ∀ x, h (C.eval x) = D.eval (m x)) :
    Restricted C.mem D.mem j h := by
  intro A
  obtain ⟨V,cover⟩ := nameCover C A
  obtain ⟨u,step⟩ := g V
  obtain ⟨f,_,read⟩ := F.toSets.pack (readFormula s u) (k V) (m V)
  obtain ⟨z,eq⟩ := D.evalGraph F.toSets f
  refine ⟨z,?_⟩
  intro x mx w
  rw [eq]
  constructor
  · rintro ⟨a,b,p,l,rfl⟩
    obtain ⟨low,_,q⟩ := (read _ _).mp p
    obtain ⟨v,mv,rfl⟩ := (initialTrace I _ _).mp low
    have same := J.inject _ _ ((old v).trans l)
    rw [← same,new,(step v mv b).mp q]
  rintro rfl
  obtain ⟨a,ma,rfl⟩ := cover x mx
  exact ⟨k a,m a,(read _ _).mpr ⟨(I.edge a V).mp ma,(e.mem a V).mp ma,
    (step a ma _).mpr rfl⟩,(old a).symm,(new a).symm⟩

namespace Step
variable (T : Step B F δ k m)
include T

theorem lowerLiftPre (h : Carries r s k P Q) (D : Q.Context K) (C : P.Context (h.pre K))
    (l : r P.base (B.stage δ)) (g : r P.graph (B.stage δ)) :
    ∃ j n : C.Universe → D.Universe, Step (C.base B) (D.base F) (C.check B δ) j n ∧
      (∀ x, j (C.eval x) = D.eval (k x)) ∧ (∀ x, n (C.eval x) = D.eval (m x)) ∧
      (∀ x, j (C.check B x) = D.check F (k x)) ∧ (∀ x, n (C.check B x) = D.check F (m x)) := by
  have low := C.smallForcing B T.low l T.small
  have high := D.smallForcing F T.high ((T.range Q.base).mpr ⟨P.base,h.base⟩) T.strong
  have fix (p : P.Cond) := T.fixed p.val (B.stageClosed T.low.1 _ l _ p.property)
  obtain ⟨j,old,jElem,oldCheck⟩ := T.inclusion.liftExtension B F C D h.base h.graph
    (fun p v => ⟨h.send p,v,rfl⟩)
  obtain ⟨n,new,nElem,newCheck⟩ := T.move.liftExtension B F C D
    ((T.fixed _ l).trans h.base) ((T.fixed _ g).trans h.graph)
    (fun p v => ⟨h.send p,v,fix p⟩)
  have init : Initial C.mem D.mem j := by
    obtain ⟨j',I,t,_⟩ := h.inclusion B F D C
    have eq : j' = j := by
      funext a
      obtain ⟨x,rfl⟩ := C.rep a
      exact (t x).trans (old x).symm
    exact eq ▸ I
  refine ⟨j,n,⟨init,jElem,nElem,C.checkLimit B δ T.low,?_,?_,low.2.1,?_,?_,?_,
    T.graph.lift F T.initial T.move C D init old new⟩,old,new,oldCheck,newCheck⟩
  · rw [newCheck]
    exact D.checkLimit F _ T.high
  · rw [oldCheck,newCheck]
    exact ((D.initial F).edge _ _).mp T.larger
  · rw [newCheck]
    exact high.2.1
  · rw [newCheck]
    intro y
    apply (high.1 y).trans
    constructor
    · rintro ⟨z,mz,rfl⟩
      obtain ⟨x,rfl⟩ := (T.range _).mp mz
      exact ⟨_,old x⟩
    rintro ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := C.rep x
    exact ⟨k z,(T.range _).mpr ⟨z,rfl⟩,(old z).symm⟩
  intro y my
  obtain ⟨x,mx,rfl⟩ := (low.1 y).mp my
  rw [old,new,T.fixed _ mx]

theorem lowerLift (h : Carries r s k P Q) (C : P.Context H) (D : Q.Context K)
    (same : h.pre K = H) (l : r P.base (B.stage δ)) (g : r P.graph (B.stage δ)) :
    ∃ j n : C.Universe → D.Universe, Step (C.base B) (D.base F) (C.check B δ) j n ∧
      (∀ x, j (C.eval x) = D.eval (k x)) ∧ (∀ x, n (C.eval x) = D.eval (m x)) ∧
      (∀ x, j (C.check B x) = D.check F (k x)) ∧ (∀ x, n (C.check B x) = D.check F (m x)) := by
  subst H
  exact T.lowerLiftPre h D C l g

#print axioms lowerLift
end Step
end LTF.CHOICE.Collapse
