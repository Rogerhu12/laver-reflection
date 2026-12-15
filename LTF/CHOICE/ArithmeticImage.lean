import LTF.CHOICE.ArithmeticOps

/-! Upward preservation uses the actual graph carried by the source
witness, including every entry and every step. -/
namespace LTF.CHOICE.Arithmetic
open G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {i : X → Y}
  (J : Initial r s i) {x y z f D : X}

include J

theorem oldRead {a b : Y} (e : Reads s (i f) a b) :
    ∃ x y, i x = a ∧ i y = b ∧ Reads r f x y := by
  obtain ⟨p,m,h⟩ := e
  obtain ⟨q,rfl⟩ := J.down _ _ m
  obtain ⟨x,y,hx,hy,k⟩ := J.pair_down h
  exact ⟨x,y,hx,hy,q,(J.edge _ _).mpr m,k⟩

theorem sendFunction (h : FunctionOn r f D) : FunctionOn s (i f) (i D) := by
  constructor
  · intro p m
    obtain ⟨a,rfl⟩ := J.down _ _ m
    obtain ⟨x,hx,y,l⟩ := h.1 a ((J.edge _ _).mpr m)
    exact ⟨i x,(J.edge _ _).mp hx,i y,J.pair_up l⟩
  intro a m
  obtain ⟨x,rfl⟩ := J.down _ _ m
  obtain ⟨y,k,g⟩ := h.2 x ((J.edge _ _).mpr m)
  refine ⟨i y,J.read_up k,?_⟩
  intro v e
  obtain ⟨u,w,q,rfl,t⟩ := oldRead J e
  have eq := J.inject _ _ q
  subst u
  exact congrArg i (g _ t)

theorem sendIterate {b : X → Prop} {c : Y → Prop} {d : X → X → Prop} {e : Y → Y → Prop}
    (m : ∀ a, b a → c (i a)) (l : ∀ a v, d a v → e (i a) (i v))
    (h : Iterate r b d y z) : Iterate s c e (i y) (i z) := by
  obtain ⟨D,f,o,k,p,t,⟨a,u,w⟩,q,g⟩ := h
  refine ⟨i D,i f,i o,sendNext J k,sendFunction J p,sendEmpty J t,
    ⟨i a,m _ u,J.read_up w⟩,J.read_up q,?_⟩
  intro j mj
  obtain ⟨v,rfl⟩ := J.down _ _ mj
  obtain ⟨s',a',b',h₁,h₂,h₃,h₄⟩ := g _ ((J.edge _ _).mpr mj)
  exact ⟨i s',i a',i b',sendNext J h₁,J.read_up h₂,J.read_up h₃,l _ _ h₄⟩

theorem sendPlus (h : Plus r x y z) : Plus s (i x) (i y) (i z) :=
  sendIterate J (fun _ e => congrArg i e) (fun _ _ => sendNext J) h

theorem sendTimes (h : Times r x y z) : Times s (i x) (i y) (i z) :=
  sendIterate J (fun _ => sendEmpty J) (fun _ _ => sendPlus J) h

theorem sendPower (h : Power r x y z) : Power s (i x) (i y) (i z) :=
  sendIterate J (fun _ ⟨o,m,k⟩ => ⟨i o,sendEmpty J m,sendNext J k⟩) (fun _ _ => sendTimes J) h

#print axioms sendPower
end LTF.CHOICE.Arithmetic
