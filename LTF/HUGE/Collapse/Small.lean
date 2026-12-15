import LTF.HUGE.Collapse.Initial

/-! A definition of the regular strong limit property using only maps of
sets. In particular, it is a formula to which internal induction applies. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

def Injects (r : X → X → Prop) (f : X) :=
  ∀ i j y, Reads r f i y → Reads r f j y → i = j

def Small (r : X → X → Prop) (t A : X) :=
  ¬ ∃ f, MapsTo r f t A ∧ Injects r f

def Regular (r : X → X → Prop) (k : X) :=
  ∀ a, r a k → ∀ f, MapsTo r f a k → ∃ b, r b k ∧ ∀ i y, Reads r f i y → r y b

def Strong (r : X → X → Prop) (k : X) :=
  ∀ a, r a k → ∀ P, (∀ x, r x P → Sub r x a) → Small r k P

def Good (r : X → X → Prop) (k : X) := Regular r k ∧ Strong r k

theorem injectsDef : D1 r (Injects r) := by
  intro Γ sc f h
  unfold Injects
  apply TypedPure.all
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (.reads (.wk (.wk (.wk h))) (.wk (.wk .top)) .top)
    (.imp (.reads (.wk (.wk (.wk h))) (.wk .top) .top) (.eq (.wk (.wk .top)) (.wk .top)))

theorem smallDef : D2 r (Small r) := by
  intro Γ sc t A a b
  unfold Small
  apply TypedPure.neg
  apply TypedPure.ex
  exact .both (pMap .top (.wk a) (.wk b)) (injectsDef .top)

theorem regularDef : D1 r (Regular r) := by
  intro Γ sc k h
  unfold Regular
  apply TypedPure.all
  apply TypedPure.imp (.mem .top (.wk h))
  apply TypedPure.all
  apply TypedPure.imp (pMap .top (.wk .top) (.wk (.wk h)))
  apply TypedPure.ex
  apply TypedPure.both (.mem .top (.wk (.wk (.wk h))))
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (.reads (.wk (.wk (.wk .top))) (.wk .top) .top)
    (.mem .top (.wk (.wk .top)))

theorem strongDef : D1 r (Strong r) := by
  intro Γ sc k h
  unfold Strong
  apply TypedPure.all
  apply TypedPure.imp (.mem .top (.wk h))
  apply TypedPure.all
  apply TypedPure.imp
  · apply TypedPure.all
    exact .imp (.mem .top (.wk .top)) (pSub .top (.wk (.wk .top)))
  exact smallDef (.wk (.wk h)) .top

theorem goodDef : D1 r (Good r) := fun v => .both (regularDef v) (strongDef v)

theorem Regular.limit (p : Regular r k) (Z : Kit r) (ord : Ordinal r k) (h : r a k)
    (ne : ∃ i, r i a) : Limit r k := by
  refine ⟨ord,fun e => e a h,?_⟩
  intro i l
  have d : D2 r (fun _ y => y = i) := fun _ v => .eq v (par i)
  obtain ⟨f,m,n⟩ := Z.select a k (R := fun _ y => y = i) d (fun _ _ => ⟨i,l,rfl⟩)
  obtain ⟨b,u,w⟩ := p a h f m
  obtain ⟨x,s⟩ := ne
  obtain ⟨y,e,_⟩ := read m s
  have t := n x y e
  subst y
  exact ⟨b,u,w x i e⟩

namespace Seed
variable (S : Seed r I U k t)
include S

theorem decisions (b : X) {P : X → X → Prop} (p : D2 r P) :
    ∃ A, Sub r A b ∧ ∀ i, r i b → Large r U (fun x => r i A ↔ P i x) := by
  obtain ⟨A,m⟩ := S.Z.cut b (P := fun i => Large r U (P i)) (fun v => p.event U v)
  refine ⟨A,fun i h => ((m i).mp h).1,?_⟩
  intro i h
  rcases S.either (p.left i) with a|a
  · exact a.mono (fun _ j => ⟨fun _ => j,fun _ => (m i).mpr ⟨h,a⟩⟩)
  have n : ¬ r i A := fun w =>
    a.clash ((m i).mp w).2 S.F (fun _ _ f y => f y)
  exact a.mono (fun _ v => ⟨fun w => False.elim (n w),fun j => False.elim (v j)⟩)

theorem agreeSmall (l : r b k) {P : X → X → Prop} (p : D2 r P) :
    ∃ A, Sub r A b ∧ Large r U (fun x => ∀ i, r i b → (r i A ↔ P i x)) := by
  obtain ⟨A,s,m⟩ := S.decisions b p
  have q : D2 r (fun i x => r i A ↔ P i x) := fun a c => .iff' (.mem a (par A)) (p a c)
  exact ⟨A,s,S.small (P := fun i x => r i A ↔ P i x) l q m⟩

theorem regular (p : Drops r U k) : Regular r k := by
  intro a h f m
  let P := fun i x => ∀ y, Reads r f i y → r y x
  have d : D2 r P := by
    intro Γ sc i x v w
    unfold P
    apply TypedPure.all
    exact .imp (.reads (par f) (.wk v) .top) (.mem .top (.wk w))
  have q : ∀ i, r i a → Large r U (P i) := by
    intro i l
    obtain ⟨y,e,s⟩ := read m l
    apply (S.point (S.top.1 k S.low y s)).mono
    intro x t z g
    exact (unique m e g) ▸ t
  obtain ⟨x,_,u,b,v,w⟩ := ((S.small h d q).both p S.F).witness S.F
  exact ⟨b,v,fun i y e => (w y).mpr ⟨u i (key m e) y e,value m e⟩⟩

theorem strong (p : Drops r U k) : Strong r k := by
  rintro a h P bound ⟨f,m,j⟩
  let Q := fun i x => ∃ d y, Cut r k x d ∧ Reads r f d y ∧ r i y
  have q : D2 r Q := by
    intro Γ sc i x v w
    unfold Q
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (cutDef (.wk (.wk w)) (.wk .top))
      (.both (.reads (par f) (.wk .top) .top) (.mem (.wk (.wk v)) .top))
  obtain ⟨A,s,g⟩ := S.agreeSmall h q
  have const : Large r U (fun x => ∃ d, r d k ∧ Cut r k x d ∧ Reads r f d A) := by
    apply (g.both p S.F).mono
    rintro x ⟨w,d,l,c⟩
    obtain ⟨y,e,n⟩ := read m l
    have eq : y = A := by
      apply S.Z.ext
      intro i
      constructor
      · intro t
        exact (w i (bound y n i t)).mpr ⟨d,y,c,e,t⟩
      intro t
      obtain ⟨b,z,u,v,o⟩ := (w i (s i t)).mp t
      have eqb := u.eq c S.Z
      subst b
      exact (unique m v e) ▸ o
    exact ⟨d,l,c,eq ▸ e⟩
  obtain ⟨_,_,d,l,_,e⟩ := const.witness S.F
  obtain ⟨x,_,⟨b,_,u,v⟩,c,_,n,w⟩ := (const.both (S.above p l) S.F).witness S.F
  have eb := j d b A e v
  have ec := n.eq u S.Z
  subst d c
  exact S.Z.ir b w

theorem good (p : Drops r U k) : Good r k := ⟨S.regular p,S.strong p⟩

end Seed
#print axioms Seed.good
end LTF.HUGE.Standard.Collapse
