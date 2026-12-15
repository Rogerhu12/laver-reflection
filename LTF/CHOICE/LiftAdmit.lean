import LTF.CHOICE.LiftStrong

/-! The upper forcing recognizes a graph by its restriction, its
direct-limit bounds and legality of each new coordinate. All three
checks are made on the very same graph constructed by separation. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P L : Poset r} {D : Network P} {tail : X}
  {σ : Projection P.order L.order} {j : P.Cond → L.Cond}

namespace Ladder
variable (F : Ladder D tail σ j) {q t : L.Cond} {i : Sites r tail}

variable {S : Base r} {A : Parameters X} {old : P.Cond} {y : X}

def Extra (r : X → X → Prop) (old tail y : X) :=
  (∀ z, r z old → r z y) ∧
  (∀ z, r z y → r z old ∨ ∃ i n, r i tail ∧ OP r i n z) ∧
  ∀ i, r i tail → ∀ n m, Reads r y i n → Reads r y i m → n = m

def Bounded (r : X → X → Prop) (tail y b : X) :=
  ∃ a, r a b ∧ ∀ i, r i b → r i tail → ∀ n, Reads r y i n → r i a

def Level (r : X → X → Prop) (pool base n : X) :=
  ∀ z, r z n → ∃ x p, r x pool ∧ r p base ∧ OP r x p z

def Low (g : ∀ i, F.Coordinate S A i) (y : X) :=
  ∀ (i : Sites r tail) n, Reads r y i.val n → Level r (g i).level (F.side i).base n

def Valid (g : ∀ i, F.Coordinate S A i) (y : X) :=
  ∀ (i : Sites r tail) n, Reads r y i.val n → ∀ {H : (F.side i).Cond → Prop} (C : (F.side i).Context H),
    Condition C.mem (C.eval (g i).d) (C.eval (g i).k) (C.eval (g i).w) (C.eval n)

structure Admission (g : ∀ i, F.Coordinate S A i) (direct : X → Prop) : Prop where
  apart : ∀ p : P.Cond, Apart r p.val tail
  regular : ∀ b, direct b → Ordinal r b ∧ RegularOn r P.base b
  support : ∀ b, direct b → ∀ t : L.Cond, Bounded r tail t.val b
  low : ∀ t : L.Cond, F.Low g t.val
  accept : ∀ (p : P.Cond) y, Extra r p.val tail y →
    (∀ b, direct b → Bounded r tail y b) → F.Low g y → F.Valid g y →
    ∃ q : L.Cond, q.val = y ∧ σ.down q = p

theorem extra (s : Sets r) (B : Construction D A old.val tail y)
    (e : Apart r old.val tail) : Extra r old.val tail y := by
  obtain ⟨u,f,h,k,z,_⟩ := B.join
  refine ⟨fun x a => (z x).mpr (.inl a),?_,?_⟩
  · intro x a
    rcases (z x).mp a with l|l
    · exact .inl l
    obtain ⟨i,n,m,w⟩ := k.1 _ l
    exact .inr ⟨i,n,((h i).mp m).1,w⟩
  intro i l n m a b
  exact ExactName.unique s (B.join.entry e l a).2 (B.join.entry e l b).2

variable {direct : X → Prop} {g : ∀ i, F.Coordinate S A i}

theorem bounded (d : F.Admission g direct) (B : Construction D A old.val tail y)
    (b : X) (m : direct b) : Bounded r tail y b := by
  obtain ⟨u,f,s,_,_,_⟩ := B.join
  obtain ⟨ord,reg⟩ := d.regular b m
  have small (p : X) (hp : r p P.base) :
      ∃ v, r v b ∧ ∀ i, r i b → r i tail → AtImage r (D.withGate B.checked).image p i → r i v := by
    obtain ⟨v,l,k⟩ := d.support b m (j ⟨p,hp⟩)
    refine ⟨v,l,?_⟩
    rintro i a h ⟨z,n,r',u'⟩
    rw [← (F.image ⟨p,hp⟩ z).mp r'] at u'
    exact k i a h n u'
  obtain ⟨v,l,k⟩ := s.bound S.toSets ord reg small
  refine ⟨v,l,?_⟩
  intro i a h n w
  exact k i a ((s i).mpr ⟨h,(B.join.entry (d.apart old) h w).1⟩)

theorem low (d : F.Admission g direct) (B : Construction D A old.val tail y) :
    F.Low g y := by
  intro i n h z m
  obtain ⟨p,x,⟨a,_,v,⟨_,_,u,w,k,_,l,b⟩,s,_,⟨z',e,o⟩,_⟩,f⟩ :=
    ((B.join.entry (d.apart old) i.property h).2 z).mp m
  rw [← (F.image ⟨u,k⟩ w).mp l] at b
  obtain ⟨x',p',mx,_,q⟩ := d.low (j ⟨u,k⟩) i v b z' e
  exact ⟨x,p,by rwa [(op_unique o q).1],((B.raw i.property (F.route i)).member p).mp a,f⟩

theorem valid (g : ∀ i, F.Coordinate S A i) (B : Construction D A old.val tail y)
    (e : Apart r old.val tail) : F.Valid g y := by
  intro i n h H C
  exact B.legal C e i.property (F.route i) (g i).params h ((g i).regular C)

theorem acceptGraph (d : F.Admission g direct) (p : P.Cond) :
    ∃ q : L.Cond, σ.down q = p ∧ Nonempty (Construction D A p.val tail q.val) := by
  obtain ⟨y,⟨B⟩⟩ := build S.toSets D A p.val tail
  obtain ⟨q,h,k⟩ := d.accept p y (extra (old := p) S.toSets B (d.apart p)) (F.bounded (old := p) d B)
    (F.low (old := p) d B) (F.valid (old := p) g B (d.apart p))
  subst y
  exact ⟨q,k,⟨B⟩⟩

end Ladder
#print axioms Ladder.acceptGraph
end LTF.CHOICE.Lift
