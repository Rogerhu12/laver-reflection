import LTF.HUGE.Seed.Entry
import LTF.HUGE.Seed.Bounds

/-! A map between bounded sets is detected entirely by bounded quantification. The domain condition also rules out junk members. -/
namespace LTF.HUGE.Standard.Seed
open G CHOICE TOP3.Separator
open B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop} {V W e : X}
variable {a b c x y z : X}
variable {E : Shift r V W e} {Γ Δ : Type}

def BoundedMap (r : X → X → Prop) (f a b : X) :=
  (∀ p, r p f → ∃ i, r i a ∧ ∃ y, r y b ∧ OP r i y p) ∧
  ∀ i, r i a → ∃ y, r y b ∧ Reads r f i y ∧ ∀ z, r z b → Reads r f i z → z = y

theorem boundedMap_iff {f : X} : BoundedMap r f a b ↔ MapsTo r f a b := by
  constructor
  · rintro ⟨g,h⟩
    have ran (i y : X) (m : Reads r f i y) : r y b := by
      obtain ⟨p,k,o⟩ := m
      obtain ⟨x,_,z,n,q⟩ := g p k
      exact (op_unique o q).2.symm ▸ n
    refine ⟨?_,?_,ran⟩
    · intro p m
      obtain ⟨i,k,y,_,q⟩ := g _ m
      exact ⟨i,y,k,q⟩
    intro i m
    obtain ⟨y,_,u,t⟩ := h i m
    exact ⟨y,u,fun z e => t z (ran i z e) e⟩
  intro h
  constructor
  · intro p m
    obtain ⟨i,y,k,o⟩ := h.1 p m
    exact ⟨i,k,y,h.2.2 _ _ ⟨p,m,o⟩,o⟩
  intro i m
  obtain ⟨y,u,t⟩ := h.2.1 i m
  exact ⟨y,h.2.2 _ _ u,u,fun z _ => t z⟩

variable {A : Ctx E Γ} {h k h' k' : Γ → X}
variable {l l' m m' n n' p p' q q' : Γ → X}
namespace Parallel

theorem maps (a : Name A h k) (b : Name A l m) (c : Name A p q) :
    Parallel A (fun t => MapsTo r (h t) (l t) (p t))
      (fun t => MapsTo r (k t) (m t) (q t)) := by
  simp only [← boundedMap_iff,BoundedMap]
  apply both
  · apply onSet a
    apply inSet b.wk
    apply inSet c.wk.wk
    exact .op Name.top.wk .top Name.top.wk.wk
  apply onSet b
  apply inSet c.wk
  apply both
  · exact .reads a.wk.wk Name.top.wk .top
  apply onSet c.wk.wk
  exact .imp (.reads a.wk.wk.wk Name.top.wk.wk .top) (.eq .top Name.top.wk)

theorem power (a : Name A h k) (b : Name A l m) :
    Parallel A (fun t => Power r (h t) (l t)) (fun t => Power r (k t) (m t)) := by
  have p : Parallel A (fun t => ∀ y, r y V → (r y (l t) ↔ G.Sub r y (h t)))
      (fun t => ∀ y, r y W → (r y (m t) ↔ G.Sub r y (k t))) := by
    apply all
    exact .iff (.mem .top b.wk) (.subset .top a.wk)
  apply p.adjust
  · exact fun _ u => ⟨fun g y => ⟨fun t => (g y (E.src.down (b.low u) t)).mp t,
      fun t => (g y (E.src.subset (a.low u) t)).mpr t⟩,fun g y _ => g y⟩
  exact fun _ u => ⟨fun g y => ⟨fun t => (g y (E.tgt.down (b.high u) t)).mp t,
    fun t => (g y (E.tgt.subset (a.high u) t)).mpr t⟩,fun g y _ => g y⟩
end Parallel

theorem Shift.mapsTo (S : Shift r V W e) {f g : X}
    (u : Reads r e f g) (h : Reads r e a b) (t : Reads r e x y) :
    MapsTo r f a x ↔ MapsTo r g b y :=
  Parallel.closed (E := S) (.maps (.param u) (.param h) (.param t))

theorem Shift.power (S : Shift r V W e) (h : Reads r e a b) (t : Reads r e x y) :
    Power r a x ↔ Power r b y :=
  Parallel.closed (E := S) (.power (.param h) (.param t))

#print axioms Shift.power
#print axioms Shift.mapsTo

end LTF.HUGE.Standard.Seed
