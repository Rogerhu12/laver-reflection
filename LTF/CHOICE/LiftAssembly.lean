import LTF.CHOICE.LiftDecode

/-! Separation for the legality gate and the final graph. The new
coordinates are written only on the ground support. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}

variable {P Q : Poset r} {D : Network P} {π : Projection P.order Q.order}
  {tail old q : X}

namespace Network

def withGate (D : Network P) (g : X) : Network P := { D with gate := g }

theorem setGate (s : Sets r) (D : Network P) (tail : X)
    {legal : X → X → Prop} (d : Formula r legal) :
    ∃ g, ∀ i p, Reads r g i p ↔ r i tail ∧ D.Member i p ∧ legal i p := by
  obtain ⟨t,m,cl⟩ := s.rows.cover D.bases
  have small {i p : X} (a : D.Member i p) : r p t := by
    obtain ⟨b,⟨z,k,u,v,_,h,e⟩,a⟩ := a
    have bnd := cl _ (cl _ (cl _ m _ k) _ ((e v).mpr (.inr rfl))) _ ((h b).mpr (.inr rfl))
    exact cl _ bnd _ a
  have dp : Formula r (fun i p => D.Member i p ∧ legal i p) := by
    intro Δ instScope i p x y
    exact .both (D.memberFormula x y) (d x y)
  obtain ⟨g,_,e⟩ := s.pack (P := fun i p => D.Member i p ∧ legal i p) dp tail t
  refine ⟨g,?_⟩
  intro i p
  apply (e i p).trans
  exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,small a.2.1,a.2⟩⟩

theorem liftGate {legal : X → X → Prop}
    (h : Stage D i π) (l : r i tail)
    (stable : ∀ p q : Q.Cond, Q.order.le q p → legal i p.val → legal i q.val)
    (g : ∀ j x, Reads r c j x ↔ r j tail ∧ D.Member j x ∧ legal j x) :
    Stage (D.withGate c) i π := by
  refine ⟨h.base,h.order,h.cut,?_⟩
  intro p q e m
  exact (g _ _).mpr ⟨l,(h.member _).mpr q.property,stable p q e ((g _ _).mp m).2.2⟩

end Network

/-- The old condition has no stored coordinates in the new interval. -/
def Apart (r : X → X → Prop) (old tail : X) :=
  ∀ i, r i tail → ∀ v, ¬ Reads r old i v

def Assembled (D : Network P) (old tail q : X) :=
  ∃ u f, Support P D.image tail u ∧ Packet r D.Merge u f ∧
    (∀ z, r z q ↔ r z old ∨ r z f) ∧
    ∀ i v, Reads r q i v ↔ Reads r old i v ∨ Reads r f i v

theorem assemble (s : Sets r) (D : Network P) (old tail : X) :
    ∃ q, Assembled D old tail q := by
  obtain ⟨u,m⟩ := supportExists P s.sep D.image tail
  obtain ⟨f,e⟩ := D.pack s u
  obtain ⟨q,x,y⟩ := joinReads s.rows old f
  exact ⟨q,u,f,m,e,x,y⟩

namespace Assembled

theorem keep (a : Assembled D old tail q) (off : ¬ r i tail) :
    Reads r q i v ↔ Reads r old i v := by
  obtain ⟨u,f,s,e,_,h⟩ := a
  apply (h i v).trans
  exact ⟨fun z => z.resolve_right (fun m => off ((s i).mp (e.2.2 i v m).1).1),Or.inl⟩

theorem entry (a : Assembled D old tail q) (empty : Apart r old tail) (l : r i tail)
    (m : Reads r q i v) : Needed P D.image i ∧ ExactName r D.Merge i v := by
  obtain ⟨u,f,s,e,_,h⟩ := a
  have k := e.2.2 i v (((h i v).mp m).resolve_left (empty i l v))
  exact ⟨((s i).mp k.1).2,k.2⟩

theorem domain (a : Assembled D old tail q) (empty : Apart r old tail) (l : r i tail) :
    (∃ v, Reads r q i v) ↔ Needed P D.image i := by
  constructor
  · rintro ⟨v,h⟩
    exact (a.entry empty l h).1
  intro b
  obtain ⟨u,f,s,e,_,h⟩ := a
  obtain ⟨v,g⟩ := e.2.1 i ((s i).mpr ⟨l,b⟩)
  exact ⟨v,(h _ _).mpr (.inr g)⟩

theorem decode (a : Assembled D old tail q) (s : Rows r)
    (empty : Apart r old tail) (l : r i tail) (b : Stage D i π)
    (m : Reads r q i v) (p : Q.Cond) (x : X) :
    Q.Active v p.val x ↔ Reads r D.gate i p.val ∧
    ∃ n, D.Offers (π.down p).val i n ∧ Q.Active n p.val x := by
  obtain ⟨u,f,_,e,_,h⟩ := a
  exact b.decode s e (((h _ _).mp m).resolve_left (empty i l v)) p x

theorem single (a : Assembled D old tail q) (s : Sets r) (empty : Apart r old tail)
    (base : ∀ i x y, Reads r old i x → Reads r old i y → x = y)
    (x : Reads r q i v) (y : Reads r q i b) : v = b := by
  by_cases l : r i tail
  · exact ExactName.unique s (a.entry empty l x).2 (a.entry empty l y).2
  exact base i v b ((a.keep l).mp x) ((a.keep l).mp y)

end Assembled
#print axioms Network.setGate
#print axioms Assembled.decode
end LTF.CHOICE.Lift
