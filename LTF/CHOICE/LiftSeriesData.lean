import LTF.CHOICE.LiftStep

/-! An internal series of forcings. Four ordinary families of ground
objects provide carriers, orders, projection graphs and image graphs.
The predicate asserting a master condition only needs those objects. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.A.Model LTF.RULES LTF.DESCENT
variable {M X : Type} [Ops M] [IsPA M] {w : World M X}

structure Series (w : World M X) where
  pos : M → Poset w.mem
  link : ∀ i, Projection (pos i).order (pos (S i)).order
  image : ∀ i, (pos i).Cond → (pos (S i)).Cond
  cuts : M → X
  maps : M → X
  down : ∀ i, Stored (link i) (cuts i)
  acts : ∀ i (p : (pos i).Cond) y, Reads w.mem (maps i) p.val y ↔ (image i p).val = y

namespace Series
variable (U : Series w)

def Master (i : M) := ∃ q, Aligned (U.link i) (U.image i) q

def Holds (i : M) :=
  ∃ q, w.mem q (U.pos (S i)).base ∧ ∀ t p,
    w.mem t (U.pos (S i)).base → w.mem p (U.pos i).base →
    Reads w.mem (U.pos (S i)).graph t q →
    (∃ x, Reads w.mem (U.cuts i) t x ∧ Reads w.mem (U.pos i).graph x p) →
    ∀ u, w.mem u (U.pos (S i)).base → Reads w.mem (U.pos (S i)).graph u t →
      ∃ v, w.mem v (U.pos (S i)).base ∧ Reads w.mem (U.pos (S i)).graph v u ∧
        ∃ z, Reads w.mem (U.maps i) p z ∧ Reads w.mem (U.pos (S i)).graph v z

theorem holds (i : M) : U.Master i ↔ U.Holds i := by
  constructor
  · rintro ⟨q,h⟩
    refine ⟨q.val,q.property,?_⟩
    rintro t p a b l ⟨x,d,e⟩ u m k
    rw [← (U.down i ⟨t,a⟩ x).mp d] at e
    obtain ⟨v,f,g⟩ := h ⟨t,a⟩ ⟨p,b⟩ l e ⟨u,m⟩ k
    exact ⟨v.val,v.property,f,_,(U.acts i ⟨p,b⟩ _).mpr rfl,g⟩
  rintro ⟨q,m,h⟩
  refine ⟨⟨q,m⟩,?_⟩
  intro t p l k u a
  obtain ⟨v,f,g,z,b,c⟩ := h t.val p.val t.property p.property l
    ⟨_,(U.down i t _).mpr rfl,k⟩ u.val u.property a
  rw [← (U.acts i p z).mp b] at c
  exact ⟨⟨v,f⟩,g,c⟩

end Series
#print axioms Series.holds
end LTF.CHOICE.Lift
