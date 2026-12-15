import LTF.CHOICE.LiftNetwork

/-! The exact active entries of the canonical coordinate name.
All comparisons of filters have been replaced by comparisons of
prefix conditions. No arbitrary witness names are selected. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}

variable {P Q : Poset r} {D : Network P} {π : Projection P.order Q.order}

/-- Reading the stored forcing data at one stage. The gate is open
under strengthening, for instance when it records forced legality. -/
structure Stage (D : Network P) (i : X) (π : Projection P.order Q.order) : Prop where
  base : ∀ b, Reads r D.bases i b ↔ b = Q.base
  order : ∀ b, Reads r D.orders i b ↔ b = Q.graph
  cut : ∀ p : Q.Cond, ∀ x, D.Project i p.val x ↔ (π.down p).val = x
  gate : ∀ p q : Q.Cond, Q.order.le q p → Reads r D.gate i p.val → Reads r D.gate i q.val

namespace Stage
variable (h : Stage D i π)
include h

theorem member (p : X) : D.Member i p ↔ r p Q.base := by
  constructor
  · rintro ⟨b,x,m⟩
    rw [← (h.base b).mp x]
    exact m
  exact fun m => ⟨_,(h.base _).mpr rfl,m⟩

theorem stronger (p q : X) : D.Stronger i p q ↔ Reads r Q.graph p q := by
  constructor
  · rintro ⟨b,x,m⟩
    rw [← (h.order b).mp x]
    exact m
  exact fun m => ⟨_,(h.order _).mpr rfl,m⟩

theorem live (p n a : X) : D.Live i p n a ↔ Q.Active n p a := by
  unfold Network.Live Poset.Active
  simp only [h.member,h.stronger]

theorem source (p : Q.Cond) (n : X) :
    D.Source i p.val n ↔ D.Offers (π.down p).val i n := by
  constructor
  · rintro ⟨x,b,e⟩
    rw [(h.cut p x).mp b]
    exact e
  exact fun e => ⟨_,(h.cut p _).mpr rfl,e⟩

theorem merge (p : Q.Cond) (a : X) :
    D.Merge i p.val a ↔ Reads r D.gate i p.val ∧
      ∃ n, D.Offers (π.down p).val i n ∧ Q.Active n p.val a := by
  unfold Network.Merge
  rw [h.member,and_iff_right p.property]
  simp only [h.source,h.live]

theorem stable (p q : Q.Cond) (l : Q.order.le q p)
    (m : D.Merge i p.val a) : D.Merge i q.val a := by
  obtain ⟨g,n,⟨y,z,b,c,d,e⟩,v⟩ := (h.merge p a).mp m
  have u : Reads r P.graph (π.down q).val y :=
    P.trans (π.down q).property (π.down p).property b (π.mono l) c
  exact (h.merge _ _).mpr ⟨h.gate _ _ l g,n,⟨y,z,b,u,d,e⟩,v.mono p.property ⟨q.property,l⟩⟩

theorem decode (s : Rows r) (e : Packet r D.Merge u f)
    (hit : Reads r f i c) (p : Q.Cond) (a : X) :
    Q.Active c p.val a ↔ Reads r D.gate i p.val ∧
      ∃ n, D.Offers (π.down p).val i n ∧ Q.Active n p.val a := by
  refine Iff.trans ?_ (h.merge p a)
  apply (e.2.2 _ _ hit).2.active s Q p.property
  intro q g l m
  exact h.stable ⟨q,g⟩ p l.2 m

theorem fallback (s : Rows r) (e : Packet r D.Merge u f)
    (hit : Reads r f i c) (p : Q.Cond) (off : ¬ Reads r D.gate i p.val) :
    ∀ a, ¬ Q.Active c p.val a :=
  fun a v => off ((h.decode s e hit p a).mp v).1

end Stage
#print axioms Stage.decode
end LTF.CHOICE.Lift
