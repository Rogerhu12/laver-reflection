import LTF.CHOICE.CollapseSegmentCut
import LTF.CHOICE.CollapseProject

/-! A forcing belonging to the smaller segment has exactly the
same conditions. The ambient generic restricts to a generic there. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {i : X → Y}
  {Q : LTF.CHOICE.Poset r} {P : LTF.CHOICE.Poset s} {H : P.Cond → Prop}

structure Carries (r : X → X → Prop) (s : Y → Y → Prop) (i : X → Y)
    (Q : LTF.CHOICE.Poset r) (P : LTF.CHOICE.Poset s) : Prop where
  initial : Initial r s i
  base : i Q.base = P.base
  graph : i Q.graph = P.graph

namespace Carries
variable (h : Carries r s i Q P)

def send (p : Q.Cond) : P.Cond :=
  ⟨i p.val,by rw [← h.base]; exact (h.initial.edge _ _).mp p.property⟩

def pre (H : P.Cond → Prop) (p : Q.Cond) := H (h.send p)

theorem onto (p : P.Cond) : ∃ q : Q.Cond, h.send q = p := by
  have m : s p.val (i Q.base) := by rw [h.base]; exact p.property
  obtain ⟨x,mx,e⟩ := (initialTrace h.initial _ _).mp m
  exact ⟨⟨x,mx⟩,Subtype.ext e⟩

theorem order (p q : Q.Cond) : P.order.le (h.send p) (h.send q) ↔ Q.order.le p q := by
  change Reads s P.graph (i p.val) (i q.val) ↔ Reads r Q.graph p.val q.val
  rw [← h.graph]
  exact (oldRead h.initial).symm

theorem generic (g : P.Ground H) : Q.Ground (h.pre H) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · obtain ⟨p,m⟩ := g.inhabited
    obtain ⟨q,rfl⟩ := h.onto p
    exact ⟨q,m⟩
  · exact fun {p q} e m => g.up ((h.order p q).mpr e) m
  · intro p q m n
    obtain ⟨z,k,l,e⟩ := g.directed (p := h.send p) (q := h.send q) m n
    obtain ⟨u,rfl⟩ := h.onto z
    exact ⟨u,k,(h.order _ _).mp l,(h.order _ _).mp e⟩
  intro a p m dense
  obtain ⟨z,k,l⟩ := g.meetSet (i a) (h.send p) m (by
    intro q e
    obtain ⟨b,rfl⟩ := h.onto q
    obtain ⟨t,u,v⟩ := dense b ((h.order _ _).mp e)
    exact ⟨h.send t,(h.order _ _).mpr u,(h.initial.edge _ _).mp v⟩)
  obtain ⟨u,rfl⟩ := h.onto z
  exact ⟨u,k,(h.initial.edge _ _).mpr l⟩

theorem context (S : Sets r) (C : P.Context H) : Q.Context (h.pre H) :=
  ⟨S.rows,S.sep,h.generic C.gen⟩

theorem filter {Z : Type} {t : Z → Z → Prop} {j : Y → Z} {F : Z}
    (e : Valuation.FilterSet P H t j F) :
    Valuation.FilterSet Q (h.pre H) t (fun x => j (i x)) F := by
  intro z
  apply (e z).trans
  constructor
  · rintro ⟨p,m,q⟩
    obtain ⟨u,rfl⟩ := h.onto p
    exact ⟨u,m,q⟩
  rintro ⟨u,m,q⟩
  exact ⟨h.send u,m,q⟩

end Carries

#print axioms Carries.generic
end LTF.CHOICE.Collapse
