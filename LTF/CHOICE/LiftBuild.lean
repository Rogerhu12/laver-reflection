import LTF.CHOICE.LiftGate

/-! Construct the two name graphs in the ground model. The first
contains every union. The second imposes the single uniform legality
test and is joined to the old condition on the required support. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}

variable {P Q : Poset r} {D : Network P} {π : Projection P.order Q.order}
  {tail old q : X} {A : Parameters X} {H : Q.Cond → Prop}

structure Route (D : Network P) (i : X) (π : Projection P.order Q.order) : Prop where
  base : ∀ b, Reads r D.bases i b ↔ b = Q.base
  order : ∀ b, Reads r D.orders i b ↔ b = Q.graph
  cut : ∀ p : Q.Cond, ∀ x, D.Project i p.val x ↔ (π.down p).val = x

theorem Route.member (a : Route D i π) (p : Q.Cond) : D.Member i p.val :=
  ⟨_,(a.base _).mpr rfl,p.property⟩

structure Construction (D : Network P) (A : Parameters X) (old tail q : X) where
  always : X
  names : X
  checked : X
  all : ∀ i p, Reads r always i p ↔ r i tail ∧ D.Member i p
  packet : Packet r (D.withGate always).Merge tail names
  gate : GoodGate (D.withGate always) A tail names checked
  join : Assembled (D.withGate checked) old tail q

theorem build (s : Sets r) (D : Network P) (A : Parameters X) (old tail : X) :
    ∃ q, Nonempty (Construction D A old tail q) := by
  have d : Formula r (fun _ p => p = p) := by
    intro Δ instScope i p _ h
    exact .eq h h
  obtain ⟨a,h⟩ := Network.setGate s D tail (legal := fun _ p => p = p) d
  obtain ⟨f,m⟩ := (D.withGate a).pack s tail
  obtain ⟨g,b⟩ := buildGate s A m
  obtain ⟨q,t⟩ := assemble s (D.withGate g) old tail
  refine ⟨q,⟨⟨a,f,g,?_,m,b,t⟩⟩⟩
  intro i p
  exact (h _ _).trans ⟨fun x => ⟨x.1,x.2.1⟩,fun x => ⟨x.1,x.2,rfl⟩⟩

namespace Construction
variable (B : Construction D A old tail q)

theorem raw (l : r i tail) (a : Route D i π) : Stage (D.withGate B.always) i π :=
  ⟨a.base,a.order,a.cut,fun _ p _ _ => (B.all i _).mpr ⟨l,a.member p⟩⟩

theorem record {d k w n : X} (l : r i tail) (a : Route D i π)
    (params : Params A r i d k w) (hit : Reads r B.names i n) :
    Stage (D.withGate B.checked) i π ∧
      ∀ {H : Q.Cond → Prop} (C : Q.Context H),
        (D.withGate B.checked).On H i ↔ Condition C.mem (C.eval d) (C.eval k)
          (C.eval w) (C.eval n) :=
  B.gate l (B.raw l a) params hit

theorem rawDecode {n : X} (s : Rows r) (l : r i tail) (a : Route D i π)
    (hit : Reads r B.names i n) (p : Q.Cond) (x : X) :
    Q.Active n p.val x ↔ ∃ y, D.Offers (π.down p).val i y ∧ Q.Active y p.val x :=
  ((B.raw l a).decode s B.packet hit p x).trans
    (and_iff_right ((B.all _ _).mpr ⟨l,a.member p⟩))

theorem rawValue {n : X} (C : Q.Context H) (l : r i tail) (a : Route D i π)
    (hit : Reads r B.names i n) :
    IsUnion C.mem (D.Values π H i C.eval) (C.eval n) := by
  intro v
  obtain ⟨x,rfl⟩ := C.rep v
  rw [C.mem_eval]
  constructor
  · rintro ⟨p,hp,t,e,f⟩
    obtain ⟨y,⟨u,z,k,d,m,r'⟩,w⟩ := (B.rawDecode C.rows l a hit p t).mp e
    exact ⟨C.eval y,⟨y,⟨⟨u,k⟩,⟨p,hp,d⟩,z,m,r'⟩,rfl⟩,
      (C.mem_eval _ _).mpr ⟨p,hp,t,w,f⟩⟩
  rintro ⟨_,⟨y,⟨u,⟨p,hp,d⟩,z,m,k⟩,rfl⟩,w⟩
  obtain ⟨q,hq,t,e,f⟩ := (C.mem_eval _ _).mp w
  obtain ⟨o,ho,op,oq⟩ := C.gen.meet hp hq
  refine ⟨o,ho,t,(B.rawDecode C.rows l a hit o t).mpr ?_,f⟩
  exact ⟨y,⟨u.val,z,u.property,P.order.trans (π.mono op) d,m,k⟩,
    e.mono q.property ⟨o.property,oq⟩⟩

end Construction
#print axioms build
#print axioms Construction.rawValue
end LTF.CHOICE.Lift
