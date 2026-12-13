import LTF.G.World
import LTF.G.Internal

namespace LTF.G.Level
variable {α : Type} {r : α → α → Prop} (L : Level r)

theorem projectTwo {u v p : α} (hu : W r u) (hv : W r v) (d : Double r u v p) :
    ∃ hp : W r p, Double L.mem (L.cls u hu) (L.cls v hv) (L.cls p hp) := by
  have hp : W r p := by
    apply W.up
    intro x e
    rcases (d x).mp e with t | t
    · exact t.symm ▸ hu
    · exact t.symm ▸ hv
  refine ⟨hp,fun X => ⟨?_,?_⟩⟩
  · intro m
    obtain ⟨x,hx,e,rfl⟩ := L.mem_cls.mp m
    rcases (d x).mp e with k | k
    · subst x
      exact .inl rfl
    · subst x
      exact .inr rfl
  · rintro (rfl | rfl)
    · exact L.edge ((d u).mpr (.inl rfl))
    · exact L.edge ((d v).mpr (.inr rfl))

theorem projectPair {x y p : α} (hx : W r x) (hy : W r y) (e : OP r x y p) :
    ∃ hp : W r p, OP L.mem (L.cls x hx) (L.cls y hy) (L.cls p hp) := by
  obtain ⟨u,v,s,t,d⟩ := e
  obtain ⟨hu,du⟩ := L.projectTwo hx hx s
  obtain ⟨hv,dv⟩ := L.projectTwo hx hy t
  obtain ⟨hp,dp⟩ := L.projectTwo hu hv d
  exact ⟨hp,L.cls u hu,L.cls v hv,du,dv,dp⟩

def RecordPart (r : α → α → Prop) (a : α) (R : α → α → Prop) (x y : α) :=
  r x a ∧ R x y

/-- R is an external record on labels. Only one bounded raw cut uses it.
Neither the record nor a selected representative function has to be a set. -/
theorem restriction {a b : α} (ha : W r a) (hb : W r b)
    (R : α → α → Prop) (h : L.World → L.World)
    (total : ∀ x, r x a → ∃ y, R x y)
    (image : ∀ x y, r x a → R x y → r y b)
    (acts : ∀ x y (xa : r x a) (p : R x y),
      L.cls y (hb.down (image x y xa p) L.toRows) = h (L.cls x (ha.down xa L.toRows)))
    (cut : Slice r (Scan r (RecordPart r a R))) :
    ∃ f, MapsTo L.mem f (L.cls a ha) (L.cls b hb) ∧
      ∀ X Y, Reads L.mem f X Y ↔ L.mem X (L.cls a ha) ∧ Y = h X := by
  obtain ⟨t,at',bt,cl⟩ := L.common a b
  obtain ⟨c,hc⟩ := L.box t
  obtain ⟨q,hq⟩ := cut c
  have pairs : ∀ p, r p q → ∃ hp : W r p, ∃ X, L.mem X (L.cls a ha) ∧
      L.mem (h X) (L.cls b hb) ∧ OP L.mem X (h X) (L.cls p hp) := by
    intro p e
    obtain ⟨x,y,⟨xa,d⟩,o⟩ := ((hq p).mp e).2
    have yb := image x y xa d
    obtain ⟨hp,g⟩ := L.projectPair (ha.down xa L.toRows) (hb.down yb L.toRows) o
    refine ⟨hp,L.cls x (ha.down xa L.toRows),L.edge xa,?_⟩
    rw [← acts x y xa d]
    exact ⟨L.edge yb,g⟩
  have wq : W r q := W.up (fun p e => (pairs p e).elim (fun hp _ => hp))
  let f := L.cls q wq
  have entries : ∀ P, L.mem P f → ∃ X, L.mem X (L.cls a ha) ∧
      L.mem (h X) (L.cls b hb) ∧ OP L.mem X (h X) P := by
    intro P e
    obtain ⟨p,_,d,rfl⟩ := L.mem_cls.mp e
    obtain ⟨_,z⟩ := pairs p d
    exact z
  have eq : ∀ X Y, Reads L.mem f X Y ↔ L.mem X (L.cls a ha) ∧ Y = h X := by
    intro X Y
    constructor
    · rintro ⟨P,e,o⟩
      obtain ⟨U,m,_,u⟩ := entries P e
      obtain ⟨rfl,d⟩ := op_unique o u
      exact ⟨m,d⟩
    · rintro ⟨e,rfl⟩
      obtain ⟨x,hx,xa,rfl⟩ := L.mem_cls.mp e
      obtain ⟨y,d⟩ := total x xa
      have yb := image x y xa d
      obtain ⟨p,pc,o⟩ := hc x y (cl a at' x xa) (cl b bt y yb)
      obtain ⟨hp,k⟩ := L.projectPair hx (hb.down yb L.toRows) o
      rw [← acts x y xa d]
      exact ⟨L.cls p hp,L.edge ((hq p).mpr ⟨pc,x,y,⟨xa,d⟩,o⟩),k⟩
  refine ⟨f,⟨?_,?_,?_⟩,eq⟩
  · intro P e
    obtain ⟨X,m,_,o⟩ := entries P e
    exact ⟨X,h X,m,o⟩
  · intro X m
    exact ⟨h X,(eq X _).mpr ⟨m,rfl⟩,fun Z e => ((eq X Z).mp e).2⟩
  · rintro X Y ⟨P,e,o⟩
    obtain ⟨U,_,m,u⟩ := entries P e
    exact (op_unique o u).2.symm ▸ m

#check restriction
#print axioms restriction
end LTF.G.Level
