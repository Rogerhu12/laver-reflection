import LTF.CHOICE.Scope
import LTF.CHOICE.Ground
import LTF.CHOICE.LiftTruth

/-! Application to posets coded by actual sets of the ground model.
Projection pulls back a dense set by separation using only the stored
graph. Foundation on an internal set of counterexamples supplies the
comparison induction on model ordinals. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P Q : Poset r}
  {π : Projection P.order Q.order} {G : Q.Cond → Prop}

theorem groundSaturated (h : Q.Ground G) (sep : CutsFor r) :
    Saturated Q.order G := by
  refine ⟨h.toFilter,?_⟩
  intro p q m d
  obtain ⟨a,f⟩ := Q.principal sep q
  have dense : Q.order.DenseBelow p (fun t => r t.val a) := by
    intro t l
    obtain ⟨u,b,c⟩ := d t l
    exact ⟨u,b,(f u).mpr c⟩
  obtain ⟨t,g,e⟩ := h.meetSet a p m dense
  exact h.up ((f t).mp e) g

def Stored (π : Projection P.order Q.order) (graph : X) :=
  ∀ p : Q.Cond, ∀ x, Reads r graph p.val x ↔ (π.down p).val = x

private theorem pullback (u a : X) (sep : CutsFor r) :
    Slice r (fun p => ∃ x, Reads r u p x ∧ r x a) := by
  apply sep
  apply TypedPure.ex
  exact .both (TypedPure.reads (.param u) (.wk .root) .top) (.mem .top (.param a))

theorem groundProject (h : Q.Ground G) (sep : CutsFor r)
    {graph : X} (e : Stored π graph) : P.Ground (π.project G) := by
  refine ⟨π.filter h.toFilter,?_⟩
  rintro a p ⟨q,b,c⟩ d
  have dense : Q.order.DenseBelow q (fun t => ∃ x, Reads r graph t.val x ∧ r x a) := by
    intro t l
    obtain ⟨s,m,f⟩ := d _ (P.order.trans (π.mono l) c)
    refine ⟨π.splice t s,π.strengthen m,s.val,(e _ _).mpr ?_,f⟩
    rw [π.cut m]
  obtain ⟨t,u,x,v,w⟩ := h.meets (pullback graph a sep) b dense
  exact ⟨π.down t,⟨t,u,P.order.refl _⟩,by rw [(e t x).mp v]; exact w⟩

theorem groundLift (h : Q.Ground G) (sep : CutsFor r)
    {graph : X} (e : Stored π graph) {j : P.Cond → Q.Cond} {q : Q.Cond}
    (a : Aligned π j q) (b : G q) :
    P.Ground (π.project G) ∧ ∀ p, π.project G p → G (j p) :=
  ⟨groundProject h sep e,fun _ t => a.includes (groundSaturated h sep) b t⟩

def Foundation (r : X → X → Prop) :=
  ∀ a, (∃ x, r x a) → ∃ x, r x a ∧ ∀ y, r y x → ¬ r y a

def modelIndex (a : X) (f : Foundation r) : Index {i : X // r i a} where
  earlier i j := r i.val j.val
  internal F := ∃ b, ∀ x, r x b ↔ ∃ i : {i : X // r i a}, i.val = x ∧ ¬ F i
  inductionOn := by
    rintro F ⟨b,h⟩ step i
    apply Classical.byContradiction
    intro bad
    obtain ⟨x,e,m⟩ := f b ⟨i.val,(h _).mpr ⟨i,rfl,bad⟩⟩
    obtain ⟨j,rfl,t⟩ := (h _).mp e
    apply t
    apply step
    intro k l
    exact Classical.byContradiction (fun z => m _ l ((h _).mpr ⟨k,rfl,z⟩))

theorem internalOfPure (a : X) (f : Foundation r) (sep : CutsFor r)
    {F : {i : X // r i a} → Prop} {U : X → Prop} (d : TypedPure r id U)
    (read : ∀ i, F i ↔ U i.val) : (modelIndex a f).internal F := by
  obtain ⟨b,h⟩ := sep _ (.neg d) a
  refine ⟨b,?_⟩
  intro x
  apply (h x).trans
  constructor
  · rintro ⟨l,t⟩
    exact ⟨⟨x,l⟩,rfl,fun e => t ((read _).mp e)⟩
  rintro ⟨i,rfl,t⟩
  exact ⟨i.property,fun e => t ((read _).mpr e)⟩

#print axioms groundLift
#print axioms internalOfPure
end LTF.CHOICE.Lift
