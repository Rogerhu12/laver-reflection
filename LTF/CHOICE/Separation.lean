import LTF.CHOICE.Scope
import LTF.CHOICE.Truth

/-! A name for the separation of a set is a subset of a ground
rectangle. Its left coordinates come from a transitive cover of the
old name. Its right coordinates are arbitrary stronger conditions. -/
namespace LTF.CHOICE.Poset
open G
variable {X : Type} {r : X → X → Prop} {P : Poset r} {H : P.Cond → Prop}
  (C : P.Context H)

def Binary (r : X → X → Prop) (R : X → X → Prop) :=
  ∀ {Δ : Type} [Scope X Δ] {i p : Δ → X}, SlotVar id i → SlotVar id p → TypedPure r id (fun z => R (i z) (p z))

include C in
theorem build {R : X → X → Prop} (f : Binary r R) (t : X) :
    ∃ b, ∀ x p, Reads r b x p ↔ r x t ∧ r p P.base ∧ R x p := by
  let T := fun x p => r x t ∧ r p P.base ∧ R x p
  have d : TypedPure r id (Scan r T) := by
    unfold Scan T
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.both (.mem (.wk .top) (.param t))
      (.both (.mem .top (.param P.base)) (f (.wk .top) .top)))
      (TypedPure.op (.wk .top) .top (.wk (.wk .root)))
  obtain ⟨u,l,m,c⟩ := C.rows.common t P.base
  exact C.rows.encode u (fun _ _ h => ⟨c t l _ h.1,c P.base m _ h.2.1⟩) (C.sep _ d)

theorem nameSet {R : X → X → Prop} (f : Binary r R) (t : X) :
    Row C.mem (fun z => ∃ x, r x t ∧ C.eval x = z ∧ ∃ p : P.Cond, H p ∧ R x p.val) := by
  obtain ⟨b,k⟩ := build C f t
  refine ⟨C.eval b,?_⟩
  intro z
  rw [C.entries]
  constructor
  · rintro ⟨a,p,h,u,v⟩
    obtain ⟨e,_,l⟩ := (k _ _).mp u
    exact ⟨a,e,v,p,h,l⟩
  rintro ⟨a,e,v,p,h,l⟩
  exact ⟨a,p,h,(k _ _).mpr ⟨e,p.property,l⟩,v⟩

theorem separateAt {Q : C.Universe → Prop} (d : TypedPure C.mem id Q) (a : X) :
    Row C.mem (fun z => C.mem z (C.eval a) ∧ Q z) := by
  obtain ⟨R,f,l,k⟩ := unary C d
  obtain ⟨t,i,c⟩ := C.rows.cover a
  let T := fun x p => P.Active a p x ∧ R x p
  have b : Binary r T := by
    intro Δ instScope x p hx hp
    exact .both (P.pureActive (.param a) hp hx) (f hx hp)
  obtain ⟨s,j⟩ := nameSet C b t
  refine ⟨s,?_⟩
  intro z
  rw [j]
  constructor
  · rintro ⟨x,_,rfl,p,h,g,u⟩
    exact ⟨(C.mem_eval _ _).mpr (C.fromEntry h g),(k _).mpr ⟨p,h,u⟩⟩
  rintro ⟨m,q⟩
  obtain ⟨x,p,h,e,rfl⟩ := (C.entries z a).mp m
  obtain ⟨v,y,b'⟩ := (k x).mp q
  obtain ⟨w,o,i',j'⟩ := C.gen.meet h y
  exact ⟨x,closedSubname c i e,rfl,w,o,⟨p.val,p.property,e,i'⟩,l x j' b'⟩

theorem separation : CutsFor C.mem := by
  intro Q d y
  obtain ⟨a,rfl⟩ := C.rep y
  exact separateAt C d a

#print axioms separation
end LTF.CHOICE.Poset
