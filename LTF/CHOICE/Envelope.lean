import LTF.CHOICE.Scope
import LTF.CHOICE.Separation

/-! The evaluations of the members of one ground set form a set.
Transitive covers in the ground therefore give transitive covers in the
extension, including for arbitrary noncanonical names. -/
namespace LTF.CHOICE.Poset.Context
open G
variable {X : Type} {r : X → X → Prop} {P : Poset r} {H : P.Cond → Prop}
  (C : P.Context H)

def Inside (t : X) (z : C.Universe) := ∃ a, r a t ∧ C.eval a = z

theorem envelope (t : X) : Row C.mem (C.Inside t) := by
  let T := fun (x _ : X) => x = x
  have d : Binary r T := by
    intro Δ instScope x p hx _
    exact .eq hx hx
  obtain ⟨s,h⟩ := nameSet C d t
  obtain ⟨p,m⟩ := C.gen.inhabited
  refine ⟨s,fun z => (h z).trans ?_⟩
  exact ⟨fun ⟨a,k,e,_⟩ => ⟨a,k,e⟩,fun ⟨a,k,e⟩ => ⟨a,k,e,p,m,rfl⟩⟩

theorem insideDown {t : X} {x y : C.Universe} (cl : Closed r t)
    (i : C.Inside t y) (m : C.mem x y) : C.Inside t x := by
  obtain ⟨a,k,rfl⟩ := i
  obtain ⟨b,_,_,e,h⟩ := (C.entries x a).mp m
  exact ⟨b,closedSubname cl k e,h⟩

theorem bounded {t : X} {Q : C.Universe → Prop} (d : TypedPure C.mem id Q)
    (small : ∀ x, Q x → C.Inside t x) : Row C.mem Q := by
  obtain ⟨s,h⟩ := C.envelope t
  obtain ⟨z,k⟩ := separation C _ d s
  exact ⟨z,fun x => (k x).trans
    ⟨And.right,fun v => ⟨(h x).mpr (small x v),v⟩⟩⟩

theorem cover (x : C.Universe) : ∃ y, C.mem x y ∧ Closed C.mem y := by
  obtain ⟨a,rfl⟩ := C.rep x
  obtain ⟨t,k,cl⟩ := C.rows.cover a
  obtain ⟨z,h⟩ := C.envelope t
  exact ⟨z,(h _).mpr ⟨a,k,rfl⟩,fun v m u l => (h _).mpr (C.insideDown cl ((h _).mp m) l)⟩

theorem pair (x y : C.Universe) : ∃ p, Double C.mem x y p := by
  obtain ⟨a,rfl⟩ := C.rep x
  obtain ⟨b,rfl⟩ := C.rep y
  obtain ⟨t,f⟩ := C.rows.two a b
  obtain ⟨z,k⟩ := C.envelope t
  refine ⟨z,fun w => (k w).trans ?_⟩
  constructor
  · rintro ⟨u,m,rfl⟩
    exact ((f u).mp m).imp (congrArg C.eval) (congrArg C.eval)
  rintro (rfl|rfl)
  · exact ⟨a,(f _).mpr (.inl rfl),rfl⟩
  exact ⟨b,(f _).mpr (.inr rfl),rfl⟩

theorem join (x y : C.Universe) : Row C.mem (fun z => C.mem z x ∨ C.mem z y) := by
  obtain ⟨a,rfl⟩ := C.rep x
  obtain ⟨b,rfl⟩ := C.rep y
  obtain ⟨t,k,l,c⟩ := C.rows.common a b
  apply C.bounded (t := t) (.either (.mem .root (.param _)) (.mem .root (.param _)))
  rintro z (h|h)
  · exact C.insideDown c ⟨a,k,rfl⟩ h
  exact C.insideDown c ⟨b,l,rfl⟩ h

theorem union (x : C.Universe) : Row C.mem (fun z => ∃ y, C.mem y x ∧ C.mem z y) := by
  obtain ⟨a,rfl⟩ := C.rep x
  obtain ⟨t,k,c⟩ := C.rows.cover a
  apply C.bounded (t := t)
  · apply TypedPure.ex
    exact .both (.mem .top (.param _)) (.mem (.wk .root) .top)
  rintro z ⟨y,m,l⟩
  exact C.insideDown c (C.insideDown c ⟨a,k,rfl⟩ m) l

#print axioms union
end LTF.CHOICE.Poset.Context
