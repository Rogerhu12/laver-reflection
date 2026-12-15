import LTF.CHOICE.Scope
import LTF.CHOICE.CheckName
import LTF.G.Transfer

/-! No condition can equate two distinct check names. This induction
uses only a ground formula, without putting the generic filter in a
predicate to which ground foundation is applied. -/
namespace LTF.CHOICE.Poset
open G
variable {X : Type} {r : X → X → Prop} (P : Poset r) (B : Base r)

def Rigid (x : X) :=
  ∀ y p, r p P.base → P.Equates p (P.checkName B x) (P.checkName B y) → x = y

theorem rigidDef : TypedPure r id (P.Rigid B) := by
  let D := fun x => ∀ y p a b, r p P.base → P.checkName B x = a →
    P.checkName B y = b → P.Equates p a b → x = y
  have d : TypedPure r id D := by
    unfold D
    apply TypedPure.all
    apply TypedPure.all
    apply TypedPure.all
    apply TypedPure.all
    exact .imp (.mem (.wk (.wk .top)) (.param P.base))
      (.imp (P.checkDef B (.wk (.wk (.wk (.wk .root)))) (.wk .top))
        (.imp (P.checkDef B (.wk (.wk (.wk .top))) .top)
          (.imp (P.pureEquates (.wk (.wk .top)) (.wk .top) .top)
            (.eq (.wk (.wk (.wk (.wk .root)))) (.wk (.wk (.wk .top)))))))
  have h : P.Rigid B = D := by
    funext x
    apply propext
    constructor
    · rintro g y p a b hp rfl rfl k
      exact g y p hp k
    exact fun g y p hp k => g y p _ _ hp rfl rfl k
  rwa [h]

theorem checkMatch {x y a p : X} (hp : r p P.base)
    (e : P.Equates p (P.checkName B x) (P.checkName B y)) (m : r a x) :
    ∃ b q, r b y ∧ r q P.base ∧ P.Equates q (P.checkName B a) (P.checkName B b) := by
  have h : P.Active (P.checkName B x) p (P.checkName B a) :=
    ⟨p,hp,(P.checkRead B _ _ _).mpr ⟨hp,a,m,rfl⟩,P.refl _ hp⟩
  obtain ⟨q,v,l,⟨s,_,j,_⟩,k⟩ := e.matches.1 p ⟨hp,P.refl _ hp⟩ _ h
  obtain ⟨_,b,i,rfl⟩ := (P.checkRead B _ _ _).mp j
  exact ⟨b,q,i,l.1,k⟩

theorem rigid (x : X) : P.Rigid B x := by
  refine B.induct (P.rigidDef B) ?_ x
  intro u ih y p k e
  apply B.ext
  intro z
  constructor
  · intro h
    obtain ⟨b,q,i,j,t⟩ := P.checkMatch B k e h
    rw [ih z h b q j t]
    exact i
  intro h
  obtain ⟨b,q,i,j,t⟩ := P.checkMatch B k (e.symm B.rows B.sep k) h
  rw [← ih b i z q j (t.symm B.rows B.sep j)]
  exact i

end LTF.CHOICE.Poset

namespace LTF.CHOICE.Poset.Context
open G
variable {X : Type} {r : X → X → Prop} {P : Poset r} {H : P.Cond → Prop} (C : P.Context H) (B : Base r)

noncomputable def check (x : X) := C.eval (P.checkName B x)

theorem checkInject (x y : X) (h : C.check B x = C.check B y) : x = y := by
  obtain ⟨p,_,e⟩ := C.eq_eval.mp h
  exact P.rigid B x y p.val p.property e

theorem checkTrace (x : X) (z : C.Universe) :
    C.mem z (C.check B x) ↔ ∃ a, r a x ∧ C.check B a = z := by
  rw [check,C.entries]
  constructor
  · rintro ⟨b,p,_,k,h⟩
    obtain ⟨_,a,i,rfl⟩ := (P.checkRead B _ _ _).mp k
    exact ⟨a,i,h⟩
  rintro ⟨a,i,h⟩
  obtain ⟨p,g⟩ := C.gen.inhabited
  exact ⟨_,p,g,(P.checkRead B _ _ _).mpr ⟨p.property,a,i,rfl⟩,h⟩

theorem initial : G.Initial r C.mem (C.check B) where
  inject := C.checkInject B
  edge := by
    intro x y
    rw [C.checkTrace B]
    constructor
    · exact fun h => ⟨x,h,rfl⟩
    rintro ⟨a,h,e⟩
    rwa [← C.checkInject B a x e]
  down := by
    intro y z m
    obtain ⟨a,_,e⟩ := (C.checkTrace B y z).mp m
    exact ⟨a,e⟩

#print axioms initial
end LTF.CHOICE.Poset.Context
