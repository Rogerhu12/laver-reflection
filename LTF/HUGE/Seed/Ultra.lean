import LTF.HUGE.Seed.Carrier
import LTF.HUGE.Seed.Ordinal

/-! A separated subset is large exactly when its transferred predicate holds at the direct image. This proves the two directions of the complement test, including nonemptiness. -/
namespace LTF.HUGE.Standard.Seed
open G CHOICE TOP3.Separator
open B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop} {V W e : X}
variable {a b c d f g i j k l m n p q s t u v w x y z : X}
variable {E : Shift r V W e} {Γ Δ : Type}

variable {E : Shift r V W e} {I U K D : X}
namespace Carrier
variable (C : Carrier E t I s U)
include C

theorem decideAt {P Q : X → Prop}
    (tr : Parallel (Ctx.nil E).bind (fun z => P z.1) (fun z => Q z.1))
    (cut : ∀ x, r x a ↔ r x I ∧ P x) : r a U ↔ Q s := by
  have small : G.Sub r a I := fun x m => ((cut x).mp m).1
  obtain ⟨b,h⟩ := E.total (E.src.subset C.carrierLow small)
  obtain ⟨J,g⟩ := E.total C.carrierLow
  have read : ∀ x, r x b ↔ r x J ∧ Q x := by
    have d : Parallel (Ctx.nil E) (fun _ => ∀ x, r x a ↔ r x I ∧ P x)
        (fun _ => ∀ x, r x b ↔ r x J ∧ Q x) := by
      apply Parallel.cut (.param h) (.param g)
      exact tr
    exact d.closed.mp cut
  exact (C.mem_iff small h).trans ((read s).trans ⟨And.right,fun q => ⟨C.inImage g,q⟩⟩)

theorem select {P Q : X → Prop} (pureP : TypedPure r id P)
    (tr : Parallel (Ctx.nil E).bind (fun z => P z.1) (fun z => Q z.1)) (yes : Q s) :
    ∃ a, r a U ∧ ∀ x, r x a ↔ r x I ∧ P x := by
  obtain ⟨a,g⟩ := E.src.sets.cut _ pureP I
  exact ⟨a,(C.decideAt (P := P) (Q := Q) tr g).mpr yes,g⟩

theorem proper (m : r a U) : ¬ EmptyAt r a := by
  obtain ⟨b,h⟩ := E.total (C.lowOf m)
  exact fun no => (E.empty h).mp no s (C.member m h)

theorem upward (m : r a U) (u : G.Sub r a b) (v : G.Sub r b I) : r b U := by
  obtain ⟨p,h⟩ := E.total (C.lowOf m)
  obtain ⟨q,g⟩ := E.total (E.src.subset C.carrierLow v)
  exact (C.mem_iff v g).mpr ((E.subset h g).mp u s (C.member m h))

theorem inter (m : r a U) (l : r b U) :
    ∃ c, r c U ∧ ∀ x, r x c ↔ r x a ∧ r x b := by
  obtain ⟨p,h⟩ := E.total (C.lowOf m)
  obtain ⟨q,g⟩ := E.total (C.lowOf l)
  obtain ⟨c,n,t⟩ := C.select (P := fun x => r x a ∧ r x b) (Q := fun x => r x p ∧ r x q)
    (.both (.mem .root (.param a)) (.mem .root (.param b)))
    (.both (.mem .top (.param h)) (.mem .top (.param g))) ⟨C.member m h,C.member l g⟩
  exact ⟨c,n,fun x => (t x).trans ⟨And.right,fun u => ⟨C.subsets m _ u.1,u⟩⟩⟩

theorem complement (u : G.Sub r a I) :
    ∃ b, (∀ x, r x b ↔ r x I ∧ ¬ r x a) ∧ (r a U ↔ ¬ r b U) := by
  obtain ⟨p,h⟩ := E.total (E.src.subset C.carrierLow u)
  obtain ⟨b,g⟩ := E.src.sets.cut (fun x => ¬ r x a) (.neg (.mem .root (.param a))) I
  have v := C.decideAt (P := fun x => ¬ r x a) (Q := fun x => ¬ r x p)
    (.neg (.mem .top (.param h))) g
  refine ⟨b,g,(C.mem_iff u h).trans ?_⟩
  exact ⟨fun m z => (v.mp z) m,fun no => Classical.byContradiction (fun d => no (v.mpr d))⟩

theorem ultra : Ultra r I U :=
  ⟨C.full,fun _ h => ⟨C.subsets h,C.proper h⟩,fun _ m _ g => C.upward m g.1 g.2,
    fun _ h _ k => C.inter h k,fun _ m => C.complement m⟩

theorem fine : Fine r I U t := by
  intro i m
  obtain ⟨j,h⟩ := E.total (E.src.down C.low m)
  exact C.select (P := fun x => r i x) (Q := fun x => r j x)
    (.mem (.param i) .root) (.mem (.param h) .top) ((C.image j).mpr ⟨i,m,h⟩)

#print axioms ultra
#print axioms fine
end Carrier

end LTF.HUGE.Standard.Seed
