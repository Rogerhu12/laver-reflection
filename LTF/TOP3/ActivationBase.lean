import LTF.TOP3.ActivationStep

/-! Grade zero is exactly the original domain, with the same
action and membership at all admissible heights. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}

structure Original (P : Slots T h M) (raw : M → M → M → Prop) (rank : M → M) : Prop where
  first : ∀ {u x}, P.ok u x ∧ rank x = num 0 ↔ Names.Ok s u x
  step : ∀ {u x j}, Names.Ok s u x → Row T h j → lt (T.action j u) s →
    P.push j x = Names.push s t j x
  entry : ∀ {u y}, Names.Ok s u y → ∀ x, raw u x y ↔ ground s u x y

theorem originalZero (T : Table s t) (pos : lt (num 0) h) :
    Original (Names.slots T pos) (ground s) (fun _ => num 0) where
  first := ⟨fun g => g.1,fun g => ⟨g,rfl⟩⟩
  step := fun _ _ _ => rfl
  entry := fun _ _ => Iff.rfl

theorem Original.next (p : Env.Finite P b) (o : Original P raw rank) (m : M) :
    Original (layer p (S m)) (members p raw) (grade b m rank) where
  first := by
    intro u x
    constructor
    · rintro ⟨a,e⟩
      have l : le (grade b m rank x) m := by rw [e]; exact zero_le _
      have g := beforeLayer p a l
      rw [gradeLow (p.small g)] at e
      exact o.first.mp ⟨g,e⟩
    intro a
    have g := o.first.mpr a
    exact ⟨.inl g.1,(gradeLow (p.small g.1)).trans g.2⟩
  step := by
    intro u x j a w l
    have v := (o.first.mpr a).1
    exact (pushOld p (p.small v)).trans (o.step a w l)
  entry := by
    intro u y a x
    exact (membersOld p (p.small (o.first.mpr a).1)).trans (o.entry a x)

#print axioms Original.next
end LTF.TOP3.Command.Heredity
