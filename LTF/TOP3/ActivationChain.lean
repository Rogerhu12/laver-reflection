import LTF.TOP3.ActivationQuant
import LTF.TOP3.ActivationPair

/-! All s activation heights, even when the given table has
nonstandard length. No new trial, column or time parameter is used. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}

theorem activate (T : Table s t) (pos : lt (num 0) h) (m : M) :
    ∃ b : M, ∃ P : Slots T h M, ∃ raw : M → M → M → Prop, ∃ rank : M → M, Env.Finite P b ∧
      Activated P raw rank m ∧ Original P raw rank := by
  have g := Matrix.ready (Names.finite T pos) (groundActivated T pos) (originalZero T pos)
  exact Matrix.read (induction_on m (Matrix.readyDef T pos) g (fun _ r => Matrix.advance r))

theorem everyPair (T : Table s t) (pos : lt (num 0) h) :
    ∃ b : M, ∃ P : Slots T h M, ∃ raw : M → M → M → Prop, ∃ rank : M → M, Env.Finite P b ∧
      Activated P raw rank s ∧ Original P raw rank ∧
      ∀ u x y, le h u → lt (S u) s → P.ok u x → P.ok u y →
        ∃ z, P.ok (S u) z ∧ ∀ j v r, Row T h j → le (T.action j (S u)) v → lt v s →
          (raw v r (P.push j z) ↔ P.push j x = r ∨ P.push j y = r) := by
  obtain ⟨b,P,raw,rank,p,f,o⟩ := activate T pos s
  exact ⟨b,P,raw,rank,p,f,o,fun _ _ _ a b x y => Activated.pair p f a b x y⟩

#print axioms activate
#print axioms everyPair
end LTF.TOP3.Command.Heredity
