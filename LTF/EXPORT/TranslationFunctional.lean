import LTF.EXPORT.TranslationReplacement
import LTF.EXPORT.TranslationNumeralValues

/-! Functionality is stated on the same internally checked numeral
body at two object-variable names. -/
namespace LTF.EXPORT.Translation
open LTF.A.Model LTF.B.Recode
open LTF.EXPORT.Logical LTF.EXPORT.SchemeLogic
variable {M : Type} [Ops M] [IsPA M]

def UniqueName (x p : M) :=
  ∀ r z, (¬ lt r (num 2)) → (¬ lt z (num 2)) →
    Implies (andCode (localize x r p) (localize x z p)) (eqCode r z)

private theorem localizeTerm {n : Nat} {x z p : (Fin n → M) → M}
    (hx : DT x) (hz : DT z) (hp : DT p) :
    DT (fun e => localize (x e) (z e) (p e)) :=
  Polynomial.ex hx (Polynomial.conj (Polynomial.equal hx hz) hp)

theorem uniqueNameDef : Definable₂ (UniqueName (M := M)) := by
  unfold Definable₂ UniqueName
  repeat' first
    | apply app₂ impliesDefinable
    | apply dp_lt
    | apply dp_not
    | apply dp_imp
    | apply dp_all
    | apply localizeTerm
    | apply Polynomial.conj
    | apply Polynomial.equal
    | apply dt_var
    | apply dt_const

/-- Under one shared numeral, the actual written value graph has
exactly the equality relation used by the finite shared template. -/
theorem valueBoth {x p r z f : M} (np : Named x p) (unique : UniqueName x p)
    (hr : ¬ lt r (num 2)) (hz : ¬ lt z (num 2))
    (hxz : x ≠ z) (hxr : x ≠ r)
    (value : Equivalent (localize x z p) f) :
    Both (localize x r p) (eqCode z r) f := by
  have nr : Named r (localize x r p) := localizeNamed np
  have nz : Named z (localize x z p) := localizeNamed np
  have forward : Under (localize x r p) (eqCode z r) f :=
    (localizeFromEqual np hxz hxr).trans (Under.ofImplies nr.1 value.1)
  have backwardGraph : Under (localize x r p) (localize x z p) (eqCode z r) :=
    Under.ofConj nr.1 nz.1
      ((Implies.conjSwap nr.1 nz.1).trans (unique z r hz hr))
  exact ⟨forward,(Under.ofImplies nr.1 value.2).trans backwardGraph⟩

#print axioms valueBoth
end LTF.EXPORT.Translation
