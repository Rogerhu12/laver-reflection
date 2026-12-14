import LTF.EXPORT.TranslationContext
import LTF.EXPORT.TranslationLocalization

namespace LTF.EXPORT.Translation
open LTF.A.Model LTF.B.Recode
open LTF.EXPORT.Logical LTF.EXPORT.SchemeLogic
variable {M : Type} [Ops M] [IsPA M] {C a b x y z r p : M}

namespace Under

/-- Exchange the two actual object-language hypotheses. -/
theorem exchange (ab : Under C a b) : Under a C b := by
  have hc : Local [C,a] C := Local.hyp ab.1
  have ha : Local [C,a] a := Local.weak _ (Local.hyp ab.2.1)
  have ax : Local [C,a] (arrow C (arrow a b)) :=
    Local.leaf (ab.1.arrow (ab.2.1.arrow ab.2.2.1)) ab.2.2.2
  have hb : Local [C,a] b :=
    (ax.app hc (ab.2.1.arrow ab.2.2.1)).app ha ab.2.2.1
  exact ofLocal ab.2.1 ab.1 ab.2.2.1 hb

theorem hypothesis (wC : Formed C) (wa : Formed a) : Under C a C :=
  ofLocal wC wa wC (Local.weak _ (Local.hyp wC))

end Under

/-- Applying the equality schema to both signs gives both directions
of replacement, under the same equality premise. -/
theorem replacedBoth (wa : Formed a) (wb : Formed b)
    (replace : Replaced a x y b) : Both (eqCode x y) a b := by
  have we := Formed.equal x y
  have forward : Under (eqCode x y) a b :=
    Under.ofConj we wa (Implies.replace wa wb replace)
  have negative : Under (eqCode x y) (notCode a) (notCode b) :=
    Under.ofConj we wa.not (Implies.replace wa.not wb.not replace.not)
  have reverse : Under (eqCode x y) b a :=
    (Under.ofImplies we (Implies.dni wb)).trans
      (negative.turn.trans (Under.ofImplies we (Implies.dne wa)))
  exact ⟨forward,reverse⟩

/-- Localization changes only the name in its equality. The numeral
body remains below its own binder, with the original code. -/
theorem localizeReplace (np : Named x p) (hxz : x ≠ z) (hxr : x ≠ r) :
    Replaced (localize x z p) z r (localize x r p) := by
  have eq : Replaced (eqCode x z) z r (eqCode x r) :=
    Replaced.atom 0 (.inl rfl) (.inr ⟨hxz,rfl⟩) (.inl ⟨rfl,rfl⟩)
  have body : Replaced p z r p := Replaced.absent (np.2.2 z (Ne.symm hxz)) r
  exact (Replaced.all hxz hxr ((eq.arrow body.not).not).not).not

theorem localizeBoth (np : Named x p) (hxz : x ≠ z) (hxr : x ≠ r) :
    Both (eqCode z r) (localize x z p) (localize x r p) :=
  replacedBoth (localizeNamed np).1 (localizeNamed np).1
    (localizeReplace np hxz hxr)

/-- The shared numeral at r supplies the value relation at z whenever
the two object variables are equal. -/
theorem localizeFromEqual (np : Named x p) (hxz : x ≠ z) (hxr : x ≠ r) :
    Under (localize x r p) (eqCode z r) (localize x z p) :=
  (localizeBoth np hxz hxr).2.exchange

#print axioms localizeFromEqual
end LTF.EXPORT.Translation
