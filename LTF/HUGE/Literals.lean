import LTF.HUGE.Builder
import LTF.B.FromTape.SourceStable

/-! The fixed pure-set bodies are closed at any arithmetic depth.
Read them by their constructors without unfolding the numeral codes. -/
namespace LTF.HUGE.Literals
open LTF.A.Model
open LaverReflection hiding equal member negS impS allS andS orS iffS exS eqn arr
open LTF.B.FromTape.Source
open LTF.EXPORT.SchemeCode.Reify (Builder)

private theorem congr2 {α β γ : Type} (f : α → β → γ) {a b : α} {c d : β}
    (h : a = b) (k : c = d) : f a c = f b d := by
  cases h
  cases k
  rfl

private theorem incStable {i : T} (a : Stable i) : Stable (inc i) := by
  intro M inst n e
  exact congrArg S (a M e)

private theorem eqn {x y : T} (a : Stable x) (b : Stable y) : Template (eqZ x y) := by
  intro _ _ M inst n e
  exact congr2 equal (a M e) (b M e)

private theorem mem {x y : T} (a : Stable x) (b : Stable y) : Template (memZ x y) := by
  intro _ _ M inst n e
  exact congr2 member (a M e) (b M e)

private theorem neg {p : Z} (a : Template p) : Template (notZ p) := by
  intro i hi M inst n e
  exact congrArg negS (a i hi M e)

private theorem arr {p q : Z} (a : Template p) (b : Template q) :
    Template (joinZ LaverReflection.impS p q) := by
  intro i hi M inst n e
  exact congr2 impS (a i hi M e) (b i hi M e)

private theorem univ {p : T → Z} (a : ∀ x, Stable x → Template (p x)) : Template (allZ p) := by
  intro i hi M inst n e
  exact congr2 allS (hi M e) (a i hi _ (incStable hi) M e)

private def stableKit : Builder.{0} where
  name := Stable
  out := Template
  eqn := eqn
  mem := mem
  neg := neg
  arr := arr
  univ := univ

theorem measure {n : T} (N' : Stable n) : Template (huge n) :=
  stableKit.hugeScheme (n := n) N'

theorem choice : Template Transfer.choiceZ := stableKit.axiomChoice

#print axioms measure
#print axioms choice
end LTF.HUGE.Literals
