import LTF.TOPQUOT.Relational
import LTF.TOP2.QuotientTransfer
import LTF.TOP2.LanguageComprehension

/-! View an ill-founded input as empty. Test equality by agreement
of the two resulting member rows, and membership by a member of
the target with the required row. All tests have two free variables. -/
namespace LTF.TOPQUOT.Well
open LTF.TOP2
open LTF.B.ArithGraph (u fresh)
variable {X : Type} {m : Nat}

def EqRow (r : X → X → Prop) (x y : X) :=
  ∀ z, (G.W r x ∧ r z x) ↔ (G.W r y ∧ r z y)

def InRow (r : X → X → Prop) (x y : X) :=
  G.W r y ∧ ∃ z, r z y ∧ EqRow r x z

def good (x : Fin m) : Describes m (fun _ r v => G.W r (v x)) :=
  ⟨Quotient.Code.good x,fun _ _ _ => Quotient.Code.holds_good x⟩

def eqTest (x y : Fin m) : Describes m (fun _ r v => EqRow r (v x) (v y)) := by
  unfold EqRow
  apply Describes.all
  exact .iff' (.both (good (u x)) (.mem (fresh m) (u x)))
    (.both (good (u y)) (.mem (fresh m) (u y)))

def memTest (x y : Fin m) : Describes m (fun _ r v => InRow r (v x) (v y)) := by
  unfold InRow
  apply Describes.both
  · exact good y
  apply Describes.ex
  exact .both (.mem (fresh m) (u y)) (eqTest (u x) (fresh m))

def language : Language where
  eqTest := ⟨(eqTest (m := 2) 0 1).code.body,(eqTest (m := 2) 1 0).code.body⟩
  memTest := ⟨(memTest (m := 2) 0 1).code.body,(memTest (m := 2) 1 0).code.body⟩

end LTF.TOPQUOT.Well
