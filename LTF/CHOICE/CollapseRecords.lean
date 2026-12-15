import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseUniformValue
import LTF.CHOICE.LiftTailEmbed

/-! A fixed tuple of internal parameters determines every prefix
filter and the values of bounded names at that filter. -/
namespace LTF.CHOICE.Collapse
open LTF.G Valuation

structure Records (Y : Type) where
  filter : Y
  bases : Y
  orders : Y
  cuts : Y
  names : Y

namespace Records
variable {Y : Type} (D : Records Y) (s : Y → Y → Prop)

def path (a x y : Y) := ∃ g, Reads s D.cuts a g ∧ Reads s g x y

def atFilter (a F : Y) :=
  ∃ b o, Reads s D.bases a b ∧ Reads s D.orders a o ∧
    ∀ z, s z F ↔ s z b ∧ ∃ p t, s p D.filter ∧ D.path s a p t ∧ Reads s o t z

def entered (a z : Y) := ∃ F n, D.atFilter s a F ∧ s n D.names ∧ Value s F n z

theorem pathDef : Formula₃ s (D.path s) := by
  intro Γ instScope a x y ha hx hy
  unfold path
  apply TypedPure.ex
  exact .both (TypedPure.reads (.param D.cuts) (.wk ha) .top) (TypedPure.reads .top (.wk hx) (.wk hy))

theorem atDef : Formula s (D.atFilter s) := by
  intro Γ instScope a F ha hF
  unfold atFilter
  apply TypedPure.ex
  apply TypedPure.ex
  apply TypedPure.both (TypedPure.reads (.param D.bases) (.wk (.wk ha)) (.wk .top))
  apply TypedPure.both (TypedPure.reads (.param D.orders) (.wk (.wk ha)) .top)
  apply TypedPure.all
  apply TypedPure.iff' (.mem .top (.wk (.wk (.wk hF))))
  apply TypedPure.both (.mem .top (.wk (.wk .top)))
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (.mem (.wk .top) (.param D.filter))
    (.both (D.pathDef s (.wk (.wk (.wk (.wk (.wk ha))))) (.wk .top) .top)
      (TypedPure.reads (.wk (.wk (.wk .top))) .top (.wk (.wk .top))))

theorem pure : Formula s (D.entered s) := by
  intro Γ instScope a z ha hz
  unfold entered
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (D.atDef s (.wk (.wk ha)) (.wk .top))
    (.both (.mem .top (.param D.names)) (uniformValue s (.wk .top) .top (.wk (.wk hz))))

end Records
#print axioms Records.pure
end LTF.CHOICE.Collapse
