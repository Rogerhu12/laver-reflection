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
  intro Δ a x y ha hx hy
  unfold path
  apply Pure.ex
  exact .both (Pure.reads (.param D.cuts) (.wk ha) .top) (Pure.reads .top (.wk hx) (.wk hy))

theorem atDef : Formula s (D.atFilter s) := by
  intro Δ a F ha hF
  unfold atFilter
  apply Pure.ex
  apply Pure.ex
  apply Pure.both (Pure.reads (.param D.bases) (.wk (.wk ha)) (.wk .top))
  apply Pure.both (Pure.reads (.param D.orders) (.wk (.wk ha)) .top)
  apply Pure.all
  apply Pure.iff' (.mem .top (.wk (.wk (.wk hF))))
  apply Pure.both (.mem .top (.wk (.wk .top)))
  apply Pure.ex
  apply Pure.ex
  exact .both (.mem (.wk .top) (.param D.filter))
    (.both (D.pathDef s (.wk (.wk (.wk (.wk (.wk ha))))) (.wk .top) .top)
      (Pure.reads (.wk (.wk (.wk .top))) .top (.wk (.wk .top))))

theorem pure : Formula s (D.entered s) := by
  intro Δ a z ha hz
  unfold entered
  apply Pure.ex
  apply Pure.ex
  exact .both (D.atDef s (.wk (.wk ha)) (.wk .top))
    (.both (.mem .top (.param D.names)) (uniformValue s (.wk .top) .top (.wk (.wk hz))))

end Records
#print axioms Records.pure
end LTF.CHOICE.Collapse
