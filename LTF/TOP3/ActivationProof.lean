import LTF.TOP3.ActivationSep
import LTF.TOP3.ActivationLiteral

/-! One action and one sign table simultaneously supply the actual
pairing line and all checked separation lines. The labels still carry
literal equality and unsaturated membership. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Command.Names (holds)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X d b i j k q x y n a v r c : M}
  {T : Table s t} {P : Slots T h M} {p : Env.Finite P b} {L : Series T h H l}
  {raw : M → M → M → Prop}
variable {w u z : Point L (Env.slots p d)}

variable {rank : M → M}

open LTF.B.HeadCheck LTF.I.References LTF.B.Raw.ZACode

theorem pairedSeparation (C : Chain T h H l X) (pos : lt (num 0) h)
    (hi : lt d H) (mark : le (num 2) d) :
    ∃ b : M, ∃ P : Slots T h M, ∃ raw : M → M → M → Prop, ∃ rank : M → M,
    ∃ p : Env.Finite P b, ∃ v : M,
    Activated P raw rank s ∧ Original P raw rank ∧
    Good C.series (Env.edit p d) (Env.atom C.series d b raw) v d ∧
    Logic d (Test.top (Point.frame C.series (Env.slots p d)))
      (CheckAt C.series p v hi) (Env.edit p d).under ∧
    (lt (num B.ZAx.pair.form.code) d →
      LTF.TOP3.Command.Valid (Test.top (Point.frame C.series (Env.slots p d)))
        (CheckAt C.series p v hi) (num 11) (num B.ZAx.pair.form.code)) ∧
    ∀ q o, Wire.Occurs d q (one 7 o) → Checked (singleton q (one 7 o)) q →
      Runs (scheme 7 sepA) (pair o q) (num 1) →
      LTF.TOP3.Command.Valid (Test.top (Point.frame C.series (Env.slots p d)))
        (CheckAt C.series p v hi) (Wire.price q (one 7 o)) q := by
  obtain ⟨b,P,raw,rank,p,g,o⟩ := activate T pos s
  have m : Env.Membership P raw := ⟨g.rows.graph,fun _ a w z e => g.rows.move a w z e⟩
  obtain ⟨v,tbl,f⟩ := Env.tables C p m hi
  refine ⟨b,P,raw,rank,p,v,g,o,tbl,f,?_,?_⟩
  · intro l w z step bad
    exact pairClosed tbl hi g f l step bad
  intro q o hit checked run w z step bad
  have low := lt_of_lt_of_le (Wire.checkedLow checked) (belowHost hit)
  exact allSeparation (C := C) g hi mark tbl f low run step bad

#print axioms pairedSeparation
end LTF.TOP3.Command.Heredity
