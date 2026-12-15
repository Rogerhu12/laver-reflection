import LTF.CHOICE.Scope
import LTF.CHOICE.TapeColumns
import LTF.CHOICE.CollapseTransfer

namespace LTF.CHOICE.Collapse.TVMap
open G
variable {X Y Γ Δ : Type} [Scope Y Δ] {r : X → X → Prop} {s : Y → Y → Prop}
  {i : X → Y} {m : Γ → Δ} {a b c d : Γ → X} {u v w t : Δ → Y}
  (E : TVMap r s i)
include E

theorem nextLevel (x : Term i m a u) (y : Term i m b v) :
    Aligned s i m (fun z => Next r (a z) (b z)) (fun z => Next s (u z) (v z)) := by
  unfold Next
  apply E.all
  exact .iff' (E.mem .top (.wk y)) (.either (E.mem .top (.wk x)) (E.eq .top (.wk x)))

theorem subsetAt (x : Term i m a u) (y : Term i m b v) :
    Aligned s i m (fun z => G.Sub r (a z) (b z)) (fun z => G.Sub s (u z) (v z)) := by
  unfold G.Sub
  apply E.all
  exact .imp (E.mem .top (.wk x)) (E.mem .top (.wk y))

theorem levelRule (x : Term i m a u) (y : Term i m b v) (h : Term i m c w) :
    Aligned s i m
      (fun z => ∀ q, r q (b z) ↔ ∃ j V, r j (a z) ∧ Reads r (c z) j V ∧ G.Sub r q V)
      (fun z => ∀ q, s q (v z) ↔ ∃ j V, s j (u z) ∧ Reads s (w z) j V ∧ G.Sub s q V) := by
  apply E.all
  apply Aligned.iff' (E.mem .top (.wk y))
  apply E.ex
  apply E.ex
  exact .both (E.mem (.wk .top) (.wk (.wk (.wk x))))
    (.both (E.reads (.wk (.wk (.wk h))) (.wk .top) .top)
      (E.subsetAt (.wk (.wk .top)) .top))

theorem rankStage (x : Term i m a u) (y : Term i m b v) :
    Aligned s i m (fun z => RankStage r (a z) (b z)) (fun z => RankStage s (u z) (v z)) := by
  unfold RankStage
  apply E.ex
  apply E.ex
  apply Aligned.both (E.nextLevel (.wk (.wk x)) (.wk .top))
  apply Aligned.both
  · apply E.all
    apply Aligned.imp (E.mem .top (.wk .top))
    apply E.ex
    apply E.ex
    exact .both (E.mem (.wk .top) (.wk (.wk (.wk (.wk .top)))))
      (E.op (.wk .top) .top (.wk (.wk .top)))
  apply Aligned.both
  · apply E.all
    apply Aligned.imp (E.mem .top (.wk (.wk .top)))
    apply E.ex
    apply Aligned.both (E.reads (.wk (.wk .top)) (.wk .top) .top)
    apply E.all
    exact .imp (E.reads (.wk (.wk (.wk .top))) (.wk (.wk .top)) .top) (E.eq .top (.wk .top))
  apply Aligned.both (E.reads .top (.wk (.wk x)) (.wk (.wk y)))
  apply E.all
  apply E.all
  exact .imp (E.reads (.wk (.wk .top)) (.wk .top) .top)
    (E.levelRule (.wk .top) .top (.wk (.wk .top)))

theorem levelAt (x y : X) : RankStage r x y ↔ RankStage s (i x) (i y) :=
  (E.rankStage (m := i) (.param x) (.param y)).agree x (validImage i x)

#print axioms levelAt
end LTF.CHOICE.Collapse.TVMap
