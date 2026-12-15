import LTF.CHOICE.Scope
import LTF.CHOICE.TapeStep
import LTF.CHOICE.ImageBound

namespace LTF.CHOICE.Collapse.TVMap
open G
variable {X Y Γ Δ : Type} [Scope Y Δ] {r : X → X → Prop} {s : Y → Y → Prop}
  {i : X → Y} {m : Γ → Δ} {a b c d : Γ → X} {u v w t : Δ → Y}
  (E : TVMap r s i)
include E

theorem serialRule (l : Term i m a u) (z : Term i m b v) (A : Term i m c w) :
    Aligned s i m (fun e => Serial r (a e) (b e) (Reads r (c e)))
      (fun e => Serial s (u e) (v e) (Reads s (w e))) := by
  unfold Serial
  apply E.all
  apply Aligned.imp (E.mem .top (.wk l))
  apply E.all
  apply Aligned.imp (E.maps .top (.wk .top) (.wk (.wk z)))
  apply E.ex
  exact .both (E.mem .top (.wk (.wk (.wk z))))
    (E.reads (.wk (.wk (.wk A))) (.wk .top) .top)

theorem dependentChoice (l : Term i m a u) :
    Aligned s i m (fun e => DC r (a e)) (fun e => DC s (u e)) := by
  unfold DC
  apply E.all
  apply E.all
  apply Aligned.imp (E.serialRule (.wk (.wk l)) (.wk .top) .top)
  apply E.ex
  exact E.solution (.wk (.wk (.wk l))) (.wk (.wk .top)) (.wk .top) .top

theorem belowChoice (x : X) : BelowDC r x ↔ BelowDC s (i x) := by
  have p : Aligned s i i (fun _ => BelowDC r x) (fun _ => BelowDC s (i x)) := by
    unfold BelowDC
    apply E.all
    exact .imp (E.mem .top (.param x)) (E.dependentChoice .top)
  exact p.agree x (validImage i x)

end LTF.CHOICE.Collapse.TVMap

namespace LTF.CHOICE.Collapse
open G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {k m : X → Y} {δ d U L : X} {B : Base r} {F : Base s}
  {P : LTF.CHOICE.Poset r} {Q : LTF.CHOICE.Poset s} {H : P.Cond → Prop} {K : Q.Cond → Prop}

namespace Step
variable (T : Step B F δ k m)
include T

theorem regularUp (h : Regular r d) : Regular s (k d) := by
  have v := T.inclusion (fun _ => d) (LTF.B.EmbeddingFormula.limit (0 : Fin 1)).body
  rw [TOP2.holds_limit,TOP2.holds_limit] at v
  exact ⟨v.mp h.limit,((T.inclusion.asTV d).regularAbove d d).mp h.bound⟩

theorem dcUp (h : BelowDC r d) : BelowDC s (k d) :=
  ((T.inclusion.asTV d).belowChoice d).mp h

#print axioms regularUp
#print axioms dcUp
end Step
end LTF.CHOICE.Collapse
