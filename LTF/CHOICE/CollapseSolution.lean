import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseAtoms

/-! The formula asserting that a branch exists is transferred as
a whole, including the internal histories at every index. -/
namespace LTF.CHOICE.Collapse.TVMap
open LTF.G
variable {X Y Γ Δ : Type} [Scope Y Δ] {r : X → X → Prop} {s : Y → Y → Prop}
  {i : X → Y} {m : Γ → Δ} (E : TVMap r s i)
  {a b c : Γ → X} {u v w : Δ → Y}
include E

theorem history (x : Term i m a u) (y : Term i m b v) (z : Term i m c w) :
    Aligned s i m (fun t => History r (a t) (b t) (c t))
      (fun t => History s (u t) (v t) (w t)) := by
  unfold History
  apply E.all
  apply Aligned.iff' (E.mem .top (.wk z))
  apply E.ex
  apply E.ex
  exact .both (E.mem (.wk .top) (.wk (.wk (.wk y))))
    (.both (E.reads (.wk (.wk (.wk x))) (.wk .top) .top)
      (E.op (.wk .top) .top (.wk (.wk .top))))

theorem cofinal (x : Term i m a u) (y : Term i m b v) (z : Term i m c w) :
    Aligned s i m (fun t => Cofinal r (a t) (b t) (c t))
      (fun t => Cofinal s (u t) (v t) (w t)) := by
  unfold Cofinal
  apply Aligned.both (E.maps x y z)
  apply E.all
  apply Aligned.imp (E.mem .top (.wk z))
  apply E.ex
  apply E.ex
  exact .both (E.reads (.wk (.wk (.wk x))) (.wk .top) .top)
    (E.mem (.wk (.wk .top)) .top)

theorem solution {d : Γ → X} {e : Δ → Y}
    (x : Term i m a u) (y : Term i m b v) (z : Term i m c w) (h : Term i m d e) :
    Aligned s i m (fun t => Solution r (a t) (b t) (Reads r (c t)) (d t))
      (fun t => Solution s (u t) (v t) (Reads s (w t)) (e t)) := by
  unfold Solution Follows
  apply Aligned.both (E.maps h x y)
  apply E.all
  apply E.all
  apply Aligned.imp (E.reads (.wk (.wk h)) (.wk .top) .top)
  apply E.ex
  exact .both (E.history (.wk (.wk (.wk h))) (.wk (.wk .top)) .top)
    (E.reads (.wk (.wk (.wk z))) .top (.wk .top))

theorem branches (d K A : X) :
    (∃ f, Solution r d K (Reads r A) f) ↔
      ∃ f, Solution s (i d) (i K) (Reads s (i A)) f := by
  have q : Aligned s i i (fun _ => ∃ f, Solution r d K (Reads r A) f)
      (fun _ => ∃ f, Solution s (i d) (i K) (Reads s (i A)) f) := by
    apply E.ex
    exact E.solution (.param d) (.param K) (.param A) .top
  exact q.agree d (validImage i d)

#print axioms branches
end LTF.CHOICE.Collapse.TVMap
