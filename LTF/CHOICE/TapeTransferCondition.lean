import LTF.CHOICE.Scope
import LTF.CHOICE.TapeTransferColumns

namespace LTF.CHOICE.Collapse.TVMap
open G
variable {X Y Γ Δ : Type} [Scope Y Δ] {r : X → X → Prop} {s : Y → Y → Prop}
  {i : X → Y} {m : Γ → Δ} {a b c d : Γ → X} {u v w t : Δ → Y}
  (E : TVMap r s i)
include E

theorem injected (x : Term i m a u) (y : Term i m b v) (z : Term i m c w) :
    Aligned s i m (fun e => Injects r (a e) (b e) (c e))
      (fun e => Injects s (u e) (v e) (w e)) := by
  unfold Injects
  apply Aligned.both (E.maps x y z)
  apply E.all
  apply E.all
  apply E.all
  have h := Term.wk (Term.wk (Term.wk x))
  exact .imp (E.reads h (.wk (.wk .top)) .top)
    (.imp (E.reads h (.wk .top) .top) (E.eq (.wk (.wk .top)) (.wk .top)))

theorem location (x : Term i m a u) (y : Term i m b v) :
    Aligned s i m (fun e => Located r (a e) (b e)) (fun e => Located s (u e) (v e)) := by
  unfold Located
  apply E.ex
  exact E.reads (.wk x) (.wk y) .top

theorem smallDomain (l K : X) (x : Term i m a u) :
    Aligned s i m (fun e => Small r l K (a e)) (fun e => Small s (i l) (i K) (u e)) := by
  unfold Small
  apply E.all
  apply Aligned.imp (E.injected .top (.param l) (.param K))
  apply E.ex
  apply Aligned.both (E.mem .top (.param l))
  apply E.all
  apply E.all
  exact .imp (E.reads (.wk (.wk (.wk .top))) (.wk .top) .top)
    (.imp (E.location (.wk (.wk (.wk (.wk x)))) .top) (E.mem (.wk .top) (.wk (.wk .top))))

def Form (r : X → X → Prop) (d K L t : X) :=
  (∀ p, r p t → ∃ x y, r x K ∧ Reads r L x y ∧ OP r x y p) ∧
    Compatible r t t ∧ Small r d K t

omit E in
theorem formIff (r : X → X → Prop) (l K L t : X) :
    Form r l K L t ↔ Condition r l K L t :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.typed,h.one,h.small⟩⟩

theorem form (l K L : X) (x : Term i m a u) :
    Aligned s i m (fun e => Form r l K L (a e))
      (fun e => Form s (i l) (i K) (i L) (u e)) := by
  unfold Form
  apply Aligned.both
  · apply E.all
    apply Aligned.imp (E.mem .top (.wk x))
    apply E.ex
    apply E.ex
    exact .both (E.mem (.wk .top) (.param K))
      (.both (E.reads (.param L) (.wk .top) .top) (E.op (.wk .top) .top (.wk (.wk .top))))
  apply Aligned.both _ (E.smallDomain l K x)
  unfold Compatible
  apply E.all
  apply E.all
  apply E.all
  have h := Term.wk (Term.wk (Term.wk x))
  exact .imp (E.reads h (.wk (.wk .top)) (.wk .top))
    (.imp (E.reads h (.wk (.wk .top)) .top) (E.eq (.wk .top) .top))

theorem conditions {P : LTF.CHOICE.Poset r} {l K L : X} (h : Presents r l K L P) :
    ∀ x, s x (i P.base) ↔ Condition s (i l) (i K) (i L) x := by
  have a : Aligned s i i (fun _ => ∀ x, r x P.base ↔ Form r l K L x)
      (fun _ => ∀ x, s x (i P.base) ↔ Form s (i l) (i K) (i L) x) := by
    apply E.all
    exact .iff' (E.mem .top (.param P.base)) (E.form l K L .top)
  have b := (a.agree l (validImage i l)).mp (fun x => (h.carrier x).trans (formIff _ _ _ _ _).symm)
  exact fun x => (b x).trans (formIff _ _ _ _ _)

#print axioms conditions
end LTF.CHOICE.Collapse.TVMap
