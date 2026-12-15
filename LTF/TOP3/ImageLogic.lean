import LTF.TOP3.UniqueDrop

/-! Explicit cost rules for excluding an existential conjunction.
The projected context carries the original output being queried. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.LA2.Checker
variable {M W : Type} [Ops M] [IsPA M] {F : Frame M W}
  {D : Test F} {s : M → Sign F} {R : M → W → W → Prop}
  {d x a b n : M} {w v : W}

variable (g : Logic d (Test.top F) s R)
include g

theorem Logic.rejectConjunction (l : lt (conj a b) d)
    (deny : Closes n ((D.both (s a).pos).both (s b).pos)) :
    Closes (S (S n)) (D.both (s (conj a b)).pos) := by
  rintro w v step ⟨p,h⟩
  unfold conj at h
  rw [g.flip l] at h
  have sub := insideNeg l
  have yes : (s (arrow a (opposite b))).pos v := by
    apply (g.imp sub).abstracted (P := D) _ step p
    intro y z e f
    have no := (s b).reject.abstracted deny e ⟨f.1,f.2.1⟩
    have good : (s (opposite b)).pos z := by rw [g.flip (argR sub)]; exact no
    exact (s _).reject.clash good ((s _).neg.stable e f.2.2)
  exact (s _).reject.clash yes ((s _).neg.stable step h)

theorem Logic.denySome {A : Test F} (l : lt (existsC x a) d)
    (update : ∀ {w u}, D w → R x w u → A u)
    (deny : Closes n (A.both (s a).pos)) :
    Closes (S (S (S n))) (D.both (s (existsC x a)).pos) := by
  rintro w v step ⟨q,yes⟩
  apply (s _).reject.clash ((s _).pos.stable step yes)
  apply g.exNoAt l step q
  intro w u v e test change
  exact (s _).reject.abstracted deny e (update test change)

#print axioms Logic.rejectConjunction
#print axioms Logic.denySome
end LTF.TOP3.Command