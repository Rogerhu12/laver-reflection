import LTF.TOP3.SeparationLogic
import LTF.TOP3.CommandOr

/-! A positive equality can first arise after moving. Consequently
the pair argument uses the implication rules on both directions of
the equivalence, without deciding either equality. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.LA2.Checker
variable {M W : Type} [Ops M] [IsPA M] {F : Frame M W} {D : Test F}
  {s : M → Sign F} {R : M → W → W → Prop} {d a b c : M} {w v : W}

namespace Logic
variable (g : Logic d (Test.top F) s R)
include g

theorem intoChoice (l : lt (arrow a (disj b c)) d)
    (take : ∀ {u}, D u → (s a).pos u → (s b).pos u ∨ (s c).pos u)
    (p : D w) (step : F.Step (num 3) w v) :
    (s (arrow a (disj b c))).pos v := by
  rw [numeral 2] at step
  apply (g.imp l).abstracted (P := D) _ step p
  intro u y e f
  exact (s _).reject.clash (g.orYes (argR l) e (take f.1 f.2.1)) ((s _).neg.stable e f.2.2)

theorem fromChoice (l : lt (arrow (disj b c) a) d)
    (give : ∀ {u}, D u → (s b).pos u ∨ (s c).pos u → (s a).pos u)
    (p : D w) (step : F.Step (num 3) w v) :
    (s (arrow (disj b c) a)).pos v := by
  rw [numeral 2] at step
  apply (g.imp l).abstracted (P := D) _ step p
  intro u y e f
  obtain ⟨z,r,t⟩ := Frame.parts (i := 1) (j := 1) e
  let P := D.both (s a).neg
  have noB : (s b).neg z := (s b).reject.now (P := P)
    (fun q h => (s a).reject.clash (give q.1 (.inl h)) q.2) r ⟨f.1,f.2.2⟩
  have noC : (s c).neg z := (s c).reject.now (P := P)
    (fun q h => (s a).reject.clash (give q.1 (.inr h)) q.2) r ⟨f.1,f.2.2⟩
  have yes : (s (opposite b)).pos z := by rw [g.flip (argL (argL l))]; exact noB
  exact (s _).reject.clash ((s _).pos.stable e f.2.1) ((g.imp (argL l)).block t yes noC)

theorem choiceAt (l : lt (iffC a (disj b c)) d)
    (read : ∀ {u}, D u → ((s a).pos u ↔ (s b).pos u ∨ (s c).pos u))
    (p : D w) (step : F.Step (num 5) w v) :
    (s (iffC a (disj b c))).pos v := by
  obtain ⟨u,r,t⟩ := Frame.parts (i := 3) (j := 2) step
  exact g.andYes l t (g.intoChoice (conjLow l).1 (fun h => (read h).mp) p r)
    (g.fromChoice (conjLow l).2 (fun h => (read h).mpr) p r)

end Logic
#print axioms Logic.choiceAt
end LTF.TOP3.Command
