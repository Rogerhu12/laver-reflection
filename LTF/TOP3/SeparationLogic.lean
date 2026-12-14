import LTF.TOP3.CommandEx

/-! From a covariant membership test and its reply condition to the
signed biconditional. No excluded-middle step on a table bit is used. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.LA2.Checker
variable {M W : Type} [Ops M] [IsPA M] {F : Frame M W} {D : Test F}
  {s : M → Sign F} {R : M → W → W → Prop} {d a b c : M} {w v : W}

namespace Logic
variable (g : Logic d (Test.top F) s R)
include g

theorem introPair (l : lt (arrow a (conj b c)) d)
    (take : ∀ {u}, D u → (s a).pos u → (s b).pos u ∧ (s c).pos u)
    (p : D w) (step : F.Step (num 3) w v) :
    (s (arrow a (conj b c))).pos v := by
  rw [numeral 2] at step
  apply (g.imp l).abstracted (P := D) _ step p
  intro u y e f
  obtain ⟨left,right⟩ := take f.1 f.2.1
  exact (s _).reject.clash (g.andYes (argR l) e left right) ((s _).neg.stable e f.2.2)

theorem denyPair (l : lt (conj b c) d)
    (deny : ∀ {u}, D u → (s b).pos u → (s c).pos u → False)
    (p : D w) (step : F.Step (num 2) w v) :
    ¬ (s (conj b c)).pos w := by
  intro h
  unfold conj at h
  rw [g.flip l] at h
  have sub := insideNeg l
  have r := g.imp sub
  have yes : (s (arrow b (opposite c))).pos v := by
    rw [numeral 1] at step
    apply r.abstracted (P := D) _ step p
    intro y z e f
    have no := (s c).reject.now (P := D.both (s b).pos)
      (fun q => deny q.1 q.2) e ⟨f.1,f.2.1⟩
    have good : (s (opposite c)).pos z := by rw [g.flip (argR sub)]; exact no
    exact (s _).reject.clash good ((s _).neg.stable e f.2.2)
  exact (s _).reject.clash yes ((s _).neg.stable step h)

theorem elimPair (l : lt (arrow (conj b c) a) d)
    (reply : ∀ {u}, D u → (s b).pos u → (s c).pos u → (s a).neg u → False)
    (p : D w) (step : F.Step (num 3) w v) :
    (s (arrow (conj b c) a)).pos v := by
  rw [numeral 2] at step
  apply (g.imp l).abstracted (P := D) _ step p
  intro u y e f
  exact g.denyPair (D := D.both (s a).neg) (argL l)
    (fun q b c => reply q.1 b c q.2) ⟨f.1,f.2.2⟩ e f.2.1

theorem separateAt (l : lt (iffC a (conj b c)) d)
    (take : ∀ {u}, D u → (s a).pos u → (s b).pos u ∧ (s c).pos u)
    (reply : ∀ {u}, D u → (s b).pos u → (s c).pos u → (s a).neg u → False)
    (p : D w) (step : F.Step (num 5) w v) :
    (s (iffC a (conj b c))).pos v := by
  obtain ⟨u,j,k⟩ := Frame.parts (i := 3) (j := 2) step
  exact g.andYes l k (g.introPair (conjLow l).1 take p j)
    (g.elimPair (conjLow l).2 reply p j)

end Logic

#print axioms Logic.separateAt
end LTF.TOP3.Command
