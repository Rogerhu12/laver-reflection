import LTF.TOP3.CommandOr

/-! A pointwise disjunction rule for the three positive tests.
Negative signs need not be logical complements at a world. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.LA2.Checker
variable {M W : Type} [Ops M] [IsPA M] {F : Frame M W}
  {D : Test F} {s : M → Sign F} {R : M → W → W → Prop}
  {d x a b c : M} {w v : W}

variable (f : Logic d (Test.top F) s R)
include f

theorem Logic.iffOrBy (hc : lt (iffC a (disj b c)) d)
    (read : ∀ {u}, D u → ((s a).pos u ↔ (s b).pos u ∨ (s c).pos u))
    (e : F.Step (num 5) w v) (q : D w) :
    (s (iffC a (disj b c))).pos v := by
  obtain ⟨_,h,k⟩ := Frame.parts (i := 3) (j := 2) e
  rw [numeral 2] at h
  apply f.andYes hc k
  · apply (f.imp (conjLow hc).1).abstracted (P := D) _ h q
    rintro u z step ⟨d₁,yes,no⟩
    exact (s _).reject.clash (f.orYes (iffLow hc).2 step ((read d₁).mp yes))
      ((s _).neg.stable step no)
  apply (f.imp (conjLow hc).2).abstracted (P := D) _ h q
  rintro u z step ⟨d₁,yes,no⟩
  obtain ⟨o,j,_⟩ := Frame.parts (i := 1) (j := 1) step
  have n : (s c).neg o := (s c).reject.now (P := D.both (s a).neg)
    (fun q t => (s a).reject.clash ((read q.1).mpr (.inr t)) q.2) j ⟨d₁,no⟩
  have m : (s (opposite b)).pos o := by
    rw [f.flip (argL (iffLow hc).2)]
    exact (s b).reject.now (P := D.both (s a).neg)
      (fun q t => (s a).reject.clash ((read q.1).mpr (.inl t)) q.2) j ⟨d₁,no⟩
  exact (f.imp (iffLow hc).2).clash ⟨m,n⟩ ((s _).pos.stable j yes)

#print axioms Logic.iffOrBy
end LTF.TOP3.Command