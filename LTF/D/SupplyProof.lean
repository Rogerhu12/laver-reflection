import LTF.D.InternalTrial

/-! Use the closed D theorem for each arity. Keep the input and
the checked output under a single block of existential binders. -/
namespace LTF.D.Internal.Supply

open Laver.Arith

theorem dataProof : PA dataSentence := LTF.D.coordinates
theorem trialProof : PA supply := LTF.D.supply
theorem windowProof : PA supply3 := packWindow.mp dataProof
theorem tripleProof : PA supply5 := LTF.D.supplyTriple

/-- The very same code and all 31 hidden fields realize both the
geometric input and the concrete checker, including zero and both cells. -/
def jointTrial : Form 2 := hide 2 31 (.and slots.source slots.checked)

theorem checkTogether : Proof [] (.imp source jointTrial) := by
  have h := Proof.here slots.source []
  exact hideImp 2 31 (p := slots.source) (q := .and slots.source slots.checked)
    (.intro (.pair h (slots.project.closed.mp h)))

theorem jointSupply : PA (.imp ltSentence (.all (.ex jointTrial))) := by
  have r : PA raw := packRaw.mp dataProof
  have h : PA (.imp (.all (.ex source)) (.all (.ex jointTrial))) := by
    apply Proof.intro
    apply Proof.gen
    exact (mapEx checkTogether).closed.mp (Proof.here (.all (.ex source)) []).fresh
  exact r.chain h

end LTF.D.Internal.Supply
