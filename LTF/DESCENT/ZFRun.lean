import LTF.DESCENT.BasicZF

/-! Soundness for the unchanged ZF checker on adjacent readings.
The theorem takes no validity premise for any of the nine branches. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.RULES.RawTree
open LTF.LA2.Checker (WF)
open LTF.DESCENT.Code
open LTF.B.Raw.ZACode (fixed scheme sepA replA)
variable {M α β : Type} [Ops M] [IsPA M] {r : α → α → Prop} {s : β → β → Prop}
  {D : G.Level r} {F : G.Level s} {j : α → β} {A : G.Adj D F j}
  {L : World M D.World} {U : World M F.World}

namespace Slices
variable (a : Slices A L U) {z q : M}

theorem literal {c : B.ZAx} (run : Runs (fixed c) (pair z q) (num 1))
    (ok : L.Valid (num c.form.code)) : L.Valid q := by
  obtain ⟨_,r,s⟩ := runEq (a := B.Raw.A.id)
    (b := .lit (B.cons c.code c.form.code)) run
  have eq := (runId r).symm.trans (runLit s)
  rw [numCons] at eq
  rwa [(pair_inj eq).2]

include a in
theorem zf (h : Runs B.Raw.zf (pair z q) (num 1)) : L.Valid q := by
  unfold B.Raw.zf at h
  rcases runEither h with ax|h
  · exact literal ax a.extensional
  rcases runEither h with ax|h
  · exact literal ax a.empty
  rcases runEither h with ax|h
  · exact literal ax a.pairing
  rcases runEither h with ax|h
  · exact a.four .unions ax
  rcases runEither h with ax|h
  · exact a.four .powers ax
  rcases runEither h with ax|h
  · exact literal ax a.infinity
  rcases runEither h with ax|h
  · exact literal ax a.foundation
  rcases runEither h with ax|ax
  · exact a.four .sep ax
  · exact a.four .repl ax

end Slices
end LTF.DESCENT
