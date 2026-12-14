import LTF.DESCENT.Inductive

/-! All nine ZF checks use the same initial segment. The four
collection arguments refer to arbitrary internal matrix codes. -/
namespace LTF.DESCENT
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.RULES.RawTree
open LTF.LA2.Checker (WF)
open LTF.DESCENT.Code
open LTF.B.Raw.ZACode (fixed scheme sepA replA)
variable {M X Y : Type} [Ops M] [IsPA M] {L : World M X} {U : World M Y}

namespace Ambient
variable (u : Ambient U)
include u

theorem extensional : U.Valid (num B.ZAx.ext.form.code) := by
  intro e
  apply (U.standard _ e).mpr
  simp [B.ZAx.form,B.Fm.Holds,B.holds_iffF,B.Fm.setAt]
  exact u.ext

theorem empty : U.Valid (num B.ZAx.empty.form.code) := by
  intro e
  apply (U.standard _ e).mpr
  simp [B.ZAx.form,B.holds_exF,B.holds_emptyAt,B.Fm.setAt]
  exact u.emptyRow

theorem pairing : U.Valid (num B.ZAx.pair.form.code) := by
  intro e
  apply (U.standard _ e).mpr
  simp [B.ZAx.form,B.Fm.Holds,B.holds_exF,B.holds_iffF,B.holds_orF,B.Fm.setAt]
  intro x y
  obtain ⟨z,hz⟩ := u.emptyRow
  obtain ⟨v,hv⟩ := u.insert z x
  obtain ⟨p,hp⟩ := u.insert v y
  exact ⟨p,fun t => by simp only [hp,hv,hz t,false_or]⟩

theorem foundation : U.Valid (num B.ZAx.foundation.form.code) := by
  intro e
  apply (U.standard _ e).mpr
  simp [B.ZAx.form,B.Fm.Holds,B.holds_exF,B.holds_emptyAt,B.holds_andF,B.Fm.setAt]
  exact fun d x h => u.minimal d ⟨x,h⟩

end Ambient

namespace Initial

theorem literal {z q : M} {c : B.ZAx} (run : Runs (fixed c) (pair z q) (num 1))
    (ok : L.Valid (num c.form.code)) : L.Valid q := by
  obtain ⟨_,r,s⟩ := runEq (a := B.Raw.A.id)
    (b := .lit (B.cons c.code c.form.code)) run
  have eq := (runId r).symm.trans (runLit s)
  rw [numCons] at eq
  rwa [(pair_inj eq).2]

variable (c : Initial L U) (u : Ambient U)
include c u

theorem zf : L.ZF := by
  intro z q h
  unfold B.Raw.zf at h
  rcases runEither h with ax|h
  · exact literal ax (c.lift.back (wfNumeral _) u.extensional)
  rcases runEither h with ax|h
  · exact literal ax (c.lift.back (wfNumeral _) u.empty)
  rcases runEither h with ax|h
  · exact literal ax (c.lift.back (wfNumeral _) u.pairing)
  rcases runEither h with ax|h
  · exact c.four u .unions ax
  rcases runEither h with ax|h
  · exact c.four u .powers ax
  rcases runEither h with ax|h
  · exact literal ax (c.infinity u)
  rcases runEither h with ax|h
  · exact literal ax (c.lift.back (wfNumeral _) u.foundation)
  rcases runEither h with ax|ax
  · exact c.four u .sep ax
  · exact c.four u .repl ax

theorem accepts {d q m : M} (covers : ∀ n, Uses d n → le n m)
    (action : Uses d m → Nonempty (u.numbers.Motion m))
    (present : (∃ n, Uses d n) → Uses d m) (ok : I.References.Checked d q) : L.Valid q := by
  refine L.sound (c.zf u) ?_ ok
  intro n z i p h pass
  have used : Uses d n := ⟨z,i,p,h,pass⟩
  obtain ⟨a⟩ := action (present ⟨n,used⟩)
  have test := extraProgram pass
  exact c.lift.back (Dial.formed test) (a.valid u.insert (covers n used) test)

end Initial
end LTF.DESCENT
