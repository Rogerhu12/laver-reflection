import LTF.DESCENT.NoAccept
import LTF.DESCENT.PeriodInput

/-! At the original count the distinguished branch cannot occur.
Every surviving translated instance exposes a bounded matrix in
the same world, at the original arity and on the original input. -/
namespace LTF.DESCENT
open Laver.Arith LTF.A.Model LTF.H6
open LTF.TOP3.High
open LTF.I.Translate.PAInd (Derived matrixRow)
variable {M X : Type} [Ops M] [IsPA M] {ρ : Fin 6 → M} {x q t m c : M}

theorem ClosedInput.unrecognized (h : ClosedInput ρ x t m c) (host : Host (core ρ)) (k : M) :
    ¬ Special.Instance (num A.sigmaBlock.code) (pair k (num 0)) x := by
  intro fixed
  rw [h.target] at fixed
  have first : Special.Instance (core ρ 2) (core ρ 1) (pair t c) :=
    ⟨t,m,c,h.source,rfl,h.cert⟩
  exact h.noAccept host (PeriodInput.witness host first fixed)

theorem ClosedInput.ordinary (h : ClosedInput ρ x t m c) (host : Host (core ρ))
    (g : Given (tail ρ) x q) :
    sat (ext (pair t c) (ext q Fin.elim0)) I.Translate.ordinary := by
  let σ := ext x (ext q Fin.elim0)
  have ns : ¬ sat σ (I.Translation.special (.var 0) (.var 1)) := by
    intro special
    obtain ⟨k,u⟩ := (sat_ex ..).mp special
    apply h.unrecognized host k
    exact Special.decode _ _ _ _ ((sat_and ..).mp u).1
  have raw : sat σ (A.Outer.bin I.Translate.ordinary (.var 0) (.var 1)) :=
    ((sat_and ..).mp (g.2 ns)).2
  rw [← h.target]
  exact (I.Lines.binary σ I.Translate.ordinary (.var 0) (.var 1)).mp raw

theorem ClosedInput.extract (h : ClosedInput ρ x t m c) (host : Host (core ρ))
    (g : Given (tail ρ) x q) {w : World M X} {e : M} (r : w.reads q e) :
    Formed (pair t c) (num 0) ∧
      ∃ p v, Derived I.Translate.program (matrixRow c t p) ∧ w.Words t v ∧ w.reads p v := by
  obtain ⟨p,v,row,read,words⟩ := w.unroll (Binders.peel _ _ _ (h.ordinary host g)) r
  exact ⟨Inst.closed_result h.cert,p,v,World.zeroRow row,words,read⟩

theorem ClosedInput.reject (h : ClosedInput ρ x t m c) (host : Host (core ρ))
    (g : Given (tail ρ) x q) {w : World M X} (matrix : w.MatrixAt t c) (e : M) :
    ¬ w.reads q e :=
  fun yes => h.noAccept host (w.accept matrix (h.ordinary host g) yes)

end LTF.DESCENT
