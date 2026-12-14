import LTF.DESCENT.Profile

/-! Include the distinguished period translation. In particular we
use the actual register output for a nonzero input, without assuming
that this input is a standard numeral. -/
namespace LTF.DESCENT.Translate
open Laver.Arith LTF.A.Model LTF.B.HeadCheck
open LTF.B.Internal
open LTF.I.References (bindEx Checked)
variable {M : Type} [Ops M] [IsPA M] {n : Nat}

omit [IsPA M] in
private theorem exprNeg (ρ : Fin 9 → M) (a : B.X) :
    Shape (val ρ (expr Circuit.regs (.neg a))) :=
  .inl ⟨val ρ (listT [expr Circuit.regs a]),rfl⟩

private theorem numNeg (p : B.Fm) : Shape (num p.neg.code : M) := by
  rw [B.Fm.code]
  exact .inl ⟨_,numCons _ _⟩

theorem graphShape (ρ : Fin n → M) (k q : Term n)
    (h : sat ρ (I.SigmaGraph.graph k q)) : Shape (val ρ q) := by
  by_cases z : sat ρ (I.SigmaGraph.zero k q)
  · have eq : val ρ q = num (B.sigmaCode 0) := ((sat_and ..).mp z).2
    rw [eq]
    exact numNeg _
  obtain ⟨j,hj⟩ := (sat_ex ..).mp (h z)
  obtain ⟨η,carry,ok⟩ := bindEx (ext j ρ) 9 _ ((sat_and ..).mp hj).2
  have eq : val η (upN 9 q.lift) =
      val η ((expr Circuit.regs (B.X.goal B.sigmaHat)).sub (slots (n+1) 9)) :=
    ((sat_and ..).mp ok).2
  rw [carry,val_lift,val_sub] at eq
  rw [eq]
  exact exprNeg _ _

theorem translation {x q : M} (h : sat (ext x (ext q Fin.elim0)) I.fixedBackend.translate) :
    Shape q := by
  let ρ := ext x (ext q Fin.elim0)
  by_cases h0 : sat ρ (I.Translation.special (.var 0) (.var 1))
  · obtain ⟨k,hk⟩ := (sat_ex ..).mp h0
    exact graphShape (ext k ρ) (.var 0) (.var 1 : Term 2).lift ((sat_and ..).mp hk).2
  have ord : sat ρ (A.Outer.bin I.Translate.ordinary (.var 0) (.var 1)) :=
    ((sat_and ..).mp (h h0)).2
  exact ordinary ((I.Lines.binary ρ I.Translate.ordinary (.var 0) (.var 1)).mp ord)

theorem accepted (τ : Fin 3 → M) (acc : sat τ I.datum.accepted) :
    ∃ q, Checked (τ 0) q ∧ Shape q := by
  have h : sat τ (A.Outer.checked I.fixedBackend (.var 2) (.var 1) (.var 0)) :=
    ((sat_and ..).mp acc).2
  rw [A.Outer.checked,sat_ex] at h
  obtain ⟨x,hx⟩ := h
  obtain ⟨q,hq⟩ := (sat_ex ..).mp hx
  rw [sat_and,sat_and,I.Lines.binary,I.Lines.binary] at hq
  exact ⟨q,hq.2.2,translation (x := x) hq.2.1⟩

theorem localOutput (ρ : Fin 6 → M) (t : M) (ctx : SatCtx (ext t ρ) H6.Pieces.ctx) :
    ∃ q, Checked (ρ 3) q ∧ Shape q := by
  have loc : SatCtx ρ (H6.Time.localCtx H6.r.plan) :=
    (raise_iff t).mp fun _ h => ctx _ (.tail _ (.tail _ h))
  have acc : sat ρ I.datum.accepted.lift.lift.lift := loc _ (.tail _ (.tail _ (.head _)))
  simp only [Form.lift,sat_sub] at acc
  exact accepted (fun i : Fin 3 => ρ i.succ.succ.succ) acc

end LTF.DESCENT.Translate
