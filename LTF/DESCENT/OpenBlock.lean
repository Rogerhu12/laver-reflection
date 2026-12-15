import LTF.DESCENT.WitnessBlock
import LTF.H6.BlockHorn

/-! Preserve the translated variable layout through possibly nonstandard
binder blocks. Only the witnesses below the current depth are read. -/
namespace LTF.DESCENT.World
open LTF.A.Model LTF.H6
open LTF.B.ArithGraph (InOmega)
variable {M X : Type} [Ops M] [IsPA M] (w : World M X)

def Words (d e : M) := ∀ i, lt i d → InOmega w.mem (w.value e (add i (num 3)))

theorem wordsDef : Definable₂ w.Words := by
  unfold Definable₂ Words
  simp only [← w.readNat]
  apply dp_all
  apply dp_imp
  · apply dp_lt <;> apply dt_var
  apply app₂ w.readsDef
  · unfold Binders.natGuard Binders.existsAt Binders.conj Binders.un Binders.bin
    repeat' first | apply dt_pair | apply dt_add | apply dt_const | apply dt_var
  apply dt_var

theorem appendWord {d e : M} {x : X} (h : w.Words d e) (hx : InOmega w.mem x) :
    w.Words (S d) (w.put e (add d (num 3)) x) := by
  intro i hi
  rcases lt_succ.mp hi with lo | rfl
  · have ne : add i (num 3) ≠ add d (num 3) := by
      intro eq
      have id := add_right_cancel eq
      subst d
      exact lt_irrefl _ lo
    rw [w.other _ _ ne]
    exact h _ lo
  rw [w.here]
  exact hx

omit [IsPA M] in
theorem provDef : Definable₄ (Binders.Prov (M := M)) := by
  unfold Definable₄ Binders.Prov
  apply Cutoff.dp_sat
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · apply dt_var
  refine Fin.cases ?_ (fun k => ?_) j
  · apply dt_var
  refine Fin.cases ?_ (fun l => ?_) k
  · apply dt_var
  refine Fin.cases ?_ (fun n => Fin.elim0 n) l
  apply dt_var

def Opened (t c : M) := ∃ p e, Binders.Prov (num 0) c t p ∧ w.reads p e ∧ w.Words t e

theorem unroll {t c a u : M} (input : Binders.Prov t c (num 0) a)
    (ok : w.reads a u) : w.Opened t c := by
  apply Classical.byContradiction
  intro no
  let P := fun k => ∀ d p e, add k d = t → Binders.Prov k c d p →
    w.reads p e → ¬ w.Words d e
  have defP : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_imp
    · apply dp_eq
      · apply dt_add <;> apply dt_var
      apply dt_const
    apply dp_imp
    · apply app₄ provDef <;> first | apply dt_var | apply dt_const
    apply dp_imp
    · apply app₂ w.readsDef <;> apply dt_var
    apply dp_not
    apply app₂ w.wordsDef <;> apply dt_var
  have start : P (num 0) := by
    intro d p e h row r ws
    rw [zero_add] at h
    subst d
    exact no ⟨p,e,row,r,ws⟩
  have step : ∀ k, P k → P (S k) := by
    intro k ih d p e h row r ws
    obtain ⟨q,m,rfl⟩ := Binders.invert row
    obtain ⟨x,n,y⟩ := (w.readWrapper _ _ _).mp r
    apply ih (S d) q _ _ m y (w.appendWord ws n)
    rwa [add_succ,← succ_add]
  exact induction_on t defP start step (num 0) a u (add_zero t) input ok
    (fun i hi => (not_lt_zero i hi).elim)

end LTF.DESCENT.World
