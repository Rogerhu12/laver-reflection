import LTF.LA2.Reflexivity
import LTF.B.Classify

namespace LTF.LA2
open Laver.Arith
open LTF.A.Model
open LTF.B.HeadCheck (Head row one numCons nonzero checkedHead)
open LTF.Endpoint
open LTF.I.Lines (suffix valid active)

set_option maxRecDepth 4096

/-- The input name is the newly quantified slot. The check remains
B.prfAt on the very suffix named by the ambient slot, in any lane. -/
def hasReflexive : Form 7 :=
  .ex (B.prfAt (.var 1) (B.Internal.nodeT 0 [.var 0,.var 0]))

private theorem excludesAt (p : Form 7)
    (no : ∀ (K : Type) [Ops K] [IsPA K] (σ : Fin 7 → K) (i : K), σ 0 = diag i → ¬ sat σ p) :
    Proof [] (.imp (valid p) (.imp suffix (.neg hasReflexive))) := by
  apply I.consequence
  intro N o a ρ _
  let σ := fun j : Fin 6 => ρ j.succ
  have he : ρ = ext (ρ 0) σ := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  rw [he,sat,sat,sat,hasReflexive,sat_ex]
  rintro v last ⟨i,pr⟩
  let η := ext (ρ 0) σ
  let check : sat (ext (diag i) η) (B.prfAt (.var 1) (.var 0)) :=
    (I.Lines.prf _ _ _).mpr ((I.Lines.prf (ext i η) (.var 1)
      (B.Internal.nodeT 0 [.var 0,.var 0])).mp pr)
  have yes := (I.sat_skip σ (ρ 0) (diag i) p).mp (v last _ check)
  exact no N (ext (diag i) σ) i rfl yes

theorem incompatible : Proof [] (.imp (valid r.truth) (.imp suffix (.neg hasReflexive))) :=
  excludesAt r.truth (by intro K ops pa σ i e; exact refute σ e)

private theorem excludeFor (u : I.Lines.Reading) (h : u.Logical)
    (no : Proof [] (.imp (valid u.truth) (.imp suffix (.neg hasReflexive)))) :
    Proof u.context (.imp (I.Lines.table u.truth).logic (.neg hasReflexive)) := by
  apply Proof.intro
  have head := Proof.here (I.Lines.table u.truth).logic u.context
  have vv := (h.more _).mp head
  exact ((no.weak (by intro p hp; cases hp)).mp vv).mp head.fst.fst

theorem excludesDiagonal (h : r.Logical) :
    Proof r.context (.imp (I.Lines.table r.truth).logic (.neg hasReflexive)) :=
  excludeFor r h incompatible

#print axioms incompatible
#print axioms excludesDiagonal
end LTF.LA2
