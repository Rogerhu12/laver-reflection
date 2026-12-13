import LTF.LA2.Root
import LTF.LA2.Atomic

namespace LTF.LA2
open Laver.Arith
open LTF.A.Model
open LTF.Endpoint
open LTF.Endpoint.Signs
open LaverReflection (T slot N)
open LTF.G.UnitPA.Coded (sat_read)
open LTF.F.Joint.Decode (signAt)
open LTF.B.HeadCheck (numCons)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M] {n : Nat}

theorem refute (σ : Fin 7 → M) {i : M} (hc : σ 0 = diag i) :
    ¬ sat σ Signs.truth := by
  let f := frameAt (slot 4) (slot 3) (N 0) (N 0)
  intro h
  obtain ⟨u,hi,hu⟩ := zeroList i
  obtain ⟨ρ,he,eq,hit,rule⟩ := rootRule σ (quotient f interior) u (h u (admissible σ f hu))
  exact atomicZero ρ f i (he.symm ▸ hi) (eq.trans hc) hit rule

theorem codeEq : (num (B.Fm.eq 0 0).code : M) = diag (num 0) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,numCons]
  rfl

def diagonal : Form 7 :=
  (F.Internal.skip Signs.truth).inst
    (B.Internal.nodeT 0 [.var 0,.var 0])

theorem rejectsAll : Proof [] (.neg diagonal) := by
  apply I.consequence
  intro N o a ρ _
  rw [sat,diagonal,sat_inst]
  let σ := fun j : Fin 6 => ρ j.succ
  have e : ρ = ext (ρ 0) σ := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  intro h
  have hs : sat (ext (diag (ρ 0)) (ext (ρ 0) σ)) (F.Internal.skip Signs.truth) := by
    rw [← e]
    exact h
  exact refute _ (i := ρ 0) rfl ((I.sat_skip σ _ _ Signs.truth).mp hs)

/-- The conclusion code is fixed here. No restriction at all is placed
on z, the trial, the index, the tape, the parameters or the block. -/
theorem rejectsRefl : Proof [] (.neg (Signs.truth.inst (.num (B.Fm.eq 0 0).code))) := by
  apply I.consequence
  intro N o a ρ _
  rw [sat,sat_inst]
  exact refute _ codeEq

#print axioms rejectsAll
#print axioms rejectsRefl
end LTF.LA2
