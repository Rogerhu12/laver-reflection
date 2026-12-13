import LTF.LA34.Binders
import LTF.LA34.Connect
import LTF.LA34.Atoms

namespace LTF.LA34
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.Endpoint.Signs (Frame)
open LaverReflection (T slot N)
open LTF.G.UnitPA.Coded (sat_read)
open LTF.F.Joint.Decode (signAt)

set_option maxRecDepth 4096
set_option maxHeartbeats 300000

variable {M : Type} [Ops M] {n : Nat}

variable [IsPA M]

omit [Ops M] [IsPA M] in
private theorem forget (ρ : Fin 6 → M) (c e b p s k v : M) :
    (fun i => ext v (ext k (ext s (ext p (ext b (ext e (ext c ρ))))))
      (param 7 i)) = ρ := by
  funext i
  simp only [param,ext_succ]

private def clauses : Form 13 :=
  .and (Signs.atomic world (slot 10) (slot 11) (slot 12) 13)
    (.and (Signs.propositional (slot 9) (slot 10) (slot 11) (slot 12) 13)
      (Signs.binder world (slot 8) (slot 9) (slot 10) (slot 11) (slot 12) 13))

private def visit : Form 13 :=
  .imp (Signs.hit (slot 9) (slot 11) (slot 12) 13) clauses

private def masks : Form 11 :=
  .and (Signs.hit (slot 9) (slot 6) (slot 7) 11)
    (.and (Signs.hit (slot 10) (slot 6) (slot 7) 11) (.all (.all visit)))

private theorem visitAt (empty : EmptySim M) (σ : Fin 13 → M) :
    sat σ visit ↔ (mark (σ 3) (σ 1) (σ 0) →
      Atoms (σ 2) (σ 1) (σ 0) ∧ Connectives (σ 3) (σ 2) (σ 1) (σ 0) ∧
      Binders (domain (fun i => σ (param 7 i))) (σ 4) (σ 3) (σ 2) (σ 1) (σ 0)) := by
  simp only [visit,sat,Signs.hit,signAt,clauses,sat_and,atomAt empty,connectAt,binderAt]
  <;> rfl

private theorem masksAt (empty : EmptySim M) (ρ : Fin 6 → M) (c e b p s : M) :
    sat (ext s (ext p (ext b (ext e (ext c ρ))))) masks ↔
      mark p c e ∧ mark s c e ∧ Diagram (domain ρ) b p s := by
  simp only [masks,sat_and,Signs.hit,signAt]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [sat]
  refine forall_congr' fun k => ?_
  rw [sat]
  refine forall_congr' fun v => ?_
  rw [visitAt empty,forget]
  <;> rfl

private theorem positiveAt (empty : EmptySim M) (ρ : Fin 6 → M) (c e : M) :
    sat (ext e (ext c ρ)) (Signs.positive world (slot 6) (slot 7) 8) ↔
      Positive (domain ρ) c e := by
  have shape : Signs.positive world (slot 6) (slot 7) 8 =
      Form.all (.ex (.ex masks)) := rfl
  rw [shape,sat]
  refine forall_congr' fun b => ?_
  rw [sat_ex]
  refine exists_congr fun p => ?_
  rw [sat_ex]
  exact exists_congr (masksAt empty ρ c e b p)

/-- The six parameters are unchanged across all suffixes and all assignments. -/
theorem truthOfEmptySim (empty : EmptySim M) (ρ : Fin 6 → M) (c : M) :
    sat (ext c ρ) Signs.truth ↔ ValidAt (domain ρ) c := by
  have shape : Signs.truth = Form.all (.imp (Signs.assignment world (slot 7) 8)
      (Signs.positive world (slot 6) (slot 7) 8)) := rfl
  rw [shape,sat]
  refine forall_congr' fun e => ?_
  rw [sat]
  exact imp_congr (assignedAt ρ c e) (positiveAt empty ρ c e)

#print axioms truthOfEmptySim
end LTF.LA34
