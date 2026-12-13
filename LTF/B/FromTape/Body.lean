import LTF.B.FromTape.Conditions
import LTF.A.ArithmeticNum

/-! The schema comparison can use a single ordinary ZF proof.
Its conclusion is an implication between two open bodies with the
same parameter 0. Neither the tape nor its conclusion depends on m. -/
namespace LTF.B.FromTape
open LTF.A.Model LTF.I.Direct
open Laver.Arith (Term Form Proof)

namespace Body

/-- Structural evaluation. No normalization of the large output
numeral by evaluation tactics is required. -/
def read : Term 0 → Nat
  | .var i => Fin.elim0 i
  | .num n => n
  | .add s t => read s + read t
  | .mul s t => read s * read t
  | .pow s t => read s ^ read t

def target : Nat :=
  read (LaverReflection.embedding (LaverReflection.N 0) (LaverReflection.N 1) 0)

variable {M : Type} [Ops M] [IsPA M]

theorem read_correct (t : Term 0) :
    val (Fin.elim0 : Fin 0 → M) t = num (read t) := by
  induction t with
  | var i => exact Fin.elim0 i
  | num i => rfl
  | add s t ih jh => rw [val,read,num_add,ih,jh]
  | mul s t ih jh => rw [val,read,num_mul,ih,jh]
  | pow s t ih jh => rw [val,read,num_pow,ih,jh]

theorem closed : (Source.embeddingCode : M) = num target :=
  read_correct _

theorem lift {d : Tape} {f : Fm} (code : f.code = target)
    (checked : check .zf d (.imp embedding.body f) = true) :
    Implies (num embedding.body.code : M) Source.embeddingCode := by
  rw [closed,← code]
  refine ⟨Syntax.code _,Syntax.code _,?_⟩
  intro p hp
  obtain ⟨t,ht,_⟩ := Scan.appendNum hp (lift_check embedding checked)
  rw [Scan.impNum] at ht
  exact ⟨t,ht⟩

end Body

variable {M : Type} [Ops M] [IsPA M]

theorem retain (body : Implies (num embedding.body.code : M) Source.embeddingCode)
    (ρ : Fin 5 → M) (proof : sat ρ independent.proof) :
    ∃ p, Scan.Valid p ∧ Scan.Has p (ρ 0) ∧ Accepted p (ρ 0) := by
  obtain ⟨B,c,l,ok,root⟩ := Source.read ρ proof
  exact import_proof ok (sideConditions ok) (axiomSteps ok body) root

/-- Change the proof calculus while keeping the actual conclusion.
No hypotheses about arithmetic translation or arithmetical truth. -/
theorem retain_PA {d : Tape} {f : Fm} (code : f.code = Body.target)
    (checked : check .zf d (.imp embedding.body f) = true) :
    Proof [] (.imp independent.proof (.ex (A.Outer.bin prfTE (.var 0) (.var 1)))) := by
  apply close_five
  intro D ops pa ρ
  rw [sat]
  intro proof
  obtain ⟨p,_,_,hp⟩ := retain (Body.lift code checked) ρ proof
  rw [sat_ex]
  refine ⟨p,?_⟩
  rw [binary]
  exact hp

theorem retainWithoutIndex (ρ : Fin 5 → M) (h : ¬ sat ρ Source.hasIndex)
    (proof : sat ρ independent.proof) :
    ∃ p, Scan.Valid p ∧ Scan.Has p (ρ 0) ∧ Accepted p (ρ 0) := by
  obtain ⟨B,c,l,eq,ok,root⟩ := Source.read_exact ρ proof
  exact import_proof ok (sideConditions ok)
    (axiomStepsWhen ok (fun _ _ row => (h (Source.eligible eq row)).elim)) root

/-- No external tape is needed for any source proof without eligible
numeral rows, including both unbounded ZF schemas. -/
theorem noIndex_PA :
    Proof [] (.imp (.neg Source.hasIndex) (.imp independent.proof
      (.ex (A.Outer.bin prfTE (.var 0) (.var 1))))) := by
  apply close_five
  intro D ops pa ρ
  rw [sat,sat]
  intro absent
  rw [sat]
  intro proof
  obtain ⟨p,_,_,hp⟩ := retainWithoutIndex ρ absent proof
  rw [sat_ex]
  refine ⟨p,?_⟩
  rw [binary]
  exact hp

end LTF.B.FromTape
