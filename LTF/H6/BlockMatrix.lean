import LTF.H6.BlockRead
import LTF.LA7.Zero

/-! Reuse the independent zero-counter inversion from LA7. The
continuation and the selected clause here refer to the new world
and time. All four witnesses and the assignment are preserved. -/
namespace LTF.H6.Binders
open Laver.Arith
open LTF.A.Model hiding slot
open LTF.Endpoint.Signs (binds value assignment get)
open LTF.G.UnitPA.Coded (sat_read)
open LaverReflection (N no eitherF slot someF both each arr eqn)
open LTF.F.Internal
open LTF.F.Joint.Decode (coordinate emptyEq semanticCtx)
set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M]

private theorem finalEvidenceAt (σ : Fin 11 → M) :
    sat σ (evidence (slot 5) (slot 8) (slot 9) (worldAt (N 0)) 11) ↔
      Realizes (σ 5) (σ 2) (σ 1) := by
  simp only [evidence,binds,assignment,worldAt,Diagonal.world,value,Endpoint.Signs.get,
    each,arr,eitherF,no,eqn,both,someF,sat_ex,sat_and,sat,sat_read,sat_suffix,
    Read.positive,Choice.sat_positive,Names.Code.sat_dom]
  <;> rfl

theorem selectedAt (ρ : Fin 5 → M) (e : M) (s : State ρ e (num 0)) :
    sat (ext e ρ) block.selected := by
  obtain ⟨b,c,d,p,inst,eq,len,prov,real⟩ := s
  change sat _ (Read.residual (slot 5) (N 0) (slot 3) true 6)
  simp only [Read.residual,someF,both,eqn,sat_ex,sat_and,↓reduceIte,sat_instanceGraph]
  refine ⟨b,c,d,p,?_,eq,len,?_,?_⟩
  · rw [InstanceAt,sat_instanceGraph] at inst
    exact inst
  · let σ := ext p (ext d (ext c (ext b (ext e ρ))))
    have f := sound (LA7.zeroBlock [] (.var 2) (.var 1) (.var 0)) σ
    rw [sat] at f
    exact f ((provAt σ (.num 0) (.var 2) (.var 1) (.var 0)).mpr prov)
  · apply (namesAt ρ (ext p (ext d (ext c (ext b (ext e ρ)))))
      (evidence (slot 5) (slot 8) (slot 9)) (by
        intro u
        repeat' first | apply coordinate | rfl | exact emptyEq)).mpr
    intro u hu
    exact (finalEvidenceAt (ext u (ext p (ext d (ext c (ext b (ext e ρ))))))).mpr (real u hu)

theorem lastAt (ρ : Fin 9 → M) (e : M) :
    sat (ext e ρ) (Block.last (Block.body block)) ↔ State (fieldsAt ρ) e (num 0) := by
  rw [Block.last,Block.atCount,sat_sub,Block.body,sat_sub]
  refine Iff.trans ?_ (stateAt ..)
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ block.continuation)
  repeat' first | apply coordinate | rfl | exact emptyEq

theorem signAt (ρ : Fin 9 → M) (e : M) :
    sat (ext e ρ) (Block.sign block) ↔ sat (ext e (fieldsAt ρ)) block.selected := by
  rw [Block.sign,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ block.selected)
  repeat' first | apply coordinate | rfl | exact emptyEq

theorem matrix (Γ : Context 9) : Proof Γ (Block.matrix block) := by
  apply I.consequence
  intro A ops pa ρ _
  rw [Block.matrix,sat]
  intro e
  rw [sat,lastAt,signAt]
  exact selectedAt _ _

theorem endAt : Proof (semanticCtx truth) (Block.matrix block) := matrix _

#print axioms selectedAt
#print axioms endAt
end LTF.H6.Binders