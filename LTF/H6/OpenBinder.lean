import LTF.H6.BlockRead
import LTF.H6.BlockHorn

/-! The successor step for the fixed H6 block. The same trial quantifier
appears in the parent, the number test and the child. If a trial exists,
open its actual positive diagram. The label and the two positive
assignments then work at all trials because the chosen world is fixed. -/
namespace LTF.H6.Binders
open Laver.Arith LTF.A.Model
open LTF.F.Internal
open LTF.F.Joint.Decode (semanticCtx)
variable {M : Type} [Ops M] [IsPA M]

theorem witness {ρ : Fin 5 → M} {e d p : M} (a : Across ρ (Realizes e d (wrapper d p))) :
    ∃ x, Across ρ (Number x) ∧ Across ρ (Realizes (pair x e) (S d) p) := by
  by_cases h : ∃ u, TrialAt ρ u
  · obtain ⟨u,trial⟩ := h
    obtain ⟨x,numX,child⟩ := openName (a u trial)
    exact ⟨x,fun _ _ => numX,fun _ _ => child⟩
  · exact ⟨num 1,fun u hu => (h ⟨u,hu⟩).elim,fun u hu => (h ⟨u,hu⟩).elim⟩

theorem step {ρ : Fin 5 → M} {e k : M} (h : State ρ e (S k)) :
    ∃ x, Across ρ (Number x) ∧ State ρ (pair x e) k := by
  obtain ⟨b,c,d,p,inst,eq,len,proof,real⟩ := h
  obtain ⟨w,child,shape⟩ := invert proof
  subst p
  obtain ⟨x,nr,hx⟩ := witness real
  refine ⟨x,nr,b,c,S d,w,inst,eq,?_,child,hx⟩
  rw [len,succ_add,add_succ]

theorem openAt (ρ : Fin 9 → M) : sat ρ (Block.openBinder block) := by
  rw [Block.openBinder,Chase.splitAt,sat]
  intro k
  rw [sat]
  intro e
  rw [sat,parentAt,sat_ex]
  intro h
  obtain ⟨x,nr,child⟩ := step h
  exact ⟨pair x e,(sat_and ..).mpr ⟨domainAt ρ x e k nr,(childAt ..).mpr child⟩⟩

theorem one : Proof (semanticCtx truth) (Block.openBinder block) := by
  apply I.consequence
  intro A o pa ρ _
  exact openAt ρ

#print axioms step
#print axioms one
end LTF.H6.Binders