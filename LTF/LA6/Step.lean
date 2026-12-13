import LTF.LA6.Read
import LTF.LA6.Horn
import LTF.LA6.Empty
import LTF.LA6.Positive

/-! A06 for H5's fixed data. The trial quantifier precedes the hidden
valuation. We never exchange it with the existential for the new name. -/
namespace LTF.LA6
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.F.Internal
open LTF.F.Joint.Decode (completeCtx semanticCtx)
open LaverReflection (slot someF both)
set_option maxRecDepth 2048
set_option maxHeartbeats 240000
set_option pp.proofs false

variable {M : Type} [Ops M] [IsPA M]

/-- At a successor, any trial at the prescribed length would require
a positive localization equality. The current interior has no such
equality, even for two identical names. -/
theorem excludesTrial {ρ : Fin 5 → M} {e k b c d p : M}
    (hs : Names ρ e (S k) b c d p) {w : M} (hp : p = wrapper d w) :
    ∀ u, ¬ TrialAt ρ u := by
  intro u trial
  have h := hs u trial
  rw [positiveAt,someF,sat_ex] at h
  obtain ⟨v,hv⟩ := h
  rw [both,sat_and,both,sat_and] at hv
  let σ := ext v (ext u (ext p (ext d (ext c (ext b (ext e (ext (S k) ρ)))))))
  exact noPositive σ (Signs.frameAt (slot 11) clock (LaverReflection.N 0)
    (LaverReflection.N 0)) d w hp noSim hv.2.2

/-- Keep the very same closed instance and matrix code. The new depth
is the successor of the old depth and the child Horn atom is forced
by the original program. Without trials every new name passes. -/
theorem step {ρ : Fin 5 → M} {e k : M} (h : State ρ e (S k)) :
    (∀ u, ¬ TrialAt ρ u) ∧ ∀ x, State ρ (pair x e) k := by
  obtain ⟨b,c,d,p,inst,eq,len,proof,names⟩ := h
  obtain ⟨w,child,shape⟩ := invert proof
  have none := excludesTrial names shape
  refine ⟨none, fun x => ⟨b,c,S d,w,inst,eq,?_,child,?_⟩⟩
  · rw [len,succ_add,add_succ]
  · exact fun u hu => (none u hu).elim

/-- Diagnostic for the fixed interface. This conditional incompatibility
does not assume that the semantic context or any particular trial exists. -/
theorem noStart (ρ : Fin 9 → M) (k u : M) (ht : ρ 1 = S k)
    (hu : TrialAt (fieldsAt ρ) u) : ¬ sat ρ (Block.beginBlock block) := by
  intro h
  rw [Block.beginBlock,Block.top,sat_inst,Block.atCount,sat_sub,Block.body,sat_sub] at h
  have init : sat (ext (num 0) (ext (ρ 1) (fieldsAt ρ))) block.continuation := by
    refine Eq.mp ?_ h
    apply congrArg (fun σ => sat σ block.continuation)
    repeat' first | apply F.Joint.Decode.coordinate | rfl | exact F.Joint.Decode.emptyEq
  rw [ht,stateAt] at init
  exact (step init).1 u hu

theorem openAt (ρ : Fin 9 → M) : sat ρ (Block.openBinder block) := by
  rw [Block.openBinder,Chase.splitAt,sat]
  intro k
  rw [sat]
  intro e
  rw [sat,parentAt,sat_ex]
  intro h
  obtain ⟨none,child⟩ := step h
  refine ⟨pair (num 0) e,(sat_and ..).mpr ⟨domainAt ρ (num 0) e k none,?_⟩⟩
  exact (childAt ..).mpr (child (num 0))

/-- The precise A06 sequent, with no other package as input. -/
theorem one : Proof (semanticCtx Signs.truth) (Block.openBinder block) := by
  apply completeCtx
  intro N o pa ρ _
  exact openAt ρ

end LTF.LA6
