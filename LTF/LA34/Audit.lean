import LTF.LA34.Expansion
import LTF.Endpoint.Remaining

/-! The only external inputs are the two syntactic reference inversions.
They refer to the original suffix of d and to the conclusion currently
being checked. The syntax table concerns the shared premise only. -/
namespace LTF.LA34
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.I.Lines (suffix valid table)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {M : Type} [Ops M]

def Checked (t c : M) : Prop := sat (ext t (ext c Fin.elim0)) B.prfTE

def Earlier (d t c : M) : Prop :=
  ∃ u j, Drops d j u ∧ lt u t ∧ Checked u c

def MPReferences : Prop :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 6 → N) (t c : N),
    sat (ext t ρ) suffix → Checked t c →
    sat (ext t ρ) (I.Instruction.mp (.var 0)) →
    ∃ a, Formed a ∧ Earlier (ρ 3) t a ∧ Earlier (ρ 3) t (binaryCode 3 a c)

def GenReferences : Prop :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 6 → N) (t c : N),
    sat (ext t ρ) suffix → Checked t c →
    sat (ext t ρ) (I.Instruction.gen (.var 0)) →
    ∃ i a, c = binaryCode 4 i a ∧ Formed a ∧ Earlier (ρ 3) t a

variable [IsPA M]

private theorem atSuffix (ρ : Fin 6 → M) (u : M) :
    sat (ext u ρ) suffix ↔ ∃ j, Drops (ρ 3) j u := by
  simp only [suffix,sat_ex,sat_suffix]
  <;> rfl

/-- Instantiate the prior at u, not at the offset j. Supply the actual
suffix witness and the checked conclusion before removing the tape slot. -/
theorem priorAt (ρ : Fin 6 → M) (t c : M)
    (prior : sat (ext t ρ) (F.Internal.Code.below (valid r.truth)))
    (ref : Earlier (ρ 3) t c) : ValidAt (domain ρ) c := by
  obtain ⟨u,j,drop,small,check⟩ := ref
  have previous := (I.Lines.below_iff ρ t (valid r.truth)).mp prior u small
  have hp : sat (ext c (ext u ρ)) (B.prfAt (.var 1) (.var 0)) :=
    (I.Lines.prf _ _ _).mpr check
  have truth := (I.sat_skip ρ u c r.truth).mp
    (previous ((atSuffix ρ u).mpr ⟨j,drop⟩) c hp)
  exact (truthAt ρ c).mp truth

private theorem splitEnv (σ : Fin 7 → M) :
    σ = ext (σ 0) (fun i : Fin 6 => σ i.succ) := by
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

/-- A03. The two prior instantiations share the same premise and
environment. No choice of a preferred conclusion of t is made. -/
theorem mp (refs : MPReferences) : r.Apply := by
  apply I.consequence
  intro N ops pa σ ctx
  let ρ : Fin 6 → N := fun i => σ i.succ
  let t := σ 0
  have prior : sat σ (F.Internal.Code.below (valid r.truth)) := ctx _ (.head _)
  rw [splitEnv σ] at prior ⊢
  intro active tail c proof
  have tag : sat (ext t ρ) (I.Instruction.mp (.var 0)) :=
    ((sat_and ..).mp active).2
  have hc : Checked t c :=
    (I.Lines.prf (ext c (ext t ρ)) (.var 1) (.var 0)).mp proof
  obtain ⟨a,wf,left,right⟩ := @refs N ops pa ρ t c tail hc tag
  apply (I.sat_skip ρ t c r.truth).mpr
  apply (truthAt ρ c).mpr
  exact applyAt (defaultIn ρ) wf (priorAt ρ t a prior left)
    (priorAt ρ t (binaryCode 3 a c) prior right)

/-- A04. The binder comes from this very instruction. The new masks
realize the premise at each demanded update of each legal assignment. -/
theorem gen (refs : GenReferences) : r.Generalize := by
  apply I.consequence
  intro N ops pa σ ctx
  let ρ : Fin 6 → N := fun i => σ i.succ
  let t := σ 0
  have prior : sat σ (F.Internal.Code.below (valid r.truth)) := ctx _ (.head _)
  rw [splitEnv σ] at prior ⊢
  intro active tail c proof
  have tag : sat (ext t ρ) (I.Instruction.gen (.var 0)) :=
    ((sat_and ..).mp active).2
  have hc : Checked t c :=
    (I.Lines.prf (ext c (ext t ρ)) (.var 1) (.var 0)).mp proof
  obtain ⟨i,a,eq,wf,ref⟩ := @refs N ops pa ρ t c tail hc tag
  apply (I.sat_skip ρ t c r.truth).mpr
  apply (truthAt ρ c).mpr
  rw [eq]
  exact generalizeAt i (defaultIn ρ) wf (priorAt ρ t a prior ref)

example : r = F.Joint.Decode.reading candidate test Signs.truth Signs.level := rfl
example : q = E.Coded.restriction := rfl
example : a.sim = Raw.sim edge := rfl

#check (Remaining.mp : Remaining → Proof r.context
  (.imp (table r.truth).mp (valid r.truth)))
#check (Remaining.gen : Remaining → Proof r.context
  (.imp (table r.truth).gen (valid r.truth)))
#check (mp : MPReferences → Proof r.context
  (.imp (table r.truth).mp (valid r.truth)))
#check (gen : GenReferences → Proof r.context
  (.imp (table r.truth).gen (valid r.truth)))

example (m : MPReferences) (g : GenReferences) (logic : r.Logical) (zf : r.ZF)
    (top : Proof r.selected (r.level.inst I.Lines.Reading.height))
    (down : r.Back) (base : r.Base) (rd : r.Read) : r.plan.Matrix :=
  r.readMatrix B.classify logic zf top down base (mp m) (gen g) rd

#print axioms priorAt
#print axioms mp
#print axioms gen
end LTF.LA34
