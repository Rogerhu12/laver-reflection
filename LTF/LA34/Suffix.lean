import LTF.LA34.Inputs
import LTF.LA34.FixedTruth

/-! Instantiate the prior at the actual drop of the original d. Keep
the six ambient slots unchanged between reading a, a → c and c. -/
namespace LTF.LA34
open Laver.Arith LTF.A.Model
open LTF.Endpoint (r)
open LTF.B.HeadCheck (row three)
open LTF.I.References
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

variable {M : Type} [Ops M] [IsPA M]

omit [IsPA M] in
private theorem validAt (ρ : Fin 6 → M) (t : M) (truth : Form 7) :
    sat (ext t ρ) (I.Lines.valid truth) ↔
      (sat (ext t ρ) I.Lines.suffix → ∀ c, Checked t c → sat (ext c ρ) truth) := by
  constructor
  · intro h st c hc
    exact (I.sat_skip ρ t c truth).mp (h st c
      ((I.Lines.prf (ext c (ext t ρ)) (.var 1) (.var 0)).mpr hc))
  · intro h st c hc
    exact (I.sat_skip ρ t c truth).mpr (h st c
      ((I.Lines.prf (ext c (ext t ρ)) (.var 1) (.var 0)).mp hc))

theorem priorAt {ρ : Fin 6 → M} {t z j p i u c : M}
    (g : SatCtx (ext t ρ) r.context) (suf : sat (ext t ρ) I.Lines.suffix)
    (eq : t = row z j p) (du : Drops p i u) (cu : Checked u c) :
    ValidAt (domain ρ) c := by
  obtain ⟨k,hk⟩ := (sat_ex ..).mp suf
  have host : Drops (ρ 3) k t := (sat_suffix ..).mp hk
  have part : Drops t (S i) u := by
    rw [eq]
    exact drops_next _ du
  have small : lt u t := by
    rw [eq]
    exact lt_of_le_of_lt (lt_succ.mp du.2.1) (snd_lt_pair _ _)
  have full := chainDrops host part
  exact (truthAt ρ c).mp (prior r ρ t g u c small ⟨_,full⟩ cu)

/-- Direct A03 when supplied with the whole-suffix inversion. The
component route in SegmentRules does not require this stronger input. -/
theorem mpOfReferences (refs : MP) : r.Apply := by
  apply I.consequence
  intro N ops pa σ g
  obtain ⟨ρ,t,rfl⟩ := splitEnv σ
  rw [sat,validAt]
  intro active suf q chk
  have tag : sat (ext t ρ) (I.Instruction.mp (.var 0)) := ((sat_and ..).mp active).2
  simp only [I.Instruction.mp,I.Instruction.inference,I.Instruction.starts,sat_ex,sat] at tag
  obtain ⟨i,j,a,z,p,e⟩ := tag
  change t = row z (three 1 i j a) p at e
  obtain ⟨_,u,v,du,cu,dv,cv⟩ := refs chk e
  exact (truthAt ρ q).mpr (applyAt (defaultIn ρ) (checkedFormed cv)
    (priorAt g suf e dv cv) (priorAt g suf e du cu))

/-- A04. I4 recovers the actual variable and premise, even for a
nonstandard tape. The diagram argument constructs the updated masks. -/
theorem gen : r.Generalize := by
  apply I.consequence
  intro N ops pa σ g
  obtain ⟨ρ,t,rfl⟩ := splitEnv σ
  rw [sat,validAt]
  intro active suf q chk
  have tag : sat (ext t ρ) (I.Instruction.gen (.var 0)) := ((sat_and ..).mp active).2
  simp only [I.Instruction.gen,I.Instruction.inference,I.Instruction.starts,sat_ex,sat] at tag
  obtain ⟨i,x,a,z,p,e⟩ := tag
  change t = row z (three 2 i x a) p at e
  obtain ⟨_,wire,u,du,cu⟩ := generalization chk e
  apply (truthAt ρ q).mpr
  rw [wire]
  exact universal x (defaultIn ρ) (priorAt g suf e du cu)

#print axioms priorAt
#print axioms mpOfReferences
#print axioms gen
end LTF.LA34
