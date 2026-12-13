import LTF.LA34.Inputs
import LTF.LA34.FixedTruth

/-! In a splice I4 reads three checked components in the original
six-slot environment. The intermediate implication has no independent
certificate. It is proved here by the inner application. -/
namespace LTF.LA34.Segments
open Laver.Arith (Form Proof)
open LTF.A.Model LTF.B.HeadCheck
open LTF.Endpoint (r)
open LTF.I.References
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {M : Type} [Ops M] [IsPA M]

private theorem acquire {ρ : Fin 6 → M} {t u c : M}
    (check : Available (reading (some r.truth) ρ) t u c) :
    Formed c ∧ ValidAt (domain ρ) c :=
  ⟨checkedFormed check.2.1,(truthAt ρ c).mp check.2.2⟩

theorem splice {ρ : Fin 6 → M} {t u q : M}
    (left : LeftCase (reading (some r.truth) ρ) t u q) : ValidAt (domain ρ) q := by
  rcases left with direct|⟨f,b,s,k,c,_,_,_,hf,hb⟩
  · exact (acquire direct).2
  obtain ⟨wf,vc⟩ := acquire hb
  exact applyAt (defaultIn ρ) wf vc (acquire hf).2

theorem application {ρ : Fin 6 → M} {t p i j a q : M}
    (parts : DataAt (reading (some r.truth) ρ) t t p i j a q) : ValidAt (domain ρ) q := by
  obtain ⟨u,v,_,_,left,right⟩ := parts
  have major := splice left
  have minor : Formed a ∧ ValidAt (domain ρ) a := by
    rcases right with direct|⟨c,s,y,z,_,_,_,part⟩
    · exact acquire direct
    · exact acquire part
  exact applyAt (defaultIn ρ) minor.1 minor.2 major

/-- A03 on all actual checked segments, including overlapping scans. -/
theorem mpStep :
    Proof (segmentContext r) (.imp (I.Instruction.mp (.var 0)) (segmentValid r.truth)) := by
  apply I.consequence
  intro N ops pa σ g
  obtain ⟨ρ,t,rfl⟩ := splitEnv σ
  rw [sat,satSegment]
  intro tag st q chk
  simp only [I.Instruction.mp,I.Instruction.inference,I.Instruction.starts,sat_ex,sat] at tag
  obtain ⟨i,j,a,z,p,e⟩ := tag
  change t = row z (three 1 i j a) p at e
  exact (truthAt ρ q).mpr (application (readParts r g st e chk).2)

/-- A04 on a segment. The new binder and its index come from the same
wire. The smaller checker is read by I4's original-or-segment prior. -/
theorem genStep :
    Proof (segmentContext r) (.imp (I.Instruction.gen (.var 0)) (segmentValid r.truth)) := by
  apply I.consequence
  intro N ops pa σ g
  obtain ⟨ρ,t,rfl⟩ := splitEnv σ
  rw [sat,satSegment]
  intro tag st q chk
  simp only [I.Instruction.gen,I.Instruction.inference,I.Instruction.starts,sat_ex,sat] at tag
  obtain ⟨i,x,a,z,p,e⟩ := tag
  change t = row z (three 2 i x a) p at e
  obtain ⟨_,wire,u,du,cu⟩ := generalization chk e
  have su : Segment (ρ 3) u := by
    rw [e] at st
    exact st.drop (drops_next _ du)
  have sm : lt u t := by
    rw [e]
    exact lt_of_le_of_lt (lt_succ.mp du.2.1) (snd_lt_pair _ _)
  have minor := onPrior r g sm su cu
  rw [wire]
  exact (truthAt ρ _).mpr (universal x (defaultIn ρ) ((truthAt ρ a).mp minor))

#print axioms mpStep
#print axioms genStep
end LTF.LA34.Segments
