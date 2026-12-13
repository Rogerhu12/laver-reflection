import LTF.LD.Align

/-! The conclusion of a selected suffix is unique even across different
accepting lanes. Use the actual first row, without a standard proof length
or a totality assumption for arbitrary programs. -/
namespace LTF.LD
open Laver.Arith
open LTF.A.Model
open LTF.B.HeadCheck
open LTF.L1.Back
open LTF.F.Internal (skip)

variable {M : Type} [Ops M] [IsPA M]

theorem headOf (ρ : Fin 10 → M) {q p : M}
    (e : ρ 3 = row q (one 0 (one 8 (ρ 2))) p) (h : sat ρ checked) :
    q = ρ 0 := by
  rw [checked,skip,sat_sub,skip,sat_sub,B.prfAt,satUnion,satUnion] at h
  rcases h with s|f|t
  · have hd : sat ρ direct := by
      rw [direct,skip,sat_sub,skip,sat_sub]
      exact s
    rw [direct,skip,sat_sub,skip,sat_sub,L1.ZFStep.directLane,satGraph,valPair] at hd
    change Runs (B.Raw.raw B.Raw.wf (B.Raw.ax B.embedding)) (pair (ρ 3) (ρ 0)) (num 1) at hd
    rw [e] at hd
    exact (scanAxiom hd).1
  · refine (hornHead ρ q p e ?_).1
    rw [horn,skip,sat_sub,skip,sat_sub]
    exact f
  · exact (L1.ZFStep.noSplice _ q (one 8 (ρ 2)) p e t).elim

def tailEnv (ρ : Fin 10 → M) : Fin 9 → M := fun i => ρ i.succ

theorem uniqueAt {r : I.Lines.Reading} {ρ : Fin 10 → M}
    (ctx : SatCtx ρ (aligned r)) (d : M)
    (hd : sat (ext d (tailEnv ρ)) checked) : d = ρ 0 := by
  have tag : sat ρ (I.Instruction.schemeAt (.var 1) (.var 0) : Form 8).lift.lift :=
    ctx _ (.tail _ (.tail _ (.tail _ (.head _))))
  rw [Form.lift,sat_sub,Form.lift,sat_sub] at tag
  simp only [I.Instruction.schemeAt,I.Instruction.starts,sat_ex,sat] at tag
  obtain ⟨q,p,e⟩ := tag
  change ρ 3 = row q (one 0 (one 8 (ρ 2))) p at e
  have hc : sat ρ checked := ctx _ (.tail _ (.head _))
  exact (headOf (ext d (tailEnv ρ)) (q := q) (p := p) e hd).symm.trans (headOf ρ e hc)

end LTF.LD
