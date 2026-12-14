import LTF.TOP2.BranchPrograms
import LTF.TOP2.InterfaceTyped

/-!
# A positive branch address pays for the seven table tests

A positive address has a chosen prefix and hence arbitrarily late
realizations of the same program. In the actual left limit clause
the index is nonempty. It therefore gives such an address through
the literal membership test, without using a prior reading.

In particular no failed-trial assumption is needed in addition to
the four existing rank and limit sequents. Their actual production
is a separate task.
-/
namespace LTF.TOP2.Branch
open Laver.Arith LTF.A.Model
open LTF.L1
open LTF.L1.Rows (env atUn atRel)
open LTF.B (Fm ZAx)
open Bill (program)
variable {M : Type} [Ops M]

theorem lateOfSignal (p : Form 10) (ρ : Fin 8 → M) {i : M}
    (yes : signal (readF p) ρ i) : Late (check p ρ) := by
  obtain ⟨n,s,_,chosen,_⟩ := (atRead p ρ i).mp yes
  intro b
  obtain ⟨k,u,hk,ok,_⟩ := chosen.1 b
  exact ⟨k,u,hk,ok⟩

private theorem lateOfMember (p : Form 10) (c : Term 8) (σ : Fin 14 → M) (x : M)
    (member : sat (ext x σ) (Top.member (levels (readF p) c) 7 0 5)) :
    Late (check p (env 6 σ)) := by
  obtain ⟨y,test⟩ := (sat_ex ..).mp member
  have e := ((sat_and ..).mp test).1
  rw [atRel 8] at e
  exact lateOfSignal p (env 6 σ) ((atEdge (readF p) c (env 6 σ) y (σ 4)).mp e)

/-- In the six-name tuple l is arithmetic slot 4, and becomes slot
5 under the bound variable of emptyAt. -/
theorem lateOfLimit (p : Form 10) (c : Term 8) (σ : Fin 14 → M)
    (h : sat σ (Top.leftLimit (levels (readF p) c))) : Late (check p (env 6 σ)) := by
  apply Classical.byContradiction
  intro none
  have empty : sat σ (Top.part (levels (readF p) c) 6 (B.ArithGraph.numeral 0 1)) := by
    intro x _ mem
    exact none (lateOfMember p c σ x mem)
  exact h (fun _ rest => rest (fun nonempty => False.elim (nonempty empty)))

variable (zs : List ZAx) (ps fs : List Fm) (c : Term 8) {Δ : Context 14}

theorem inputOfLimit (asked : ∀ {q : Fm}, q ∈ tableMatrices → ZAx.sep q ∈ zs)
    (left : Proof Δ (Top.leftLimit (levels (readF (program zs ps fs)) c))) :
    Interface.InputOfTests (levels (readF (program zs ps fs)) c) Δ := by
  intro N _ _ σ ctx
  let ρ := env 6 σ
  let w := readF (program zs ps fs)
  have late := lateOfLimit (program zs ps fs) c σ (soundCtx left σ ctx)
  obtain ⟨cert,_⟩ := Bill.collect zs ps fs ρ late
  have t : Traced (signal w ρ) Equalities := cert.map (fun _ _ h => h.1)
  refine ⟨Equalities.World t,Equalities.mem t,⟨reading w c ρ (Equalities.atoms t)⟩,?_⟩
  intro q h
  exact Bill.valid zs ps cert t (z := ZAx.sep q) (asked h)

/-- The original PA fields of T13–T17 on an arbitrary fourteen-slot
context. The same upper interpretation reads every name. -/
theorem tablesOfLimits (asked : ∀ {q : Fm}, q ∈ tableMatrices → ZAx.sep q ∈ zs)
    (left : Proof Δ (Top.leftLimit (levels (readF (program zs ps fs)) c)))
    (right : Proof Δ (Top.rightLimit (levels (readF (program zs ps fs)) c)))
    (src : Proof Δ (Top.sourceRank (levels (readF (program zs ps fs)) c)))
    (tgt : Proof Δ (Top.targetRank (levels (readF (program zs ps fs)) c))) :
    Interface.Components (levels (readF (program zs ps fs)) c) Δ := by
  refine Interface.componentsOfTests (inputOfLimit zs ps fs c asked left)
    ⟨?_,left,right,src,tgt⟩
  apply I.consequence
  intro N _ _ σ _
  simp only [Top.domain,sat_and,atUn 6]
  exact ⟨atUpper ..,atUpper ..,atUpper ..,atUpper ..,atUpper ..,atUpper ..⟩

#print axioms lateOfSignal
#print axioms lateOfLimit
#print axioms inputOfLimit
#print axioms tablesOfLimits
end LTF.TOP2.Branch
