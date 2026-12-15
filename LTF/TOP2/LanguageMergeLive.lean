import LTF.TOP2.LanguageMergeStream
import LTF.TOP2.LanguageLive

/-!
# Recovering the table tests from the chosen left limit

A member in the quotient yields a raw member through the existential
in the membership probe. That raw edge already gives arbitrarily late
certificates of the same program. The four original limit and rank
sequents can therefore be used on any context of six names.
-/
namespace LTF.TOP2.Branch.Merge
open Laver.Arith LTF.A.Model LTF.L1
open LTF.L1.Rows (env atRel)
open LTF.B (Fm)
open FullInput (axiomsAt diagonal tests)
variable {M : Type} [Ops M] [IsPA M]

omit [IsPA M] in
theorem lateOfRawMember (p : Form 10) (c : Term 8) {j : Nat}
    (σ : Fin (8+j) → M) (i k : Fin (8+j))
    (hit : sat σ (Top.member (levels (readF p) c) j i k)) :
    Late (check p (env j σ)) := by
  obtain ⟨x,test⟩ := (sat_ex ..).mp hit
  have e := ((sat_and ..).mp test).1
  rw [atRel (j+1)] at e
  exact lateOfSignal p (env j σ) ((atEdge (readF p) c (env j σ) x (σ k)).mp e)

theorem lateOfEdge (p : Form 10) (ρ : Fin 8 → M) (x y : M)
    (edge : signal (wrapper (readF p)) ρ (atom 1 x y)) :
    Late (check p ρ) := by
  rcases (atWrapper (readF p) ρ 1 x y).mp edge with ⟨e,_⟩|⟨_,member⟩
  · exact ((by decide : (1 : Nat) ≠ 0) e).elim
  apply Classical.byContradiction
  intro none
  apply member
  intro z _ both
  apply both
  intro raw _
  exact none (lateOfRawMember p (.num 0) (j := 3) (ext z (ext x (ext y ρ))) 0 2 raw)

private theorem lateOfMember (p : Form 10) (c : Term 8) (σ : Fin 14 → M) (x : M)
    (h : sat (ext x σ) (Top.member (levels (wrapper (readF p)) c) 7 0 5)) :
    Late (check p (env 6 σ)) := by
  obtain ⟨y,test⟩ := (sat_ex ..).mp h
  have e := ((sat_and ..).mp test).1
  rw [atRel 8] at e
  exact lateOfEdge p (env 6 σ) y (σ 4)
    ((atEdge (wrapper (readF p)) c (env 6 σ) y (σ 4)).mp e)

theorem lateOfLimit (p : Form 10) (c : Term 8) (σ : Fin 14 → M)
    (h : sat σ (Top.leftLimit (levels (wrapper (readF p)) c))) :
    Late (check p (env 6 σ)) := by
  apply Classical.byContradiction
  intro none
  have empty : sat σ (Top.part (levels (wrapper (readF p)) c) 6
      (B.ArithGraph.numeral 0 1)) := by
    intro x _ mem
    exact none (lateOfMember p c σ x mem)
  exact h (fun _ rest => rest (fun nonempty => False.elim (nonempty empty)))

variable (ss rs ps more : List Fm) (c : Term 8) {Δ : Context 14}

theorem inputOfLimit (left : Proof Δ (Top.leftLimit (levels (output ss rs ps more) c))) :
    Interface.InputOfTests (levels (output ss rs ps more) c) Δ := by
  intro N _ _ σ ctx
  let p := Bill.program (axiomsAt (diagonal.body :: charges ss) rs)
    (tests (query ps)) (FullInput.Nested.roots more)
  have late := lateOfLimit p c σ (soundCtx left σ ctx)
  obtain ⟨t,L,_,_,pay,_⟩ := onBranch ss rs ps more (env 6 σ) late
  exact ⟨L.World,L.mem,⟨L.reading (Equalities.atoms t) c⟩,tables pay⟩

theorem tablesOfLimits
    (left : Proof Δ (Top.leftLimit (levels (output ss rs ps more) c)))
    (right : Proof Δ (Top.rightLimit (levels (output ss rs ps more) c)))
    (src : Proof Δ (Top.sourceRank (levels (output ss rs ps more) c)))
    (tgt : Proof Δ (Top.targetRank (levels (output ss rs ps more) c))) :
    Interface.Components (levels (output ss rs ps more) c) Δ :=
  Interface.componentsOfTests (inputOfLimit ss rs ps more c left)
    ⟨FullInput.labels _ _,left,right,src,tgt⟩

#print axioms lateOfRawMember
#print axioms lateOfEdge
#print axioms lateOfLimit
#print axioms inputOfLimit
#print axioms tablesOfLimits
end LTF.TOP2.Branch.Merge
