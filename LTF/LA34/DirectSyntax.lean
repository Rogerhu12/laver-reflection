import LTF.LA34.Formation

/-! Keep the output equality of the direct scan when applying the
formation test. The terminal output check and the row test use distinct
projections, respectively on the input pair and on the suffix. -/
namespace LTF.LA34
open Laver.Arith (Term)
open LTF.A.Model LTF.B.HeadCheck
open LTF.B.Raw.TapeAux (good pop)

variable {M : Type} [Ops M] [IsPA M]
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private theorem scanRow {a r p q : M} (wf ax : B.Raw.A)
    (h : Runs (B.Raw.raw wf ax) (pair (row a r p) q) (num 1)) :
    Runs wf q (num 1) := by
  let t := row a r p
  unfold B.Raw.raw at h
  obtain ⟨u,v,hu,hv,⟨_,hz⟩|⟨_,ok⟩⟩ := runIf h
  · exact (oneNe (runLit hz)).elim
  obtain ⟨scan,output⟩ := runBoth ok
  obtain ⟨z,hiter,hz⟩ := runEq scan
  have first : Runs (good wf ax) t (num 1) := by
    apply Classical.byContradiction
    intro no
    have eq := stationary hiter (d := t) (fun _ g => fstOf g) (by
      intro w hw
      obtain ⟨i,j,hi,hj,⟨e,_⟩|⟨_,stay⟩⟩ := runIf hw
      · exact (no ((e.trans (runLit hj)) ▸ hi)).elim
      · exact runId stay)
    exact nonzero _ _ (eq.symm.trans (runLit hz))
  obtain ⟨c,hc,eq⟩ := runEq output
  have h1 : ∀ w, Runs B.Raw.A.id.hd.hd (pair t q) w →
      w = pair (num 0) (pair a (pair r (num 0))) :=
    fun _ g => hdOf (q := p) (fun _ f => fstOf f) g
  have e : c = a := hdOf (a := B.Raw.A.id.hd.hd.tl) (q := pair r (num 0))
    (fun _ f => tlOf h1 f) hc
  have h2 : ∀ w, Runs B.Raw.A.id.hd t w →
      w = pair (num 0) (pair a (pair r (num 0))) := fun _ g => fstOf g
  unfold good at first
  obtain ⟨x,hx,check⟩ := runComp (runBoth (runBoth first).2).1
  have ex : x = a := hdOf (a := B.Raw.A.id.hd.tl) (q := pair r (num 0))
    (fun _ f => tlOf h2 f) hx
  rw [← sndOf eq,e,← ex]
  exact check

theorem directFormedAt {n : Nat} (ρ : Fin n → M) (d q : Term n)
    (h : sat ρ ((B.Raw.verify B.embedding).graph (B.Internal.pairT d q) (.num 1))) :
    Formed (val ρ q) := by
  have head := directHead ρ d q h
  rw [satGraph,valPair] at h
  apply formedOfRun
  generalize val ρ d = t at head h
  cases head <;> exact scanRow B.Raw.wf (B.Raw.ax B.embedding) h

#print axioms directFormedAt
end LTF.LA34
