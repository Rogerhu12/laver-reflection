import LTF.B.Recode.History

/-! Read the ordinary certificate backwards along the very iteration
selected by Raw.raw. The local row hypothesis sees only its saved tail. -/
namespace LTF.B.Recode
open Laver.Arith (PA)
open LTF.A.Model
open HeadCheck (Runs runId runLit runTl runHd runIf runBoth runEq sndOf fstOf nonzero)
open Raw.TapeAux (good pop)

variable {M : Type} [Ops M] [IsPA M]

theorem tailBound {z w : M} (h : Runs Raw.A.id.tl z w) : le w z := by
  obtain ⟨u,hu,⟨hz,hw⟩ | ⟨v,hv⟩⟩ := runTl h
  · rw [hw]
    exact zero_le _
  · rw [← runId hu,hv]
    exact le_of_lt (snd_lt_pair _ _)

theorem popBound (z w : M) (h : Runs (pop Raw.wf (Raw.ax embedding)) z w) : le w z := by
  obtain ⟨u,v,_,_,⟨_,hw⟩ | ⟨_,hw⟩⟩ := runIf h
  · exact tailBound hw
  · rw [runId hw]
    exact le_refl _

def RowStep (D : Type) [Ops D] := ∀ z p : D,
  Runs (good Raw.wf (Raw.ax embedding)) z (num 1) →
  Runs Raw.A.id.tl z p → Saved p → Saved z

omit [IsPA M] in
theorem backPop (step : RowStep M) (z w : M)
    (h : Runs (pop Raw.wf (Raw.ax embedding)) z w) (hw : Saved w) : Saved z := by
  obtain ⟨u,v,hu,hv,⟨eq,hp⟩ | ⟨_,hi⟩⟩ := runIf h
  · rw [eq,runLit hv] at hu
    exact step z w hu hp hw
  · rw [runId hi] at hw
    exact hw

theorem readTop {a : Raw.A} {x q r p y : M}
    (src : ∀ u, Runs a x u → u = HeadCheck.row q r p)
    (h : Runs a.hd.child x y) : y = q := by
  have head : ∀ u, Runs a.hd x u → u = pair (num 0) (pair q (pair r (num 0))) :=
    fun _ hu => HeadCheck.hdOf src hu
  exact HeadCheck.hdOf (a := a.hd.tl) (q := pair r (num 0))
    (fun _ hu => HeadCheck.tlOf head hu) h

theorem fromRaw (step : RowStep M) {d q : M}
    (h : Runs (Raw.verify embedding) (pair d q) (num 1)) : Built q := by
  change Runs (Raw.raw Raw.wf (Raw.ax embedding)) (pair d q) (num 1) at h
  unfold Raw.raw at h
  obtain ⟨u,v,hu,hv,⟨_,bad⟩ | ⟨ne,ok⟩⟩ := runIf h
  · exact (HeadCheck.oneNe (runLit bad)).elim
  have hd : d ≠ num 0 := by
    rw [← fstOf hu,← runLit hv]
    exact ne
  obtain ⟨iter,last⟩ := runBoth ok
  obtain ⟨z,hs,hz⟩ := runEq iter
  rw [runLit hz] at hs
  have saved : Saved d := iterBack savedDefinable (fun _ hh => fstOf hh)
    popBound (backPop step) hs savedEmpty
  obtain ⟨s,b,H,mem⟩ := saved
  rcases (H d mem).2 with eq | ⟨t,r,p,e,ht,_⟩
  · exact (hd eq).elim
  subst d
  obtain ⟨w,h₁,h₂⟩ := runEq last
  have top : w = t := readTop (a := Raw.A.id.hd) (r := r) (p := p)
    (fun _ hh => fstOf hh) h₁
  exact (top.symm.trans (sndOf h₂)) ▸ ht

theorem rawStepPA (step : ∀ (D : Type) [Ops D] [IsPA D], RowStep D) : PA (baseStep produced) := by
  apply completeness
  intro D _ _ q d
  rw [sat,HeadCheck.satGraph,HeadCheck.valPair,satPlug,satProduced]
  exact fun h => fromRaw (step D) h

end LTF.B.Recode
