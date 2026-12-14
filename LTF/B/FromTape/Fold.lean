import LTF.B.FromTape.History
import LTF.B.FromTape.ScanTotal

/-! Evaluation of the actual bottom-up syntax program in a PA model.
The stack invariant records results even at indices which do not
represent formulas. -/
namespace LTF.B.FromTape.Fold
open LTF.A.Model LTF.B.HeadCheck Scan
variable {M : Type} [Ops M] [IsPA M] {n u v x i : M} {a : Raw.A}

def Fields (n u v : M) : Prop :=
  (∀ k t s, n = pair k (pair t s) → u = t) ∧
  (∀ k t w s, n = pair k (pair t (pair w s)) → v = w)

private theorem hd_le (h : Runs a.hd x v) : ∃ z, Runs a x z ∧ le v z := by
  obtain ⟨z,hz,⟨e,g⟩|⟨b,e⟩⟩ := runHd h
  · exact ⟨z,hz,.inr (g.trans e.symm)⟩
  · exact ⟨z,hz,.inl (by rw [e]; exact fst_lt_pair v b)⟩

private theorem tl_le (h : Runs a.tl x v) : ∃ z, Runs a x z ∧ le v z := by
  obtain ⟨z,hz,⟨e,g⟩|⟨b,e⟩⟩ := runTl h
  · exact ⟨z,hz,.inr (g.trans e.symm)⟩
  · exact ⟨z,hz,.inl (by rw [e]; exact snd_lt_pair b v)⟩

private theorem tl_lt (h : Runs a.tl x v) (ne : n ≠ num 0)
    (det : ∀ z, Runs a x z → z = n) : lt v n := by
  obtain ⟨z,hz,⟨e,_⟩|⟨b,e⟩⟩ := runTl h
  · exact (ne ((det z hz).symm.trans e)).elim
  · rw [← det z hz,e]
    exact snd_lt_pair _ _

private theorem children (det : ∀ z, Runs a x z → z = n) (ne : n ≠ num 0)
    (hu : Runs a.child x u) (hv : Runs a.tl.child x v) :
    lt u n ∧ lt v n ∧ Fields n u v := by
  obtain ⟨z,hz,leu⟩ := hd_le hu
  obtain ⟨w,hw,lev⟩ := hd_le hv
  obtain ⟨s,hs,lew⟩ := tl_le hw
  refine ⟨lt_of_le_of_lt leu (tl_lt hz ne det),
    lt_of_le_of_lt (le_trans lev lew) (tl_lt hs ne det),?_,?_⟩
  · intro k t r e
    exact hdOf (fun _ h => tlOf (fun y g => (det y g).trans e) h) hu
  · intro k t w r e
    exact hdOf (fun _ h => tlOf (fun _ g => tlOf
      (fun y f => (det y f).trans e) g) h) hv

private def idx := Raw.A.id.tl.hd
private def nextIdx := Raw.A.add idx (.lit 1)

private theorem idx_det (h : Runs nextIdx (pair x (pair i u)) v) : v = S i := by
  unfold Runs nextIdx at h
  rw [Raw.A.graph] at h
  simp only [Raw.bindTwo, Raw.bindOne, sat_ex, sat_and, satGraph, sat, val_lift, val] at h
  obtain ⟨j,hj,t,ht,e⟩ := h
  have hi : j = i := hdOf (fun _ h => sndOf h) hj
  have ht' : t = num 1 := runLit ht
  change v = add j t at e
  calc
    v = add j t := e
    _ = add i (num 1) := by rw [hi, ht']
    _ = S i := rfl

private theorem read {P : M → M → Prop} (hs : Stack P i u)
    (ha : Runs a (pair x (pair i u)) v) (hv : lt v (S i)) :
    ∃ w, Runs (Raw.A.atPos Raw.A.id.tl.tl (.sub idx a)) (pair x (pair i u)) w ∧ P v w := by
  obtain ⟨b,w,t,e,get,ok⟩ := hs v hv
  have inner := tlRun (idRun (pair x (pair i u)))
  exact ⟨w,hdRun (dropRun (tlRun inner) (subRun (hdRun inner) ha e) get),ok⟩

def Algebra (f : Raw.A) (P : M → M → Prop) :=
  ∀ n u v, n ≠ num 0 → Fields n u v → ∀ g h, P u g → P v h →
    ∃ w, Runs f (pair n (pair g h)) w ∧ P n w

def AlgebraP (f : Raw.A) (param : M) (P : M → M → Prop) :=
  ∀ n u v, n ≠ num 0 → Fields n u v → ∀ g h, P u g → P v h →
    ∃ w, Runs f (pair param (pair n (pair g h))) w ∧ P n w

private theorem advanceP {P : M → M → Prop} {f p : Raw.A} {param : M}
    (alg : AlgebraP f param P) (hp : Runs p x param) (i z : M) (hs : Stack P i z) :
    ∃ w, Runs (Raw.A.makeStep p f) (pair x (pair i z)) (pair w z) ∧ P (S i) w := by
  let y := pair x (pair i z)
  obtain ⟨u,hu⟩ := total nextIdx.child y
  obtain ⟨v,hv⟩ := total nextIdx.tl.child y
  obtain ⟨lu,lv,fields⟩ := children (fun _ e => idx_det e) (succ_ne_zero i) hu hv
  obtain ⟨g,hg,pg⟩ := read hs hu lu
  obtain ⟨h,hh,ph⟩ := read hs hv lv
  obtain ⟨w,hw,pw⟩ := alg _ _ _ (succ_ne_zero i) fields g h pg ph
  have first := tlRun (idRun (pair x (pair i z)))
  have arg := pairRun (compRun (hdRun (idRun (pair x (pair i z)))) hp)
    (pairRun (addRun (hdRun first) (litRun 1 y)) (pairRun hg hh))
  exact ⟨w,pairRun (compRun arg hw) (tlRun first),pw⟩

theorem evaluateP {P : M → M → Prop} {f p : Raw.A} {param : M}
    (dp : Definable₂ P) (base : P (num 0) (num 0)) (alg : AlgebraP f param P)
    (hp : Runs p x param) (ha : Runs a x n) :
    ∃ w, Runs (Raw.A.foldP p a f) x w ∧ P n w := by
  obtain ⟨z,reach,st⟩ := stack_run dp x n base (advanceP alg hp)
  obtain ⟨w,t,e,ok⟩ := st.top
  subst z
  have init := litRun (cons 0 0) x
  rw [numCons] at init
  exact ⟨w,hdRun (primRun init ha reach),ok⟩

theorem evaluate {P : M → M → Prop} {f : Raw.A} (dp : Definable₂ P)
    (base : P (num 0) (num 0)) (alg : Algebra f P) (x : M) :
    ∃ w, Runs (Raw.A.fold .id f) x w ∧ P x w := by
  have lifted : AlgebraP (.comp f Raw.A.id.tl) (num 0) P := by
    intro n u v ne fields g h pg ph
    obtain ⟨w,hw,pw⟩ := alg n u v ne fields g h pg ph
    exact ⟨w,compRun (tlRun (idRun (pair (num 0) (pair n (pair g h))))) hw,pw⟩
  exact evaluateP dp base lifted (litRun 0 x) (idRun x)

end LTF.B.FromTape.Fold
