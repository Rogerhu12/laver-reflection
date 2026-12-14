import LTF.B.FromTape.ScanPop
import LTF.H.Rows

/-! Construction of actual Hilbert rows. Each reference is a number of
tails from the *old* tape. Prepending shifts every old witness by one. -/
namespace LTF.B.FromTape.Scan
open LTF.A.Model
open LTF.B.HeadCheck
open Raw.TapeAux

variable {M : Type} [Ops M]
variable {wf axiomTest a b c : Raw.A} {x y z w : M}

private theorem tagOne (k : Nat) (ha : Runs a x y) :
    Runs (.tag k [a]) x (one k y) :=
  pairRun (litRun k x) (pairRun ha (litRun 0 x))

private theorem tagTwo (k : Nat) (ha : Runs a x y) (hb : Runs b x z) :
    Runs (.tag k [a,b]) x (H.pack k [y,z]) :=
  pairRun (litRun k x) (pairRun ha (pairRun hb (litRun 0 x)))

private theorem tagThree (k : Nat) (ha : Runs a x y) (hb : Runs b x z)
    (hc : Runs c x w) : Runs (.tag k [a,b,c]) x (three k y z w) :=
  pairRun (litRun k x) (pairRun ha (pairRun hb (pairRun hc (litRun 0 x))))

variable {p q r o i j u v t t' : M}

private theorem axGood (p : M) (hq : Runs wf q (num 1))
    (ho : Runs axiomTest (pair o q) (num 1)) :
    Runs (good wf axiomTest) (row q (one 0 o) p) (num 1) := by
  have hl := hdRun (idRun (row q (one 0 o) p))
  have hq' := hdRun (tlRun hl)
  have hr := hdRun (tlRun (tlRun hl))
  have hi := hdRun (tlRun hr)
  unfold good
  exact bothRun (eqRun hl (tagTwo 0 hq' hr)) (bothRun (compRun hq' hq)
    (eitherLeft (bothRun (eqRun hr (tagOne 0 hi)) (compRun (pairRun hi hq') ho))))

variable [IsPA M]

private theorem readRef (hp : Runs a x p) (hi : Runs b x i)
    (h : Drops p i (row q r t)) : Runs (Raw.A.atPos a b).child x q :=
  hdRun (tlRun (hdRun (dropRun hp hi h)))

private theorem mpGood (hq : Runs wf q (num 1)) (hu : Runs wf u (num 1))
    (hi : Drops p i (row (H.pack 3 [u,q]) r t)) (hj : Drops p j (row u v t')) :
    Runs (good wf axiomTest) (row q (three 1 i j u) p) (num 1) := by
  have h := idRun (row q (three 1 i j u) p)
  have hl := hdRun h
  have hp := tlRun h
  have hq' := hdRun (tlRun hl)
  have hr := hdRun (tlRun (tlRun hl))
  have hi' := hdRun (tlRun hr)
  have hj' := hdRun (tlRun (tlRun hr))
  have hu' := hdRun (tlRun (tlRun (tlRun hr)))
  have hiq := eqRun (readRef hp hi' hi) (tagTwo 3 hu' hq')
  have hju := eqRun (readRef hp hj' hj) hu'
  unfold good
  exact bothRun (eqRun hl (tagTwo 0 hq' hr)) (bothRun (compRun hq' hq)
    (eitherRight (eitherLeft (bothRun (eqRun hr (tagThree 1 hi' hj' hu'))
      (bothRun (compRun hu' hu) (bothRun hiq hju))))))

private theorem genGood (hq : Runs wf (H.pack 4 [j,u]) (num 1))
    (hu : Runs wf u (num 1)) (hi : Drops p i (row u r t)) :
    Runs (good wf axiomTest) (row (H.pack 4 [j,u]) (three 2 i j u) p) (num 1) := by
  have h := idRun (row (H.pack 4 [j,u]) (three 2 i j u) p)
  have hl := hdRun h
  have hp := tlRun h
  have hq' := hdRun (tlRun hl)
  have hr := hdRun (tlRun (tlRun hl))
  have hi' := hdRun (tlRun hr)
  have hj' := hdRun (tlRun (tlRun hr))
  have hu' := hdRun (tlRun (tlRun (tlRun hr)))
  have hiu := eqRun (readRef hp hi' hi) hu'
  have he := eqRun hq' (tagTwo 4 hj' hu')
  unfold good
  exact bothRun (eqRun hl (tagTwo 0 hq' hr)) (bothRun (compRun hq' hq)
    (eitherRight (eitherRight (bothRun (eqRun hr (tagThree 2 hi' hj' hu'))
      (bothRun (compRun hu' hu) (bothRun hiu he))))))

private theorem append (hp : Valid p) (hq : WF q)
    (hg : Runs (good Raw.wf (Raw.ax embedding)) (row q r p) (num 1)) :
    ∃ v, (Valid v ∧ Has v q ∧ ∀ y, Has p y → Has v y) ∧ Accept v q := by
  have hv := pushValid hp hg
  exact ⟨row q r p,⟨hv,⟨hq,num 0,r,p,drops_start _⟩,fun _ => pushHas q r⟩,accept hv⟩

theorem ax (hp : Valid p) (hq : WF q) (ho : Ax o q) :
    ∃ v, (Valid v ∧ Has v q ∧ ∀ y, Has p y → Has v y) ∧ Accept v q :=
  append hp hq (axGood p hq ho)

theorem mp (hp : Valid p) (hq : WF q) (ha : Has p u) (hi : Has p (H.pack 3 [u,q])) :
    ∃ v, (Valid v ∧ Has v q ∧ ∀ y, Has p y → Has v y) ∧ Accept v q := by
  obtain ⟨hu,j,s,z,hj⟩ := ha
  obtain ⟨_,i,r,t,hd⟩ := hi
  exact append hp hq (mpGood hq hu hd hj)

theorem gen (hp : Valid p) (hq : WF (H.pack 4 [x,u])) (ha : Has p u) :
    ∃ v, (Valid v ∧ Has v (H.pack 4 [x,u]) ∧ ∀ y, Has p y → Has v y) ∧
      Accept v (H.pack 4 [x,u]) := by
  obtain ⟨hu,i,r,t,hi⟩ := ha
  exact append hp hq (genGood hq hu hi)

end LTF.B.FromTape.Scan

