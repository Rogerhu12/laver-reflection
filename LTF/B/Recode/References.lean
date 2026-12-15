import LTF.B.Recode.Scan

/-! Read actual relative indices. Different occurrences of one projection
program in an inference can use different graph witnesses. Prove equality
of their values before constructing the target rule. -/
namespace LTF.B.Recode
open LTF.A.Model
open HeadCheck (Runs runId runLit runHd runTl runPair runComp runEq runBoth runEither
  hdOf tlOf fstOf sndOf nonzero)

variable {M : Type} [Ops M] [IsPA M]
variable {x : M} {a : Raw.A}

def UniqueAt (a : Raw.A) (x : M) := ∀ {u v}, Runs a x u → Runs a x v → u = v

omit [IsPA M] in
theorem uniqueId : UniqueAt Raw.A.id x :=
  fun h g => (runId h).trans (runId g).symm

theorem UniqueAt.hd (ha : UniqueAt a x) : UniqueAt a.hd x := by
  intro u v hu hv
  obtain ⟨w,hw,⟨z,zu⟩ | ⟨t,e⟩⟩ := runHd hu
  · obtain ⟨s,hs,⟨_,zv⟩ | ⟨r,f⟩⟩ := runHd hv
    · exact zu.trans zv.symm
    · exact (nonzero v r (f.symm.trans ((ha hs hw).trans z))).elim
  · exact (hdOf (a := a) (p := u) (q := t) (fun _ h => (ha h hw).trans e) hv).symm

theorem UniqueAt.tl (ha : UniqueAt a x) : UniqueAt a.tl x := by
  intro u v hu hv
  obtain ⟨w,hw,⟨z,zu⟩ | ⟨t,e⟩⟩ := runTl hu
  · obtain ⟨s,hs,⟨_,zv⟩ | ⟨r,f⟩⟩ := runTl hv
    · exact zu.trans zv.symm
    · exact (nonzero r v (f.symm.trans ((ha hs hw).trans z))).elim
  · exact (tlOf (a := a) (p := t) (q := u) (fun _ h => (ha h hw).trans e) hv).symm

theorem UniqueAt.child (ha : UniqueAt a x) : UniqueAt a.child x :=
  UniqueAt.hd (a := a.tl) (x := x) (UniqueAt.tl ha)

theorem readReference {p y : M} {i : Raw.A} (tail : Runs Raw.A.id.tl x p)
    (hp : Saved p) (h : Runs (Raw.A.atPos Raw.A.id.tl i).child x y)
    (ne : y ≠ num 0) : Built y := by
  obtain ⟨s,b,H,mem⟩ := hp
  obtain ⟨u,hu,⟨_,zy⟩ | ⟨v,ey⟩⟩ := runHd h
  · exact (ne zy).elim
  obtain ⟨l,hl,⟨_,zu⟩ | ⟨k,eu⟩⟩ := runTl hu
  · exact (nonzero y v (ey.symm.trans zu)).elim
  obtain ⟨d,hd,⟨_,zl⟩ | ⟨r,el⟩⟩ := runHd hl
  · exact (nonzero k u (eu.symm.trans zl)).elim
  have init : ∀ t, Runs Raw.A.id.tl x t → bit s t := by
    intro t ht
    rw [uniqueId.tl ht tail]
    exact mem
  have hm := H.drop (a := Raw.A.id.tl) (k := i) init hd
  rcases (H d hm).2 with z | ⟨q,o,w,eq,hq,_⟩
  · exact (nonzero l r (el.symm.trans z)).elim
  have e₁ := (pair_inj (el.symm.trans eq)).1
  have e₂ := (pair_inj (eu.symm.trans e₁)).2
  have e₃ := (pair_inj (ey.symm.trans e₂)).1
  exact e₃.symm ▸ hq

omit [IsPA M] in
theorem readBinary {k : Nat} {a b : Raw.A} {y : M}
    (h : Runs (.tag k [a,b]) x y) :
    ∃ u v, Runs a x u ∧ Runs b x v ∧ y = A.Model.node k u (pair v (num 0)) := by
  obtain ⟨t,r,ht,hr,e⟩ := runPair h
  obtain ⟨u,s,hu,hs,f⟩ := runPair hr
  obtain ⟨v,z,hv,hz,g⟩ := runPair hs
  exact ⟨u,v,hu,hv,by rw [e,runLit ht,f,g,runLit hz] <;> rfl⟩

def formulaAt := Raw.A.id.hd.child
def reasonAt := Raw.A.id.hd.tl.child
def premiseAt := reasonAt.tl.tl.child
def refAtRow (i : Raw.A) := (Raw.A.atPos Raw.A.id.tl i).child

theorem uniqueFormula : UniqueAt formulaAt x :=
  UniqueAt.child (a := Raw.A.id.hd) (x := x) (UniqueAt.hd uniqueId)
theorem uniquePremise : UniqueAt premiseAt x := by
  have hd : UniqueAt Raw.A.id.hd x := UniqueAt.hd uniqueId
  have why : UniqueAt reasonAt x := UniqueAt.child (a := Raw.A.id.hd.tl) (UniqueAt.tl hd)
  have t : UniqueAt reasonAt.tl x := UniqueAt.tl why
  intro u v hu hv
  exact UniqueAt.child (a := reasonAt.tl.tl) (x := x) (UniqueAt.tl t) hu hv

def WFPositive (D : Type) [Ops D] :=
  ∀ a : D, Runs Raw.wf a (num 1) → a ≠ num 0

def OriginRows (D : Type) [Ops D] :=
  ∀ o q : D, Runs Raw.wf q (num 1) → Runs (Raw.ax embedding) (pair o q) (num 1) → Built q

theorem readMP (wf : WFPositive M) {p q : M} {i j : Raw.A}
    (tail : Runs Raw.A.id.tl x p) (hp : Saved p) (out : Runs formulaAt x q)
    (formed : Runs (Raw.wf.comp premiseAt) x (num 1))
    (left : Runs (Raw.TapeAux.eqT (refAtRow i) (.tag 3 [premiseAt,formulaAt])) x (num 1))
    (right : Runs (Raw.TapeAux.eqT (refAtRow j) premiseAt) x (num 1)) : Built q := by
  obtain ⟨a,ha,hs⟩ := runComp formed
  obtain ⟨l,hl,ht⟩ := runEq left
  obtain ⟨u,v,hu,hv,e⟩ := readBinary ht
  rw [uniquePremise hu ha,uniqueFormula hv out] at e
  obtain ⟨r,hr,he⟩ := runEq right
  rw [uniquePremise he ha] at hr
  rw [e] at hl
  have hab : Built (arrow a q) := readReference (i := i) tail hp hl (nonzero _ _)
  exact builtMP hab (readReference (i := j) tail hp hr (wf a hs))

theorem readGen (wf : WFPositive M) {p q : M} {i j : Raw.A}
    (tail : Runs Raw.A.id.tl x p) (hp : Saved p) (out : Runs formulaAt x q)
    (formed : Runs (Raw.wf.comp premiseAt) x (num 1))
    (left : Runs (Raw.TapeAux.eqT (refAtRow i) premiseAt) x (num 1))
    (right : Runs (Raw.TapeAux.eqT formulaAt (.tag 4 [j,premiseAt])) x (num 1)) : Built q := by
  obtain ⟨a,ha,hs⟩ := runComp formed
  obtain ⟨l,hl,he⟩ := runEq left
  rw [uniquePremise he ha] at hl
  obtain ⟨r,hr,ht⟩ := runEq right
  obtain ⟨u,v,_,hv,e⟩ := readBinary ht
  rw [uniqueFormula hr out,uniquePremise hv ha] at e
  rw [e]
  exact builtGen u (readReference (i := i) tail hp hl (wf a hs))

theorem simulateRow (wf : WFPositive M) (origin : OriginRows M) : RowStep M := by
  intro z p h tail saved
  by_cases hz : z = num 0
  · rw [hz]
    exact savedEmpty
  unfold Raw.TapeAux.good at h
  obtain ⟨line,rest⟩ := runBoth h
  obtain ⟨l,hl,t⟩ := runEq line
  obtain ⟨q,r,hq,_,e⟩ := readBinary t
  obtain ⟨u,hu,⟨h0,_⟩ | ⟨w,hw⟩⟩ := runHd hl
  · exact (hz ((runId hu).symm.trans h0)).elim
  have eq : z = pair l w := (runId hu).symm.trans hw
  have ep : p = w := tlOf (a := Raw.A.id) (p := l) (q := w)
    (fun _ hh => (runId hh).trans eq) tail
  have row : z = HeadCheck.row q r p := by rw [eq,e,ep] <;> rfl
  suffices b : Built q by rw [row]; exact savedCons saved b r
  obtain ⟨formed,casesR⟩ := runBoth rest
  rcases runEither casesR with ho | hs
  · obtain ⟨v,hv,ha⟩ := runComp (runBoth ho).2
    obtain ⟨o,a,_,ha',ev⟩ := runPair hv
    obtain ⟨f,hf,hwf⟩ := runComp formed
    rw [ev,uniqueFormula ha' hq] at ha
    rw [uniqueFormula hf hq] at hwf
    exact origin o q hwf ha
  rcases runEither hs with hm | hg
  · obtain ⟨ha,hb⟩ := runBoth (runBoth hm).2
    exact readMP (i := reasonAt.child) (j := reasonAt.tl.child)
      wf tail saved hq ha (runBoth hb).1 (runBoth hb).2
  · obtain ⟨ha,hb⟩ := runBoth (runBoth hg).2
    exact readGen (i := reasonAt.child) (j := reasonAt.tl.child)
      wf tail saved hq ha (runBoth hb).1 (runBoth hb).2

theorem icOfOrigins
    (wf : ∀ (D : Type) [Ops D] [IsPA D], WFPositive D)
    (origin : ∀ (D : Type) [Ops D] [IsPA D], OriginRows D)
    (scheme : ∀ (D : Type) [Ops D] [IsPA D], SchemeRows D)
    (logical : ∀ (D : Type) [Ops D] [IsPA D], LogicalRows D)
    (special : SpecialRows) (program : ProgramRows) :
    I.Direct.Recode I.Direct.implementation I.Direct.independent :=
  icOfSteps (rawStepPA fun D _ _ => simulateRow (wf D) (origin D))
    scheme logical special program

end LTF.B.Recode
