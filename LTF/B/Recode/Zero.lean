import LTF.B.Recode.References

/-! The fold used by the source wf test cannot accept the padding
value zero. Even at recursion length zero the graph tests one successor
step, so the separating table must also accommodate that step. -/
namespace LTF.B.Recode
open LTF.A.Model
open HeadCheck (Runs runId runLit runIf runPair runPrim runComp runHd runTl
  nonzero fstOf sndOf hdOf tlOf table)

variable {M : Type} [Ops M] [IsPA M]

private def seed : M := pair (num 0) (num 0)

private theorem atSeed {x y : M} {a b : Raw.A}
    (start : ∀ u, Runs a x u → u = seed)
    (h : Runs (Raw.A.atPos a b) x y) : y = num 0 := by
  let P := fun z : M => z = num 0 ∨ z = seed
  have dp : Definable P := by
    unfold P
    definable
  have bound (z : M) (hz : P z) : lt z (S seed) := by
    rcases hz with e|e
    · rw [e]; exact zero_lt_succ _
    · rw [e]; exact lt_succ_self _
  have closed (z w : M) (hz : P z) (hw : Runs Raw.A.id.tl z w) : P w := by
    left
    rcases hz with e|e
    · obtain ⟨u,hu,⟨_,h0⟩ | ⟨v,hv⟩⟩ := runTl hw
      · exact h0
      · exact (nonzero v w (hv.symm.trans ((runId hu).trans e))).elim
    · rw [e] at hw
      exact sndOf hw
  obtain ⟨d,hd,⟨_,h0⟩ | ⟨v,hv⟩⟩ := runHd h
  · exact h0
  have hp := iterClosed dp (S seed) bound (fun u hu => Or.inr (start u hu)) closed hd
  rcases hp with e|e
  · exact (nonzero y v (hv.symm.trans e)).elim
  · exact (pair_inj (hv.symm.trans e)).1

private def BinaryAt (f : Raw.A) (x : M) :=
  ∀ y, Runs f x y → y = num 0 ∨ y = num 1

omit [IsPA M] in
private theorem eitherValue {x : M} {a b c d : Raw.A}
    (hc : BinaryAt c x) (hd : BinaryAt d x) : BinaryAt (.ite a b c d) x := by
  intro y hy
  obtain ⟨_,_,_,_,⟨_,h⟩ | ⟨_,h⟩⟩ := runIf hy
  · exact hc y h
  · exact hd y h

private theorem pushSeed {f : Raw.A} (small : ∀ j : M, BinaryAt f (pair j seed))
    {w : M} (h : Runs (Raw.A.makeStep (.lit 0) (f.comp Raw.A.id.tl))
      (pair (num 0) (pair (num 0) seed)) w) :
    w = pair (num 0) seed ∨ w = pair (num 1) seed := by
  let x : M := pair (num 0) (pair (num 0) seed)
  have old (v : M) (hv : Runs Raw.A.id.tl.tl x v) : v = seed :=
    tlOf (fun _ h => sndOf h) hv
  unfold Raw.A.makeStep at h
  obtain ⟨u,v,hu,hv,ew⟩ := runPair h
  obtain ⟨z,hz,hf⟩ := runComp hu
  obtain ⟨r,t,_,ht,ez⟩ := runPair hz
  obtain ⟨j,l,_,hl,et⟩ := runPair ht
  obtain ⟨g,k,hg,hk,el⟩ := runPair hl
  obtain ⟨p,hp,hr⟩ := runComp hf
  rw [ez] at hp
  rw [sndOf hp,et,el,atSeed old hg,atSeed old hk] at hr
  rw [ew,old v hv]
  rcases small j u hr with e|e
  · left; rw [e]
  · right; rw [e]

private theorem initialFold {f : Raw.A} (small : ∀ j : M, BinaryAt f (pair j seed))
    {v : M} (h : Runs (Raw.A.prim (.lit (cons 0 0)) .id
      (Raw.A.makeStep (.lit 0) (f.comp Raw.A.id.tl))) (num 0) v) : v = seed := by
  obtain ⟨u,hu,k,hk,hrec⟩ := runPrim h
  have e : u = seed := (runLit hu).trans (HeadCheck.numCons 0 0)
  rw [runId hk,e] at hrec
  let a : M := pair (num 0) seed
  let b : M := pair (S (num 0)) (pair (num 0) seed)
  let c : M := pair (S (num 0)) (pair (num 1) seed)
  let P := fun j => j = a ∨ j = b ∨ j = c
  have dp : Definable P := by unfold P; definable
  obtain ⟨s,put,get⟩ := table dp (S (add a (add b c)))
  have read (z : M) (hz : mark s (num 0) z) : z = seed := by
    rcases get _ hz with eq | eq | eq
    · exact (pair_inj eq).2
    · exact (succ_ne_zero _ (pair_inj eq.symm).1).elim
    · exact (succ_ne_zero _ (pair_inj eq.symm).1).elim
  have beginRow : mark s (num 0) seed :=
    put a (lt_succ.mpr (le_add_right _ _)) (.inl rfl)
  apply read v
  apply hrec s
  refine ⟨beginRow,?_⟩
  rintro i ⟨t,ht⟩ z w hz hw
  have hi : i = num 0 := by
    have le0 : le i (num 0) := ht.symm ▸ le_add_right i t
    exact le0.elim (fun h => (not_lt_zero i h).elim) id
  subst i
  rw [read z hz] at hw
  have bound := le_add_left a (add b c)
  rcases pushSeed small hw with ew|ew
  · rw [ew]
    exact put b (lt_succ.mpr (le_trans (le_add_right b c) bound)) (.inr (.inl rfl))
  · rw [ew]
    exact put c (lt_succ.mpr (le_trans (le_add_left b c) bound)) (.inr (.inr rfl))

private theorem foldRejects {f : Raw.A} (small : ∀ j : M, BinaryAt f (pair j seed))
    (h : Runs (Raw.A.fold .id f) (num 0 : M) (num 1)) : False := by
  obtain ⟨v,hv,⟨_,bad⟩ | ⟨w,ew⟩⟩ := runHd h
  · exact HeadCheck.oneNe bad
  have e := initialFold small hv
  exact HeadCheck.oneNe (pair_inj (ew.symm.trans e)).1

theorem wfPositive : WFPositive M := by
  intro a h ha
  subst a
  unfold Raw.wf at h
  refine foldRejects ?_ h
  intro j
  have yes : BinaryAt (.lit 1) (pair j seed) := fun _ hy => .inr (runLit hy)
  have no : BinaryAt (.lit 0) (pair j seed) := fun _ hy => .inl (runLit hy)
  have p : BinaryAt Raw.A.id.tl.hd (pair j seed) :=
    fun _ hy => .inl (hdOf (fun _ hh => sndOf hh) hy)
  have q : BinaryAt Raw.A.id.tl.tl (pair j seed) :=
    fun _ hy => .inl (tlOf (fun _ hh => sndOf hh) hy)
  exact eitherValue yes (eitherValue yes (eitherValue p
    (eitherValue (eitherValue q no) (eitherValue q no))))

theorem icOfAxioms
    (origin : ∀ (D : Type) [Ops D] [IsPA D], OriginRows D)
    (scheme : ∀ (D : Type) [Ops D] [IsPA D], SchemeRows D)
    (logical : ∀ (D : Type) [Ops D] [IsPA D], LogicalRows D)
    (special : SpecialRows) (program : ProgramRows) :
    I.Direct.Recode I.Direct.implementation I.Direct.independent :=
  icOfOrigins (fun _ _ _ => wfPositive) origin scheme logical special program

#print axioms mpProduced
#print axioms genProduced
#print axioms readProduced
#print axioms icOfAxioms

end LTF.B.Recode
