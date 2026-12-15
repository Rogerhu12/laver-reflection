import LTF.TOP3.Retape

/-! T3-R. Preserve the *actual* good-row test when adjoining older rows.
The checker only needs successful reference reads. For generalization
the skipped MP test already fails at the rule tag. -/
namespace LTF.TOP3.Retape
open LTF.A.Model LTF.B LTF.B.HeadCheck LTF.I.References
open Raw.TapeAux (good both eqT either)
variable {M : Type} [Ops M] [IsPA M]
variable {f g k a b q i j r : Raw.A} {x y p s z : M}

private theorem chooseOrigin (keep : Keep x y f) (use : Runs g x (num 1) → Runs g y (num 1))
    (h : Runs (either f g) x (num 1)) : Runs (either f g) y (num 1) := by
  obtain ⟨_,_,hf,hl,hb⟩ := runIf h
  refine ifRuns (keep hf) (Keep.lit 1 hl) ?_
  rcases hb with ⟨eq,_⟩|⟨ne,right⟩
  · exact .inl ⟨eq,rfl⟩
  · exact .inr ⟨ne,use right⟩

private theorem disjoint {vs ws : List Raw.A}
    (h : Runs (eqT r (.tag 1 vs)) x (num 1))
    (k : Runs (eqT r (.tag 2 ws)) x (num 1)) : False := by
  obtain ⟨u,a,b⟩ := runEq h
  obtain ⟨v,c,d⟩ := runEq k
  obtain ⟨_,_,e,_,eu⟩ := runPair b
  obtain ⟨_,_,f,_,ev⟩ := runPair d
  have tags := (pair_inj (eu.symm.trans ((runsUnique a c).trans ev))).1
  have eq : (1 : Nat) = 2 := num_inj.mp ((runLit e).symm.trans (tags.trans (runLit f)))
  contradiction

private theorem chooseTag {vs ws : List Raw.A}
    (test : Keep x y (eqT r (.tag 1 vs)))
    (left : Runs (both (eqT r (.tag 1 vs)) a) x (num 1) →
      Runs (both (eqT r (.tag 1 vs)) a) y (num 1))
    (right : Runs (both (eqT r (.tag 2 ws)) b) x (num 1) →
      Runs (both (eqT r (.tag 2 ws)) b) y (num 1))
    (h : Runs (either (both (eqT r (.tag 1 vs)) a)
      (both (eqT r (.tag 2 ws)) b)) x (num 1)) :
    Runs (either (both (eqT r (.tag 1 vs)) a)
      (both (eqT r (.tag 2 ws)) b)) y (num 1) := by
  obtain ⟨u,v,hu,hv,⟨yes,_⟩|⟨no,g⟩⟩ := runIf h
  · rw [yes,runLit hv] at hu
    exact ifRuns (left hu) rfl (.inl ⟨rfl,rfl⟩)
  · obtain ⟨_,_,e,f,⟨yes,_⟩|⟨fail,hz⟩⟩ := runIf hu
    · rw [yes,runLit f] at e
      exact (disjoint e (runBoth g).1).elim
    · have bad : Runs (both (eqT r (.tag 1 vs)) a) y u :=
        ifRuns (test e) (Keep.lit 1 f) (.inr ⟨fail,Keep.lit 0 hz⟩)
      exact ifRuns bad (Keep.lit 1 hv) (.inr ⟨no,right g⟩)

private def ref (i : Raw.A) := (Raw.A.atPos Raw.A.id.tl i).child

private theorem premise (h : Runs (Raw.wf.comp a) x (num 1))
    {u : M} (r : Runs a x u) : u ≠ num 0 := by
  obtain ⟨_,e,wf⟩ := runComp h
  rw [← runsUnique e r]
  exact wfNonzero wf

private theorem transportMP (cut : Cut s p) (clean : Clean p)
    (ki : Keep (pair z p) (pair z s) i) (kj : Keep (pair z p) (pair z s) j)
    (ka : Keep (pair z p) (pair z s) a) (kq : Keep (pair z p) (pair z s) q)
    (h : Runs (both (Raw.wf.comp a) (both
        (eqT (ref i) (.tag 3 [a,q])) (eqT (ref j) a))) (pair z p) (num 1)) :
    Runs (both (Raw.wf.comp a) (both
        (eqT (ref i) (.tag 3 [a,q])) (eqT (ref j) a))) (pair z s) (num 1) := by
  obtain ⟨wf,refs⟩ := runBoth h
  obtain ⟨fst,snd⟩ := runBoth refs
  obtain ⟨u,e₁,g₁⟩ := runEq fst
  obtain ⟨v,e₂,g₂⟩ := runEq snd
  have nz : u ≠ num 0 := by
    obtain ⟨_,_,_,_,eq⟩ := runPair g₁
    rw [eq]
    exact nonzero _ _
  exact conjoin (ka.comp _ wf)
    (conjoin (eqRuns (read cut clean ki nz e₁) (ka.tag₂ kq 3 g₁))
      (eqRuns (read cut clean kj (premise wf g₂) e₂) (ka g₂)))

private theorem transportGen (cut : Cut s p) (clean : Clean p)
    (ki : Keep (pair z p) (pair z s) i) (kj : Keep (pair z p) (pair z s) j)
    (ka : Keep (pair z p) (pair z s) a) (kq : Keep (pair z p) (pair z s) q)
    (h : Runs (both (Raw.wf.comp a) (both
        (eqT (ref i) a) (eqT q (.tag 4 [j,a])))) (pair z p) (num 1)) :
    Runs (both (Raw.wf.comp a) (both
        (eqT (ref i) a) (eqT q (.tag 4 [j,a])))) (pair z s) (num 1) := by
  obtain ⟨wf,refs⟩ := runBoth h
  obtain ⟨fst,snd⟩ := runBoth refs
  obtain ⟨u,e,g⟩ := runEq fst
  exact conjoin (ka.comp _ wf)
    (conjoin (eqRuns (read cut clean ki (premise wf g) e) (ka g))
      (kq.test (kj.tag₂ ka 4) snd))

theorem liftRow (cut : Cut s p) (clean : Clean p) (ok : Good (pair z p)) :
    Good (pair z s) := by
  have l := headKept z p s
  have q := l.child
  have r := l.tl.child
  have i := r.child
  have j := r.tl.child
  have a := r.tl.tl.child
  unfold Good good at ok ⊢
  obtain ⟨e,t⟩ := runBoth ok
  obtain ⟨wf,origin⟩ := runBoth t
  refine conjoin (l.test (q.tag₂ r 0) e) (conjoin (q.comp _ wf) ?_)
  refine chooseOrigin ((r.test (i.tag₁ 0)).both ((i.pair q).comp _)) ?_ origin
  intro active
  refine chooseTag (r.test (i.tag₃ j a 1)) ?_ ?_ active
  · intro h
    obtain ⟨tag,step⟩ := runBoth h
    exact conjoin (r.test (i.tag₃ j a 1) tag) (transportMP cut clean i j a q step)
  · intro h
    obtain ⟨tag,step⟩ := runBoth h
    exact conjoin (r.test (i.tag₃ j a 2) tag) (transportGen cut clean i j a q step)

#print axioms read
#print axioms liftRow
end LTF.TOP3.Retape
