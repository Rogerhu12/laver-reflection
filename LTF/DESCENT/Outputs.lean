import LTF.DESCENT.Code

/-! Invert the two arithmetic scheme tests on their original complete
input. Closure is handled by induction over the compiler's own run. -/
namespace LTF.DESCENT.Code
open LTF.A.Model LTF.H6 LTF.B.HeadCheck
open LTF.LA2.Checker (WF)
open LTF.RULES LTF.RULES.RawTree
open LTF.B.Raw (A)
open LTF.B.Raw.ZACode
variable {M : Type} [Ops M] [IsPA M] {p z q u v : M}

theorem readScheme {k : Nat} {body : A}
    (h : Runs (scheme k body) (pair z q) (num 1)) :
    ∃ p r, z = B.HeadCheck.one k p ∧ WF p ∧ Runs body p r ∧ Runs closeA r q := by
  let s := A.tag k [matrix]
  let t := closeA.comp (body.comp matrix)
  obtain ⟨hw,hr⟩ := runBoth (a := B.Raw.wf.comp matrix)
    (b := B.Raw.TapeAux.eqT A.id (s.pair t)) h
  obtain ⟨p,hp,wf⟩ := runComp hw
  obtain ⟨d,hd,hx⟩ := runEq hr
  rw [runId hd] at hx
  obtain ⟨a,b,ha,hb,e⟩ := runPair hx
  obtain ⟨r,y,cl⟩ := runComp hb
  obtain ⟨m,hm,run⟩ := runComp y
  rw [RawRun.unique hm hp] at run
  obtain ⟨rfl,rfl⟩ := pair_inj e
  exact ⟨_,_,RawRun.unique ha (RawTree.one k hp),wf,run,cl⟩

theorem readSep (h : Runs (scheme 7 sepA) (pair z q) (num 1)) :
    ∃ p n, z = B.HeadCheck.one 7 p ∧ WF p ∧ Span.Bound p n ∧ Runs closeA (separation n p) q := by
  obtain ⟨m,r,e,w,y,close⟩ := readScheme h
  obtain ⟨n,hn⟩ := RawRun.total B.Raw.span m
  rw [RawRun.unique y (sep hn)] at close
  exact ⟨m,n,e,w,hn,close⟩

theorem readRepl (h : Runs (scheme 8 replA) (pair z q) (num 1)) :
    ∃ p n, z = B.HeadCheck.one 8 p ∧ WF p ∧ Span.Bound p n ∧ Runs closeA (replacement n p) q := by
  obtain ⟨m,r,e,w,y,close⟩ := readScheme h
  obtain ⟨n,hn⟩ := RawRun.total B.Raw.span m
  rw [RawRun.unique y (repl hn)] at close
  exact ⟨m,n,e,w,hn,close⟩

theorem closeInduction (h : Runs closeA p q) (P : M → Prop) (dp : Definable P)
    (init : P p) (generalize : ∀ i c, P c → P (each i c)) : P q := by
  apply Scan.invariant dp (a := .id) (b := B.Raw.span) (f := bindStep) h
  · intro y hy
    rwa [runId hy]
  intro i c r t step
  let e := pair p (pair i c)
  have d : Runs A.id e e := rfl
  have a := RawAccess.head (RawAccess.tail d)
  have b := RawAccess.tail (RawAccess.tail d)
  unfold bindStep at step
  obtain ⟨_,_,_,_,⟨_,w⟩|⟨_,w⟩⟩ := runIf step
  · rw [RawRun.unique w (runAll a b)]
    exact generalize i c t
  rwa [RawRun.unique w b]

theorem wfSome (i : M) (w : WF u) : WF (someF i u) :=
  wfNegIntro (wfAllIntro i (wfNegIntro w))

theorem wfConj (a : WF u) (b : WF v) : WF (conj u v) :=
  wfNegIntro (wfImpIntro a (wfNegIntro b))

theorem wfEquiv (a : WF u) (b : WF v) : WF (equiv u v) :=
  wfConj (wfImpIntro a b) (wfImpIntro b a)

theorem wfSep (n : M) (w : WF p) : WF (separation n p) :=
  wfAllIntro _ (wfSome _ (wfAllIntro _
    (wfEquiv (wfMemIntro _ _) (wfConj (wfMemIntro _ _) w))))

theorem wfUniq (n : M) (w : WF p) : WF (uniqueOutput n p) :=
  wfSome _ (wfConj w (wfSome _ (wfConj (wfEqIntro _ _)
    (wfAllIntro _ (wfImpIntro w (wfEqIntro _ _))))))

theorem wfRepl (n : M) (w : WF p) : WF (replacement n p) :=
  wfAllIntro _ (wfImpIntro (wfAllIntro _ (wfImpIntro (wfMemIntro _ _) (wfUniq n w)))
    (wfSome _ (wfAllIntro _ (wfEquiv (wfMemIntro _ _) (wfSome _ (wfConj (wfMemIntro _ _) w))))))

theorem wfClose (h : Runs closeA p q) (w : WF p) : WF q := by
  apply closeInduction h WF _ w (fun i _ => wfAllIntro i)
  unfold Definable WF
  apply app₂ (RawRec.runDef _) <;> definable

end LTF.DESCENT.Code
