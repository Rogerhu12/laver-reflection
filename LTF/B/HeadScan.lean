import LTF.B.HeadGraph

/-! The scan can reach zero from a nonempty input only if the test at
the very first row succeeds. Keep just the equalities that reconstruct it. -/

namespace LTF.B.HeadCheck
open Laver.Arith (Term Form)
open LTF.A.Model
open LTF.B.Internal

variable {M : Type} [Ops M] {n : Nat}
open Raw.TapeAux (both either eqT good pop)

private theorem tagged {k : Nat} {xs : List Raw.A} {x y : M}
    (h : Runs (.tag k xs) x y) :
    ∃ v, Runs (Raw.A.list xs) x v ∧ y = pair (num k) v := by
  obtain ⟨u,v,hu,hv,e⟩ := runPair h
  exact ⟨v,hv,by rw [e,runLit hu]⟩

private theorem unary {k : Nat} {a : Raw.A} {x y : M}
    (h : Runs (.tag k [a]) x y) : ∃ i, Runs a x i ∧ y = one k i := by
  obtain ⟨v,hv,e⟩ := tagged h
  obtain ⟨i,t,hi,ht,hv⟩ := runPair hv
  exact ⟨i,hi,by rw [e,hv,runLit ht] <;> rfl⟩

private theorem binary {a b : Raw.A} {x y : M}
    (h : Runs (.tag 0 [a,b]) x y) :
    ∃ q r, y = pair (num 0) (pair q (pair r (num 0))) := by
  obtain ⟨v,hv,e⟩ := tagged h
  obtain ⟨q,u,_,hu,hv⟩ := runPair hv
  obtain ⟨r,t,_,ht,hu⟩ := runPair hu
  exact ⟨q,r,by rw [e,hv,hu,runLit ht]⟩

private theorem triple {k : Nat} {a b c : Raw.A} {x y : M}
    (h : Runs (.tag k [a,b,c]) x y) : ∃ i j z, y = three k i j z := by
  obtain ⟨v,hv,e⟩ := tagged h
  obtain ⟨i,u,_,hu,hv⟩ := runPair hv
  obtain ⟨j,s,_,hs,hu⟩ := runPair hu
  obtain ⟨z,t,_,ht,hs⟩ := runPair hs
  exact ⟨i,j,z,by rw [e,hv,hu,hs,runLit ht] <;> rfl⟩

private def OriginOK (o : M) := ∀ q p, Head (row q (one 0 o) p)

variable [IsPA M]

section Axioms
open Raw.LogicCheck (meet test build)

omit [IsPA M] in
private theorem splitJoin {a b : Raw.A} {x : M} (h : Runs (Raw.LogicCheck.join a b) x (num 1)) :
    Runs a x (num 1) ∨ Runs b x (num 1) :=
  runEither (a := a) (b := b) h

private theorem checkTag {k : Nat} {xs : List Raw.A} {g : Raw.A} {o t : M}
    (h : Runs (meet (test Raw.A.id.hd (.tag k xs)) g) (pair o t) (num 1)) :
    Runs (.tag k xs) (pair o t) o := by
  have h₁ := (runBoth (a := test Raw.A.id.hd (.tag k xs)) (b := g) h).1
  obtain ⟨v,hv,ht⟩ := runEq (a := Raw.A.id.hd) (b := .tag k xs) h₁
  rw [fstOf hv] at ht
  exact ht

private theorem logicCase {k : Nat} {xs : List Raw.A} {g : Raw.A} {o t : M}
    (hk : k < 7)
    (h : Runs (meet (test Raw.A.id.hd (.tag k xs)) g) (pair o t) (num 1)) :
    OriginOK o := by
  obtain ⟨v,_,e⟩ := tagged (checkTag h)
  intro q p
  rw [e]
  exact Head.logic q p (num k) v (small hk)

private theorem logicCases (a b c f : Raw.A) {o t : M}
    (h : Runs (build Raw.A.id.hd f a b c) (pair o t) (num 1)) : OriginOK o := by
  unfold build at h
  rcases splitJoin h with hk|h
  · exact logicCase (k := 0) (by decide) hk
  rcases splitJoin h with hs|h
  · exact logicCase (k := 1) (by decide) hs
  rcases splitJoin h with hc|h
  · exact logicCase (k := 2) (by decide) hc
  rcases splitJoin h with hi|h
  · exact logicCase (k := 3) (by decide) hi
  rcases splitJoin h with hd|h
  · exact logicCase (k := 4) (by decide) hd
  rcases splitJoin h with hr|hu
  · exact logicCase (k := 5) (by decide) hr
  · exact logicCase (k := 6) (by decide) hu

private theorem axCases (e : Unary) {o t : M}
    (h : Runs (Raw.ax e) (pair o t) (num 1)) : OriginOK o := by
  unfold Raw.ax at h
  rcases splitJoin h with hl|h
  · unfold Raw.logical at hl
    exact logicCases _ _ _ _ hl
  rcases splitJoin h with hz|hs
  · obtain ⟨z,_,he⟩ := unary (checkTag hz)
    intro q p
    rw [he]
    exact Head.zf q p z
  · obtain ⟨m,_,he⟩ := unary (checkTag hs)
    intro q p
    rw [he]
    exact Head.scheme q p m

end Axioms

private def ruleCode := Raw.A.id.hd.tl.child

private theorem ruleRead {q r p v : M} (h : Runs ruleCode (row q r p) v) : v = r := by
  have line : ∀ u, Runs Raw.A.id.hd (row q r p) u →
      u = pair (num 0) (pair q (pair r (num 0))) := fun _ hh => fstOf hh
  have fields : ∀ u, Runs Raw.A.id.hd.tl (row q r p) u →
      u = pair q (pair r (num 0)) := fun _ hh => tlOf line hh
  exact hdOf (a := Raw.A.id.hd.tl.tl) (q := num 0) (fun _ hh => tlOf fields hh) h

private theorem originRead {q o p v : M}
    (h : Runs ruleCode.child (row q (one 0 o) p) v) : v = o := by
  have hr : ∀ u, Runs ruleCode (row q (one 0 o) p) u →
      u = pair (num 0) (pair o (num 0)) := fun _ hh => ruleRead hh
  exact hdOf (a := ruleCode.tl) (q := num 0) (fun _ hh => tlOf hr hh) h

private theorem originCase (e : Unary) (q r p : M) (f : Raw.A)
    (h : Runs (both (eqT ruleCode (.tag 0 [ruleCode.child]))
      ((Raw.ax e).comp (.pair ruleCode.child f))) (row q r p) (num 1)) :
    Head (row q r p) := by
  obtain ⟨hr,ha⟩ := runBoth h
  obtain ⟨v,hv,htag⟩ := runEq hr
  obtain ⟨o,_,he⟩ := unary htag
  have er := (ruleRead hv).symm.trans he
  subst r
  obtain ⟨u,hu,hax⟩ := runComp ha
  obtain ⟨i,t,hi,_,eu⟩ := runPair hu
  rw [eu,originRead hi] at hax
  exact axCases e hax q p

private theorem inferenceCase (q r p : M) (k : Nat) (a b c f : Raw.A)
    (h : Runs (both (eqT ruleCode (.tag k [a,b,c])) f) (row q r p) (num 1)) :
    ∃ i j z, r = three k i j z := by
  obtain ⟨v,hv,ht⟩ := runEq (runBoth h).1
  rw [ruleRead hv] at ht
  exact triple ht

private theorem goodHead (wf : Raw.A) (e : Unary) {d : M} (hd : d ≠ num 0)
    (h : Runs (good wf (Raw.ax e)) d (num 1)) : Head d := by
  unfold good at h
  obtain ⟨line,rest⟩ := runBoth h
  obtain ⟨l,hl,ht⟩ := runEq line
  obtain ⟨q,r,el⟩ := binary ht
  obtain ⟨u,hu,⟨hz,_⟩|⟨p,eu⟩⟩ := runHd hl
  · exact (hd ((runId hu).symm.trans hz)).elim
  have ed : d = row q r p := by
    rw [← runId hu,eu,el] <;> rfl
  rw [ed] at rest ⊢
  rcases runEither (runBoth rest).2 with ha|hi
  · exact originCase e q r p _ ha
  rcases runEither hi with hm|hg
  · obtain ⟨i,j,z,he⟩ := inferenceCase q r p 1 _ _ _ _ hm
    rw [he]
    exact Head.mp q p i j z
  · obtain ⟨i,j,z,he⟩ := inferenceCase q r p 2 _ _ _ _ hg
    rw [he]
    exact Head.gen q p i j z

omit [IsPA M] in
private theorem popFixed (wf ax : Raw.A) {d : M}
    (bad : ¬ Runs (good wf ax) d (num 1)) (w : M) (h : Runs (pop wf ax) d w) :
    w = d := by
  obtain ⟨u,v,hu,hv,⟨e,_⟩|⟨_,hw⟩⟩ := runIf h
  · exact (bad ((e.trans (runLit hv)) ▸ hu)).elim
  · exact runId hw

private theorem scanHead (wf : Raw.A) (e : Unary) {d q : M}
    (h : Runs (Raw.raw wf (Raw.ax e)) (pair d q) (num 1)) : Head d := by
  unfold Raw.raw at h
  obtain ⟨u,v,hu,hv,⟨_,hz⟩|⟨ne,ok⟩⟩ := runIf h
  · exact (oneNe (runLit hz)).elim
  have hd : d ≠ num 0 := by
    rw [← fstOf hu,← runLit hv]
    exact ne
  obtain ⟨z,hiter,hz⟩ := runEq (runBoth ok).1
  apply goodHead wf e hd
  apply Classical.byContradiction
  intro bad
  have he := stationary hiter (d := d) (fun _ hh => fstOf hh) (popFixed wf _ bad)
  exact hd (he.symm.trans (runLit hz))

theorem directHead (ρ : Fin n → M) (d q : Term n)
    (h : sat ρ ((Raw.verify embedding).graph (pairT d q) (.num 1))) : Head (val ρ d) := by
  rw [satGraph,valPair] at h
  exact scanHead Raw.wf embedding (q := val ρ q) h

end LTF.B.HeadCheck
