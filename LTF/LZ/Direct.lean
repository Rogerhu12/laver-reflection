import LTF.L1.ZF

/-! Z01. Retain the output comparison in the direct scan and pass the
original ZF code, including any internal matrix, to the raw verifier. -/
namespace LTF.LZ
open Laver.Arith
open LTF.A.Model
open LTF.B.HeadCheck
open LTF.L1.ZFStep

namespace Direct
open LTF.B.Raw.TapeAux (both either eqT good pop)
open LTF.B.Raw.LogicCheck (meet build)

variable {M : Type} [Ops M] [IsPA M]

/-- A child projection of a node with at least one field. -/
private theorem fieldOf {a : B.Raw.A} {x t y z v : M}
    (e : ∀ u, Runs a x u → u = pair t (pair y z))
    (h : Runs a.child x v) : v = y :=
  hdOf (a := a.tl) (q := z) (fun _ hh => tlOf e hh) h

private theorem disagree {a g : B.Raw.A} {k j : Nat} {xs : List B.Raw.A}
    {x v : M} (ne : k ≠ j) (e : ∀ u, Runs a x u → u = pair (num k) v)
    (h : Runs (both (eqT a (.tag j xs)) g) x (num 1)) : False := by
  obtain ⟨u,hu,ht⟩ := runEq (runBoth h).1
  obtain ⟨i,l,hi,_,eu⟩ := runPair ht
  have eq : (num k : M) = num j :=
    (pair_inj ((e u hu).symm.trans eu)).1.trans (runLit hi)
  exact (sound (A.Outer.neNum ne) (M := M) Fin.elim0) eq

private theorem otherOrigin {k : Nat} {xs : List B.Raw.A} {g : B.Raw.A}
    {z q : M} (ne : 7 ≠ k)
    (h : Runs (meet (B.Raw.LogicCheck.test B.Raw.A.id.hd (.tag k xs)) g)
      (pair (one 7 z) q) (num 1)) : False :=
  disagree (a := B.Raw.A.id.hd) (g := g) (xs := xs) (v := pair z (num 0))
    ne (fun _ hu => fstOf hu) h

omit [IsPA M] in
private theorem splitJoin {a b : B.Raw.A} {x : M} (h : Runs (B.Raw.LogicCheck.join a b) x (num 1)) :
    Runs a x (num 1) ∨ Runs b x (num 1) :=
  runEither (a := a) (b := b) h

private theorem notLogical (f a b c : B.Raw.A) {z q : M}
    (h : Runs (build B.Raw.A.id.hd f a b c) (pair (one 7 z) q) (num 1)) : False := by
  unfold build at h
  rcases splitJoin h with hk|h
  · exact otherOrigin (k := 0) (by decide) hk
  rcases splitJoin h with hs|h
  · exact otherOrigin (k := 1) (by decide) hs
  rcases splitJoin h with hc|h
  · exact otherOrigin (k := 2) (by decide) hc
  rcases splitJoin h with hi|h
  · exact otherOrigin (k := 3) (by decide) hi
  rcases splitJoin h with hd|h
  · exact otherOrigin (k := 4) (by decide) hd
  rcases splitJoin h with hr|hu
  · exact otherOrigin (k := 5) (by decide) hr
  · exact otherOrigin (k := 6) (by decide) hu

private theorem atZF (f g : B.Raw.A) {z q : M}
    (h : Runs (meet g (f.comp (.pair B.Raw.A.id.hd.child B.Raw.A.id.tl)))
      (pair (one 7 z) q) (num 1)) : Runs f (pair z q) (num 1) := by
  obtain ⟨u,hu,hf⟩ := runComp (runBoth (a := g)
    (b := f.comp (.pair B.Raw.A.id.hd.child B.Raw.A.id.tl)) h).2
  obtain ⟨i,t,hi,ht,eu⟩ := runPair hu
  have ei : i = z := fieldOf (a := B.Raw.A.id.hd) (t := num 7) (z := num 0)
    (fun _ hh => fstOf hh) hi
  rw [eu,ei,sndOf ht] at hf
  exact hf

theorem axiomTest (e : B.Unary) {z q : M}
    (h : Runs (B.Raw.ax e) (pair (one 7 z) q) (num 1)) :
    Runs B.Raw.zf (pair z q) (num 1) := by
  unfold B.Raw.ax at h
  rcases splitJoin h with hl|h
  · unfold B.Raw.logical at hl
    exact (notLogical _ _ _ _ hl).elim
  rcases splitJoin h with hz|hs
  · exact atZF B.Raw.zf _ hz
  · exact (otherOrigin (k := 8) (by decide) hs).elim

private def rule := B.Raw.A.id.hd.tl.child

private theorem ruleAt {q r p v : M} (h : Runs rule (row q r p) v) : v = r := by
  have line : ∀ u, Runs B.Raw.A.id.hd (row q r p) u →
      u = pair (num 0) (pair q (pair r (num 0))) := fun _ hh => fstOf hh
  exact fieldOf (a := B.Raw.A.id.hd.tl) (t := q) (z := num 0)
    (fun _ hh => tlOf line hh) h

private theorem noInference {k : Nat} {xs : List B.Raw.A} {g : B.Raw.A}
    {q o p : M} (ne : 0 ≠ k)
    (h : Runs (both (eqT rule (.tag k xs)) g) (row q (one 0 o) p) (num 1)) : False :=
  disagree (v := pair o (num 0)) ne (fun _ hh => ruleAt hh) h

private theorem atOrigin (f g : B.Raw.A) {q o p : M}
    (h : Runs (both g (f.comp (.pair rule.child B.Raw.A.id.hd.child)))
      (row q (one 0 o) p) (num 1)) : Runs f (pair o q) (num 1) := by
  obtain ⟨u,hu,hf⟩ := runComp (runBoth h).2
  obtain ⟨i,t,hi,ht,eu⟩ := runPair hu
  have ei : i = o := fieldOf (a := rule) (t := num 0) (z := num 0)
    (fun _ hh => ruleAt hh) hi
  have et : t = q := fieldOf (a := B.Raw.A.id.hd) (t := num 0)
    (z := pair (one 0 o) (num 0)) (fun _ hh => fstOf hh) ht
  rw [eu,ei,et] at hf
  exact hf

/-- No further property of the formula checker or axiom program is
required for the recovery of the exact input to the axiom program. -/
theorem goodAxiom (wf ax : B.Raw.A) {q o p : M}
    (h : Runs (good wf ax) (row q (one 0 o) p) (num 1)) :
    Runs ax (pair o q) (num 1) := by
  unfold good at h
  rcases runEither (runBoth (runBoth h).2).2 with ha|hi
  · exact atOrigin ax _ ha
  rcases runEither hi with hm|hg
  · exact (noInference (k := 1) (by decide) hm).elim
  · exact (noInference (k := 2) (by decide) hg).elim

omit [IsPA M] in
private theorem failed (wf ax : B.Raw.A) {d : M}
    (bad : ¬ Runs (good wf ax) d (num 1)) (w : M) (h : Runs (pop wf ax) d w) :
    w = d := by
  obtain ⟨u,v,hu,hv,⟨e,_⟩|⟨_,hw⟩⟩ := runIf h
  · exact (bad ((e.trans (runLit hv)) ▸ hu)).elim
  · exact runId hw

/-- The two conjuncts of the nonempty branch concern the same row.
Stationarity handles the iteration even if its count is nonstandard. -/
theorem scanRow (wf ax : B.Raw.A) {q r p c : M}
    (h : Runs (B.Raw.raw wf ax) (pair (row q r p) c) (num 1)) :
    q = c ∧ Runs (good wf ax) (row q r p) (num 1) := by
  unfold B.Raw.raw at h
  obtain ⟨u,v,hu,hv,⟨_,hz⟩|⟨_,ok⟩⟩ := runIf h
  · exact (oneNe (runLit hz)).elim
  obtain ⟨iter,out⟩ := runBoth ok
  constructor
  · obtain ⟨t,ht,he⟩ := runEq out
    have line : ∀ x, Runs B.Raw.A.id.hd.hd (pair (row q r p) c) x →
        x = pair (num 0) (pair q (pair r (num 0))) :=
      fun _ hh => hdOf (a := B.Raw.A.id.hd) (q := p) (fun _ h' => fstOf h') hh
    exact (fieldOf line ht).symm.trans (sndOf he)
  · obtain ⟨z,hiter,hz⟩ := runEq iter
    apply Classical.byContradiction
    intro bad
    have e := stationary hiter (d := row q r p) (fun _ hh => fstOf hh) (failed wf ax bad)
    exact nonzero _ p (e.symm.trans (runLit hz))

end Direct

/-- The output of the direct scan belongs to the given ZF origin and
coincides with the conclusion carried by that same tape. -/
theorem directChecked {M : Type} [Ops M] [IsPA M] {d q a p z : M}
    (e : d = row a (one 0 (one 7 z)) p)
    (h : Runs (B.Raw.verify B.embedding) (pair d q) (num 1)) :
    a = q ∧ Runs B.Raw.zf (pair z q) (num 1) := by
  rw [e] at h
  obtain ⟨eq,ok⟩ := Direct.scanRow B.Raw.wf (B.Raw.ax B.embedding) h
  have pass := Direct.axiomTest B.embedding (Direct.goodAxiom _ _ ok)
  rw [eq] at pass
  exact ⟨eq,pass⟩

/-- Z01 at the exact eight slots of the checked suffix. -/
theorem scan (r : I.Lines.Reading) : Proof (directLane :: prior r) checked := by
  apply I.consequence
  intro M _ _ ρ ctx
  have h : sat ρ (I.Lines.table r.truth).zf.lift :=
    ctx _ (.tail _ (.tail _ (.head _)))
  change sat ρ (Form.and I.Lines.active (I.Instruction.zf (.var 0))).lift at h
  rw [Form.lift,sat_sub,sat_and] at h
  have z := h.2
  simp only [I.Instruction.zf,I.Instruction.starts,sat_ex,sat] at z
  obtain ⟨o,q,p,e⟩ := z
  change ρ 1 = row q (one 0 (one 7 o)) p at e
  have lane : sat ρ directLane := ctx _ (.head _)
  rw [directLane,satGraph,valPair] at lane
  change Runs (B.Raw.verify B.embedding) (pair (ρ 1) (ρ 0)) (num 1) at lane
  obtain ⟨eq,pass⟩ := directChecked e lane
  rw [eq] at e
  rw [checked,sat_ex]
  refine ⟨o,(sat_and ..).mpr ⟨?_,?_⟩⟩
  · rw [src,sat_ex]
    exact ⟨p,e⟩
  · rw [test,satGraph,valPair]
    exact pass

end LTF.LZ
