import LTF.I.ReferenceRun

/-! Recover the exact reference distances, premise and quantified variable
from a successful instruction test. Reads beyond the end give zero, so the
nonzero formula check is essential even on a tape passing the row test. -/
namespace LTF.I.References
open LTF.A.Model LTF.B LTF.B.HeadCheck
open Raw.TapeAux (good both eqT)

variable {M : Type} [Ops M] {b : Raw.A} {x y z : M}

private theorem buildHd (h : Runs b x z)
    (e : (z = num 0 ∧ y = num 0) ∨ ∃ t, z = pair y t) : Runs b.hd x y := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindOne, Raw.proj, ↓reduceIte, satUnion, sat_ex, sat_and,
    satGraph, sat, valPair, val_lift, val]
  exact ⟨z,h,e⟩

private theorem buildTl (h : Runs b x z)
    (e : (z = num 0 ∧ y = num 0) ∨ ∃ t, z = pair t y) : Runs b.tl x y := by
  unfold Runs
  rw [Raw.A.graph]
  simp only [Raw.bindOne, Raw.proj, Bool.false_eq_true, ↓reduceIte, satUnion,
    sat_ex, sat_and, satGraph, sat, valPair, val_lift, val]
  exact ⟨z,h,e⟩

variable [IsPA M]

/-- Iteration of tail may return zero on exhausted input. Every other
output comes with its exact internal drop index. -/
private theorem dropRead {p i u : M} {a : Raw.A} (hi : ∀ j, Runs a x j → j = i)
    (hp : ∀ r, Runs b x r → r = p) (hu : Runs (.iter Raw.A.id.tl b a) x u)
    (hn : u ≠ num 0) : Drops p i u := by
  obtain ⟨r,hr,k,hk,hrec⟩ := runPrim hu
  rw [hp _ hr,hi _ hk] at hrec
  have hd := drops_def p
  have hdef : Definable (fun c : M => ∃ j v, c = pair j v ∧ (v = num 0 ∨ Drops p j v)) := by
    unfold pair S
    definable
  obtain ⟨s,put,get⟩ := table hdef (pair (S (S i)) (S p))
  have read (j v : M) (h : mark s j v) : v = num 0 ∨ Drops p j v := by
    obtain ⟨l,w,e,h'⟩ := get _ h
    obtain ⟨rfl,rfl⟩ := pair_inj e
    exact h'
  have write (j v : M) (hj : lt j (S (S i))) (h : v = num 0 ∨ Drops p j v) :
      mark s j v := by
    have hv : lt v (S p) := h.elim (fun e => e.symm ▸ zero_lt_succ p) (fun g => g.2.1)
    exact put _ (pair_lt_pair hj hv) ⟨j,v,rfl,h⟩
  refine (read i u (hrec s ⟨write _ _ (zero_lt_succ _) (.inr (drops_start p)),?_⟩)).resolve_left hn
  rintro j ⟨t,ht⟩ v w hv hw
  obtain ⟨m,hm,g⟩ := runComp hw
  have em : m = v := tlOf (fun _ hh => sndOf hh) hm
  rw [em] at g
  apply write
  · rw [ht]
    exact succ_lt_succ (lt_succ.mpr (le_add_right _ _))
  obtain ⟨r,hr,⟨_,e⟩|⟨l,e⟩⟩ := runTl g
  · exact .inl e
  have ev := (runId hr).symm.trans e
  have d := read j v hv
  rw [ev] at d
  have cur := d.resolve_left (nonzero _ _)
  have lp := lt_succ.mp cur.2.1
  have lj := lt_of_lt_of_le (lt_add_of_pos_right j (pair_pos l w)) (drops_budget cur)
  exact .inr (drops_step lj (lt_of_lt_of_le (fst_lt_pair _ _) lp)
    (lt_of_lt_of_le (snd_lt_pair _ _) lp) lp cur)

private theorem reference {r p i q : M} {a : Raw.A}
    (hi : ∀ j, Runs a (row z r p) j → j = i) (hq : q ≠ num 0)
    (h : Runs (Raw.A.atPos Raw.A.id.tl a).child (row z r p) q) :
    ∃ u, Drops p i u ∧ u ≠ num 0 ∧ Runs Raw.A.id.hd.child u q := by
  obtain ⟨f,hf,ef⟩ := runHd h
  obtain ⟨l,hl,el⟩ := runTl hf
  obtain ⟨u,hu,eu⟩ := runHd hl
  have read : Runs Raw.A.id.hd.child u q :=
    buildHd (buildTl (buildHd (show Runs .id u u from rfl) eu) el) ef
  have hn : u ≠ num 0 := by
    intro e
    rw [e] at read
    have h0 : Runs Raw.A.id.hd.child (num 0 : M) (num 0) :=
      buildHd (buildTl (buildHd (show Runs .id (num 0 : M) (num 0) from rfl)
        (.inl ⟨rfl,rfl⟩)) (.inl ⟨rfl,rfl⟩)) (.inl ⟨rfl,rfl⟩)
    exact hq (runsUnique read h0)
  exact ⟨u,dropRead hi (fun _ g => sndOf g) hu hn,hn,read⟩

private def ruleField := Raw.A.id.hd.tl.child
private def fstField := ruleField.child
private def sndField := ruleField.tl.child
private def premField := ruleField.tl.tl.child

variable {p i j r v a : M} {k : Nat}

private theorem fields (h : Runs Raw.A.id.hd.tl (row z r p) v) :
    v = pair z (pair r (num 0)) :=
  tlOf (fun _ g => fstOf g) h

private theorem outputField (h : Runs Raw.A.id.hd.child (row z r p) v) : v = z :=
  hdOf (a := Raw.A.id.hd.tl) (q := pair r (num 0)) (fun _ g => fields g) h

private theorem ruleValue (h : Runs ruleField (row z r p) v) : v = r :=
  hdOf (a := Raw.A.id.hd.tl.tl) (q := num 0) (fun _ g => tlOf (fun _ t => fields t) g) h

private theorem args (h : Runs ruleField.tl (row z (three k i j a) p) v) :
    v = pair i (pair j (pair a (num 0))) :=
  tlOf (p := num k) (fun _ g => ruleValue g) h

private theorem argsTail (h : Runs ruleField.tl.tl (row z (three k i j a) p) v) :
    v = pair j (pair a (num 0)) :=
  tlOf (p := i) (fun _ g => args g) h

private theorem fstValue (h : Runs fstField (row z (three k i j a) p) v) : v = i :=
  hdOf (a := ruleField.tl) (q := pair j (pair a (num 0))) (fun _ g => args g) h

private theorem sndValue (h : Runs sndField (row z (three k i j a) p) v) : v = j :=
  hdOf (a := ruleField.tl.tl) (q := pair a (num 0)) (fun _ g => argsTail g) h

private theorem premValue (h : Runs premField (row z (three k i j a) p) v) : v = a :=
  hdOf (a := ruleField.tl.tl.tl) (q := num 0) (fun _ g => tlOf (fun _ t => argsTail t) g) h

private theorem wrongTag {m : Nat} {xs : List Raw.A} {f : Raw.A}
    (hne : k ≠ m)
    (h : Runs (both (eqT ruleField (.tag m xs)) f) (row z (three k i j a) p) (num 1)) :
    False := by
  obtain ⟨u,hu,ht⟩ := runEq (runBoth h).1
  obtain ⟨t,w,ht,_,e⟩ := runPair ht
  have ne : (num k : M) ≠ num m := sound (A.Outer.neNum hne) (M := M) Fin.elim0
  exact ne ((pair_inj ((ruleValue hu).symm.trans e)).1.trans (runLit ht))

omit [IsPA M] in
private theorem twoFields {s t : Raw.A} {u w : M}
    (hs : ∀ v, Runs s x v → v = u) (ht : ∀ v, Runs t x v → v = w)
    (h : Runs (.tag k [s,t]) x y) : y = pair (num k) (pair u (pair w (num 0))) := by
  obtain ⟨m,l,hm,hl,e⟩ := runPair h
  obtain ⟨r,l',hr,hl',e'⟩ := runPair hl
  obtain ⟨v,b,hv,hb,e''⟩ := runPair hl'
  rw [e,e',e'',runLit hm,hs _ hr,ht _ hv,runLit hb]

private theorem nonemptyPrem
    (h : Runs (Raw.wf.comp premField) (row z (three k i j a) p) (num 1)) : a ≠ num 0 := by
  obtain ⟨v,hv,hw⟩ := runComp h
  rw [premValue hv] at hw
  exact wfNonzero hw

theorem goodMP (h : Runs (good Raw.wf (Raw.ax B.embedding))
    (row z (three 1 i j a) p) (num 1)) :
    ∃ u v, Drops p i u ∧ u ≠ num 0 ∧ Runs Raw.A.id.hd.child u (impCode a z) ∧
      Drops p j v ∧ v ≠ num 0 ∧ Runs Raw.A.id.hd.child v a := by
  unfold good at h
  rcases runEither (runBoth (runBoth h).2).2 with ha|hi
  · exact (wrongTag (k := 1) (m := 0) (by decide) ha).elim
  rcases runEither hi with hm|hg
  · obtain ⟨wf,refs⟩ := runBoth (runBoth hm).2
    obtain ⟨h₁,h₂⟩ := runBoth refs
    obtain ⟨b,hb,eb⟩ := runEq h₁
    obtain ⟨c,hc,ec⟩ := runEq h₂
    have e : b = impCode a z := twoFields (fun _ g => premValue g)
      (fun _ g => outputField g) eb
    rw [e] at hb
    rw [premValue ec] at hc
    obtain ⟨u,du,nu,ru⟩ := reference (fun _ g => fstValue g) (nonzero _ _) hb
    obtain ⟨v,dv,nv,rv⟩ := reference (fun _ g => sndValue g) (nonemptyPrem wf) hc
    exact ⟨u,v,du,nu,ru,dv,nv,rv⟩
  · exact (wrongTag (k := 1) (m := 2) (by decide) hg).elim

theorem goodGen (h : Runs (good Raw.wf (Raw.ax B.embedding))
    (row z (three 2 i x a) p) (num 1)) :
    z = allCode x a ∧ ∃ u, Drops p i u ∧ u ≠ num 0 ∧ Runs Raw.A.id.hd.child u a := by
  unfold good at h
  rcases runEither (runBoth (runBoth h).2).2 with ha|hi
  · exact (wrongTag (k := 2) (m := 0) (by decide) ha).elim
  rcases runEither hi with hm|hg
  · exact (wrongTag (k := 2) (m := 1) (by decide) hm).elim
  obtain ⟨wf,refs⟩ := runBoth (runBoth hg).2
  obtain ⟨h₁,h₂⟩ := runBoth refs
  obtain ⟨b,hb,eb⟩ := runEq h₁
  obtain ⟨c,hc,ec⟩ := runEq h₂
  rw [premValue eb] at hb
  refine ⟨(outputField hc).symm.trans ?_,reference (fun _ g => fstValue g) (nonemptyPrem wf) hb⟩
  exact twoFields (fun _ g => sndValue g) (fun _ g => premValue g) ec

end LTF.I.References
