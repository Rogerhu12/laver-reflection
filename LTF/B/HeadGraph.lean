import LTF.B.HeadModel

/-! Inversion of the part of the scan graph used by the head test.
No functionality or totality hypothesis is needed for a subprogram. -/

namespace LTF.B.HeadCheck
open Laver.Arith (Term Form)
open LTF.A.Model
open LTF.B.Internal

variable {M : Type} [Ops M] {n : Nat}

open Raw.TapeAux (both either eqT)

/-- Relational semantics using the actual compiler. -/
def Runs (a : Raw.A) (x y : M) :=
  sat (ext x (ext y Fin.elim0)) (a.graph (.var 0) (.var 1))

theorem satGraph (ρ : Fin n → M) (a : Raw.A) (x y : Term n) :
    sat ρ (a.graph x y) ↔ Runs a (val ρ x) (val ρ y) := by
  have h := I.Lines.binary ρ (a.graph (.var 0) (.var 1)) x y
  rw [LTF.A.Outer.bin, Raw.A.sub_graph] at h
  exact h

variable {a b c f : Raw.A} {x y z : M}

theorem runId (h : Runs .id x y) : y = x := h

theorem runLit {i : Nat} (h : Runs (.lit i) x y) : y = num i := h

theorem runComp (h : Runs (.comp f a) x y) : ∃ u, Runs a x u ∧ Runs f u y := by
  unfold Runs at h
  rw [Raw.A.graph] at h
  simp only [Raw.bindOne, sat_ex, sat_and, satGraph, val_lift, val] at h
  exact h

theorem runPair (h : Runs (.pair a b) x y) :
    ∃ u v, Runs a x u ∧ Runs b x v ∧ y = pair u v := by
  unfold Runs at h
  rw [Raw.A.graph] at h
  simp only [Raw.bindTwo, Raw.bindOne, sat_ex, sat_and, satGraph, sat,
    valPair, val_lift, val] at h
  obtain ⟨u,hu,v,hv,he⟩ := h
  exact ⟨u,v,hu,hv,he⟩

theorem runHd (h : Runs (.hd a) x y) :
    ∃ u, Runs a x u ∧ ((u = num 0 ∧ y = num 0) ∨ ∃ v, u = pair y v) := by
  unfold Runs at h
  rw [Raw.A.graph] at h
  simp only [Raw.bindOne, Raw.proj, ↓reduceIte, satUnion, sat_ex, sat_and,
    satGraph, sat, valPair, val_lift, val] at h
  exact h

theorem runTl (h : Runs (.tl a) x y) :
    ∃ u, Runs a x u ∧ ((u = num 0 ∧ y = num 0) ∨ ∃ v, u = pair v y) := by
  unfold Runs at h
  rw [Raw.A.graph] at h
  simp only [Raw.bindOne, Raw.proj, Bool.false_eq_true, ↓reduceIte, satUnion,
    sat_ex, sat_and, satGraph, sat, valPair, val_lift, val] at h
  exact h

theorem runIf (h : Runs (.ite a b c f) x y) :
    ∃ u v, Runs a x u ∧ Runs b x v ∧
      ((u = v ∧ Runs c x y) ∨ (u ≠ v ∧ Runs f x y)) := by
  unfold Runs at h
  rw [Raw.A.graph] at h
  simp only [Raw.bindTwo, Raw.bindOne, Raw.branch, sat_ex, sat_and, satGraph,
    satUnion, sat, val_lift, val] at h
  obtain ⟨u,hu,v,hv,hh⟩ := h
  exact ⟨u,v,hu,hv,hh⟩

theorem runEither (h : Runs (either a b) x (num 1)) :
    Runs a x (num 1) ∨ Runs b x (num 1) := by
  obtain ⟨u,v,hu,hv,⟨e,_⟩|⟨_,hb⟩⟩ := runIf h
  · exact .inl ((e.trans (runLit hv)) ▸ hu)
  · exact .inr hb

variable [IsPA M]

theorem hdOf {p q : M} (ha : ∀ u, Runs a x u → u = pair p q) (h : Runs a.hd x y) :
    y = p := by
  obtain ⟨u,hu,⟨h0,_⟩|⟨v,e⟩⟩ := runHd h
  · exact (nonzero p q ((ha u hu).symm.trans h0)).elim
  · exact (pair_inj (e.symm.trans (ha u hu))).1

theorem tlOf {p q : M} (ha : ∀ u, Runs a x u → u = pair p q) (h : Runs a.tl x y) :
    y = q := by
  obtain ⟨u,hu,⟨h0,_⟩|⟨v,e⟩⟩ := runTl h
  · exact (nonzero p q ((ha u hu).symm.trans h0)).elim
  · exact (pair_inj (e.symm.trans (ha u hu))).2

theorem fstOf {p q : M} (h : Runs Raw.A.id.hd (pair p q) y) : y = p :=
  hdOf (fun _ h => runId h) h

theorem sndOf {p q : M} (h : Runs Raw.A.id.tl (pair p q) y) : y = q :=
  tlOf (fun _ h => runId h) h

theorem runBoth (h : Runs (both a b) x (num 1)) :
    Runs a x (num 1) ∧ Runs b x (num 1) := by
  obtain ⟨u,v,hu,hv,⟨e,hb⟩|⟨_,hz⟩⟩ := runIf h
  · exact ⟨(e.trans (runLit hv)) ▸ hu,hb⟩
  · exact (oneNe (runLit hz)).elim

theorem runEq (h : Runs (eqT a b) x (num 1)) :
    ∃ u, Runs a x u ∧ Runs b x u := by
  obtain ⟨u,v,hu,hv,⟨e,_⟩|⟨_,hz⟩⟩ := runIf h
  · exact ⟨v,e ▸ hu,hv⟩
  · exact (oneNe (runLit hz)).elim

omit [IsPA M] in
private theorem leWitness (ρ : Fin n → M) (x y : Term n) :
    sat ρ (B.Order.le x y) ↔ ∃ t, val ρ y = add (val ρ x) t := by
  simp only [B.Order.le, sat_ex, sat, val_lift, val]
  rfl

/-- The recursion tests all tables closed through the step at k itself. -/
theorem runPrim (h : Runs (.prim a b f) x y) :
    ∃ d, Runs a x d ∧ ∃ k, Runs b x k ∧ ∀ s : M,
      (A.Model.mark s (num 0) d ∧ ∀ i, (∃ t, k = add i t) → ∀ z w,
        A.Model.mark s i z → Runs f (pair x (pair i z)) w → A.Model.mark s (S i) w) →
      A.Model.mark s k y := by
  unfold Runs at h
  rw [Raw.A.graph] at h
  simp only [Raw.bindTwo, Raw.bindOne, Raw.recGraph, Raw.closed, Raw.rule,
    Raw.advance, Raw.mark, Raw.stepArg, satBit, leWitness, sat_and, sat_ex, sat,
    satGraph, valNext, valPair, val_lift, val] at h
  exact h

/-- If every possible transition at d stays at d, a table containing just
that value at each time separates every other output, even for nonstandard k. -/
theorem stationary (h : Runs (.iter f a b) x y) {d : M}
    (init : ∀ u, Runs a x u → u = d) (step : ∀ w, Runs f d w → w = d) : y = d := by
  obtain ⟨u,hu,k,_,hrec⟩ := runPrim h
  have he := init u hu
  subst u
  have hp : Definable (fun j : M => ∃ i, j = pair i d) := by
    unfold pair S
    definable
  obtain ⟨s,put,get⟩ := table hp (pair (S (S k)) (S d))
  have read (i z : M) (hz : A.Model.mark s i z) : z = d := by
    obtain ⟨j,e⟩ := get _ hz
    exact (pair_inj e).2
  have write (i : M) (hi : lt i (S (S k))) : A.Model.mark s i d :=
    put _ (pair_lt_pair hi (lt_succ_self d)) ⟨i,rfl⟩
  refine read k y (hrec s ⟨write _ (zero_lt_succ _),?_⟩)
  rintro i ⟨t,ht⟩ z w hz hw
  obtain ⟨v,hv,hw'⟩ := runComp hw
  have ev : v = z := tlOf (fun _ hh => sndOf hh) hv
  have ew := step w (by rw [ev,read i z hz] at hw'; exact hw')
  rw [ew]
  apply write
  apply succ_lt_succ
  apply lt_succ.mpr
  rw [ht]
  exact le_add_right _ _

end LTF.B.HeadCheck
