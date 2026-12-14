import LTF.B.FromTape.ScanTotal
import LTF.A.AssignmentAccess

/-! The verifier iterates for a number of steps equal to the *code*, not
the length. Once zero is reached this proof continues through all remaining
steps. No external induction over the rows of a model is involved. -/
namespace LTF.B.FromTape.Scan
open LTF.A.Model
open LTF.B.HeadCheck
open Raw.TapeAux

variable {M : Type} [Ops M] [IsPA M] {d p q r : M}

theorem empty : Valid (num 0 : M) := by
  intro i z h hn
  have hz : le z (num 0) := lt_succ.mp h.2.1
  exact (hn (le_antisymm hz (zero_le _))).elim

theorem pushValid (hp : Valid p) (hg : Runs (good Raw.wf (Raw.ax embedding))
    (row q r p) (num 1)) : Valid (row q r p) := by
  intro i z h hn
  rcases zero_or_succ i with rfl|⟨j,rfl⟩
  · rw [drops_zero.mp h]
    exact hg
  · exact hp j z (drops_cons_iff.mp h) hn

theorem pushHas {x : M} (q r : M) (h : Has p x) : Has (row q r p) x := by
  obtain ⟨hw,i,v,t,hd⟩ := h
  exact ⟨hw,S i,v,t,drops_next _ hd⟩

private theorem popZero (wf ax : Raw.A) :
    Runs (pop wf ax) (num 0 : M) (num 0) := by
  obtain ⟨y,hy⟩ := total (good wf ax) (num 0 : M)
  by_cases he : y = num 1
  · subst y
    exact ifPos hy (litRun 1 _) (tlZero (idRun _))
  · exact ifNeg hy (litRun 1 _) he (idRun _)

private theorem popPair {w t : M} {wf ax : Raw.A}
    (hg : Runs (good wf ax) (pair w t) (num 1)) : Runs (pop wf ax) (pair w t) t :=
  ifPos hg (litRun 1 _) (tlRun (idRun _))

/-- Every closed table reaches zero at time d. -/
theorem scan {a : Raw.A} {x : M} (hd : Valid d) (h : Runs a x d) :
    Runs (.iter (pop Raw.wf (Raw.ax embedding)) a a) x (num 0) := by
  apply iterRun h h
  intro s hs
  have dd := drops_def d
  have de : Definable (fun i => le i d →
      ∃ z, mark s i z ∧ (z = num 0 ∨ Drops d i z)) := by
    unfold le mark bit pair S
    definable
  suffices aux : le d d → ∃ z, mark s d z ∧ (z = num 0 ∨ Drops d d z) by
    obtain ⟨z,hz,e|e⟩ := aux (le_refl _)
    · exact e ▸ hz
    · have he : z = num 0 := by
        apply add_left_cancel (a := d)
        rw [add_zero]
        exact le_antisymm (drops_budget e) (le_add_right d z)
      exact he ▸ hz
  apply induction_on d de
  · exact fun _ => ⟨d,hs.1,.inr (drops_start _)⟩
  · intro i ih hi
    have l := lt_of_lt_of_le (lt_succ_self i) hi
    obtain ⟨z,hz,he⟩ := ih (le_of_lt l)
    by_cases h0 : z = num 0
    · subst z
      exact ⟨_,hs.2 i (witness (le_of_lt l)) _ _ hz (popZero _ _),.inl rfl⟩
    · have dz := he.resolve_left h0
      obtain ⟨w,t,hwt⟩ := (H.zero_or_pair z).resolve_left h0
      subst z
      have bound : le (pair w t) d := lt_succ.mp dz.2.1
      have dt := drops_step l (lt_of_lt_of_le (fst_lt_pair w t) bound)
        (lt_of_lt_of_le (snd_lt_pair w t) bound) bound dz
      exact ⟨t,hs.2 i (witness (le_of_lt l)) _ _ hz
        (popPair (hd i _ dz h0)),.inr dt⟩

theorem verify (h : Valid (row q r p)) :
    Runs (Raw.verify embedding) (pair (row q r p) q) (num 1) := by
  have harg := idRun (pair (row q r p) q)
  have hrow := hdRun harg
  exact ifNeg hrow (litRun 0 _) (nonzero _ _)
    (bothRun (eqRun (scan h hrow) (litRun 0 _))
      (eqRun (hdRun (tlRun (hdRun hrow))) (tlRun harg)))

theorem accept (h : Valid (row q r p)) : Accept (row q r p) q := by
  unfold Accept prfTE prfAt
  apply (satUnion _ _ _).mpr
  exact .inl ((satGraph _ _ _ _).mpr (verify h))

end LTF.B.FromTape.Scan

