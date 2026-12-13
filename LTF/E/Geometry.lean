import LT.Columns

/-!
Column calculations used to test a binary record.  All comparisons are on the
finite prefix of a column.  In particular the returning construction only acts
on the *first two* positions of the current column by the chosen witness.
-/

namespace LTF.E

open Laver Laver.Columns

variable {s H b N : Nat} {O PO U V F A C : Col} {P W c Q l : Nat}

private theorem belowGuard {D E : Col} (w : Witness s b D E Q) (h : Good s H E)
    (hb : b < H) {u : Nat} (hu : u < E b) :
    act s Q u < E (b + 1) := by
  have small := Nat.lt_of_le_of_lt (act_mono (a := Q) (s := s) (Nat.le_of_lt hu))
    (Nat.lt_of_le_of_lt w.guard (h.lt hb))
  exact Nat.lt_of_lt_of_le (act_strict small hu) w.guard

private theorem pathTop {Z : Nat → Col} (edges : ∀ i, i < N → Edge s H (Z i) (Z (i+1)))
    {i : Nat} (hi : i ≤ N) : Z i H ≤ Z N H := by
  rcases Nat.lt_or_eq_of_le hi with h | h
  · exact Nat.le_of_lt ((Edge.along edges h (Nat.le_refl _)).before
      (Nat.le_refl H) (Nat.le_refl H))
  · rw [h]; exact Nat.le_refl _

private theorem pathMap {Z : Nat → Col} (edges : ∀ i, i < N → Edge s H (Z i) (Z (i+1)))
    (small : act s Q (Z N H) < s) :
    ∀ i, i < N → Edge s H (image s Q (Z i)) (image s Q (Z (i+1))) :=
  fun i hi => (edges i hi).map (Nat.lt_of_le_of_lt (act_mono (pathTop edges hi)) small)

/-- Evidence for a read with row `comp s l Q`. The last bound is strict even
when the two guards used in producing the read are equalities. -/
structure Forward (s H b N : Nat) (O PO U : Col) (T : Nat → Col)
    (F V : Col) (P Q l : Nat) : Prop where
  first : Witness s b O F Q
  second : Witness s 1 F V l
  fix : Fix s (comp s l Q) (O 0)
  head : ∀ i, i ≤ 1 → act s (comp s l Q) (O i) = V i
  firstBound : act s Q (T N H) < F (b+1)
  firstOld : Edge s H (image s Q O) (image s Q PO)
  firstGap : Edge s H (image s Q PO) (image s Q U)
  firstNew : Edge s H (image s Q U) (image s Q (T 0))
  old : Edge s H (image s (comp s l Q) O) (image s (comp s l Q) PO)
  skip : Edge s H (image s (comp s l Q) PO) (image s (comp s l Q) (T 0))
  edges : ∀ i, i < N → Edge s H (image s (comp s l Q) (T i))
    (image s (comp s l Q) (T (i+1)))
  last : act s (comp s l Q) (T N H) < V 2
  start : act s (table s Q P) (F 0) = act s Q (PO 0)
  current : act s (table s Q P) (act s Q (U 0)) = act s Q (T 0 0)
  row : table s l (table s Q P) = table s (comp s l Q) P

theorem bridgeForward {T : Nat → Col} (hb : 1 ≤ b) (hH : b < H)
    (old : Edge s H O PO) (gap : Edge s H PO U) (step : Edge s H U (T 0))
    (edges : ∀ i, i < N → Edge s H (T i) (T (i+1)))
    (finish : Edge s H (T N) F) (next : Edge s H F V)
    (pOld : act s P (O 0) = PO 0) (pNow : act s P (U 0) = T 0 0) :
    ∃ Q l, Forward s H b N O PO U T F V P Q l := by
  have firstLast : Edge s H (T 0) F := by
    by_cases h : N = 0
    · subst N; exact finish
    exact (Edge.along edges (show 0 < N by omega) (Nat.le_refl _)).trans finish
  have ofe := ((old.trans gap).trans step).trans firstLast
  obtain ⟨q,hq⟩ := ofe.atPos b hH
  obtain ⟨j,hj⟩ := next.atPos 1 (by omega)
  have qBound := belowGuard hq finish.dst hH
    (finish.before (Nat.le_refl _) (Nat.le_of_lt hH))
  have jBound : act s (comp s j q) (T N H) < V 2 := by
    rw [act_comp]
    exact belowGuard hj next.dst (by omega)
      (Nat.lt_trans qBound (next.before hH (by omega : 1 ≤ H)))
  have qSmall := Nat.lt_trans qBound (finish.dst.lt hH)
  have jSmall := Nat.lt_trans jBound (next.dst.lt (by omega))
  have startSmall (a : Nat) (ha : act s a (T N H) < s) :
      act s a (T 0 H) < s :=
    Nat.lt_of_le_of_lt (act_mono (pathTop edges (Nat.zero_le _))) ha
  have prev {a : Nat} {D E : Col} (e : Edge s H D E) (he : act s a (E H) < s) :
      act s a (D H) < s :=
    Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt (e.before (Nat.le_refl _) (Nat.le_refl _)))) he
  have qt := startSmall q qSmall
  have jt := startSmall (comp s j q) jSmall
  refine ⟨q,j,hq,hj,?_,?_,qBound,old.map (prev gap (prev step qt)),
    gap.map (prev step qt),step.map qt,old.map (prev (gap.trans step) jt),
    (gap.trans step).map jt,pathMap edges jSmall,jBound,?_,?_,(comp_table s j q P).symm⟩
  · intro i hi
    rw [act_comp, hq.fix i hi, hj.fix i (Nat.lt_trans hi
      (ofe.before (Nat.zero_le _) (Nat.zero_le _)))]
  · intro i hi
    rw [act_comp, hq.agree i (Nat.le_trans hi hb), hj.agree i hi]
  · rw [← hq.agree 0 (Nat.zero_le _), act_intertwine, pOld]
  · rw [act_intertwine, pNow]

/-- The reader's chain, transported into the comparison column. The four
rows acting on low prefixes are `Q`, `table s Q W`, `table s Q Q` and
`table s Q P`. Their required domains can differ. -/
structure Reverse (s H b N : Nat) (O PO U T A C : Col) (S : Nat → Col)
    (P W c Q : Nat) : Prop where
  first : Witness s b O T Q
  bound : act s Q (S N H) < T (b+1)
  old : Edge s H (image s Q A) (image s Q C)
  skip : Edge s H (image s Q C) (image s Q (S 0))
  edges : ∀ i, i < N → Edge s H (image s Q (S i)) (image s Q (S (i+1)))
  iFix : Fix s (table s Q W) c
  lFix : Fix s (table s Q Q) (T 0)
  iHead : ∀ i, i ≤ b → act s (table s Q W) (T i) = act s Q (A i)
  jHead : ∀ i, i ≤ b → act s (table s Q P) (T i) = act s Q (PO i)
  ijHead : ∀ i, i ≤ b → act s (table s Q W) (act s (table s Q P) (T i)) = act s Q (C i)
  qLow : ∀ i, i ≤ 1 → act s Q (T i) = act s Q (A i)
  lLow : ∀ i, i ≤ 1 → act s (table s Q Q) (T i) = act s Q (A i)
  mHead : ∀ i, i ≤ b → act s (table s Q (table s W P)) (act s Q (A i)) = act s Q (C i)
  split : comp s (table s Q (table s W P)) (table s Q W) =
    comp s (table s Q W) (table s Q P)
  start : T 0 < act s Q (U 0)
  current : act s (table s Q P) (act s Q (U 0)) = act s Q (A 0)
  lowEdge : Edge s 1 (image s Q PO) (image s Q A)
  lowMove : ∃ D, D < 2^s ∧ Fix s D (act s Q (PO 0)) ∧
    ∀ i, i ≤ 1 → act s D (act s Q (PO i)) = act s Q (A i)

theorem bridgeReverse {T : Col} {S : Nat → Col} (hb : 2 ≤ b) (hH : b < H)
    (old : Edge s H O PO) (gap : Edge s H PO U) (step : Edge s H U T)
    (pOld : ∀ i, i ≤ b → act s P (O i) = PO i) (pNow : act s P (U 0) = T 0)
    (fix : Fix s W c) (hc : c < O 0)
    (first : Edge s H A C) (skip : Edge s H C (S 0))
    (edges : ∀ i, i < N → Edge s H (S i) (S (i+1))) (last : S N H < T 2)
    (aOld : ∀ i, i ≤ b → act s W (O i) = A i)
    (cOld : ∀ i, i ≤ b → act s W (PO i) = C i)
    (head : ∀ i, i ≤ 1 → A i = T i) :
    ∃ Q, Reverse s H b N O PO U T A C S P W c Q := by
  have pt := gap.trans step
  obtain ⟨q,hq⟩ := (old.trans pt).atPos b hH
  have qBound := belowGuard hq step.dst hH
    (Nat.lt_of_lt_of_le last (step.dst.mono hb (Nat.le_of_lt hH)))
  have qSmall := Nat.lt_trans qBound (step.dst.lt hH)
  have sTop := Nat.lt_of_le_of_lt (act_mono (pathTop edges (Nat.zero_le _))) qSmall
  have cTop := Nat.lt_of_le_of_lt (act_mono
    (Nat.le_of_lt (skip.before (Nat.le_refl _) (Nat.le_refl _)))) sTop
  have iFix := fix_lift (Nat.le_of_lt (Nat.lt_trans hc (old.src.lt (Nat.zero_le _)))) fix q
  rw [hq.fix c hc] at iFix
  have lFix := fix_lift (Nat.le_of_lt (old.src.lt (Nat.zero_le _))) hq.fix q
  rw [hq.agree 0 (Nat.zero_le _)] at lFix
  have jHead (i : Nat) (hi : i ≤ b) : act s (table s q P) (T i) = act s q (PO i) := by
    rw [← hq.agree i hi, act_intertwine, pOld i hi]
  have qLow (i : Nat) (hi : i ≤ 1) : act s q (T i) = act s q (A i) := by
    rw [head i hi]
  have low (i : Nat) (hi : i ≤ 1) : act s q (T i) < s :=
    Nat.lt_of_le_of_lt (act_mono (step.dst.mono (by omega : i ≤ b) (by omega)))
      (Nat.lt_of_le_of_lt hq.guard (step.dst.lt hH))
  refine ⟨q,hq,qBound,first.map cTop,skip.map sTop,pathMap edges qSmall,iFix,lFix,
    ?_,jHead,?_,qLow,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [← hq.agree i hi, act_intertwine, aOld i hi]
  · intro i hi
    rw [jHead i hi, act_intertwine, cOld i hi]
  · intro i hi
    calc
      _ = act s (table s q q) (act s q (O i)) := by rw [hq.agree i (by omega)]
      _ = act s q (act s q (O i)) := act_intertwine _ _ _ _
      _ = act s q (A i) := by rw [hq.agree i (by omega), head i hi]
  · intro i hi
    rw [act_intertwine, ← aOld i hi, act_intertwine, pOld i hi, cOld i hi]
  · rw [ld s q W P, comp_intertwine]
  · have small : act s q (O 0) < s := by
      rw [hq.agree 0 (Nat.zero_le _)]
      exact step.dst.lt (Nat.zero_le _)
    rw [← hq.agree 0 (Nat.zero_le _)]
    exact act_strict small ((old.trans gap).before (Nat.zero_le _) (Nat.zero_le _))
  · rw [act_intertwine, pNow, head 0 (by omega)]
  · have e := (pt.cut (show 1 ≤ H by omega)).map (low 1 (by omega))
    have h₀ : image s q T 0 = image s q A 0 := qLow 0 (by omega)
    have h₁ : image s q T 1 = image s q A 1 := qLow 1 (by omega)
    refine ⟨e.src,(first.map cTop).src.cut (by omega),?_,?_⟩
    · rw [← h₀]; exact e.sep
    · intro r hr
      have : r = 0 := by omega
      subst r
      obtain ⟨d,hd⟩ := e.atPos 0 (by omega)
      refine ⟨d,hd.small,hd.fix,?_,?_⟩
      · intro i hi
        have hi0 : i = 0 := by omega
        subst i; rw [← h₀]; exact hd.agree 0 (by omega)
      · change act s d (image s q A 0) ≤ image s q A 1
        rw [← h₀,← h₁]; exact hd.guard
  · obtain ⟨d,hd⟩ := pt.atPos 1 (by omega)
    refine ⟨table s q d,table_lt _ _ _,fix_lift
      (Nat.le_of_lt (pt.src.lt (Nat.zero_le _))) hd.fix q,?_⟩
    intro i hi
    rw [act_intertwine, hd.agree i hi, head i hi]

end LTF.E
