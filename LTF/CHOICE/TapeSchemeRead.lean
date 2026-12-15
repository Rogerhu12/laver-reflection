import LTF.CHOICE.TapeSchemas

/-! Tape rows require an upper bound on *free* names. It can be smaller
than the span computed from the whole syntax tree. -/
namespace LTF.DESCENT.World
open LTF.A.Model LTF.H6
open LTF.DESCENT.Code
open LTF.LA2.Checker (WF Absent)
variable {M X : Type} [Ops M] [IsPA M] (w : World M X) {p n : M}

namespace Same
variable {w} {e f i : M}

theorem highTicket (a : w.Same p e f) (_h : WF p) (b : ∀ i, le n i → Absent i p) (l : le n i) (x : X) :
    w.Same p (w.put e i x) f := by
  intro j hj
  have r : j ≠ i := by
    rintro rfl
    exact RULES.RawTree.absentNotFree (b _ l) hj
  exact (w.other e x r).trans (a j hj)

end Same

theorem lowPairTicket (h : WF p) (b : ∀ i, le n i → Absent i p) (e : M) (a t : X) :
    w.Same p (w.put (w.put e (input n) a) (output n) t) e :=
  ((Same.refl w p e).highTicket h b (inputBound n) a).highTicket h b (outputBound n) t

theorem sliceFreshTicket (h : WF p) (b : ∀ i, le n i → Absent i p) (e : M) (a t x : X) :
    w.holds p (w.put (w.put (w.put e (input n) a) (output n) t) (num 0) x) ↔
    w.test p e x :=
  ((w.lowPairTicket h b e a t).both _ x).truth h

theorem sliceAtTicket (h : WF p) (b : ∀ i, le n i → Absent i p) (e : M) (a : X) :
    w.holds (sliceBody n p) (w.put e (input n) a) ↔
      G.Row w.mem (fun x => w.mem x a ∧ w.test p e x) := by
  rw [sliceBody,w.someAt]
  apply exists_congr
  intro t
  rw [w.allAt]
  apply forall_congr'
  intro x
  rw [w.equivAt,w.memAt,w.conjAt,w.memAt,w.sliceFreshTicket h b,w.here,
    w.other _ _ (outputZero n),w.other _ _ (inputZero n),
    w.other _ _ (inputOutput n),w.here,w.here]

theorem separationAtTicket (h : WF p) (b : ∀ i, le n i → Absent i p) (e : M) :
    w.holds (separation n p) e ↔ G.Slice w.mem (w.test p e) := by
  change w.holds (each (input n) (sliceBody n p)) e ↔ _
  rw [w.allAt]
  exact forall_congr' (w.sliceAtTicket h b e)

theorem oldValueTicket (h : WF p) (b : ∀ i, le n i → Absent i p) (e : M) (a x y : X) :
    w.holds p (w.put (w.put (w.put e (input n) a) (num 0) x) (num 1) y) ↔
    w.binary p e x y :=
  ((((Same.refl w p e).highTicket h b (inputBound n) a).both _ x).both _ y).truth h

theorem candidateTicket (h : WF p) (b : ∀ i, le n i → Absent i p) (e : M) (a x y t v : X) :
    w.holds p
      (w.put (w.put (w.put (w.put (w.put e (input n) a) (num 0) x)
        (num 1) y) (auxiliary n) t) (num 1) v) ↔ w.binary p e x v := by
  let σ := w.put (w.put e (input n) a) (num 0) x
  have old := (Same.refl w p (w.put σ (num 1) y)).highTicket h b (auxiliaryBound n) t
  exact ((old.both (num 1) v).truth h).trans
    ((w.overwrite h σ (num 1) y v).trans (w.oldValueTicket h b e a x v))

theorem uniquenessAtTicket (h : WF p) (b : ∀ i, le n i → Absent i p) (e : M) (a x : X) :
    w.holds (uniqueOutput n p) (w.put (w.put e (input n) a) (num 0) x) ↔
    ∃ y, w.binary p e x y ∧ ∀ v, w.binary p e x v → v = y := by
  simp only [uniqueOutput,w.someAt,w.conjAt,w.eqAt,w.allAt,w.impAt,
    w.oldValueTicket h b,w.candidateTicket h b,w.other _ _ (auxOne n),w.other _ _ (Ne.symm (auxOne n)),
    w.here,exists_eq_left]

theorem premiseAtTicket (h : WF p) (b : ∀ i, le n i → Absent i p) (e : M) (a : X) :
    w.holds (premise n p) (w.put e (input n) a) ↔
      G.FunctionalOn w.mem (w.binary p e) a := by
  rw [premise,w.allAt]
  apply forall_congr'
  intro x
  rw [w.impAt,w.memAt,w.here,w.other _ _ (inputZero n),w.here,w.uniquenessAtTicket h b]

theorem reversedTicket (h : WF p) (b : ∀ i, le n i → Absent i p) (e : M) (a t y x : X) :
    w.holds p (w.put (w.put (w.put (w.put e (input n) a) (output n) t)
      (num 1) y) (num 0) x) ↔ w.binary p e x y := by
  have old := ((w.lowPairTicket h b e a t).both (num 1) y).both (num 0) x
  exact (old.truth h).trans (w.swap h oneZero e y x)

theorem imageAtTicket (h : WF p) (b : ∀ i, le n i → Absent i p) (e : M) (a : X) :
    w.holds (imageBody n p) (w.put e (input n) a) ↔
      G.Row w.mem (G.ImageOf w.mem (w.binary p e) a) := by
  rw [imageBody,w.someAt]
  apply exists_congr
  intro t
  rw [w.allAt]
  apply forall_congr'
  intro y
  simp only [G.ImageOf,w.equivAt,w.memAt,w.someAt,w.conjAt,w.reversedTicket h b,
    w.here,w.other _ _ (outputOne n),w.other _ _ (inputZero n),
    w.other _ _ (inputOne n),w.other _ _ (inputOutput n)]

theorem replacementAtTicket (h : WF p) (b : ∀ i, le n i → Absent i p) (e : M) :
    w.holds (replacement n p) e ↔
      ∀ a, G.FunctionalOn w.mem (w.binary p e) a →
        G.Row w.mem (G.ImageOf w.mem (w.binary p e) a) := by
  change w.holds (each (input n) (arrow (premise n p) (imageBody n p))) e ↔ _
  simp only [w.allAt,w.impAt,w.premiseAtTicket h b,w.imageAtTicket h b]

#print axioms separationAtTicket
#print axioms replacementAtTicket
end LTF.DESCENT.World
