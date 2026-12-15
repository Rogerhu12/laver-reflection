import LTF.TOP3.NameDouble
import LTF.TOP3.CommandOut

/-! Signed decision of a doubleton matrix. In the negative
direction an old bag admits an old distinguishing member. A large
ordinal is distinguished using the next available block-zero name. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w v' : World L p d} {z u a b q : M}

theorem differentPair (a : Depth u u x) (b : Depth u u y) (c : Depth u u z)
    (bad : ¬ Pairing x y z) :
    ∃ t, Depth (S u) (S u) t ∧ ¬ (mem t z ↔ t = x ∨ t = y) := by
  rcases oldOrLarge c with small|⟨i,k,rfl,m⟩
  · apply Classical.byContradiction
    intro none
    have eq (t : M) (o : Depth u u t) : mem t z ↔ t = x ∨ t = y :=
      Classical.byContradiction (fun h => none ⟨t,o.next,h⟩)
    apply bad
    intro t
    constructor
    · intro hit
      exact (eq t (small _ hit)).mp hit
    rintro (rfl|rfl)
    · exact (eq _ a).mpr (.inl rfl)
    · exact (eq _ b).mpr (.inr rfl)
  refine ⟨_,newOrdinal u,?_⟩
  intro eq
  rcases eq.mp (H6.Names.comparable.mpr (.inl m)) with e|e
  · exact fresh u (e.symm ▸ a)
  · exact fresh u (e.symm ▸ b)

private theorem pairFloor (x a : M) : le (num 7) (quant x a) := by
  have low : lt (num 7 : M) (pow (num 2) (num 4)) := by
    rw [← num_pow]
    exact num_lt.mpr (by decide)
  change le (num 7) (mul (pow (num 2) (num 4)) (S (mul (num 2) (pair x (pair a (num 0))))))
  exact le_trans (le_of_lt low) (le_mul_of_pos_right _ (zero_lt_succ _))

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem pairMismatch (hc : lt (pairBody i j k r) d)
    (a : Load w i x) (b : Load w j y) (c : Load w k z) (t : Load w r q)
    (bad : ¬ (mem q z ↔ q = x ∨ q = y))
    (e : (frame L p d).Step (num 5) w v') :
    (signs L p v hd (pairBody i j k r)).neg v' := by
  obtain ⟨u,early,late⟩ := Frame.parts (i := 2) (j := 3) e
  have m := (iffLow hc).1
  have l := (disjLow (iffLow hc).2).1
  have r := (disjLow (iffLow hc).2).2
  apply f.iffNo hc late
  by_cases h : mem q z
  · have miss : ¬ (q = x ∨ q = y) := fun hit => bad (iff_of_true h hit)
    exact .inl ⟨memYes g hd m (t.stable early) (c.stable early) h,
      f.orNo (iffLow hc).2 early (eqNo g hd l t a (fun v => miss (.inl v)))
        (eqNo g hd r t b (fun v => miss (.inr v)))⟩
  have ok : q = x ∨ q = y := Classical.byContradiction
    (fun miss => bad (iff_of_false h miss))
  exact .inr ⟨f.orYes (iffLow hc).2 early
    (ok.imp (eqYes g hd l t a) (eqYes g hd r t b)),
    memNo g hd m (t.stable early) (c.stable early) h⟩

def doubleAt (i j k r : M) := quant r (pairBody i j k r)

theorem doubleAnswer (hc : lt (doubleAt i j k r) d)
    (ir : i ≠ r) (jr : j ≠ r) (kr : k ≠ r)
    (a : Load w i x) (b : Load w j y) (c : Load w k z) :
    Out (signs L p v hd) (doubleAt i j k r) w (Pairing x y z) := by
  unfold doubleAt at hc ⊢
  constructor
  · intro ok y step
    apply Test.after step (le_trans (le_of_lt (num_lt.mpr (by decide : 6 < 7))) (pairFloor ..))
    intro v e
    exact allMembers g hd f hc ir jr kr ⟨_,_,_,a,b,c,ok⟩ e
  intro bad y step
  apply Test.after step (pairFloor ..)
  intro v e
  obtain ⟨q,first,rest⟩ := Frame.parts (i := 1) (j := 6) e
  obtain ⟨t,o,miss⟩ := differentPair a.ok.2 b.ok.2 c.ok.2 bad
  have depth := o.mono (later first) (later first)
  obtain ⟨u,edit,load⟩ := install (y := t) q (varLow hc) ⟨q.front.bound (zero_le _),depth⟩
  rw [numeral 5] at rest
  apply f.allNoAt hc rest edit
  intro z e
  exact pairMismatch g hd f (subLow hc) ((a.stable first).alt edit ir)
    ((b.stable first).alt edit jr) ((c.stable first).alt edit kr) load miss e

#print axioms doubleAnswer
end LTF.TOP3.Command.Names
