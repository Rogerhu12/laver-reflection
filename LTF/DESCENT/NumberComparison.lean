import LTF.DESCENT.Focus

/-! Arithmetic on the very same numerical copy as the DESCENT digit
program. Membership in a labelled numeral is exhaustive, unlike
membership in the represented omega. Local template reads below do not
change the input assignment outside the specified scratch slots. -/
namespace LTF.DESCENT.World
open LTF.A.Model LTF.H6
open LTF.TOP3
open LTF.B.ArithGraph
variable {M X : Type} [Ops M] [IsPA M] (w : World M X)

structure NumberCopy (k : w.NumberOps) : Prop where
  members : ∀ n x, w.mem x (k.number n) ↔ ∃ i, lt i n ∧ x = k.number i
  injective : ∀ i j, k.number i = k.number j → i = j
  order : ∀ i j, w.mem (k.number i) (k.number j) ↔ lt i j
  addition : ∀ i j x, AddGraph w.mem (k.number i) (k.number j) x ↔ x = k.number (add i j)
  multiplication : ∀ i j x, MulGraph w.mem (k.number i) (k.number j) x ↔ x = k.number (mul i j)
  exponentiation : ∀ i j x, PowGraph w.mem (k.number i) (k.number j) x ↔ x = k.number (pow i j)

theorem numberCopy (k : w.NumberOps) (adjoin : Critical.Adjoin w.mem) :
    w.NumberCopy k := by
  obtain ⟨a,ρ,R,N,_,eq⟩ := w.numberPresentation k adjoin
  constructor
  · intro n x
    simpa only [eq] using N.members n x
  · intro i j h
    exact N.inj (by simpa only [eq] using h)
  · intro i j
    simpa only [eq] using N.lt_iff i j
  · intro i j x
    simpa only [eq] using N.addition i j x
  · intro i j x
    simpa only [eq] using N.multiplication i j x
  · intro i j x
    simpa only [eq] using N.exponentiation i j x

def NumericSlots (k : w.NumberOps) (e t : M) : Prop :=
  ∀ i, lt i t → ∃ n, w.value e (add i (num 3)) = k.number n

def BoundedSlots (k : w.NumberOps) (e t : M) : Prop :=
  ∃ B, ∀ i, lt i t → w.mem (w.value e (add i (num 3))) (k.number B)

theorem numericSlots_iff_bounded {k : w.NumberOps} (C : w.NumberCopy k) (e t : M) :
    w.NumericSlots k e t ↔ w.BoundedSlots k e t := by
  constructor
  · intro h
    obtain ⟨B,b⟩ := w.boundedDigits k e t h
    exact ⟨B,fun i hi => (C.members _ _).mpr (b i hi)⟩
  · rintro ⟨B,b⟩ i hi
    obtain ⟨n,_,eq⟩ := (C.members _ _).mp (b i hi)
    exact ⟨n,eq⟩

theorem packBelow {k : w.NumberOps} (C : w.NumberCopy k) {e t B : M}
    (bounded : ∀ i, lt i t → w.mem (w.value e (add i (num 3))) (k.number B)) :
    ∃ z, Drops z t (num 0) ∧ ∀ i l n, add l (S i) = t → Gets z i n →
      w.value e (add l (num 3)) = k.number n :=
  w.packValues k ((w.numericSlots_iff_bounded C e t).mpr ⟨B,bounded⟩)

/-- If a particular internally long tuple cannot be read numerically,
one of its occupied slots is outside every labelled numeral. This is
an obstruction about this tuple, not a claim of full omega coverage. -/
theorem missingSlot {k : w.NumberOps} (C : w.NumberCopy k) {e t : M}
    (h : ¬ w.NumericSlots k e t) :
    ∃ i, lt i t ∧ ∀ n, ¬ w.mem (w.value e (add i (num 3))) (k.number n) := by
  classical
  apply Classical.byContradiction
  intro no
  apply h
  intro i hi
  apply Classical.byContradiction
  intro miss
  apply no
  refine ⟨i,hi,fun n hn => ?_⟩
  obtain ⟨j,_,eq⟩ := (C.members _ _).mp hn
  exact miss ⟨j,eq⟩

open LTF.I.Translate.Internal (loc)
open LTF.LA2.Checker (WF)

/-- The scratch name is overwritten by the exact old value of the
source name. This works even when the body is an internal formula. -/
theorem readLoc (i : Nat) (x p e : M) (ne : num i ≠ x) :
    w.reads (loc i x p) e ↔ w.reads p (w.put e (num i) (w.value e x)) := by
  change w.reads (Binders.existsAt (num i) (Binders.conj (Binders.bin 0 (num i) x) p)) e ↔ _
  simp only [w.readEx,w.readAnd,w.readEq,w.here,w.other _ _ (Ne.symm ne)]
  constructor
  · rintro ⟨u,rfl,h⟩
    exact h
  · intro h
    exact ⟨_,rfl,h⟩

/-- Read a fixed ternary graph template using three actual source
slots, without asserting a standard code for the surrounding formula. -/
theorem readLocalThree (x y z e : M) (f : LTF.B.Fm)
    (hx : num 0 ≠ x) (hy₀ : num 0 ≠ y) (hy₁ : num 1 ≠ y)
    (hz₀ : num 0 ≠ z) (hz₁ : num 1 ≠ z) (hz₂ : num 2 ≠ z) :
    w.reads (loc 0 x (loc 1 y (loc 2 z (num f.code)))) e ↔
      LTF.B.Fm.Holds w.mem
        (LTF.B.Fm.setAt (LTF.B.Fm.setAt (LTF.B.Fm.setAt (w.env e) 0
          (w.value e x)) 1 (w.value e y)) 2 (w.value e z)) f := by
  rw [w.readLoc 0 x _ _ hx,w.readLoc 1 y _ _ hy₁,w.readLoc 2 z _ _ hz₂]
  simp only [w.other _ _ (Ne.symm hy₀),w.other _ _ (Ne.symm hz₀),w.other _ _ (Ne.symm hz₁)]
  rw [reads,Repair.sameCode (wfNumeral _),w.standard]
  simp only [w.changeAt]

#print axioms numberCopy
#print axioms numericSlots_iff_bounded
#print axioms packBelow
#print axioms missingSlot
#print axioms readLoc
#print axioms readLocalThree
end LTF.DESCENT.World
