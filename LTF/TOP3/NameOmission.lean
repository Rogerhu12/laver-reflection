import LTF.TOP3.NameDifferent

/-! A candidate set missing a requested numeral either misses
zero, or misses a successor whose predecessor it contains. The
two counterexample names fit at the original column. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}

def containsZero (i j r : M) :=
  quant j (arrow (quant r (opposite (holds r j))) (holds j i))

def closedSucc (i j k r : M) :=
  quant j (arrow (holds j i) (quant k (arrow (quant r (succTest j k r)) (holds k i))))

def naturalBody (y i j k r : M) :=
  arrow (containsZero i j r) (arrow (closedSucc i j k r) (holds y i))

theorem missingStep (base : mem (beta (num 0)) x) (bad : ¬ mem (beta n) x) :
    ∃ y, le (S y) n ∧ mem (beta y) x ∧ ¬ mem (beta (S y)) x := by
  have d : Definable (fun k => ¬ mem (beta k) x) := by
    unfold Definable
    apply dp_not
    apply app₂ H6.FiniteGraph.memDef
    · unfold beta ord pair S
      definable
    · exact dt_const _
  obtain ⟨k,no,least⟩ := H6.Names.least d n bad
  rcases zero_or_succ k with rfl|⟨y,rfl⟩
  · exact (no base).elim
  exact ⟨y,le_of_not_lt (fun b => least _ b bad),
    Classical.byContradiction (least y (lt_succ_self y)),no⟩

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem missingZero (hc : lt (containsZero i j r) d) (ij : i ≠ j) (jr : j ≠ r)
    (a : Load w i x) (bad : ¬ mem (beta (num 0)) x)
    (e : (frame L p d).Step (num 3) w z) :
    (signs L p v hd (containsZero i j r)).neg z := by
  unfold containsZero at hc ⊢
  have low := lt_of_lt_of_le p w.front.start
  obtain ⟨u,hit,b⟩ := install (y := beta (num 0)) w (varLow hc)
    ⟨w.front.bound (zero_le _),betaDepth low⟩
  rw [numeral 2] at e
  apply f.allNoAt hc e hit
  intro y r
  obtain ⟨_,k,l⟩ := Frame.parts (i := 1) (j := 1) r
  exact (f.imp (subLow hc)).block l (emptyYes g hd f (argL (subLow hc)) jr b k)
    (memNo g hd (argR (subLow hc)) (b.stable k) ((a.alt hit ij).stable k) bad)

theorem missingSucc (hc : lt (closedSucc i j k r) d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r)
    (a : Load w i x) (m : Fits (w.col (num 0)) (S n))
    (yes : mem (beta n) x) (no : ¬ mem (beta (S n)) x)
    (e : (frame L p d).Step (num 10) w z) :
    (signs L p v hd (closedSucc i j k r)).neg z := by
  unfold closedSucc at hc ⊢
  have small := w.front.bound (zero_le _)
  have low := lt_of_lt_of_le p w.front.start
  obtain ⟨u,hit,b⟩ := install (y := beta n) w (varLow hc)
    ⟨small,ordFits _ low (fits_iff.mpr (lt_trans (lt_succ_self _) (fits_iff.mp m)))⟩
  rw [numeral 9] at e
  apply f.allNoAt hc e hit
  intro y first
  obtain ⟨_,t,o⟩ := Frame.parts (i := 8) (j := 1) first
  have h₁ := subLow hc
  have base := a.alt hit ij
  apply (f.imp h₁).block o (memYes g hd (argL h₁) (b.stable t) (base.stable t) yes)
  have h₂ := argR h₁
  have fits : Fits (u.col (num 0)) (S n) := by rw [← hit.2.1]; exact m
  obtain ⟨q,edit,c⟩ := install (y := beta (S n)) u (varLow h₂)
    ⟨u.front.bound (zero_le _),ordFits _ (lt_of_lt_of_le p u.front.start) fits⟩
  rw [numeral 7] at t
  apply f.allNoAt h₂ t edit
  intro z final
  obtain ⟨_,l,r⟩ := Frame.parts (i := 6) (j := 1) final
  have h₃ := subLow h₂
  exact (f.imp h₃).block r (succYes g hd f (argL h₃) jr kr (b.alt edit jk) c l)
    (memNo g hd (argR h₃) (c.stable l) ((base.alt edit ik).stable l) no)

#print axioms missingStep
#print axioms missingSucc
end LTF.TOP3.Command.Names
