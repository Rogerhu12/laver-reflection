import LTF.TOP3.ActionLocal
import LTF.SUPPLY.NumericTrial

/-! T3-R. Read the first-return test on the very same table as the
selected trial. An unsaturated action at exponent t excludes every
positive return below 2^(t+1). The valuation and least-period arguments
used here are the internal ones from D. -/
namespace LTF.TOP3.Trial
open Laver.Arith LTF.A.Model
open LTF.D.Internal (two valueF dividesF valueExists)
open LTF.D.Internal.Supply (tableOK slots Fields orbit)
open LTF.D.Internal.Step (C)
open LTF.E.Coded.PAQuery (Digit Entry Act sat_entry sat_action sat_read sat_below sat_adjacent)

section
open LTF.D.Internal
open LTF.D.Internal.Step (active sameResidue changeZero)

private theorem moveReturn {n : Nat} (s c t x j : Term n) :
    Proof [] (.imp (.and (tableOK s c) (.and (valueF s x j)
        (.and (dividesF (two x) (two t)) (.and (.lt j (two s))
          (.and (.lt t s) (C (two s) c (.num 1) j (.num 0)))))))
      (C (two s) c (.num 1) (two t) (.num 0))) := by
  let p := Form.and (tableOK s c) (.and (valueF s x j)
    (.and (dividesF (two x) (two t)) (.and (.lt j (two s))
      (.and (.lt t s) (C (two s) c (.num 1) j (.num 0))))))
  have h := Proof.here p []
  have f := h.fst
  have g := h.snd.snd
  have a : Proof [p] (active (two s) c (.num 1)) :=
    .pair f.snd.snd.snd (.pair f.snd.fst f.snd.fst)
  have dd : Proof [p] (dividesF (two s) (two s)) :=
    divIntro (.num 1) (sym (mulOneRight _))
  exact .intro (changeZero a dd h.snd.fst g.fst g.snd.fst
    (Projection.powerLt g.snd.snd.fst) (sameResidue _ _) (sameResidue _ _) g.snd.snd.snd)

end

variable {M : Type} [Ops M] [IsPA M] {s c t v j k : M}

private theorem returnAtPower (h : Table s c) (ht : lt t s)
    (small : lt j (pow (num 2) (S t))) (pos : lt (num 0) j)
    (zero : Entry s c (num 1) j (num 0)) :
    Entry s c (num 1) (pow (num 2) t) (num 0) := by
  have ne : j ≠ num 0 := by
    intro e
    rw [e] at pos
    exact lt_irrefl _ pos
  have q := sound (valueExists (n := 2) (.var 1) (.var 0))
    (ext j (ext (S t) Fin.elim0)) small ne
  simp only [sat_ex,valueF,dividesF,sat_and,sat,two,Laver.Arith.next,val_lift,val,
    ext_zero] at q
  obtain ⟨x,hx,lo,hi⟩ := q
  have xt : le x t := lt_succ.mp hx
  have dvd : ∃ u, pow (num 2) t = mul (pow (num 2) x) u := by
    rcases xt with b|e
    · obtain ⟨r,hr⟩ := lt_iff_add.mp b
      exact ⟨pow (num 2) (S r),by rw [hr,pow_add]⟩
    · exact ⟨num 1,by rw [e,mul_one]⟩
  let ρ := ext j (ext x (ext t (ext c (ext s Fin.elim0))))
  have move := sound (moveReturn (n := 5)
    (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)) ρ
  simp only [sat,sat_and,tableAt,C,sat_entry] at move
  simp only [valueF,dividesF,sat_ex,sat_and,sat,two,Laver.Arith.next,val_lift,val] at move
  exact move ⟨h,⟨lt_of_le_of_lt xt ht,lo,hi⟩,dvd,
    lt_of_lt_of_le small (pow_le_pow_two (succ_le_of_lt ht)),ht,zero⟩

theorem noReturn (h : Table s c) (a : Act s c (num 1) t v)
    (small : lt j (pow (num 2) (S t))) (pos : lt (num 0) j) :
    ¬ Entry s c (num 1) j (num 0) := by
  intro zero
  have atPower := returnAtPower h a.1 small pos zero
  obtain ⟨z,read,_,_,odd⟩ := a.2
  have eq : z = num 0 := Digit.unique read atPower
  exact odd ⟨num 0,eq.trans (mul_zero _).symm⟩

theorem periodMatrix (h : Table s c) (a : Act s c (num 1) t v)
    (b : le k (S t)) :
    sat (ext c (ext s (ext k Fin.elim0))) matrix.toForm := by
  have tab : sat (ext c (ext s (ext k Fin.elim0))) (tableOK (.var 1) (.var 0)) :=
    (tableAt ..).mpr h
  simp only [tableOK,sat_and] at tab
  have lim := le_trans b (succ_le_of_lt a.1)
  simp only [matrix,certF,BForm.toForm,sat_and]
  refine ⟨tab.1,tab.2.2.1,tab.2.2.2,not_lt_of_le (pow_le_pow_two lim),?_⟩
  intro u hu pos zero
  have z : Entry s c (num 1) u (num 0) :=
    (sat_entry (ext u (ext c (ext s (ext k Fin.elim0)))) (.var 2) (.var 1)
      (.num 1) (.var 0) (.num 0)).mp zero
  exact noReturn h a (lt_of_lt_of_le hu (pow_le_pow_two b)) pos z

/-- Read the last step of the original orbit. The input is at least
the requested count, even in a nonstandard PA model. -/
theorem lastAction (η : Fin 33 → M) (ok : sat η slots.checked) :
    Table (η 26) (η 25) ∧ le (η 32) (η 22) ∧ Act (η 26) (η 25) (num 1) (η 22) (η 21) := by
  have facts : sat η slots.facts := ((sat_and ..).mp ((sat_and ..).mp ok).1).2
  simp only [Fields.facts,sat_and] at facts
  have count : lt (η 32) (η 27) := facts.1.2.1
  have height : S (η 30) = η 27 := facts.1.2.2
  have ltH : lt (η 30) (η 27) := by rw [← height]; exact lt_succ_self _
  have f : Digit (η 26) (η 28) (η 30) (η 22) := (sat_read ..).mp facts.2.2.1.1
  have g : Digit (η 26) (η 28) (η 27) (η 21) := (sat_read ..).mp facts.2.2.1.2.1
  have index : le (η 30) (η 22) :=
    SUPPLY.Numeric.columnBound η (.var 27) (.var 26) (.var 28) facts.2.2.2.1
      (η 30) (η 22) (le_of_lt ltH) f
  rw [← height] at count
  refine ⟨(tableAt ..).mp facts.2.1,le_trans (lt_succ.mp count) index,?_⟩
  have path := facts.2.2.2.2.1
  rw [orbit,sat_and,sat_below] at path
  obtain ⟨x,y,dx,dy,step⟩ := (sat_adjacent ..).mp (path.2 (η 30) ltH)
  rw [← height] at g
  have e : x = η 22 := Digit.unique dx f
  have r : y = η 21 := Digit.unique dy g
  subst x
  subst y
  exact (sat_action ..).mp step

theorem checkedPeriod (η : Fin 33 → M) (ok : sat η slots.checked)
    (hk : le k (S (η 32))) :
    sat (ext (η 25) (ext (η 26) (ext k Fin.elim0))) matrix.toForm := by
  obtain ⟨tab,fit,a⟩ := lastAction η ok
  exact periodMatrix tab a (le_trans hk (lt_succ.mp (succ_lt_succ (lt_succ.mpr fit))))

#print axioms noReturn
#print axioms checkedPeriod
end LTF.TOP3.Trial
