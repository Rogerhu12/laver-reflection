import LTF.D.Power
import LT.Sync

/-! Graphs for an unsaturated action and the two parts of a prefix test.
The table uses the existing certificate digits in base 2^s+1.
A column here is a base-s digit block. -/
namespace LTF.D.Internal

open Laver Laver.Arith
open Laver.Arith.Term (var num add mul pow)

set_option maxHeartbeats 1000000

variable {n : Nat}

def dividesF (d x : Term n) : Form n := .ex (.eq x.lift (mul d.lift (var 0)))

theorem divides_eval (ρ : Env n) (d x : Term n) :
    (dividesF d x).eval ρ ↔ d.eval ρ ∣ x.eval ρ := by
  simp only [dividesF, Form.eval_ex, Form.eval, Term.eval, Term.eval_lift] <;> rfl

def valueF (s y z : Term n) : Form n :=
  .and (.lt y s) (.and (dividesF (two y) z)
    (.neg (dividesF (two (Laver.Arith.next y)) z)))

theorem value_eval (ρ : Env n) (s y z : Term n) :
    (valueF s y z).eval ρ ↔ y.eval ρ < s.eval ρ ∧ v (s.eval ρ) (z.eval ρ) = y.eval ρ := by
  simp only [valueF, Form.eval_and, Form.eval, divides_eval, two, Laver.Arith.next, Term.eval]
  constructor
  · rintro ⟨hy,d,nd⟩
    have lo := (le_v (Nat.le_of_lt hy) _).mpr d
    have hi : ¬ y.eval ρ + 1 ≤ v (s.eval ρ) (z.eval ρ) :=
      fun h => nd ((le_v hy _).mp h)
    exact ⟨hy,by omega⟩
  · rintro ⟨hy,e⟩
    refine ⟨hy,(le_v (Nat.le_of_lt hy) _).mp (Nat.le_of_eq e.symm),?_⟩
    intro hd
    have hi := (le_v hy _).mpr hd
    omega

def actionF (s M q x y : Term n) : Form n :=
  .and (.lt x s) (.ex (.and
    (cellF (two s.lift) M.lift q.lift (two x.lift) (var 0)).toForm
    (valueF s.lift y.lift (var 0))))

theorem action_eval (ρ : Env n) (s M q x y : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hq : q.eval ρ < 2^s.eval ρ) :
    (actionF s M q x y).eval ρ ↔ x.eval ρ < s.eval ρ ∧ y.eval ρ < s.eval ρ ∧
      act (s.eval ρ) (q.eval ρ) (x.eval ρ) = y.eval ρ := by
  simp only [actionF, Form.eval_and, Form.eval_ex, BForm.toForm_correct, cellF_eval,
    value_eval, Form.eval, two, Term.eval, Term.eval_lift, Certificate.cell_iff]
  change (x.eval ρ < s.eval ρ ∧ ∃ z,
    Certificate.cell (2^s.eval ρ) (M.eval ρ) (q.eval ρ) (2^x.eval ρ) = z ∧
      y.eval ρ < s.eval ρ ∧ v (s.eval ρ) z = y.eval ρ) ↔ _
  constructor
  · rintro ⟨hx,z,hz,hy,e⟩
    rw [Certificate.valid_unique hs hm hq ((Nat.pow_lt_pow_iff_right (show 1 < (2 : Nat) by decide)).mpr hx)] at hz
    exact ⟨hx,hy,by rw [act, hz]; exact e⟩
  · rintro ⟨hx,hy,e⟩
    exact ⟨hx,_,Certificate.valid_unique hs hm hq
      ((Nat.pow_lt_pow_iff_right (show 1 < (2 : Nat) by decide)).mpr hx),hy,e⟩

def readF (s U i x : Term n) := (digitF s U i x).toForm

theorem read_eval (ρ : Env n) (s U i x : Term n) (hs : 0 < s.eval ρ) :
    (readF s U i x).eval ρ ↔
      Certificate.digit (s.eval ρ) (U.eval ρ) (i.eval ρ) = x.eval ρ := by
  rw [readF, BForm.toForm_correct, digitF_eval, Certificate.digit_iff hs]

def fixBody (s M q : Term n) : Form (n+1) :=
  actionF s.lift M.lift q.lift (var 0) (var 0)

def fixesF (s M q a : Term n) := below a (fixBody s M q)

theorem below_eval (ρ : Env n) (x : Term n) (R : Form (n+1)) :
    (below x R).eval ρ ↔ ∀ i, i < x.eval ρ → R.eval (push i ρ) := by
  simp only [below, Form.eval, Term.eval, Term.eval_lift] <;> rfl

theorem fixes_eval (ρ : Env n) (s M q a : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hq : q.eval ρ < 2^s.eval ρ) (ha : a.eval ρ ≤ s.eval ρ) :
    (fixesF s M q a).eval ρ ↔ Fix (s.eval ρ) (q.eval ρ) (a.eval ρ) := by
  rw [fixesF, below_eval]
  unfold Fix
  apply forall_congr'
  intro i
  have h := action_eval (push i ρ) s.lift M.lift q.lift (var 0) (var 0)
    (by simpa only [Term.eval_lift] using hs)
    (by simpa only [Term.eval_lift] using hm)
    (by simpa only [Term.eval_lift] using hq)
  simp only [Term.eval_lift, Term.eval] at h
  rw [fixBody, h]
  exact ⟨fun k hi => (k hi).2.2, fun k hi =>
    ⟨Nat.lt_of_lt_of_le hi ha,Nat.lt_of_lt_of_le hi ha,k hi⟩⟩

/-- Slots 0,1 in the body are the destination and source digits. -/
def hitF (s M q U T i : Term n) : Form n :=
  .ex (.ex (.and (readF s.lift.lift U.lift.lift i.lift.lift (var 1))
    (.and (readF s.lift.lift T.lift.lift i.lift.lift (var 0))
      (actionF s.lift.lift M.lift.lift q.lift.lift (var 1) (var 0)))))

/-- Slots 0,1,2 are the image, target successor and target digit. -/
def guardF (s M q T r : Term n) : Form n :=
  .ex (.ex (.ex (.and (readF s.lift.lift.lift T.lift.lift.lift r.lift.lift.lift (var 2))
    (.and (readF s.lift.lift.lift T.lift.lift.lift
        (Laver.Arith.next r.lift.lift.lift) (var 1))
      (.and (actionF s.lift.lift.lift M.lift.lift.lift q.lift.lift.lift (var 2) (var 0))
        (.neg (.lt (var 1) (var 0))))))))

def prefixF (s M q U T r : Term n) : Form n :=
  .and (below (Laver.Arith.next r)
    (hitF s.lift M.lift q.lift U.lift T.lift (var 0))) (guardF s M q T r)

end LTF.D.Internal
