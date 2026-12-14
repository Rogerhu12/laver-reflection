import LTF.C.Hilbert

/-! G18. A single substitution does not introduce new binders.
This permits a second substitution at a name above the original
bound even if the first replacement used a still higher free name. -/
namespace LTF.UG2.ChangeName
open LTF.C.Hilbert LTF.C.Hilbert.Formula

theorem high {p : Formula} {x y : Nat} (h : p.bound ≤ y) : p.allowed x y = true := by
  induction p with
  | eq i j | mem i j => rfl
  | neg p ih => exact ih h
  | imp p q ih jh =>
    simp only [bound] at h
    simp [allowed,ih (by omega),jh (by omega)]
  | all i p ih =>
    simp only [bound] at h
    have n : i ≠ y := by omega
    simp [allowed,bne,n,ih (by omega)]

theorem inert {p : Formula} {x y : Nat} (h : p.occurs x = false) :
    p.change x y = p := by
  induction p with
  | eq i j | mem i j =>
    have a : x ≠ i ∧ x ≠ j := by simpa [occurs] using h
    simp [change,Ne.symm a.1,Ne.symm a.2]
  | neg p ih => simp [change,ih h]
  | imp p q ih jh =>
    have t : p.occurs x = false ∧ q.occurs x = false := by simpa [occurs] using h
    simp [change,ih t.1,jh t.2]
  | all i p ih =>
    by_cases e : i = x
    · simp [change,e]
    · have a : p.occurs x = false := by simpa [occurs,bne,Ne.symm e] using h
      simp [change,e,ih a]

theorem freeAfter {p : Formula} {x y z : Nat} (h : p.occurs z = false) (ne : z ≠ y) :
    (p.change x y).occurs z = false := by
  induction p with
  | eq i j | mem i j =>
    have a : z ≠ i ∧ z ≠ j := by simpa [occurs] using h
    by_cases l : i = x <;> by_cases r : j = x <;>
      simp [change,occurs,l,r,ne,a.1,a.2]
  | neg p ih => exact ih h
  | imp p q ih jh =>
    have a : p.occurs z = false ∧ q.occurs z = false := by simpa [occurs] using h
    simp [change,occurs,ih a.1,jh a.2]
  | all i p ih =>
    by_cases e : z = i
    · simp [change,occurs,e]
    · have a : p.occurs z = false := by simpa [occurs,bne,e] using h
      by_cases d : i = x <;> simp [change,occurs,d,a,ih a]

theorem highAfter {p : Formula} {x y z v : Nat} (h : p.bound ≤ z) :
    (p.change x y).allowed v z = true := by
  induction p with
  | eq i j | mem i j => rfl
  | neg p ih => exact ih h
  | imp p q ih jh =>
    simp only [bound] at h
    simp [change,allowed,ih (by omega),jh (by omega)]
  | all i p ih =>
    simp only [bound] at h
    have n : i ≠ z := by omega
    have b : p.bound ≤ z := by omega
    have a : p.allowed v z = true := high b
    by_cases e : i = x
    · have m : x ≠ z := by omega
      simp [change,allowed,bne,e,m,a]
    · simp [change,allowed,bne,e,n,ih b]

end LTF.UG2.ChangeName