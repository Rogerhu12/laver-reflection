import LTF.UG2.CodeAtoms

namespace LTF.UG2.CodeMove
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open CodeAtoms (base)
open CodeRecord (record item)
open Sat (eval legal cert unused quiet absent)
open Relation (fresh)

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private theorem allows {x y : Nat} {p : Formula} (h : p.occurs x = false) :
    p.allowed x y = true := by
  induction p with
  | eq _ _ | mem _ _ => rfl
  | neg _ ih => exact ih h
  | imp p q ih jh =>
    have u : p.occurs x = false ∧ q.occurs x = false := by simpa [occurs] using h
    simp [allowed,ih u.1,jh u.2]
  | all i p ih =>
    by_cases e : x = i
    · simp [allowed,e]
    have a : p.occurs x = false := by simpa [occurs,bne,e] using h
    simp [allowed,a,ih a]

private theorem positions {p : Formula} {c : Nat} (h : legal p) (k : c = 251 ∨ c = 252) :
    (cert p c).allowed c 250 = true ∧ (cert p c).change c 250 = cert p 250 := by
  have t : unused c := by rcases k with rfl|rfl <;> unfold unused <;> decide
  have a := quiet t p h (r := 8) (t := 211) (show c ≠ 210 by omega) (show c ≠ 3 by omega)
  have b := quiet t p h (r := 8) (t := 210) (show c ≠ 211 by omega) (show c ≠ 3 by omega)
  have d := quiet t p h (r := 9) (t := 211) (show c ≠ 210 by omega) (show c ≠ 4 by omega)
  have e := quiet t p h (r := 9) (t := 210) (show c ≠ 211 by omega) (show c ≠ 4 by omega)
  have fa := allows (y := 250) a
  have fb := allows (y := 250) b
  have fd := allows (y := 250) d
  have fe := allows (y := 250) e
  have ma := ChangeName.inert (y := 250) a
  have mb := ChangeName.inert (y := 250) b
  have md := ChangeName.inert (y := 250) d
  have me := ChangeName.inert (y := 250) e
  rcases k with rfl|rfl <;> constructor
  all_goals
    simp [cert,record,item,iff,conj,change,allowed,fa,fb,fd,fe,ma,mb,md,me,
      AtomicClause.maps,Coordinate.total,Ordered.op,EntryCanon.query,Restriction.unordered,ex] <;> rfl

def switch {p : Formula} (h : legal p) (c : Nat) (k : c = 251 ∨ c = 252) :
    Rule (ex 250 (cert p 250)) (ex c (cert p c)) := by
  have z := positions h k
  have t : (ex c (cert p c)).occurs 250 = false := by
    have g : (cert p c).occurs 250 = false :=
      absent (by unfold unused; decide) p h (by omega)
    simp [ex,occurs,g]
  let a := ex 250 (cert p 250)
  have u : Seq [a] (ex c (cert p c)) := by
    apply Seq.obtainEx Seq.top _ (fresh (by simp [ex,occurs])) t
    let n := all c (neg (cert p c))
    have w : Seq [n,cert p 250,a] n := Seq.top
    have x : Seq [n,cert p 250,a] (neg (cert p 250)) := by
      have y : Seq [n,cert p 250,a] (neg ((cert p c).change c 250)) := w.inst 250 z.1
      rw [z.2] at y
      exact y
    exact Seq.deny Seq.top.weak x
  exact u.intro.proof

theorem clear {p : Formula} (h : legal p) {c : Nat} (k : c = 251 ∨ c = 252) :
    (ex 250 (cert p 250)).occurs c = false := by
  have u : unused c := by rcases k with rfl|rfl <;> unfold unused <;> decide
  have a := absent (c := 250) u p h (by omega)
  simp [ex,occurs,a]

end LTF.UG2.CodeMove
