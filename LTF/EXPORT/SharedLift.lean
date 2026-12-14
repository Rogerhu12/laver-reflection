import LTF.EXPORT.SharedTermSyntax
import LTF.A.Readback

/-! Entering a bounded arithmetic binder preserves every old set
name. Only the de Bruijn input slot is shifted. -/
namespace LTF.EXPORT.Shared

theorem termWk {n : Nat} (t : LTF.A.Tm n) (r d z : Nat) :
    term r (d+1) t.wk z = term r d t z := by
  induction t generalizing z with
  | var i =>
    change LTF.B.Fm.eq z (if i.val+1 < d+1 then d+1-1-(i.val+1) else r) =
      LTF.B.Fm.eq z (if i.val < d then d-1-i.val else r)
    by_cases old : i.val < d
    · have next : i.val+1 < d+1 := by omega
      have same : d+1-1-(i.val+1) = d-1-i.val := by omega
      rw [if_pos old,if_pos next,same]
    · have next : ¬ i.val+1 < d+1 := by omega
      rw [if_neg old,if_neg next]
  | zero => rfl
  | succ t ih =>
    change nextValue z (term r (d+1) t.wk (z+1)) =
      nextValue z (term r d t (z+1))
    rw [ih]
  | add t u ih jh =>
    change binaryValue LTF.B.FromTape.GraphTemplate.addZ z
      (term r (d+1) t.wk (z+1)) (term r (d+1) u.wk (z+2)) =
      binaryValue LTF.B.FromTape.GraphTemplate.addZ z
        (term r d t (z+1)) (term r d u (z+2))
    rw [ih,jh]
  | mul t u ih jh =>
    change binaryValue LTF.B.FromTape.GraphTemplate.mulZ z
      (term r (d+1) t.wk (z+1)) (term r (d+1) u.wk (z+2)) =
      binaryValue LTF.B.FromTape.GraphTemplate.mulZ z
        (term r d t (z+1)) (term r d u (z+2))
    rw [ih,jh]
  | pow t u ih jh =>
    change binaryValue LTF.B.FromTape.GraphTemplate.powZ z
      (term r (d+1) t.wk (z+1)) (term r (d+1) u.wk (z+2)) =
      binaryValue LTF.B.FromTape.GraphTemplate.powZ z
        (term r d t (z+1)) (term r d u (z+2))
    rw [ih,jh]

theorem termLift {n : Nat} (t : Laver.Arith.Term n) (r d z : Nat) :
    term r (d+1) (LTF.A.encodeTerm t.lift) z =
      term r d (LTF.A.encodeTerm t) z := by
  rw [LTF.A.encodeTerm_lift]
  exact termWk (LTF.A.encodeTerm t) r d z


theorem formalTermLift {n : Nat} (t : Laver.Arith.Term n) (r d z : Nat) :
    formalTerm r (d+1) t.lift z = formalTerm r d t z := by
  induction t generalizing z with
  | var i =>
    change LTF.B.Fm.eq (if i.val+1 < d+1 then d+1-1-(i.val+1) else r) z =
      LTF.B.Fm.eq (if i.val < d then d-1-i.val else r) z
    by_cases old : i.val < d
    · have next : i.val+1 < d+1 := by omega
      have same : d+1-1-(i.val+1) = d-1-i.val := by omega
      rw [if_pos old,if_pos next,same]
    · have next : ¬ i.val+1 < d+1 := by omega
      rw [if_neg old,if_neg next]
  | num k => rfl
  | add t u ih jh =>
    change formalBinary LTF.B.ArithGraph.addition z
      (formalTerm r (d+1) t.lift (z+1)) (formalTerm r (d+1) u.lift (z+2)) =
      formalBinary LTF.B.ArithGraph.addition z
        (formalTerm r d t (z+1)) (formalTerm r d u (z+2))
    rw [ih,jh]
  | mul t u ih jh =>
    change formalBinary LTF.B.ArithGraph.multiplication z
      (formalTerm r (d+1) t.lift (z+1)) (formalTerm r (d+1) u.lift (z+2)) =
      formalBinary LTF.B.ArithGraph.multiplication z
        (formalTerm r d t (z+1)) (formalTerm r d u (z+2))
    rw [ih,jh]
  | pow t u ih jh =>
    change formalBinary LTF.B.ArithGraph.exponentiation z
      (formalTerm r (d+1) t.lift (z+1)) (formalTerm r (d+1) u.lift (z+2)) =
      formalBinary LTF.B.ArithGraph.exponentiation z
        (formalTerm r d t (z+1)) (formalTerm r d u (z+2))
    rw [ih,jh]

theorem formalValueLift {n : Nat} (t : Laver.Arith.Term n) (r d z : Nat) :
    formalValue r (d+1) t.lift z = formalValue r d t z :=
  congrArg LTF.C.Hilbert.Formula.fromB (formalTermLift t r d z)

#print axioms formalTermLift

#print axioms termWk
#print axioms termLift
end LTF.EXPORT.Shared
