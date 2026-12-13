import LTF.D.Append

/-! Appending an arbitrary digit leaves every lower reading unchanged. -/
namespace LTF.D.Internal.Block

open Laver.Arith
open Laver.Arith.Term (num var add mul pow)
variable {n : Nat} {Γ : Context n} {d i j z x q y : Term n}

theorem extendDivision {p t : Term n} (h : Proof Γ (divisionF p z q)) :
    Proof Γ (divisionF p (add z (mul p t)) (add q t)) := by
  let f := Form.and (.lt (var 0) p.lift) (.eq z.lift (add (var 0) (mul p.lift q.lift)))
  apply Proof.exE h
  rw [liftDivision]
  have k := Proof.here f (raiseCtx Γ)
  exact putDivision k.fst (tr (addR (mul p.lift t.lift) k.snd)
    (tr (assoc _ _ _) (sym (addL (var 0) (mulAdd _ _ _)))))

theorem moveQuotient {p r : Term n}
    (h : Proof Γ (divisionF p z q)) (e : Proof Γ (.eq q r)) : Proof Γ (divisionF p z r) := by
  have k := Proof.replace (divisionF p.lift z.lift (var 0)) e
  simp only [Form.inst, divisionSub, Term.sub, unplug] at k
  exact k h

theorem moveCode {w : Term n}
    (h : Proof Γ (readF d z i x)) (e : Proof Γ (.eq z w)) : Proof Γ (readF d w i x) := by
  have k := Proof.replace (readF d.lift (var 0) i.lift x.lift) e
  simp only [Form.inst, readSub, Term.sub, unplug] at k
  exact k h

theorem readMultiple (hd : Proof Γ (.lt (num 0) d)) (h : Proof Γ (readF d z i x))
    (t : Term n) : Proof Γ (readF d (append d z i (mul d t)) i x) := by
  rw [digitSplit] at h
  apply Proof.exE h.snd
  rw [readLift]
  let f := digitBody d z i x
  have k := (Proof.here f (raiseCtx Γ)).snd
  have v := extendDivision (t := mul d.lift t.lift) k
  have e := tr (Γ := f :: raiseCtx Γ)
    (assoc x.lift (mul d.lift (var 0)) (mul d.lift t.lift))
    (sym (addL x.lift (mulAdd d.lift (var 0) t.lift)))
  exact putRead (q := add (var 0) t.lift) ((shiftLess hd).more f) ((shiftLess h.fst).more f)
    (moveQuotient v e)

theorem placeValue (d i j w y : Term n)
    (h : Proof Γ (.eq j (add i (Laver.Arith.next w)))) :
    Proof Γ (.eq (mul (pow d j) y) (mul (pow d i) (mul d (mul (pow d w) y)))) := by
  have e := tr h (tr (.base (.addS i w)) (sym (succAdd i w)))
  have z := tr (powCongr d e) (tr (powSum d (Laver.Arith.next i) w)
    (mulR (pow d w) (.base (.powS d i))))
  exact tr (mulR y z) (tr (mulAssoc (mul (pow d i) d) (pow d w) y)
    (mulAssoc (pow d i) d (mul (pow d w) y)))

theorem preserveRead (hd : Proof Γ (.lt (num 0) d)) (h : Proof Γ (readF d z i x))
    (lt : Proof Γ (.lt i j)) (y : Term n) : Proof Γ (readF d (append d z j y) i x) := by
  let f := Form.eq j.lift (add i.lift (Laver.Arith.next (var 0)))
  apply Proof.exE (Proof.mp (Proof.fst (Proof.base (.ldef i j))) lt)
  rw [readLift]
  have e := placeValue d.lift i.lift j.lift (var 0) y.lift (Proof.here f (raiseCtx Γ))
  have k := readMultiple ((shiftLess hd).more f) ((shiftRead h).more f)
    (mul (pow d.lift (var 0)) y.lift)
  exact moveCode k (sym (addL z.lift e))

def rule (d z i j x y : Term n) : Form n :=
  .imp (.lt (num 0) d) (.imp (readF d z i x) (.imp (.lt i j) (readF d (append d z j y) i x)))

theorem ruleProof (d z i j x y : Term n) : Proof [] (rule d z i j x y) := by
  let a := Form.lt (num 0) d
  let b := readF d z i x
  let c := Form.lt i j
  exact .intro (.intro (.intro (preserveRead (((Proof.here a []).more b).more c)
    ((Proof.here b [a]).more c) (.here c [b,a]) y)))

def sentence : Form 0 :=
  close (rule (var 5) (var 4) (var 3) (var 2) (var 1) (var 0) : Form 6)

theorem proof : PA sentence :=
  closeProof (n := 6) (ruleProof (var 5) (var 4) (var 3) (var 2) (var 1) (var 0))

end LTF.D.Internal.Block
