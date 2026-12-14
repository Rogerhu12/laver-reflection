import LTF.D.RhoAction

/-! Internal suffix shifts at arbitrary orbit indices, with all
exponents and the cut digit bound inside the arithmetic language. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Step (findEntry datum)
open LTF.D.Internal.Path (walk)
open LTF.D.Internal.Supply (tableOK column)
open LTF.D.Internal.Coordinates (shiftColumn withWitness)

variable {n : Nat} {Γ : Context n} {K s M B j x a r : Term n}

theorem RhoData.rowSpec (d : RhoData Γ K s M B j a r)
    (b : Proof Γ (.lt j (Laver.Arith.next K))) (v : Proof Γ (readF s B j x)) :
    Proof Γ (shiftRow K s M B j (num 1) x r) :=
  .pair (productBound d.table d.row d.table.snd.fst d.entry)
    (.pair (d.fixed b v) d.suffix)

theorem suffixOfPower (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (w : Proof Γ (walk s B s M K)) (b : Proof Γ (.lt j (Laver.Arith.next K)))
    (v : Proof Γ (readF s B j x)) (h : Proof Γ (shiftRow K s M B (num 0) j (num 0) a)) :
    Proof Γ (powerRow K s M B j (num 1) x) := by
  let p := datum (two s.lift) M.lift a.lift (num 1) (var 0)
  have d : RhoData (p :: raiseCtx Γ) K.lift s.lift M.lift B.lift j.lift a.lift (var 0) :=
    ⟨(raiseLevels levels).more p, (Path.raiseOK f).more p, (raiseRun w).more p,
      (shiftLess h.fst).more p, (raiseShifts h.snd.snd).more p, (Proof.here p _).snd.fst⟩
  exact withWitness (p := p) (findEntry f.snd.snd.snd f.snd.fst h.fst f.snd.fst)
    (d.rowSpec ((shiftLess b).more p) ((shiftRead v).more p))

theorem suffixOne (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (col : Proof Γ (column K s B)) (w : Proof Γ (walk s B s M K))
    (b : Proof Γ (.lt j (Laver.Arith.next K))) (v : Proof Γ (readF s B j x)) :
    Proof Γ (powerRow K s M B j (num 1) x) := by
  have h := (allOrbitPowers levels f col w).spec j
  simp only [Form.inst, powerRowSub, Term.sub, unplug] at h
  let p := shiftRow K.lift s.lift M.lift B.lift (num 0) j.lift (num 0) (var 0)
  apply Proof.exE (p := p) h
  simp only [Form.lift, powerRowSub, Term.sub, shiftEq]
  exact suffixOfPower ((raiseLevels levels).more p) ((Path.raiseOK f).more p)
    ((raiseRun w).more p) ((shiftLess b).more p) ((shiftRead v).more p) (Proof.here p _)

theorem suffixPower (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (col : Proof Γ (column K s B)) (w : Proof Γ (walk s B s M K))
    (b : Proof Γ (.lt j (Laver.Arith.next K))) (v : Proof Γ (readF s B j x)) (q : Term n) :
    Proof Γ (powerRow K s M B j q x) := by
  let p := shiftRow K.lift s.lift M.lift B.lift j.lift (num 1) x.lift (var 0)
  apply Proof.exE (p := p) (suffixOne levels f col w b v)
  simp only [Form.lift, powerRowSub, shiftEq]
  rw [digitSplit] at v
  exact powerAt ((raiseLevels levels).more p) ((Path.raiseOK f).more p)
    ((shiftColumn col).more p) (noReverse ((shiftLess v.fst).more p)) (Proof.here p _) q.lift

def suffixRule (K s M B j x q : Term n) : Form n :=
  .imp (.and (tableOK s M) (.and (column K s B) (.and (Supply.orbit K s M B)
    (.and (.lt j (Laver.Arith.next K)) (readF s B j x)))))
    (powerRow K s M B j q x)

theorem suffixOpen (K s M B j x q : Term n) :
    Proof [allLevels n] (suffixRule K s M B j x q) := by
  let p := Form.and (tableOK s M) (.and (column K s B) (.and (walk s B s M K)
    (.and (.lt j (Laver.Arith.next K)) (readF s B j x))))
  have d := Proof.here p [allLevels n]
  have l := (Proof.here (allLevels n) []).more p
  exact .intro (suffixPower l d.fst d.snd.fst d.snd.snd.fst
    d.snd.snd.snd.fst d.snd.snd.snd.snd q)

def suffixSentence : Form 0 := .imp ltSentence (close
  (suffixRule (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0) : Form 7))

theorem suffixProof : PA suffixSentence :=
  closeLevels (n := 7) (suffixOpen (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0))

end LTF.D.Internal.Exact
