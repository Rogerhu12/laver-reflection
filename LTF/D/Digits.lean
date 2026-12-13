import LTF.D.Quotient

/-! The digit relation is functional even before the table laws are used. -/
namespace LTF.D.Internal

open Laver.Arith
open Laver.Arith.Term (var num add mul pow)

variable {n : Nat} {Γ : Context n}

def divisionF (d z q : Term n) : Form n :=
  .ex (.and (.lt (var 0) d.lift) (.eq z.lift (add (var 0) (mul d.lift q.lift))))

theorem liftDivision (d z q : Term n) :
    (divisionF d z q).lift = divisionF d.lift z.lift q.lift := by
  simp only [divisionF, Form.lift, Form.ex, Form.and, Form.sub, upTerm, Term.sub, shiftEq] <;> rfl

theorem shiftDivision {d z q : Term n} (h : Proof Γ (divisionF d z q)) :
    Proof (raiseCtx Γ) (divisionF d.lift z.lift q.lift) := by
  have e := shiftProof h
  rw [liftDivision] at e
  exact e

theorem functionalDivision (d z x y : Term n)
    (hx : Proof Γ (divisionF d z x)) (hy : Proof Γ (divisionF d z y)) :
    Proof Γ (.eq x y) := by
  let a := Form.and (.lt (var 0) d.lift) (.eq z.lift (add (var 0) (mul d.lift x.lift)))
  let b := Form.and (.lt (var 0) d.lift.lift)
    (.eq z.lift.lift (add (var 0) (mul d.lift.lift y.lift.lift)))
  apply Proof.exE hx
  have h := Proof.here a (raiseCtx Γ)
  apply Proof.exE ((shiftDivision hy).more a)
  have k := Proof.here b (raiseCtx (a :: raiseCtx Γ))
  simp only [Form.lift, Form.sub, shiftEq]
  have e := tr (sym ((shiftEqual h.snd).more b)) k.snd
  exact (divisionUnique d.lift.lift (var 1) (var 0) x.lift.lift y.lift.lift
    ((shiftLess h.fst).more b) k.fst e).fst

def digitBody (D z i x : Term n) : Form (n+1) :=
  .and (.lt (var 0) (Laver.Arith.next z.lift))
    (divisionF (pow D.lift i.lift) z.lift (add x.lift (mul D.lift (var 0))))

theorem digitSplit (D z i x : Term n) :
    readF D z i x = Form.and (.lt x D) (.ex (digitBody D z i x)) := by rfl

theorem shiftRead {D z i x : Term n} (h : Proof Γ (readF D z i x)) :
    Proof (raiseCtx Γ) (readF D.lift z.lift i.lift x.lift) := by
  have e : (readF D z i x).lift = readF D.lift z.lift i.lift x.lift := by
    rw [digitSplit, digitSplit]
    simp only [digitBody, divisionF, Form.lift, Form.ex, Form.and, Form.sub, upTerm,
      Term.sub, shiftEq, Laver.Arith.next, Term.lift] <;> rfl
  rw [← e]
  exact shiftProof h

theorem functionalRead (D z i x y : Term n)
    (hx : Proof Γ (readF D z i x)) (hy : Proof Γ (readF D z i y)) :
    Proof Γ (.eq x y) := by
  have raised := shiftRead hy
  rw [digitSplit] at hx hy raised
  let a := digitBody D z i x
  let b := digitBody D.lift z.lift i.lift y.lift
  apply Proof.exE hx.snd
  have h := Proof.here a (raiseCtx Γ)
  apply Proof.exE (raised.snd.more a)
  have k := Proof.here b (raiseCtx (a :: raiseCtx Γ))
  have eq := functionalDivision (pow D.lift.lift i.lift.lift) z.lift.lift
    (add x.lift.lift (mul D.lift.lift (var 1))) (add y.lift.lift (mul D.lift.lift (var 0)))
    ((shiftDivision h.snd).more b) k.snd
  simp only [Form.lift, Form.sub, shiftEq]
  exact (divisionUnique D.lift.lift x.lift.lift y.lift.lift (var 1) (var 0)
    ((shiftLess ((shiftLess hx.fst).more a)).more b)
    ((shiftLess ((shiftLess hy.fst).more a)).more b) eq).snd

def entryUnique (d M a b x y : Term n) : Form n :=
  .imp (cellF d M a b x).toForm (.imp (cellF d M a b y).toForm (.eq x y))

theorem entryProof (d M a b x y : Term n) : Proof [] (entryUnique d M a b x y) := by
  let p := (cellF d M a b x).toForm
  let q := (cellF d M a b y).toForm
  exact .intro (.intro (functionalRead (Laver.Arith.next d) M (add b (mul d a)) x y
    ((Proof.here p []).more q) (.here _ _)))

def uniquenessSentence : Form 0 :=
  close (entryUnique (var 5) (var 4) (var 3) (var 2) (var 1) (var 0) : Form 6)

theorem uniquenessProof : PA uniquenessSentence :=
  closeProof (n:=6) (entryProof (var 5) (var 4) (var 3) (var 2) (var 1) (var 0))

end LTF.D.Internal
