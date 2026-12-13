import LTF.D.ZeroArithmetic

/-! The representative map into the upper half of a doubled modulus.
Zero retains its old address. Positive addresses receive one copy of h. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var add)
open LTF.D.Internal.Block (ltAddL afterAdd)

variable {n m : Nat} {Γ : Context n} {h x y X Y : Term n}

def upper (h x X : Term n) : Form n :=
  .and (.lt x h) (.and (.lt X (add h h))
    (.and (.imp (.eq x (num 0)) (.eq X (num 0)))
      (.imp (.lt (num 0) x) (.eq X (add h x)))))

theorem upperSub (h x X : Term n) (σ : Laver.Arith.Sub n m) :
    (upper h x X).sub σ = upper (h.sub σ) (x.sub σ) (X.sub σ) := by
  simp only [upper, Form.and, Form.sub, Term.sub]

theorem upperLift (h x X : Term n) :
    (upper h x X).lift = upper h.lift x.lift X.lift := by
  simp only [Form.lift, upperSub, shiftEq]

theorem raiseUpper (r : Proof Γ (upper h x X)) :
    Proof (raiseCtx Γ) (upper h.lift x.lift X.lift) := by
  rw [← upperLift]
  exact shiftProof r

theorem upperChange (r : Proof Γ (upper h x X)) (e : Proof Γ (.eq X Y)) :
    Proof Γ (upper h x Y) := by
  have k := Proof.replace (upper h.lift x.lift (var 0)) e
  simp only [Form.inst, upperSub, Term.sub, unplug] at k
  exact k r

theorem upperReindex (r : Proof Γ (upper h x X)) (e : Proof Γ (.eq x y)) :
    Proof Γ (upper h y X) := by
  have k := Proof.replace (upper h.lift (var 0) X.lift) e
  simp only [Form.inst, upperSub, Term.sub, unplug] at k
  exact k r

theorem upperZero (hh : Proof Γ (.lt (num 1) h)) :
    Proof Γ (upper h (num 0) (num 0)) := by
  have b := zeroInside hh
  have c := ltTrans b (afterAdd h b)
  have e := Proof.here (.lt (num 0) (num 0)) Γ
  exact .pair b (.pair c (.pair (.intro (.refl _))
    (.intro (.reductio (e.more _) (irreflexive (num 0))))))

theorem upperPos (hx : Proof Γ (.lt (num 0) x)) (lt : Proof Γ (.lt x h)) :
    Proof Γ (upper h x (add h x)) := by
  let e := Form.eq x (num 0)
  have bad := (positiveNe hx).more e
  exact .pair lt (.pair (ltAddL h lt) (.pair
    (.intro (.reductio ((Proof.here e Γ).more _) (bad.more _))) (.intro (.refl _))))

theorem upperCases (x : Term n) {p : Form n}
    (pos : Proof (Form.lt (num 0) x :: Γ) p)
    (zero : Proof (Form.eq x (num 0) :: Γ) p) : Proof Γ p :=
  byCases (.lt (num 0) x) (.eq x (num 0)) p
    (.intro (antisymmGap x (num 0) (notLtZero x) (.here _ _)))
    (.intro pos) (.intro zero)

theorem upperExists (r : Proof Γ (upper h x X)) :
    Proof Γ (.ex (upper h.lift x.lift (var 0))) := by
  apply Proof.exI X
  simp only [Form.inst, upperSub, Term.sub, unplug]
  exact r

theorem upperTotal (hh : Proof Γ (.lt (num 1) h)) (lt : Proof Γ (.lt x h)) :
    Proof Γ (.ex (upper h.lift x.lift (var 0))) := by
  apply upperCases x
  · exact upperExists (upperPos (.here _ _) (lt.more _))
  · exact upperExists (upperReindex ((upperZero hh).more _) (sym (.here _ _)))

theorem upperSingle (l : Proof Γ (upper h x X)) (r : Proof Γ (upper h x Y)) :
    Proof Γ (.eq X Y) := by
  apply upperCases x
  · have p := Proof.here (.lt (num 0) x) Γ
    exact tr ((l.snd.snd.snd.more _).mp p) (sym ((r.snd.snd.snd.more _).mp p))
  · have z := Proof.here (.eq x (num 0)) Γ
    exact tr ((l.snd.snd.fst.more _).mp z) (sym ((r.snd.snd.fst.more _).mp z))

theorem upperResidue (r : Proof Γ (upper h x X)) : Proof Γ (residue h X x) := by
  apply upperCases x
  · have e := (r.snd.snd.snd.more (.lt (num 0) x)).mp (.here _ _)
    exact putResidue (num 1) (tr e (tr (addSwap h x) (sym (addL x (mulOneRight h)))))
  · have z := Proof.here (.eq x (num 0)) Γ
    have e := (r.snd.snd.fst.more _).mp z
    exact largeCongr (sameResidue h x) (tr z (sym e))

theorem upperInjective (l : Proof Γ (upper h x X)) (r : Proof Γ (upper h y X)) :
    Proof Γ (.eq x y) :=
  residueUnique l.fst r.fst (upperResidue l) (upperResidue r)

theorem upperPreimage (r : Proof Γ (upper h x X)) :
    Proof Γ (.ex (upper h.lift (var 0) X.lift)) := by
  apply Proof.exI x
  simp only [Form.inst, upperSub, Term.sub, unplug]
  exact r

theorem upperBack (lt : Proof Γ (.lt X (add h h))) (big : Proof Γ (.lt h X)) :
    Proof Γ (.ex (upper h.lift (var 0) X.lift)) := by
  let p := Form.eq X.lift (add h.lift (Laver.Arith.next (var 0)))
  apply Proof.exE (p := p) ((Proof.base (.ldef h X)).fst.mp big)
  have e := Proof.here p (raiseCtx Γ)
  have b := cancelLtLeft h.lift (leftLt (sym e) ((shiftLess lt).more p))
  have u := upperChange (upperPos (positiveSucc (var 0)) b) (sym e)
  change Proof _ (.ex ((upper h.lift (var 0) X.lift).sub (Sub.shift n).up))
  simp only [upperSub, Term.sub, upTerm, shiftEq]
  exact upperPreimage u

end LTF.D.Internal.Step
