import LTF.D.Graph
import LTF.D.LinearIndex
import LTF.D.DigitCollection
import LTF.D.ImageTotal

/-! Flatten a square image relation, collect its values at the h*h
addresses, and turn the single resulting code back into a table. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var add mul pow)
open LTF.D.Internal.Block
variable {n m : Nat} {Γ : Context n}
variable {h i M N x a b A B : Term n}

/-- One output at every decomposition of the address. -/
private def atAddress (h M i x : Term n) : Form n :=
  below h (below h.lift
    (.imp (.eq i.lift.lift (add (var 0) (mul h.lift.lift (var 1))))
      (image h.lift.lift M.lift.lift (var 1) (var 0) x.lift.lift)))

private theorem addressSub (h M i x : Term n) (σ : Laver.Arith.Sub n m) :
    (atAddress h M i x).sub σ =
      atAddress (h.sub σ) (M.sub σ) (i.sub σ) (x.sub σ) := by
  simp only [atAddress, below, Form.sub, imageSub, Term.sub, upTerm] <;> rfl

private theorem readAddress (v : Proof Γ (atAddress h M (add b (mul h a)) x))
    (ha : Proof Γ (.lt a h)) (hb : Proof Γ (.lt b h)) : Proof Γ (image h M a b x) := by
  have k := specializeBelow v ha
  simp only [below, Form.inst, Form.sub, imageSub, Term.sub, upTerm, unplug] at k
  have r : Proof Γ (below h (.imp (.eq (add b (mul h a)).lift (add (var 0) (mul h.lift a.lift)))
      (image h.lift M.lift a.lift (var 0) x.lift))) := k
  have t := specializeBelow r hb
  simp only [Form.inst, Form.sub, imageSub, Term.sub, unplug] at t
  exact t.mp (.refl _)

private theorem changeImage (v : Proof Γ (image h M a b x))
    (ea : Proof Γ (.eq a A)) (eb : Proof Γ (.eq b B)) : Proof Γ (image h M A B x) := by
  have l := Proof.replace (image h.lift M.lift (var 0) b.lift x.lift) ea
  have r := Proof.replace (image h.lift M.lift A.lift (var 0) x.lift) eb
  simp only [Form.inst, imageSub, Term.sub, unplug] at l r
  exact r (l v)

private theorem proveAddress (v : Proof Γ (image h M a b x)) (hb : Proof Γ (.lt b h))
    (e : Proof Γ (.eq i (add b (mul h a)))) : Proof Γ (atAddress h M i x) := by
  let ra := Form.lt (var 0) h.lift
  let rb := Form.lt (var 0) h.lift.lift
  let r := Form.eq i.lift.lift (add (var 0) (mul h.lift.lift (var 1)))
  have e' := ((shiftEqual ((shiftEqual e).more ra)).more rb).more r
  have hb' := ((shiftLess ((shiftLess hb).more ra)).more rb).more r
  have hB := (Proof.here rb (raiseCtx (ra :: raiseCtx Γ))).more r
  have eq := rowUnique (a := a.lift.lift) (A := var 1) hb' hB (tr (sym e') (.here _ _))
  have v' := ((raiseImage ((raiseImage v).more ra)).more rb).more r
  exact .gen (.intro (.gen (.intro (.intro (changeImage v' eq.snd eq.fst)))))

private def candidate (h M i : Term n) :=
  Form.ex (.and (.lt (var 0) h.lift) (atAddress h.lift M.lift i.lift (var 0)))

private theorem candidateLift (h M i : Term n) :
    (candidate h M i).lift = candidate h.lift M.lift i.lift := by
  simp only [candidate, Form.lift, Form.ex, Form.and, Form.sub, addressSub, Term.sub,
    upTerm, shiftEq] <;> rfl

private theorem fromPosition (f : Proof Γ (valid (add h h) M)) (hh : Proof Γ (.lt (num 1) h))
    (ha : Proof Γ (.lt a h)) (hb : Proof Γ (.lt b h))
    (e : Proof Γ (.eq i (add b (mul h a)))) : Proof Γ (candidate h M i) := by
  let p := Form.and (.lt (var 0) h.lift) (image h.lift M.lift a.lift b.lift (var 0))
  apply Proof.exE (p := p) (imageTotal f hh ha hb)
  have v := Proof.here p (raiseCtx Γ)
  exact repack (.pair v.fst (proveAddress v.snd ((shiftLess hb).more p)
    ((shiftEqual e).more p)))

private theorem forEveryIndex (f : Proof Γ (valid (add h h) M)) (hh : Proof Γ (.lt (num 1) h))
    (hi : Proof Γ (.lt i (mul h h))) : Proof Γ (candidate h M i) := by
  let p := Form.and (.lt (var 0) h.lift) (divisionF h.lift i.lift (var 0))
  let q := Form.and (.lt (var 0) h.lift.lift)
    (.eq i.lift.lift (add (var 0) (mul h.lift.lift (var 1))))
  apply Proof.exE (p := p) (rowCover hi)
  rw [candidateLift]
  have row := Proof.here p (raiseCtx Γ)
  apply Proof.exE (p := q) row.snd
  rw [candidateLift]
  have col := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  exact fromPosition ((validLift ((validLift f).more p)).more q)
    ((shiftLess ((shiftLess hh).more p)).more q) ((shiftLess row.fst).more q) col.fst col.snd

private def encoding (h M : Term n) : Form (n+2) :=
  atAddress h.lift.lift M.lift.lift (var 1) (var 0)

private theorem encodingLift (h M : Term n) :
    raiseRel (encoding h M) = encoding h.lift M.lift := by
  simp only [encoding, raiseRel, addressSub, Term.sub, upTerm, shiftEq] <;> rfl

private theorem encodingAt (h M i : Term n) :
    indexed (encoding h M) i = atAddress h.lift M.lift i.lift (var 0) := by
  simp only [encoding, indexed, addressSub, Term.sub, upTerm, unplug] <;> rfl

private def recorded (h M N : Term n) := digitSpec h (mul h h) N (encoding h M)

private theorem raiseRecorded (v : Proof Γ (recorded h M N)) :
    Proof (raiseCtx Γ) (recorded h.lift M.lift N.lift) := by
  have u := shiftProof v
  unfold recorded at u
  simp only [Form.lift, digitSpecSub, shiftEq, Term.lift] at u
  have e := encodingLift h M
  unfold raiseRel at e
  rw [e] at u
  exact u

private theorem atCell (v : Proof Γ (recorded h M N)) (ha : Proof Γ (.lt a h))
    (hb : Proof Γ (.lt b h)) :
    Proof Γ (.ex (.and (.lt (var 0) h.lift)
      (.and (image h.lift M.lift a.lift b.lift (var 0))
        (C h.lift N.lift a.lift b.lift (var 0))))) := by
  let i := add b (mul h a)
  have g := getDigit (R := encoding h M) v (rowBound hb ha)
  rw [encodingAt] at g
  let p := Form.and (.lt (var 0) h.lift) (.and (atAddress h.lift M.lift i.lift (var 0))
    (readF (Laver.Arith.next h.lift) N.lift i.lift (var 0)))
  apply Proof.exE (p := p) g
  have k := Proof.here p (raiseCtx Γ)
  have t := readAddress (a := a.lift) (b := b.lift) k.snd.fst
    ((shiftLess ha).more p) ((shiftLess hb).more p)
  exact repack (.pair k.fst (.pair t k.snd.snd))

private theorem graphOfRecorded (v : Proof Γ (recorded h M N)) : Proof Γ (graph h M N) := by
  let ra := Form.lt (var 0) h.lift
  let rb := Form.lt (var 0) h.lift.lift
  have t := (raiseRecorded ((raiseRecorded v).more ra)).more rb
  have a' := (shiftLess (Proof.here ra (raiseCtx Γ))).more rb
  exact .gen (.intro (.gen (.intro (atCell t a' (.here _ _)))))

theorem graphCode (f : Proof Γ (valid (add h h) M)) (hh : Proof Γ (.lt (num 1) h)) :
    Proof Γ (.ex (.and (.lt (var 0) (pow (Laver.Arith.next h.lift) (mul h.lift h.lift)))
      (graph h.lift M.lift (var 0)))) := by
  let b := Form.lt (var 0) (mul h.lift h.lift)
  have v : Proof Γ (totalDigits h (mul h h) (encoding h M)) :=
    .gen (.intro (forEveryIndex (i := var 0) ((validLift f).more b)
      ((shiftLess hh).more b) (.here b _)))
  have k := collectDigits h (mul h h) (encoding h M) v
  unfold packedDigits at k
  rw [encodingLift] at k
  let p := recorded h.lift M.lift (var 0)
  have r := Proof.here p (raiseCtx Γ)
  exact .exE (p := p) k (repack (.pair r.fst (graphOfRecorded r)))

end LTF.D.Internal.Step
