import LTF.D.ZeroRow
import LTF.D.Descent

/-! Strict rise of the nonzero entries. All witnesses are readings
of one arithmetic table code, even in the higher rows. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var)
variable {n m : Nat} {Γ : Context n} {d M a b x u w : Term n}

def grows (a x : Term n) := Form.imp (.neg (.eq x (num 0))) (.lt a x)

def datum (d M a b x : Term n) : Form n :=
  .and (.lt x d) (.and (C d M a b x) (grows a x))

def found (d M a b : Term n) : Form n :=
  .ex (datum d.lift M.lift a.lift b.lift (var 0))

def goodRow (d M a : Term n) : Form n :=
  below d (found d.lift M.lift a.lift (var 0))

def higher (d M a : Term n) : Form n :=
  above d a (goodRow d.lift M.lift (var 0))

def ready (d M a : Term n) : Form n :=
  .and (valid d M) (.and (.lt (num 1) d) (.and (.lt a d) (higher d M a)))

theorem datumSub (d M a b x : Term n) (σ : Laver.Arith.Sub n m) :
    (datum d M a b x).sub σ =
      datum (d.sub σ) (M.sub σ) (a.sub σ) (b.sub σ) (x.sub σ) := by
  simp only [datum, grows, Form.and, Form.sub, entrySub, Term.sub]

theorem foundSub (d M a b : Term n) (σ : Laver.Arith.Sub n m) :
    (found d M a b).sub σ = found (d.sub σ) (M.sub σ) (a.sub σ) (b.sub σ) := by
  simp only [found, Form.ex, Form.sub, datumSub, Term.sub, upTerm] <;> rfl

theorem goodRowSub (d M a : Term n) (σ : Laver.Arith.Sub n m) :
    (goodRow d M a).sub σ = goodRow (d.sub σ) (M.sub σ) (a.sub σ) := by
  simp only [goodRow, below, Form.sub, foundSub, Term.sub, upTerm] <;> rfl

theorem higherSub (d M a : Term n) (σ : Laver.Arith.Sub n m) :
    (higher d M a).sub σ = higher (d.sub σ) (M.sub σ) (a.sub σ) := by
  simp only [higher, above, below, Form.sub, goodRowSub, Term.sub, upTerm] <;> rfl

theorem readyLift (f : Proof Γ (ready d M a)) :
    Proof (raiseCtx Γ) (ready d.lift M.lift a.lift) := by
  have k := shiftProof f
  simp only [ready, Form.lift, Form.and, Form.sub, validSub, higherSub, Term.sub, shiftEq] at k
  exact k

theorem datumLift (e : Proof Γ (datum d M a b x)) :
    Proof (raiseCtx Γ) (datum d.lift M.lift a.lift b.lift x.lift) := by
  have k := shiftProof e
  simp only [Form.lift, datumSub, shiftEq] at k
  exact k

theorem foundLift (d M a b : Term n) :
    (found d M a b).lift = found d.lift M.lift a.lift b.lift := by
  simp only [Form.lift, foundSub, shiftEq]

theorem recordEntry (e : Proof Γ (datum d M a b x)) : Proof Γ (found d M a b) := by
  apply Proof.exI x
  simp only [Form.inst, datumSub, Term.sub, unplug]
  exact e

theorem convertGrowth {y : Term n} (h : Proof Γ (grows a x)) (e : Proof Γ (.eq x y)) :
    Proof Γ (grows a y) := by
  have k := Proof.replace (grows a.lift (var 0)) e
  simp only [grows, Form.inst, Form.sub, Term.sub, unplug] at k
  exact k h

theorem readGrowth (g : Proof Γ (found d M a b)) (c : Proof Γ (C d M a b x)) :
    Proof Γ (grows a x) := by
  let p := datum d.lift M.lift a.lift b.lift (var 0)
  apply Proof.exE (p := p) g
  have k := Proof.here p (raiseCtx Γ)
  have e := ((entryProof d.lift M.lift a.lift b.lift (var 0) x.lift).closed.mp
    k.snd.fst).mp ((raiseEntry c).more p)
  simp only [grows, Form.lift, Form.sub, Term.sub, shiftEq]
  exact convertGrowth k.snd.snd e

theorem rowAt (h : Proof Γ (goodRow d M a)) (hb : Proof Γ (.lt b d)) :
    Proof Γ (found d M a b) := by
  have k := specializeBelow h hb
  simp only [Form.inst, foundSub, Term.sub, unplug] at k
  exact k

theorem higherAt (h : Proof Γ (higher d M a)) (hx : Proof Γ (.lt x d))
    (ax : Proof Γ (.lt a x)) : Proof Γ (goodRow d M x) := by
  have k := specializeBelow h hx
  simp only [Form.inst, Form.sub, goodRowSub, Term.sub, unplug] at k
  exact k.mp ax

theorem firstGrowth (h : Proof Γ (valid d M)) (hd : Proof Γ (.lt (num 1) d))
    (ha : Proof Γ (.lt a d)) : Proof Γ (found d M a (num 1)) := by
  let t := Laver.Arith.next a
  let b := Form.lt t d
  have k := firstAt d M a h ha
  have ordinary : Proof (b :: Γ) (found d M a (num 1)) :=
    recordEntry (x := t) (.pair (.here _ _)
      (.pair ((k.fst.more b).mp (.here _ _)) (.intro (selfNext a))))
  have he := antisymmGap t d (Proof.here (.neg b) Γ) ((noReverseSucc ha).more _)
  have wrap : Proof (.neg b :: Γ) (found d M a (num 1)) := by
    have gz : Proof (.neg b :: Γ) (grows a (num 0)) := by
      apply Proof.intro
      exact .reductio (.refl (num 0)) ((Proof.here _ _).more _)
    exact recordEntry (x := num 0) (.pair ((zeroInside hd).more _)
      (.pair ((k.snd.more _).mp he) gz))
  exact byCases b (.neg b) _ (.intro (.here _ _)) (.intro ordinary) (.intro wrap)

theorem moveRow {y : Term n} (c : Proof Γ (C d M a b x)) (e : Proof Γ (.eq a y)) :
    Proof Γ (C d M y b x) := by
  have k := Proof.replace (C d.lift M.lift (var 0) b.lift x.lift) e
  simp only [Form.inst, entrySub, Term.sub, unplug] at k
  exact k c

theorem climb (h : Proof Γ (ready d M a))
    (cx : Proof Γ (datum d M a b x)) (eu : Proof Γ (datum d M a (num 1) u))
    (out : Proof Γ (C d M x u w)) : Proof Γ (grows a w) := by
  let z := Form.eq x (num 0)
  have easy : Proof (z :: Γ) (grows a w) := by
    have k := identityEntry h.fst h.snd.fst eu.fst
    have v := moveRow (out.more z) (Proof.here z Γ)
    have e := ((entryProof d M (num 0) u u w).closed.mp (k.more z)).mp v
    exact convertGrowth (eu.snd.snd.more z) e
  have hard : Proof (.neg z :: Γ) (grows a w) := by
    have ax := (cx.snd.snd.more (.neg z)).mp (.here _ _)
    have hx := higherAt (h.snd.snd.snd.more _) (cx.fst.more _) ax
    have k := readGrowth (rowAt hx (eu.fst.more _)) (out.more _)
    exact .intro (ltTrans (ax.more _) ((k.more _).mp (.here _ _)))
  exact byCases z (.neg z) _ (.intro (.here _ _)) (.intro easy) (.intro hard)

end LTF.D.Internal.Step
