import LTF.D.Shift
import LTF.D.Distrib

/-! Composition of two rows of an arithmetic table. The candidate row
is selected by its value at one. A bounded induction propagates the
three matching readings through the ordinary and wrapping steps. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var add)
variable {n m : Nat} {Γ : Context n} {d M a b c i j u y z v x w : Term n}

namespace Compose

theorem commonSub (d M a c i z : Term n) (σ : Laver.Arith.Sub n m) :
    (commonValue d M a c i z).sub σ =
      commonValue (d.sub σ) (M.sub σ) (a.sub σ) (c.sub σ) (i.sub σ) (z.sub σ) := by
  simp only [commonValue, Form.ex, Form.and, Form.sub, entrySub, Term.sub, upTerm] <;> rfl

theorem commonLift (d M a c i z : Term n) :
    (commonValue d M a c i z).lift =
      commonValue d.lift M.lift a.lift c.lift i.lift z.lift := by
  simp only [Form.lift, commonSub, shiftEq]

theorem putCommon (hv : Proof Γ (.lt v d)) (r : Proof Γ (C d M a z v))
    (s : Proof Γ (C d M c i v)) : Proof Γ (commonValue d M a c i z) := by
  apply Proof.exI v
  simp only [Form.inst, Form.and, Form.sub, entrySub, Term.sub, unplug]
  exact .pair hv (.pair r s)

theorem readCommon (h : Proof Γ (commonValue d M a c i z)) (r : Proof Γ (C d M a z v)) :
    Proof Γ (C d M c i v) := by
  let p := Form.and (.lt (var 0) d.lift)
    (.and (C d.lift M.lift a.lift z.lift (var 0)) (C d.lift M.lift c.lift i.lift (var 0)))
  apply Proof.exE (p := p) h
  rw [entryLift]
  have k := Proof.here p (raiseCtx Γ)
  exact moveEntry k.snd.snd (LD.single k.snd.fst ((raiseEntry r).more p))

def chain (d M a b c i z : Term n) : Form n :=
  .and (.lt z d) (.and (C d M b i z) (commonValue d M a c i z))

def point (d M a b c i : Term n) : Form n :=
  .ex (chain d.lift M.lift a.lift b.lift c.lift i.lift (var 0))

theorem chainSub (d M a b c i z : Term n) (σ : Laver.Arith.Sub n m) :
    (chain d M a b c i z).sub σ =
      chain (d.sub σ) (M.sub σ) (a.sub σ) (b.sub σ) (c.sub σ) (i.sub σ) (z.sub σ) := by
  simp only [chain, Form.and, Form.sub, entrySub, commonSub]

theorem pointSub (d M a b c i : Term n) (σ : Laver.Arith.Sub n m) :
    (point d M a b c i).sub σ =
      point (d.sub σ) (M.sub σ) (a.sub σ) (b.sub σ) (c.sub σ) (i.sub σ) := by
  simp only [point, Form.ex, Form.sub, chainSub, Term.sub, upTerm] <;> rfl

theorem pointLift (d M a b c i : Term n) :
    (point d M a b c i).lift = point d.lift M.lift a.lift b.lift c.lift i.lift := by
  simp only [Form.lift, pointSub, shiftEq]

theorem putPoint (hz : Proof Γ (.lt z d)) (r : Proof Γ (C d M b i z))
    (s : Proof Γ (commonValue d M a c i z)) : Proof Γ (point d M a b c i) := by
  apply Proof.exI z
  simp only [Form.inst, chainSub, Term.sub, unplug]
  exact .pair hz (.pair r s)

theorem readPoint (h : Proof Γ (point d M a b c i)) (r : Proof Γ (C d M b i z))
    (s : Proof Γ (C d M a z v)) : Proof Γ (C d M c i v) := by
  let p := chain d.lift M.lift a.lift b.lift c.lift i.lift (var 0)
  apply Proof.exE (p := p) h
  rw [entryLift]
  have k := Proof.here p (raiseCtx Γ)
  have e := LD.single ((raiseEntry r).more p) k.snd.fst
  exact readCommon k.snd.snd (moveColumn ((raiseEntry s).more p) e)

/-- Given x = z*u, v = a*z and y = a*u, transfer v*y to a*x. -/
theorem transfer (f : Proof Γ (active d M a)) (hz : Proof Γ (.lt z d))
    (hu : Proof Γ (.lt u d)) (hx : Proof Γ (.lt x d))
    (zx : Proof Γ (C d M z u x)) (av : Proof Γ (C d M a z v))
    (ay : Proof Γ (C d M a u y)) (vw : Proof Γ (C d M v y w)) :
    Proof Γ (C d M a x w) := by
  let p := datum d.lift M.lift a.lift x.lift (var 0)
  apply Proof.exE (p := p) (findEntry f.fst f.snd.fst f.snd.snd hx)
  rw [entryLift]
  have g := (shiftActive f).more p
  have r := (Proof.here p (raiseCtx Γ)).snd.fst
  exact moveEntry r (distribEq g.fst g.snd.snd ((shiftLess hz).more p)
    ((shiftLess hu).more p) ((raiseEntry zx).more p) ((raiseEntry av).more p)
    ((raiseEntry ay).more p) r ((raiseEntry vw).more p))

theorem matchOuter (f : Proof Γ (active d M a)) (hz : Proof Γ (.lt z d))
    (hu : Proof Γ (.lt u d)) (hx : Proof Γ (.lt x d))
    (zx : Proof Γ (C d M z u x)) (av : Proof Γ (C d M a z v))
    (ay : Proof Γ (C d M a u y)) (s : Proof Γ (commonValue d M c v y j)) :
    Proof Γ (commonValue d M a c j x) := by
  let p := Form.and (.lt (var 0) d.lift)
    (.and (C d.lift M.lift c.lift j.lift (var 0)) (C d.lift M.lift v.lift y.lift (var 0)))
  apply Proof.exE (p := p) s
  rw [commonLift]
  have k := Proof.here p (raiseCtx Γ)
  have r := transfer ((shiftActive f).more p) ((shiftLess hz).more p) ((shiftLess hu).more p)
    ((shiftLess hx).more p) ((raiseEntry zx).more p) ((raiseEntry av).more p)
    ((raiseEntry ay).more p) k.snd.snd
  exact putCommon k.fst r k.snd.fst

theorem matchBoth (f : Proof Γ (active d M a)) (hz : Proof Γ (.lt z d))
    (hu : Proof Γ (.lt u d)) (av : Proof Γ (C d M a z v)) (ay : Proof Γ (C d M a u y))
    (r : Proof Γ (commonValue d M b z u j)) (s : Proof Γ (commonValue d M c v y j)) :
    Proof Γ (point d M a b c j) := by
  let p := Form.and (.lt (var 0) d.lift)
    (.and (C d.lift M.lift b.lift j.lift (var 0)) (C d.lift M.lift z.lift u.lift (var 0)))
  apply Proof.exE (p := p) r
  rw [pointLift]
  have k := Proof.here p (raiseCtx Γ)
  have m := shiftProof s
  rw [commonLift] at m
  exact putPoint k.fst k.snd.fst (matchOuter ((shiftActive f).more p) ((shiftLess hz).more p)
    ((shiftLess hu).more p) k.fst k.snd.snd ((raiseEntry av).more p) ((raiseEntry ay).more p)
    (m.more p))

def start (d M a b c u y : Term n) : Form n :=
  .and (active d M a) (.and (.and (.lt b d) (.lt c d))
    (.and (datum d M b (num 1) u) (.and (datum d M a u y) (C d M c (num 1) y))))

theorem raiseStart (h : Proof Γ (start d M a b c u y)) :
    Proof (raiseCtx Γ) (start d.lift M.lift a.lift b.lift c.lift u.lift y.lift) :=
  .pair (shiftActive h.fst) (.pair (.pair (shiftLess h.snd.fst.fst) (shiftLess h.snd.fst.snd))
    (.pair (datumLift h.snd.snd.fst) (.pair (datumLift h.snd.snd.snd.fst)
      (raiseEntry h.snd.snd.snd.snd))))

theorem advanceReadings (h : Proof Γ (start d M a b c u y)) (hi : Proof Γ (.lt i d))
    (ij : Proof Γ (C d M i (num 1) j)) (hz : Proof Γ (.lt z d))
    (bz : Proof Γ (C d M b i z)) (av : Proof Γ (C d M a z v))
    (cv : Proof Γ (C d M c i v)) : Proof Γ (point d M a b c j) := by
  have s := h.snd.snd
  have r := ((dynamicStep d M b i z u j).closed.mp h.fst.fst).mp
    (.pair h.snd.fst.fst (.pair hi h.fst.snd.fst))
  have t := ((dynamicStep d M c i v y j).closed.mp h.fst.fst).mp
    (.pair h.snd.fst.snd (.pair hi h.fst.snd.fst))
  exact matchBoth h.fst hz s.fst.fst av s.snd.fst.snd.fst
    (r.mp (.pair ij (.pair bz s.fst.snd.fst))) (t.mp (.pair ij (.pair cv s.snd.snd)))

theorem advanceChain (h : Proof Γ (start d M a b c u y)) (hi : Proof Γ (.lt i d))
    (ij : Proof Γ (C d M i (num 1) j)) (r : Proof Γ (chain d M a b c i z)) :
    Proof Γ (point d M a b c j) := by
  let p := Form.and (.lt (var 0) d.lift)
    (.and (C d.lift M.lift a.lift z.lift (var 0)) (C d.lift M.lift c.lift i.lift (var 0)))
  apply Proof.exE (p := p) r.snd.snd
  rw [pointLift]
  have k := Proof.here p (raiseCtx Γ)
  exact advanceReadings ((raiseStart h).more p) ((shiftLess hi).more p) ((raiseEntry ij).more p)
    ((shiftLess r.fst).more p) ((raiseEntry r.snd.fst).more p) k.snd.fst k.snd.snd

theorem advance (h : Proof Γ (start d M a b c u y)) (hi : Proof Γ (.lt i d))
    (ij : Proof Γ (C d M i (num 1) j)) (r : Proof Γ (point d M a b c i)) :
    Proof Γ (point d M a b c j) := by
  let p := chain d.lift M.lift a.lift b.lift c.lift i.lift (var 0)
  apply Proof.exE (p := p) r
  rw [pointLift]
  exact advanceChain ((raiseStart h).more p) ((shiftLess hi).more p)
    ((raiseEntry ij).more p) (Proof.here p _)

theorem ordinary (h : Proof Γ (start d M a b c u y)) :
    Proof (raiseCtx Γ) (boundedStep d (point d.lift M.lift a.lift b.lift c.lift (var 0))) := by
  let p := point d.lift M.lift a.lift b.lift c.lift (var 0)
  let l := Form.lt (Laver.Arith.next (var 0)) d.lift
  have k := (Proof.here l (raiseCtx Γ)).more p
  have hi := ltTrans (selfNext (var 0)) k
  have f := ((raiseStart h).more l).more p
  have e := (firstAt d.lift M.lift (var 0) f.fst.fst hi).fst.mp k
  apply Proof.intro
  apply Proof.intro
  simp only [pointSub, Term.sub, skeep]
  exact advance f hi e (.here p _)

theorem wrap (h : Proof Γ (start d M a b c u y)) :
    Proof (raiseCtx Γ) (boundedWrap d (point d.lift M.lift a.lift b.lift c.lift (var 0))) := by
  let p := point d.lift M.lift a.lift b.lift c.lift (var 0)
  let l := Form.eq (Laver.Arith.next (var 0)) d.lift
  have k := (Proof.here l (raiseCtx Γ)).more p
  have hi := rightLt (selfNext (var 0)) k
  have f := ((raiseStart h).more l).more p
  have e := (firstAt d.lift M.lift (var 0) f.fst.fst hi).snd.mp k
  apply Proof.intro
  apply Proof.intro
  simp only [Form.inst, pointSub, Term.sub, unplug, pointLift]
  exact advance f hi e (.here p _)

end Compose

def composition (d M a b c : Term n) : Form n :=
  below d (Compose.point d.lift M.lift a.lift b.lift c.lift (var 0))

theorem compositionSub (d M a b c : Term n) (σ : Laver.Arith.Sub n m) :
    (composition d M a b c).sub σ =
      composition (d.sub σ) (M.sub σ) (a.sub σ) (b.sub σ) (c.sub σ) := by
  simp only [composition, below, Form.sub, Compose.pointSub, Term.sub, upTerm] <;> rfl

theorem compositionLift (d M a b c : Term n) :
    (composition d M a b c).lift = composition d.lift M.lift a.lift b.lift c.lift := by
  simp only [Form.lift, compositionSub, shiftEq]

theorem compositionRead (h : Proof Γ (composition d M a b c)) (hi : Proof Γ (.lt i d))
    (r : Proof Γ (C d M b i z)) (s : Proof Γ (C d M a z v)) : Proof Γ (C d M c i v) := by
  have k := specializeBelow h hi
  simp only [Form.inst, Compose.pointSub, Term.sub, unplug] at k
  exact Compose.readPoint k r s

namespace Compose

theorem allColumns (h : Proof Γ (start d M a b c u y)) :
    Proof Γ (composition d M a b c) := by
  refine cyclicBelow d _ h.fst.snd.fst ?_ (ordinary h) (wrap h)
  simp only [Form.inst, pointSub, Term.sub, unplug]
  have s := h.snd.snd
  exact putPoint s.fst.fst s.fst.snd.fst
    (putCommon s.snd.fst.fst s.snd.fst.snd.fst s.snd.snd)

def generator (d M y : Term n) : Form n :=
  .ex (.and (.lt (var 0) d.lift) (C d.lift M.lift (var 0) (num 1) y.lift))

theorem generatorLift (d M y : Term n) :
    (generator d M y).lift = generator d.lift M.lift y.lift := by
  simp only [generator, Form.lift, Form.ex, Form.and, Form.sub, entrySub, Term.sub, upTerm,
    shiftEq] <;> rfl

theorem putGenerator (hc : Proof Γ (.lt c d)) (k : Proof Γ (C d M c (num 1) y)) :
    Proof Γ (generator d M y) := by
  apply Proof.exI c
  simp only [Form.inst, Form.and, Form.sub, entrySub, Term.sub, unplug]
  exact .pair hc k

theorem positiveGenerator (f : Proof Γ (valid d M)) (hy : Proof Γ (.lt y d))
    (pos : Proof Γ (.lt (num 0) y)) : Proof Γ (generator d M y) := by
  let p := Form.eq y.lift (add (num 0) (Laver.Arith.next (var 0)))
  apply Proof.exE (p := p) (Proof.mp (Proof.fst (Proof.base (.ldef (num 0) y))) pos)
  rw [generatorLift]
  have e := tr (Proof.here p (raiseCtx Γ)) (zeroPlus (Laver.Arith.next (var 0)))
  have lt := leftLt (sym e) ((shiftLess hy).more p)
  have hc := ltTrans (selfNext (var 0)) lt
  have r := (firstAt d.lift M.lift (var 0) ((validLift f).more p) hc).fst.mp lt
  exact putGenerator hc (moveEntry r (sym e))

theorem lastGenerator (f : Proof Γ (valid d M)) (hd : Proof Γ (.lt (num 1) d))
    (zero : Proof Γ (.eq y (num 0))) : Proof Γ (generator d M y) := by
  let p := Form.eq d.lift (add (num 0) (Laver.Arith.next (var 0)))
  apply Proof.exE (p := p) (Proof.mp (Proof.fst (Proof.base (.ldef (num 0) d))) (zeroInside hd))
  rw [generatorLift]
  have e := sym (tr (Proof.here p (raiseCtx Γ)) (zeroPlus (Laver.Arith.next (var 0))))
  have hc := rightLt (selfNext (var 0)) e
  have r := (firstAt d.lift M.lift (var 0) ((validLift f).more p) hc).snd.mp e
  exact putGenerator hc (moveEntry r ((shiftEqual (sym zero)).more p))

theorem firstSurjective (f : Proof Γ (valid d M)) (hd : Proof Γ (.lt (num 1) d))
    (hy : Proof Γ (.lt y d)) : Proof Γ (generator d M y) := by
  let p := Form.lt (num 0) y
  apply byCases p (.neg p) _ (.intro (.here _ _))
  · exact .intro (positiveGenerator (f.more p) (hy.more p) (.here _ _))
  · have e := antisymmGap y (num 0) (notLtZero y) (Proof.here (.neg p) Γ)
    exact .intro (lastGenerator (f.more _) (hd.more _) e)

def existsRow (d M a b : Term n) : Form n :=
  .ex (.and (.lt (var 0) d.lift) (composition d.lift M.lift a.lift b.lift (var 0)))

theorem existsRowLift (d M a b : Term n) :
    (existsRow d M a b).lift = existsRow d.lift M.lift a.lift b.lift := by
  simp only [existsRow, Form.lift, Form.ex, Form.and, Form.sub, compositionSub, Term.sub, upTerm,
    shiftEq] <;> rfl

theorem fromStart (h : Proof Γ (start d M a b c u y)) : Proof Γ (existsRow d M a b) := by
  apply Proof.exI c
  simp only [Form.inst, Form.and, Form.sub, compositionSub, Term.sub, unplug]
  exact .pair h.snd.fst.snd (allColumns h)

theorem chooseRow (f : Proof Γ (active d M a)) (hb : Proof Γ (.lt b d))
    (r : Proof Γ (datum d M b (num 1) u)) (s : Proof Γ (datum d M a u y)) :
    Proof Γ (existsRow d M a b) := by
  let p := Form.and (.lt (var 0) d.lift) (C d.lift M.lift (var 0) (num 1) y.lift)
  apply Proof.exE (p := p) (firstSurjective f.fst f.snd.fst s.fst)
  rw [existsRowLift]
  have k := Proof.here p (raiseCtx Γ)
  exact fromStart (c := var 0) (u := u.lift) (y := y.lift)
    (.pair ((shiftActive f).more p) (.pair (.pair ((shiftLess hb).more p) k.fst)
      (.pair ((datumLift r).more p) (.pair ((datumLift s).more p) k.snd))))

theorem chooseOuter (f : Proof Γ (active d M a)) (hb : Proof Γ (.lt b d))
    (r : Proof Γ (datum d M b (num 1) u)) : Proof Γ (existsRow d M a b) := by
  let p := datum d.lift M.lift a.lift u.lift (var 0)
  apply Proof.exE (p := p) (findEntry f.fst f.snd.fst f.snd.snd r.fst)
  rw [existsRowLift]
  exact chooseRow ((shiftActive f).more p) ((shiftLess hb).more p) ((datumLift r).more p)
    (Proof.here p _)

theorem chooseInner (f : Proof Γ (active d M a)) (hb : Proof Γ (.lt b d)) :
    Proof Γ (existsRow d M a b) := by
  let p := datum d.lift M.lift b.lift (num 1) (var 0)
  apply Proof.exE (p := p) (firstGrowth f.fst f.snd.fst hb)
  rw [existsRowLift]
  exact chooseOuter ((shiftActive f).more p) ((shiftLess hb).more p) (Proof.here p _)

end Compose

theorem composeRows (f : Proof Γ (valid d M)) (hd : Proof Γ (.lt (num 1) d))
    (ha : Proof Γ (.lt a d)) (hb : Proof Γ (.lt b d)) :
    Proof Γ (.ex (.and (.lt (var 0) d.lift)
      (composition d.lift M.lift a.lift b.lift (var 0)))) :=
  Compose.chooseInner (.pair f (.pair hd ha)) hb

def compositionRule (d M a b : Term n) : Form n :=
  .imp (valid d M) (.imp (.lt (num 1) d) (.imp (.lt a d) (.imp (.lt b d)
    (Compose.existsRow d M a b))))

theorem compositionOpen (d M a b : Term n) : Proof [] (compositionRule d M a b) := by
  let v := valid d M
  let t := Form.lt (num 1) d
  let l := Form.lt a d
  let r := Form.lt b d
  exact .intro (.intro (.intro (.intro (composeRows ((((Proof.here v []).more t).more l).more r)
    (((Proof.here t [v]).more l).more r) ((Proof.here l [t,v]).more r) (Proof.here r [l,t,v])))))

def compositionSentence : Form 0 :=
  close (compositionRule (var 3) (var 2) (var 1) (var 0) : Form 4)

theorem compositionProof : PA compositionSentence :=
  closeProof (n := 4) (compositionOpen (var 3) (var 2) (var 1) (var 0))

end LTF.D.Internal.Step
