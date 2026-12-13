import LTF.D.Jump
import LTF.D.ImageColumn
import LTF.D.SyncRow

/-! The first edge of the ladder. The image of B at i is the
reading in the original orbit at i + width H i. For each prefix we
choose its own jump row. Acting again at that prefix ends one address
before the image of the next input, giving the required guard. -/
namespace LTF.D.Internal.Exact.Sync

open Laver.Arith
open Laver.Arith.Term (var num add)
open LTF.D.Internal.Supply (column tableOK edge)
open LTF.D.Internal.Coordinates (shiftColumn readPair readings second reindex readAt transport)
open LTF.D.Internal.Block (readLift)
variable {n : Nat} {Γ : Context n} {K H s M B L a b i j x y z : Term n}

private theorem firstIndexBound (hk : Proof Γ (.lt (add H (width H H)) K))
    (hi : Proof Γ (.lt i (Laver.Arith.next H))) :
    Proof Γ (.lt (add i (width H i)) K) := by
  have t : Proof Γ (.neg (.lt H i)) := .negI (hi.more _) (noReverseSucc (.here _ _))
  have p : Proof Γ (.neg (.lt (two H) (two i))) :=
    .negI ((powReflect H i).closed.mp (.here _ _)) (t.more _)
  have v := Block.noShrink (Laver.Arith.next H) ((gapOfNot _ _).closed.mp p)
  have m : Proof Γ (.neg (.lt (add H (width H H)) (add H (width H i)))) :=
    .negI (Step.cancelLtLeft H (.here _ _)) (v.more _)
  have q : Proof Γ (.neg (.lt (add H (width H i)) (add i (width H i)))) := by
    let r := Form.lt (add H (width H i)) (add i (width H i))
    have h := rightLt (leftLt (addSwap (width H i) H) (Proof.here r Γ)) (addSwap i (width H i))
    exact .negI (Step.cancelLtLeft (width H i) h) (t.more r)
  have h := ((gapLeft _ _ K).closed.mp ((gapOfNot _ _).closed.mp m)).mp hk
  exact ((gapLeft _ _ K).closed.mp ((gapOfNot _ _).closed.mp q)).mp h

private theorem firstIndexNext (H i : Term n) :
    Proof Γ (.eq (add (Laver.Arith.next i) (width H (Laver.Arith.next i)))
      (Laver.Arith.next (add (add i (width H i)) (width H i)))) := by
  let w := width H i
  exact tr (addL (Laver.Arith.next i) (widthDouble H i))
    (tr (succAdd i (add w w)) (addR (num 1) (sym (assoc i w w))))

private structure FirstData (Γ : Context n) (K s M B H a L : Term n) : Prop where
  levels : Proof Γ (allLevels n)
  table : Proof Γ (tableOK s M)
  source : Proof Γ (column K s B)
  path : Proof Γ (Path.walk s B s M K)
  bound : Proof Γ (.lt (add H (width H H)) K)
  row : Proof Γ (jumpRow K s M B H H a)
  image : Proof Γ (transport H s M a B L)

private theorem FirstData.under (d : FirstData Γ K s M B H a L) (p : Form (n+1)) :
    FirstData (p :: raiseCtx Γ) K.lift s.lift M.lift B.lift H.lift a.lift L.lift :=
  ⟨(raiseLevels d.levels).more p, (Path.raiseOK d.table).more p, (shiftColumn d.source).more p,
   (raiseRun d.path).more p, (shiftLess d.bound).more p, (raiseJumpRow d.row).more p,
   (raiseTransport d.image).more p⟩

private theorem FirstData.inside (d : FirstData Γ K s M B H a L)
    (hi : Proof Γ (.lt i (Laver.Arith.next H))) : Proof Γ (.lt i K) :=
  Step.tailLess (leftLt (addSwap (width H i) i) (firstIndexBound d.bound hi))

private theorem FirstData.target (d : FirstData Γ K s M B H a L)
    (hi : Proof Γ (.lt i (Laver.Arith.next H)))
    (r : Proof Γ (readF s B (add i (width H i)) y)) : Proof Γ (readF s L i y) := by
  let p := readF s.lift B.lift i.lift (var 0)
  apply Proof.exE (p := p) (readAt d.source (d.inside hi))
  rw [readLift]
  have q := (shiftLess hi).more p
  have v := (shiftLess (ltTrans (firstIndexBound d.bound hi) (selfNext K))).more p
  have h := Proof.here p (raiseCtx Γ)
  have g := d.under p
  exact hitRead (hitAt g.image q) h (jumpLowAt g.row.snd.snd q v h ((shiftRead r).more p))

private theorem FirstData.prefixHit (d : FirstData Γ K s M B H a L)
    (l : Proof Γ (.lt i H)) (t : Proof Γ (jumpRow K s M B H i b))
    (h : Proof Γ (.lt j (Laver.Arith.next i))) : Proof Γ (hitF s M b B L j) := by
  have hj := ((ltLast j i H).closed.mp h).mp l
  have le := ltTrans hj (selfNext H)
  have v := firstIndexBound d.bound le
  let p := readF s.lift B.lift j.lift (var 0)
  let q := readF s.lift.lift B.lift.lift (add j.lift.lift (width H.lift.lift j.lift.lift)) (var 0)
  apply Proof.exE (p := p) (readAt d.source (d.inside le))
  rw [hitLift]
  apply Proof.exE (p := q) (readAt (d.under p).source ((shiftLess v).more p))
  rw [hitLift]
  have a₀ := (shiftRead (Proof.here p (raiseCtx Γ))).more q
  have a₁ := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  have g := (d.under p).under q
  have r := (raiseJumpRow ((raiseJumpRow t).more p)).more q
  have k := (shiftLess ((shiftLess h).more p)).more q
  have m := (shiftLess ((shiftLess (ltTrans v (selfNext K))).more p)).more q
  have e := (shiftLess ((shiftLess le).more p)).more q
  exact putHit a₀ (g.target e a₁) (jumpLowAt r.snd.snd k m a₀ a₁)

private theorem FirstData.prefixHits (d : FirstData Γ K s M B H a L)
    (h : Proof Γ (.lt i H)) (t : Proof Γ (jumpRow K s M B H i b)) :
    Proof Γ (transport i s M b B L) := by
  let p := Form.lt (var 0) (Laver.Arith.next i.lift)
  exact .gen (.intro ((d.under p).prefixHit ((shiftLess h).more p)
    ((raiseJumpRow t).more p) (Proof.here p _)))

private theorem FirstData.cap (d : FirstData Γ K s M B H a L)
    (h : Proof Γ (.lt i H)) (t : Proof Γ (jumpRow K s M B H i b))
    (r : Proof Γ (readF s B (add i (width H i)) x))
    (u : Proof Γ (readings s B (add (add i (width H i)) (width H i)) y z)) :
    Proof Γ (guardF s M b L i) := by
  have hi := ltTrans h (selfNext H)
  have hj := Step.nextInside h (selfNext H)
  have k := leftLt (sym (firstIndexNext H i)) (firstIndexBound d.bound hj)
  have m := ltTrans (selfNext (add (add i (width H i)) (width H i))) (ltTrans k (selfNext K))
  have l := noReverse (Block.afterAdd i (widthPos (Γ := Γ) H i))
  have e := shiftAt t.snd.fst l m r u.fst
  exact putGuard (d.target hi r) (d.target hj (reindex u.snd.fst (sym (firstIndexNext H i))))
    (capIntro e (noReverse u.snd.snd))

private theorem FirstData.guardAt (d : FirstData Γ K s M B H a L)
    (h : Proof Γ (.lt i H)) (t : Proof Γ (jumpRow K s M B H i b)) :
    Proof Γ (guardF s M b L i) := by
  let m := add i (width H i)
  let k := add m (width H i)
  have hj := Step.nextInside h (selfNext H)
  have lt := leftLt (sym (firstIndexNext H i)) (firstIndexBound d.bound hj)
  have hk : Proof Γ (.lt k K) := ltTrans (selfNext k) lt
  let p := readF s.lift B.lift m.lift (var 0)
  let q := second s.lift.lift B.lift.lift k.lift.lift (var 0)
  let v := readings s.lift.lift.lift B.lift.lift.lift k.lift.lift.lift (var 1) (var 0)
  apply Proof.exE (p := p) (readAt d.source (firstIndexBound d.bound (ltTrans h (selfNext H))))
  rw [guardLift]
  apply Proof.exE (p := q) (readPair (d.under p).source ((shiftLess hk).more p))
  rw [guardLift]
  apply Proof.exE (p := v) (Proof.here q (raiseCtx (p :: raiseCtx Γ)))
  rw [guardLift]
  have g := ((d.under p).under q).under v
  have r := (shiftRead ((shiftRead (Proof.here p (raiseCtx Γ))).more q)).more v
  have b₀ := (raiseJumpRow ((raiseJumpRow ((raiseJumpRow t).more p)).more q)).more v
  have l := (shiftLess ((shiftLess ((shiftLess h).more p)).more q)).more v
  exact g.cap (y := var 1) (z := var 0) l b₀ r (Proof.here v _)

private theorem FirstData.witness (d : FirstData Γ K s M B H a L)
    (h : Proof Γ (.lt i H)) : Proof Γ (hasRowAt s M (num 0) B L i) := by
  let p := jumpRow K.lift s.lift M.lift B.lift H.lift i.lift (var 0)
  apply Coordinates.withWitness (p := p) (jumpAt d.levels d.table d.source d.path
    (d.inside (ltTrans h (selfNext H))) H)
  have r := Proof.here p (raiseCtx Γ)
  have b₀ := (shiftLess h).more p
  have g := d.under p
  exact .pair (.pair r.fst (Path.noHops _)) (.pair (g.prefixHits b₀ r) (g.guardAt b₀ r))

private theorem FirstData.family (d : FirstData Γ K s M B H a L) :
    Proof Γ (witnessesF H s M (num 0) B L) := by
  rw [rowsEq]
  let p := Form.lt (var 0) H.lift
  exact .gen (.intro ((d.under p).witness (Proof.here p _)))

private theorem FirstData.finish (d : FirstData Γ K s M B H a L)
    (r : Proof Γ (readings s B H x y)) : Proof Γ (edge H s M B L) := by
  have e := tr (zeroPlus (width H (num 0))) (widthZero (Γ := Γ) H)
  have t := d.target (zeroBound H) (reindex r.snd.fst (sym e))
  exact putEdge d.path.fst r.fst t r.snd.snd d.family

theorem initialEdge (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (u : Proof Γ (column K s B)) (w : Proof Γ (Path.walk s B s M K))
    (hk : Proof Γ (.lt (add H (width H H)) K)) (j : Proof Γ (jumpRow K s M B H H a))
    (l : Proof Γ (transport H s M a B L)) : Proof Γ (edge H s M B L) := by
  have d : FirstData Γ K s M B H a L := ⟨levels, f, u, w, hk, j, l⟩
  let p := second s.lift B.lift H.lift (var 0)
  let q := readings s.lift.lift B.lift.lift H.lift.lift (var 1) (var 0)
  apply Proof.exE (p := p) (readPair u (d.inside (selfNext H)))
  rw [edgeLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [edgeLift]
  exact ((d.under p).under q).finish (x := var 1) (y := var 0) (Proof.here q _)

def initialInput (K s M B H a L : Term n) : Form n :=
  .and (tableOK s M) (.and (column K s B) (.and (Path.walk s B s M K)
    (.and (.lt (add H (width H H)) K) (.and (jumpRow K s M B H H a)
      (transport H s M a B L)))))

def initialRule (K s M B H a L : Term n) : Form n :=
  .imp (initialInput K s M B H a L) (edge H s M B L)

theorem initialOpen (K s M B H a L : Term n) :
    Proof [allLevels n] (initialRule K s M B H a L) := by
  let p := initialInput K s M B H a L
  have t := Proof.here p [allLevels n]
  have r := t.snd.snd.snd
  exact .intro (initialEdge ((Proof.here (allLevels n) []).more p) t.fst t.snd.fst
    t.snd.snd.fst r.fst r.snd.fst r.snd.snd)

def initialSentence : Form 0 := .imp ltSentence (close
  (initialRule (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0) : Form 7))

theorem initialProof : PA initialSentence :=
  closeLevels (n := 7) (initialOpen (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0))

end LTF.D.Internal.Exact.Sync
