import LTF.D.ImageDigits
import LTF.D.FullDigits
import LTF.D.EdgeRules

/-! Build the image in base s, including the top index H.
One realized action at the top suffices for the whole column. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var)
open LTF.D.Internal.Supply (column tableOK radix)
open LTF.D.Internal.Coordinates (transport shiftColumn withWitness)

variable {n : Nat} {Γ : Context n} {H s M a U V i x y : Term n}

theorem imageHit (v : Proof Γ (Full.digitSpec s (Laver.Arith.next H) V (imageRel s M a U)))
    (b : Proof Γ (.lt i (Laver.Arith.next H))) : Proof Γ (hitF s M a U V i) := by
  have w := Full.getDigit v b
  rw [imageIndexed] at w
  let p := Form.and (.lt (var 0) s.lift)
    (.and (imageAt s.lift M.lift a.lift U.lift i.lift (var 0))
      (readF s.lift V.lift i.lift (var 0)))
  apply Proof.exE (p := p) w
  rw [hitLift]
  have k := Proof.here p (raiseCtx Γ)
  exact imageAtHit k.snd.fst k.snd.snd

theorem imageTransport
    (v : Proof Γ (Full.digitSpec s (Laver.Arith.next H) V (imageRel s M a U))) :
    Proof Γ (transport H s M a U V) := by
  let p := Form.lt (var 0) (Laver.Arith.next H.lift)
  have w := shiftProof v
  simp only [Form.lift, Full.digitSpecSub, Laver.Arith.next, Term.sub, shiftEq,
    imageRelSub] at w
  exact .gen (.intro (imageHit (H := H.lift) (w.more p) (Proof.here p _)))

def hasImage (H s M a U : Term n) : Form n :=
  .ex (.and (.lt (var 0) (radix s.lift H.lift))
    (.and (column H.lift s.lift (var 0))
      (transport H.lift s.lift M.lift a.lift U.lift (var 0))))

theorem imageColumn (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (u : Proof Γ (column H s U))
    (r : Proof Γ (readF s U H x)) (h : Proof Γ (actionF s M a x y)) :
    Proof Γ (hasImage H s M a U) := by
  have v := Full.collectDigits s (Laver.Arith.next H) (imageRel s M a U) f.fst
    (imageTotal levels f ha u r h)
  unfold Full.packedDigits at v
  rw [imageRelLift] at v
  let p := Full.digitSpec s.lift (Laver.Arith.next H.lift) (var 0)
    (imageRel s.lift M.lift a.lift U.lift)
  have k := Proof.here p (raiseCtx Γ)
  have t := imageTransport (H := H.lift) k
  have g := mapColumn ((raiseLevels levels).more p) ((Path.raiseOK f).more p)
    ((shiftLess ha).more p) ((shiftColumn u).more p) t
  exact withWitness (p := p) v (.pair k.fst (.pair g t))

def imageRule (H s M a U x y : Term n) : Form n :=
  .imp (tableOK s M) (.imp (.lt a (two s)) (.imp (column H s U)
    (.imp (readF s U H x) (.imp (actionF s M a x y) (hasImage H s M a U)))))

theorem imageOpen (H s M a U x y : Term n) :
    Proof [allLevels n] (imageRule H s M a U x y) := by
  let f := tableOK s M
  let b := Form.lt a (two s)
  let g := column H s U
  let r := readF s U H x
  let t := actionF s M a x y
  have l := Proof.here (allLevels n) []
  have k := Proof.here f [allLevels n]
  have j := Proof.here b [f, allLevels n]
  have u := Proof.here g [b, f, allLevels n]
  have v := Proof.here r [g, b, f, allLevels n]
  exact .intro (.intro (.intro (.intro (.intro
    (imageColumn (((((l.more f).more b).more g).more r).more t)
      ((((k.more b).more g).more r).more t) (((j.more g).more r).more t)
      ((u.more r).more t) (v.more t) (Proof.here t _))))))

def imageSentence : Form 0 := .imp ltSentence (close
  (imageRule (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0) : Form 7))

theorem imageProof : PA imageSentence :=
  closeLevels (n := 7) (imageOpen (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0))

end LTF.D.Internal.Exact
