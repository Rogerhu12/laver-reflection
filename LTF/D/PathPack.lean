import LTF.D.EdgeIntro

/-! Encode a synchronized trajectory in the exact radix used by Supply.
The invariant remembers both endpoints and the bound required for the
next append. The row P and the table are shared by every step. -/
namespace LTF.D.Internal.PathPack

open Laver.Arith
open Laver.Arith.Term (num var pow)
open LTF.D.Internal.Block
open LTF.D.Internal.Supply (radix column edge usable moved chain)
open LTF.D.Internal.Coordinates (columnEq pairSub edgeSub hitSub shiftColumn withWitness)

variable {n m : Nat} {Γ : Context n} {len H s M B P T X U V i : Term n}

def stopAt (H s M B X i U : Term n) : Form n :=
  .and (readF (radix s H) X i U) (.and (column H s U) (edge H s M B U))

def visit (H s M B X i : Term n) : Form n :=
  .ex (stopAt H.lift s.lift M.lift B.lift X.lift i.lift (var 0))

def linkAt (H s M P X i U V : Term n) : Form n :=
  .and (readF (radix s H) X i U)
    (.and (readF (radix s H) X (Laver.Arith.next i) V) (moved H s M P U V))

def follow (H s M P X i U : Term n) : Form n :=
  .ex (linkAt H.lift s.lift M.lift P.lift X.lift i.lift U.lift (var 0))

def link (H s M P X i : Term n) : Form n :=
  .ex (follow H.lift s.lift M.lift P.lift X.lift i.lift (var 0))

theorem usableEq (len H s M B X : Term n) :
    usable len H s M B X =
      below (Laver.Arith.next len) (visit H.lift s.lift M.lift B.lift X.lift (var 0)) := rfl

theorem chainEq (len H s M P X : Term n) :
    chain len H s M P X = below len (link H.lift s.lift M.lift P.lift X.lift (var 0)) := rfl

theorem columnSub (H s U : Term n) (σ : Laver.Arith.Sub n m) :
    (column H s U).sub σ = column (H.sub σ) (s.sub σ) (U.sub σ) := by
  rw [columnEq, columnEq]
  simp only [below, Form.sub, pairSub, Term.sub, upTerm] <;> rfl

theorem movedSub (H s M P U V : Term n) (σ : Laver.Arith.Sub n m) :
    (moved H s M P U V).sub σ = moved (H.sub σ) (s.sub σ) (M.sub σ)
      (P.sub σ) (U.sub σ) (V.sub σ) := by
  simp only [moved, Form.and, Form.sub, edgeSub, below, hitSub,
    Laver.Arith.next, Term.sub, upTerm] <;> rfl

theorem stopAtSub (H s M B X i U : Term n) (σ : Laver.Arith.Sub n m) :
    (stopAt H s M B X i U).sub σ = stopAt (H.sub σ) (s.sub σ) (M.sub σ)
      (B.sub σ) (X.sub σ) (i.sub σ) (U.sub σ) := by
  simp only [stopAt, Form.and, Form.sub, readSub, columnSub, edgeSub,
    radix, Laver.Arith.next, Term.sub]

theorem visitSub (H s M B X i : Term n) (σ : Laver.Arith.Sub n m) :
    (visit H s M B X i).sub σ = visit (H.sub σ) (s.sub σ) (M.sub σ)
      (B.sub σ) (X.sub σ) (i.sub σ) := by
  simp only [visit, Form.ex, Form.sub, stopAtSub, Term.sub, upTerm] <;> rfl

theorem linkAtSub (H s M P X i U V : Term n) (σ : Laver.Arith.Sub n m) :
    (linkAt H s M P X i U V).sub σ = linkAt (H.sub σ) (s.sub σ) (M.sub σ)
      (P.sub σ) (X.sub σ) (i.sub σ) (U.sub σ) (V.sub σ) := by
  simp only [linkAt, Form.and, Form.sub, readSub, movedSub, radix,
    Laver.Arith.next, Term.sub]

theorem followSub (H s M P X i U : Term n) (σ : Laver.Arith.Sub n m) :
    (follow H s M P X i U).sub σ = follow (H.sub σ) (s.sub σ) (M.sub σ)
      (P.sub σ) (X.sub σ) (i.sub σ) (U.sub σ) := by
  simp only [follow, Form.ex, Form.sub, linkAtSub, Term.sub, upTerm] <;> rfl

theorem linkSub (H s M P X i : Term n) (σ : Laver.Arith.Sub n m) :
    (link H s M P X i).sub σ = link (H.sub σ) (s.sub σ) (M.sub σ)
      (P.sub σ) (X.sub σ) (i.sub σ) := by
  simp only [link, Form.ex, Form.sub, followSub, Term.sub, upTerm] <;> rfl

theorem usableSub (len H s M B X : Term n) (σ : Laver.Arith.Sub n m) :
    (usable len H s M B X).sub σ = usable (len.sub σ) (H.sub σ) (s.sub σ)
      (M.sub σ) (B.sub σ) (X.sub σ) := by
  rw [usableEq, usableEq]
  simp only [below, Form.sub, visitSub, upTerm, Term.sub, Laver.Arith.next] <;> rfl

theorem chainSub (len H s M P X : Term n) (σ : Laver.Arith.Sub n m) :
    (chain len H s M P X).sub σ = chain (len.sub σ) (H.sub σ) (s.sub σ)
      (M.sub σ) (P.sub σ) (X.sub σ) := by
  rw [chainEq, chainEq]
  simp only [below, Form.sub, linkSub, upTerm, Term.sub] <;> rfl

def segment (len H s M B P T X U : Term n) : Form n :=
  .and (.lt X (pow (radix s H) (Laver.Arith.next len)))
    (.and (readF (radix s H) X len U) (.and (readF (radix s H) X (num 0) T)
      (.and (usable len H s M B X) (chain len H s M P X))))

def ends (len H s M B P T U : Term n) : Form n :=
  .ex (segment len.lift H.lift s.lift M.lift B.lift P.lift T.lift (var 0) U.lift)

theorem segmentSub (len H s M B P T X U : Term n) (σ : Laver.Arith.Sub n m) :
    (segment len H s M B P T X U).sub σ =
      segment (len.sub σ) (H.sub σ) (s.sub σ) (M.sub σ) (B.sub σ) (P.sub σ)
        (T.sub σ) (X.sub σ) (U.sub σ) := by
  simp only [segment, Form.and, Form.sub, readSub, usableSub, chainSub,
    radix, Laver.Arith.next, Term.sub]

theorem endsSub (len H s M B P T U : Term n) (σ : Laver.Arith.Sub n m) :
    (ends len H s M B P T U).sub σ = ends (len.sub σ) (H.sub σ) (s.sub σ)
      (M.sub σ) (B.sub σ) (P.sub σ) (T.sub σ) (U.sub σ) := by
  simp only [ends, Form.ex, Form.sub, segmentSub, Term.sub, upTerm] <;> rfl

theorem putVisit (h : Proof Γ (stopAt H s M B X i U)) :
    Proof Γ (visit H s M B X i) := by
  apply Proof.exI U
  simp only [Form.inst, stopAtSub, Term.sub, unplug]
  exact h

theorem putLink (h : Proof Γ (linkAt H s M P X i U V)) :
    Proof Γ (link H s M P X i) := by
  apply Proof.exI U
  simp only [Form.inst, followSub, Term.sub, unplug]
  apply Proof.exI V
  simp only [Form.inst, linkAtSub, Term.sub, unplug]
  exact h

theorem putEnds (h : Proof Γ (segment len H s M B P T X U)) :
    Proof Γ (ends len H s M B P T U) := by
  apply Proof.exI X
  simp only [Form.inst, segmentSub, Term.sub, unplug]
  exact h

def extend (H s X len V : Term n) : Term n :=
  Block.append (radix s H) X (Laver.Arith.next len) V

theorem keepVisit (hs : Proof Γ (.lt (num 0) s))
    (lt : Proof Γ (.lt i (Laver.Arith.next len))) (h : Proof Γ (visit H s M B X i))
    (V : Term n) : Proof Γ (visit H s M B (extend H s X len V) i) := by
  let p := stopAt H.lift s.lift M.lift B.lift X.lift i.lift (var 0)
  have k := Proof.here p (raiseCtx Γ)
  have hd := posPow ((shiftLess hs).more p) (Laver.Arith.next H.lift)
  have r := preserveRead hd k.fst ((shiftLess lt).more p) V.lift
  exact withWitness (p := p) h (.pair r k.snd)

theorem keepUsable (hs : Proof Γ (.lt (num 0) s))
    (h : Proof Γ (usable len H s M B X)) (V : Term n) :
    Proof Γ (usable len H s M B (extend H s X len V)) := by
  rw [usableEq] at h ⊢
  let b := Form.lt (var 0) (Laver.Arith.next len.lift)
  have k := (h.fresh.more b).mp (Proof.here b _)
  exact .gen (.intro (keepVisit (len := len.lift) ((shiftLess hs).more b)
    (Proof.here b _) k V.lift))

theorem keepLink (hs : Proof Γ (.lt (num 0) s)) (lt : Proof Γ (.lt i len))
    (h : Proof Γ (link H s M P X i)) (V : Term n) :
    Proof Γ (link H s M P (extend H s X len V) i) := by
  let p := follow H.lift s.lift M.lift P.lift X.lift i.lift (var 0)
  let q := linkAt H.lift.lift s.lift.lift M.lift.lift P.lift.lift X.lift.lift
    i.lift.lift (var 1) (var 0)
  have k := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  have hd := posPow ((shiftLess ((shiftLess hs).more p)).more q) (Laver.Arith.next H.lift.lift)
  have hi := (shiftLess ((shiftLess lt).more p)).more q
  have l := preserveRead hd k.fst (ltTrans hi (selfNext _)) V.lift.lift
  have r := preserveRead hd k.snd.fst ((bothSucc _ _).closed.mp hi) V.lift.lift
  apply withWitness (p := p) h
  apply withWitness (p := q) (Proof.here p (raiseCtx Γ))
  exact .pair l (.pair r k.snd.snd)

theorem keepChain (hs : Proof Γ (.lt (num 0) s))
    (h : Proof Γ (chain len H s M P X)) (V : Term n) :
    Proof Γ (chain len H s M P (extend H s X len V)) := by
  rw [chainEq] at h ⊢
  let b := Form.lt (var 0) len.lift
  have k := (h.fresh.more b).mp (Proof.here b _)
  exact .gen (.intro (keepLink ((shiftLess hs).more b) (Proof.here b _) k V.lift))

theorem seed (hs : Proof Γ (.lt (num 0) s)) (b : Proof Γ (.lt T (radix s H)))
    (g : Proof Γ (column H s T)) (e : Proof Γ (edge H s M B T)) (P : Term n) :
    Proof Γ (ends (num 0) H s M B P T T) := by
  have hd := posPow hs (Laver.Arith.next H)
  have z := posPow hd (num 0)
  have r := readAppended hd z b
  refine putEnds (X := Block.append (radix s H) (num 0) (num 0) T)
    (.pair (appendBound z b) (.pair r (.pair r (.pair ?_ ?_))))
  · rw [usableEq]
    refine Path.nextBelow (num 0) _ (Path.noHops _) ?_
    simp only [Form.inst, visitSub, Term.sub, unplug]
    exact putVisit (U := T) (.pair r (.pair g e))
  · rw [chainEq]
    exact Path.noHops _

theorem appendSegment (hs : Proof Γ (.lt (num 0) s))
    (h : Proof Γ (segment len H s M B P T X U)) (b : Proof Γ (.lt V (radix s H)))
    (g : Proof Γ (column H s V)) (e : Proof Γ (edge H s M B V))
    (a : Proof Γ (moved H s M P U V)) :
    Proof Γ (segment (Laver.Arith.next len) H s M B P T (extend H s X len V) V) := by
  have hd := posPow hs (Laver.Arith.next H)
  have r := readAppended hd h.fst b
  have l := preserveRead hd h.snd.fst (selfNext len) V
  have first := preserveRead hd h.snd.snd.fst (Exact.zeroBound len) V
  have good := keepUsable hs h.snd.snd.snd.fst V
  have path := keepChain hs h.snd.snd.snd.snd V
  refine .pair (appendBound h.fst b) (.pair r (.pair first (.pair ?_ ?_)))
  · rw [usableEq] at good ⊢
    refine Path.nextBelow (Laver.Arith.next len) _ good ?_
    simp only [Form.inst, visitSub, Term.sub, unplug]
    exact putVisit (U := V) (.pair r (.pair g e))
  · rw [chainEq] at path ⊢
    refine Path.nextBelow len _ path ?_
    simp only [Form.inst, linkSub, Term.sub, unplug]
    exact putLink (U := U) (V := V) (.pair l (.pair r a))

theorem step (hs : Proof Γ (.lt (num 0) s))
    (h : Proof Γ (ends len H s M B P T U)) (b : Proof Γ (.lt V (radix s H)))
    (g : Proof Γ (column H s V)) (e : Proof Γ (edge H s M B V))
    (a : Proof Γ (moved H s M P U V)) :
    Proof Γ (ends (Laver.Arith.next len) H s M B P T V) := by
  let p := segment len.lift H.lift s.lift M.lift B.lift P.lift T.lift (var 0) U.lift
  have k := shiftProof a
  simp only [Form.lift, movedSub, shiftEq] at k
  apply Proof.exE (p := p) h
  simp only [Form.lift, endsSub, shiftEq, Laver.Arith.next, Term.sub]
  exact putEnds (appendSegment (X := var 0) ((shiftLess hs).more p) (Proof.here p _)
    ((shiftLess b).more p) ((shiftColumn g).more p) ((Exact.raiseEdge e).more p) (k.more p))

end LTF.D.Internal.PathPack
