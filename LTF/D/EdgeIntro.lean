import LTF.D.WitnessRows
import LTF.D.ColumnOrder
import LTF.D.Allocate

/-! The endpoint readings in an edge are part of its PA formula.
Give introduction and lifting rules without fixing the length. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var num)
open LTF.D.Internal.Block (readSub)
open LTF.D.Internal.Supply (edge column)
open LTF.D.Internal.Coordinates (edgeRest edgeBody front familySub shiftColumn transport
  readAt)
variable {n m : Nat} {Γ : Context n} {H s M U V a b y i q : Term n}

theorem frontSub (s V b : Term n) (σ : Laver.Arith.Sub n m) :
    (front s V b).sub σ = front (s.sub σ) (V.sub σ) (b.sub σ) := by
  simp only [front, Form.and, Form.ex, Form.sub, readSub, Term.sub, upTerm] <;> rfl

theorem edgeBodySub (H s M U V a b : Term n) (σ : Laver.Arith.Sub n m) :
    (edgeBody H s M U V a b).sub σ =
    edgeBody (H.sub σ) (s.sub σ) (M.sub σ) (U.sub σ) (V.sub σ) (a.sub σ) (b.sub σ) := by
  simp only [edgeBody, Form.and, Form.sub, readSub, frontSub, familySub, Term.sub]

theorem edgeRestSub (H s M U V a : Term n) (σ : Laver.Arith.Sub n m) :
    (edgeRest H s M U V a).sub σ =
    edgeRest (H.sub σ) (s.sub σ) (M.sub σ) (U.sub σ) (V.sub σ) (a.sub σ) := by
  simp only [edgeRest, Form.ex, Form.sub, edgeBodySub, upTerm, Term.sub] <;> rfl

theorem edgeLift (H s M U V : Term n) :
    (edge H s M U V).lift = edge H.lift s.lift M.lift U.lift V.lift := by
  simp only [Form.lift, Coordinates.edgeSub, shiftEq]

theorem raiseEdge (h : Proof Γ (edge H s M U V)) :
    Proof (raiseCtx Γ) (edge H.lift s.lift M.lift U.lift V.lift) := by
  have k := shiftProof h
  rw [edgeLift] at k
  exact k

theorem putEdge (l : Proof Γ (readF s U (num 0) a)) (r : Proof Γ (readF s U H b))
    (t : Proof Γ (readF s V (num 0) y)) (g : Proof Γ (.lt b y))
    (w : Proof Γ (witnessesF H s M a U V)) : Proof Γ (edge H s M U V) := by
  change Proof Γ (.ex (edgeRest H.lift s.lift M.lift U.lift V.lift (var 0)))
  apply Proof.exI a
  simp only [Form.inst, edgeRestSub, Term.sub, unplug]
  apply Proof.exI b
  simp only [Form.inst, edgeBodySub, Term.sub, unplug]
  refine .pair l (.pair r (.pair ?_ w))
  apply Proof.exI y
  simp only [Form.inst, Form.and, Form.sub, readSub, Term.sub, unplug]
  exact .pair t g

theorem zeroBound (H : Term n) : Proof Γ (.lt (num 0) (Laver.Arith.next H)) :=
  Step.positiveSucc H

theorem selfHitBelow (u : Proof Γ (column H s U)) (v : Proof Γ (column H s V))
    (e : Proof Γ (edge H s M U V)) (t : Proof Γ (readF s V (num 0) y))
    (k : Proof Γ (fixesF s M q y)) (hi : Proof Γ (.lt i H)) :
    Proof Γ (hitF s M q U U i) := by
  let p := readF s.lift U.lift i.lift (var 0)
  apply Proof.exE (p := p) (readAt u hi)
  rw [hitLift]
  have l := Proof.here p (raiseCtx Γ)
  have b := beforeEdge ((shiftColumn u).more p) ((shiftColumn v).more p)
    ((raiseEdge e).more p) ((shiftLess (ltTrans hi (selfNext H))).more p)
    (zeroBound _) l ((shiftRead t).more p)
  exact putHit l l (fixedRead ((raiseFixes k).more p) b)

theorem selfTransport (u : Proof Γ (column H s U)) (v : Proof Γ (column H s V))
    (e : Proof Γ (edge H s M U V)) (t : Proof Γ (readF s V (num 0) y))
    (k : Proof Γ (fixesF s M q y)) (hi : Proof Γ (.lt i H)) :
    Proof Γ (transport i s M q U U) := by
  let p := Form.lt (var 0) (Laver.Arith.next i.lift)
  have j := ((ltLast (var 0) i.lift H.lift).closed.mp (Proof.here p (raiseCtx Γ))).mp
    ((shiftLess hi).more p)
  exact .gen (.intro (selfHitBelow ((shiftColumn u).more p) ((shiftColumn v).more p)
    ((raiseEdge e).more p) ((shiftRead t).more p) ((raiseFixes k).more p) j))

end LTF.D.Internal.Exact
