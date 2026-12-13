import LTF.D.MapWitness
import LTF.D.EdgeIntro

/-! The whole edge relation is transported by the same row on its two
columns. The strict gap uses the last source and first target hits. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var num)
open LTF.D.Internal.Supply (tableOK edge)
open LTF.D.Internal.Coordinates (transport edgeGap edgeWitnesses)
variable {n : Nat} {Γ : Context n} {H s M a U V U' V' x y t i x' y' t' : Term n}

private structure MapData (Γ : Context n) (H s M a U V U' V' : Term n) : Prop where
  levels : Proof Γ (allLevels n)
  table : Proof Γ (tableOK s M)
  small : Proof Γ (.lt a (two s))
  base : Proof Γ (edge H s M U V)
  left : Proof Γ (transport H s M a U U')
  right : Proof Γ (transport H s M a V V')

private theorem MapData.under (d : MapData Γ H s M a U V U' V') (p : Form (n+1)) :
    MapData (p :: raiseCtx Γ) H.lift s.lift M.lift a.lift U.lift V.lift U'.lift V'.lift :=
  ⟨(raiseLevels d.levels).more p, (Path.raiseOK d.table).more p, (shiftLess d.small).more p,
    (raiseEdge d.base).more p, (raiseTransport d.left).more p, (raiseTransport d.right).more p⟩

private def point (s M a U V i x y : Term n) :=
  Form.and (readF s U i x) (.and (readF s V i y) (actionF s M a x y))

private theorem raisePoint (h : Proof Γ (point s M a U V i x y)) :
    Proof (raiseCtx Γ) (point s.lift M.lift a.lift U.lift V.lift i.lift x.lift y.lift) :=
  .pair (shiftRead h.fst) (.pair (shiftRead h.snd.fst) (raiseAction h.snd.snd))

private theorem mapThree (d : MapData Γ H s M a U V U' V')
    (l : Proof Γ (point s M a U U' (num 0) x x'))
    (r : Proof Γ (point s M a U U' H y y'))
    (k : Proof Γ (point s M a V V' (num 0) t t')) :
    Proof Γ (edge H s M U' V') := by
  have g := edgeGap d.base r.fst k.fst
  have b := actionStrict d.levels d.table d.small g r.snd.snd k.snd.snd
  have w := mapFamily d.levels d.table d.small l.snd.snd d.left d.right
    (edgeWitnesses d.base l.fst)
  exact putEdge l.snd.fst r.snd.fst k.snd.fst b w

private theorem mapTwo (d : MapData Γ H s M a U V U' V')
    (l : Proof Γ (point s M a U U' (num 0) x x'))
    (r : Proof Γ (point s M a U U' H y y')) : Proof Γ (edge H s M U' V') := by
  let p := point s.lift.lift M.lift.lift a.lift.lift V.lift.lift V'.lift.lift
    (num 0) (var 1) (var 0)
  let q := Form.ex p
  apply Proof.exE (p := q) (hitAt d.right (zeroBound H))
  rw [edgeLift]
  apply Proof.exE (p := p) (Proof.here q (raiseCtx Γ))
  rw [edgeLift]
  exact mapThree (t := var 1) (t' := var 0) ((d.under q).under p)
    ((raisePoint ((raisePoint l).more q)).more p)
    ((raisePoint ((raisePoint r).more q)).more p) (Proof.here p _)

private theorem mapOne (d : MapData Γ H s M a U V U' V')
    (l : Proof Γ (point s M a U U' (num 0) x x')) : Proof Γ (edge H s M U' V') := by
  let p := point s.lift.lift M.lift.lift a.lift.lift U.lift.lift U'.lift.lift
    H.lift.lift (var 1) (var 0)
  let q := Form.ex p
  apply Proof.exE (p := q) (hitAt d.left (selfNext H))
  rw [edgeLift]
  apply Proof.exE (p := p) (Proof.here q (raiseCtx Γ))
  rw [edgeLift]
  exact mapTwo (y := var 1) (y' := var 0) ((d.under q).under p)
    ((raisePoint ((raisePoint l).more q)).more p) (Proof.here p _)

theorem mapEdge (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (e : Proof Γ (edge H s M U V))
    (l : Proof Γ (transport H s M a U U')) (r : Proof Γ (transport H s M a V V')) :
    Proof Γ (edge H s M U' V') := by
  let p := point s.lift.lift M.lift.lift a.lift.lift U.lift.lift U'.lift.lift
    (num 0) (var 1) (var 0)
  let q := Form.ex p
  have d : MapData Γ H s M a U V U' V' := ⟨levels,f,ha,e,l,r⟩
  apply Proof.exE (p := q) (hitAt l (zeroBound H))
  rw [edgeLift]
  apply Proof.exE (p := p) (Proof.here q (raiseCtx Γ))
  rw [edgeLift]
  exact mapOne (x := var 1) (x' := var 0) ((d.under q).under p) (Proof.here p _)

end LTF.D.Internal.Exact
