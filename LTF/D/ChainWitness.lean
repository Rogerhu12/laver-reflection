import LTF.D.EdgeIntro
import LTF.D.GuardChain

/-! Compose two prefix witnesses. The second witness fixes every
source digit in the prefix because the first edge separates the columns. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var num)
open LTF.D.Internal.Supply (tableOK column edge)
open LTF.D.Internal.Step (C datum findEntry)
open LTF.D.Internal.Coordinates (transport shiftColumn withWitness)
variable {n : Nat} {Γ : Context n} {H s M x y U V W a b r i : Term n}

structure TwoEdges (Γ : Context n) (H s M U V W : Term n) : Prop where
  levels : Proof Γ (allLevels n)
  table : Proof Γ (tableOK s M)
  left : Proof Γ (column H s U)
  mid : Proof Γ (column H s V)
  right : Proof Γ (column H s W)
  first : Proof Γ (edge H s M U V)
  last : Proof Γ (edge H s M V W)

theorem TwoEdges.under (d : TwoEdges Γ H s M U V W) (p : Form (n+1)) :
    TwoEdges (p :: raiseCtx Γ) H.lift s.lift M.lift U.lift V.lift W.lift :=
  ⟨(raiseLevels d.levels).more p, (Path.raiseOK d.table).more p,
    (shiftColumn d.left).more p, (shiftColumn d.mid).more p, (shiftColumn d.right).more p,
    (raiseEdge d.first).more p, (raiseEdge d.last).more p⟩

theorem chainWitness (d : TwoEdges Γ H s M U V W)
    (l : Proof Γ (readF s U (num 0) x)) (m : Proof Γ (readF s V (num 0) y))
    (hi : Proof Γ (.lt i H)) (h : Proof Γ (rowAt s M x U V i b))
    (k : Proof Γ (rowAt s M y V W i a)) (c : Proof Γ (C (two s) M a b r)) :
    Proof Γ (rowAt s M x U W i r) := by
  have lt := beforeEdge d.left d.mid d.first (zeroBound H) (zeroBound H) l m
  have z := fixedRead k.fst.snd lt
  have t := selfTransport d.left d.mid d.first m k.fst.snd hi
  have e := productBound d.table k.fst.fst h.fst.fst c
  have q := fixLift d.levels d.table k.fst.fst h.fst.fst e c z h.fst.snd
  have p : Proof Γ (transport i s M r U W) :=
    transferHits d.levels d.table k.fst.fst h.fst.fst c h.snd.fst t k.snd.fst
  have g := chainGuard d.levels d.table k.fst.fst h.fst.fst c d.mid d.right d.last hi
    h.snd.snd (hitAt k.snd.fst (selfNext i)) k.snd.snd
  exact .pair (.pair e q) (.pair p g)

theorem chainRows (d : TwoEdges Γ H s M U V W)
    (l : Proof Γ (readF s U (num 0) x)) (m : Proof Γ (readF s V (num 0) y))
    (hi : Proof Γ (.lt i H)) (h : Proof Γ (rowAt s M x U V i b))
    (k : Proof Γ (rowAt s M y V W i a)) : Proof Γ (hasRowAt s M x U W i) := by
  let p := datum (two s.lift) M.lift a.lift b.lift (var 0)
  apply withWitness (p := p) (findEntry d.table.snd.snd.snd d.table.snd.fst k.fst.fst h.fst.fst)
  exact chainWitness (d.under p) ((shiftRead l).more p) ((shiftRead m).more p)
    ((shiftLess hi).more p) ((raiseRowAt h).more p) ((raiseRowAt k).more p)
    (Proof.here p _).snd.fst

theorem chainAtIndex (d : TwoEdges Γ H s M U V W)
    (l : Proof Γ (readF s U (num 0) x)) (m : Proof Γ (readF s V (num 0) y))
    (hi : Proof Γ (.lt i H)) : Proof Γ (hasRowAt s M x U W i) := by
  let p := rowAt s.lift M.lift x.lift U.lift V.lift i.lift (var 0)
  let q := rowAt s.lift.lift M.lift.lift y.lift.lift V.lift.lift W.lift.lift i.lift.lift (var 0)
  apply Proof.exE (p := p) (useRowAt (Coordinates.edgeWitnesses d.first l) hi)
  rw [hasRowLift]
  have g := d.under p
  have z := (shiftRead m).more p
  have b := (shiftLess hi).more p
  apply Proof.exE (p := q) (useRowAt (Coordinates.edgeWitnesses g.last z) b)
  rw [hasRowLift]
  exact chainRows (a := var 0) (b := var 1) (g.under q)
    ((shiftRead ((shiftRead l).more p)).more q) ((shiftRead z).more q) ((shiftLess b).more q)
    ((raiseRowAt (Proof.here p (raiseCtx Γ))).more q) (Proof.here q _)

theorem chainFamily (d : TwoEdges Γ H s M U V W)
    (l : Proof Γ (readF s U (num 0) x)) (m : Proof Γ (readF s V (num 0) y)) :
    Proof Γ (witnessesF H s M x U W) := by
  rw [rowsEq]
  let p := Form.lt (var 0) H.lift
  exact .gen (.intro (chainAtIndex (d.under p) ((shiftRead l).more p)
    ((shiftRead m).more p) (Proof.here p _)))

end LTF.D.Internal.Exact
