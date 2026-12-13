import LTF.C.GeometryRestriction
import LTF.C.DiagonalLookup

/-! Remove both domain guards in the diagonal equivalence. The edge on
the output is bounded by cleanliness. A positive test on a segment is
bounded by its own rank, even before one knows the output edge. -/
namespace LTF.C.Hilbert.C2.Geometry
open Formula
open Stage (g elt mul)
open Descent (edge)
open CommonRank (law pieceAt acts)
open Right (L F)
open Diagonal (block hit)
open Height (D describes)
open IdentityDiagonal (rankData)
set_option maxRecDepth 8192

private theorem freshAction {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def found := conj (mem 17 31)
  (conj (conj (pieceAt 13 31 32) (edge F 32 33)) (edge 33 17 17))
private def rights := conj rankData (conj (elt 13) (conj rows cutsLaw))
private def coded := block (hit 17)

private def expose : Rule rights (imp coded (conj (mem 17 D) (block found))) := by
  let Γ := [hit 17,rights]
  have r : Seq Γ rights := Seq.top.weak
  have h : Seq Γ (hit 17) := Seq.top
  have p := ((Seq.mp.liftTree segPiece).mp r.second.second.second).mp h.second.first.first
  have m := (((Seq.mp.liftTree insideLevel).mp r.first).mp p).mp h.first
  have d : Seq Γ found := Seq.pair h.first (Seq.pair (Seq.pair p h.second.first.second) h.second.second)
  have x := Seq.pair m (Seq.witness 31 (Seq.witness 32 (Seq.witness 33 d)))
  exact (Height.unpack [31,32,33] x (by decide +kernel)).intro.intro.proof

private def insertHit : Rule rights (imp (block found) coded) := by
  let Γ := [found,rights]
  have r : Seq Γ rights := Seq.top.weak
  have h : Seq Γ found := Seq.top
  have p := (((Seq.mp.liftTree pieceSeg).mp r.second.second).mp r.second.first).mp h.second.first.first
  have d : Seq Γ (hit 17) := Seq.pair h.first (Seq.pair (Seq.pair p h.second.first.second) h.second.second)
  have x := Seq.witness 31 (Seq.witness 32 (Seq.witness 33 d))
  exact (Height.unpack [31,32,33] x (by decide +kernel)).intro.intro.proof

private def test17 : Rule rankData (imp (describes D g F) (imp (acts g 13 112)
    (imp (mem 17 D) (iff (edge 112 17 17) (block found))))) := by
  let d := Tree.generalize 115 (Tree.generalize 44 DiagonalLookup.test)
  have t : Seq [] (imp rankData (imp (describes D g F) (imp (acts g 13 112)
      (imp (mem 17 D) (iff (edge 112 17 17) (block found)))))) :=
    ((Seq.mp.liftTree d).inst 13 (by decide +kernel)).inst 17 (by decide +kernel)
  exact t.proof

private def readDiagonal : Rule rights (imp (describes D g F) (imp (acts g 13 112)
    (iff (edge 112 17 17) coded))) := by
  let Γ := [acts g 13 112,describes D g F,rights]
  have a : Seq Γ (acts g 13 112) := Seq.top
  have r : Seq Γ rights := Seq.top.weak.weak
  have b : Seq Γ (imp (Height.clean 112) (imp (edge 112 17 17) (mem 17 D))) :=
    (Seq.mp.liftTree (Tree.generalize 32 diagonalBound)).inst 112 (by decide)
  have d := (((Seq.mp.liftTree test17).mp r.first).mp Seq.top.weak).mp a
  have f : Seq (edge 112 17 17::Γ) coded := by
    have k := (b.mp a.first).weak.mp Seq.top
    exact ((Seq.mp.liftTree insertHit).mp r.weak).mp ((d.weak.mp k).first.mp Seq.top)
  have v : Seq (coded::Γ) (edge 112 17 17) := by
    have k := ((Seq.mp.liftTree expose).mp r.weak).mp Seq.top
    exact (d.weak.mp k.first).second.mp k.second
  exact (Seq.pair f.intro v.intro).intro.intro.intro.proof

private def sourceData := conj rankData (conj (describes D g F)
  (conj (elt g) (conj Stage.row (conj law (conj rows cutsLaw)))))

private def atOutput : Rule sourceData (imp (edge L 13 112) (iff (edge 112 17 17) coded)) := by
  let Γ := [edge L 13 112,sourceData]
  have h : Seq Γ sourceData := Seq.top.weak
  have a := h.second.second
  have f : Seq Γ (imp (edge L 13 112) (conj (elt 13) (mul g 13 112))) :=
    (a.second.first.inst 13 (by decide)).inst 112 (by decide)
  have k := f.mp Seq.top
  have u : Seq Γ (imp (conj (elt g) (elt 13))
      (all 112 (iff (mul g 13 112) (acts g 13 112)))) :=
    (a.second.second.first.inst g (by decide +kernel)).inst 13 (by decide +kernel)
  have v := ((u.mp (Seq.pair a.first k.first)).spec).first.mp k.second
  have r : Seq Γ rights := Seq.pair h.first (Seq.pair k.first a.second.second.second)
  exact ((((Seq.mp.liftTree readDiagonal).mp r).mp h.second.first).mp v).intro.intro.proof

private def projectAction : Rule sourceData Diagonal.action := by
  have t : Seq [sourceData] (imp (edge L 13 15) (Diagonal.agreeAt 17)) :=
    ((Seq.mp.liftTree (Δ:=[sourceData]) (Tree.generalize 112 atOutput)).inst 15 (by decide +kernel)).mp Seq.top
  have v := Seq.gen 17 (t.weak.mp (Seq.top : Seq [edge L 13 15,sourceData] (edge L 13 15))) (freshAction (by decide +kernel))
  have u := Seq.gen 15 v.intro (freshAction (by decide +kernel))
  exact (Seq.gen 13 u (freshAction (by decide +kernel))).intro.proof

def action (generator : Rule carrierData (elt g)) : Rule system Diagonal.action := by
  have h : Seq [system] system := Seq.top
  have t : Seq [system] ticket := h.first.first.first.first
  have c := t.first.first.first
  have a := (Seq.mp.liftTree rank).mp c
  have r := (Seq.mp.liftTree row).mp h.first.first
  have e := (Seq.mp.liftTree generator).mp c
  have d := c.second.second.second.second.second.second
  have z : Seq [system] sourceData :=
    Seq.pair a (Seq.pair d (Seq.pair e (Seq.pair r (Seq.pair t.first.first.second h.second))))
  exact ((Seq.mp.liftTree projectAction).mp z).intro.proof

#check action
#print axioms action
end LTF.C.Hilbert.C2.Geometry
