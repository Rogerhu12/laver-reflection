import LTF.C.LimitInspect
import LTF.C.LimitIndex
import LTF.C.MapRestriction

/-! Specialize all three comparisons at the original embedding and
recover the limit clauses for the two stages used in the table. -/
namespace LTF.C.Hilbert.C2.Geometry.LimitProof
open LTF Formula LimitCodes
open Descent (edge)
open EntryCanon (query)
open LimitMotion (good)
open OpenB (read)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def test (f : Nat) := all 31 (all 32 (all 41 (all 42 (imp
  (conj (edge f 31 41) (edge f 32 42)) (observes 31 32 41 42)))))

private def onEdges : Rule assumptions (test 5) := by
  let e := conj (edge 5 31 41) (edge 5 32 42)
  let Γ := [e,assumptions]
  have h : Seq Γ assumptions := Seq.top.weak
  have a : Seq Γ e := Seq.top
  have t := (entryRule (Γ:=Γ)).inst 5 (by decide)
  have x : Seq Γ (iff (query 5 31 41) (edge 5 31 41)) :=
    (t.inst 31 (by decide)).inst 41 (by decide)
  have y : Seq Γ (iff (query 5 32 42) (edge 5 32 42)) :=
    (t.inst 32 (by decide)).inst 42 (by decide)
  have d := ((Seq.mp.liftTree transfer).mp h).mp
    (Seq.pair (x.second.mp a.first) (y.second.mp a.second))
  have u := Seq.gen 42 d.intro (fresh (by decide +kernel))
  have v := Seq.gen 41 u (fresh (by decide +kernel))
  have w := Seq.gen 32 v (fresh (by decide +kernel))
  exact (Seq.gen 31 w (fresh (by decide +kernel))).intro.proof

private def base := ((OpenB.elementary.change 5 86).change 3 84).change 4 85
private def full := read (B.EmbeddingFormula.elementary (86 : Fin 100) 84 85)
private def changeBase : Rule full base := FastAlpha.convert 256 full base (by decide +kernel)

private def useBase : Rule (conj base (conj (transitive 84) (transitive 85))) (test 86) := by
  let t := Tree.generalize 5 (Tree.generalize 3 (Tree.generalize 4 onEdges))
  have w : Seq [] (imp (conj base (conj (transitive 84) (transitive 85))) (test 86)) :=
    (((Seq.mp.liftTree t).inst 86 (by decide +kernel)).inst 84 (by decide +kernel)).inst
      85 (by decide +kernel)
  exact w.proof

private def higher : Rule (LowerStage.dataAt 83 85) (transitive 85) := by
  let g := Tree.generalize 82 (Tree.generalize 84 MapRestriction.trans)
  have v : Seq [LowerStage.dataAt 83 85] (imp (LowerStage.dataAt 83 85) (Endpoint.trans 85)) :=
    ((Seq.mp.liftTree g).inst 83 (by decide +kernel)).inst 85 (by decide +kernel)
  exact (Alpha.convert (v.mp Seq.top) (q:=transitive 85) (by decide)).intro.proof

def readTests : Rule seed (test 86) := by
  have h : Seq [seed] seed := Seq.top
  have a := h.second.first
  have l := (Seq.mp.liftTree MapRestriction.trans).mp (Seq.pair a.first a.second.second.second.second.first)
  have r := (Seq.mp.liftTree higher).mp (Seq.pair a.second.first a.second.second.second.second.second)
  have x : Seq [seed] (transitive 84) := Alpha.convert l (by decide)
  have e := (Seq.mp.liftTree changeBase).mp h.second.second.first
  exact ((Seq.mp.liftTree useBase).mp (Seq.pair e (Seq.pair x r))).intro.proof

private def empty : Rule (test 86) LimitMotion.emptyTransfer := by
  let Γ := [vacuous 16,edge 86 16 18,test 86]
  have h : Seq Γ (test 86) := Seq.top.weak.weak
  have e : Seq Γ (edge 86 16 18) := Seq.top.weak
  have k := (((((h.inst 16 (by decide)).inst 16 (by decide)).inst 18 (by decide)).inst
    18 (by decide)).mp (Seq.pair e e)).first
  have v : Seq Γ (all 51 (neg (mem 51 16))) :=
    Alpha.convert (Seq.top : Seq Γ (vacuous 16)) (by decide)
  have n : Seq Γ (all 51 (neg (mem 51 18))) := Seq.raa v.weak (k.second.weak.mp Seq.top)
  have u : Seq Γ (vacuous 18) := Alpha.convert n (by decide)
  have s := Seq.gen 18 u.intro.intro (fresh (by decide))
  exact (Seq.gen 16 s (fresh (by decide))).intro.proof

private def between : Rule (test 86) LimitMotion.betweenTransfer := by
  let Γ := [edge 86 20 20,edge 86 16 18,test 86]
  have h : Seq Γ (test 86) := Seq.top.weak.weak
  have e : Seq Γ (edge 86 16 18) := Seq.top.weak
  have w : Seq Γ (edge 86 20 20) := Seq.top
  have k := (((((h.inst 16 (by decide)).inst 20 (by decide)).inst 18 (by decide)).inst
    20 (by decide)).mp (Seq.pair e w)).second.second
  have v : Seq Γ (imp (LimitMotion.between 20 18) (LimitMotion.between 20 16)) :=
    Alpha.convert k.second (by decide)
  have t := Seq.gen 20 v.intro.intro (fresh (by decide))
  have s := Seq.gen 18 t (fresh (by decide))
  exact (Seq.gen 16 s (fresh (by decide))).intro.proof

private def preserve : Rule (test 86) LimitMotion.preserve := by
  let Γ := [good 14,edge 86 14 16,test 86]
  have h : Seq Γ (test 86) := Seq.top.weak.weak
  have e : Seq Γ (edge 86 14 16) := Seq.top.weak
  have a : Seq Γ (good 14) := Seq.top
  have k := ((((h.inst 14 (by decide)).inst 14 (by decide)).inst 16 (by decide)).inst
    16 (by decide)).mp (Seq.pair e e)
  have non : Seq Γ (has 14) := Alpha.convert a.first (by decide)
  have v : Seq Γ (neg (vacuous 16)) := Alpha.convert (k.first.first.mp non) (by decide)
  have r : Seq Γ (all 51 (imp (mem 51 14) (LimitCodes.between 14 51))) :=
    Alpha.convert a.second (by decide)
  have n : Seq Γ (neg (maximum 14)) := by
    let p := conj (mem 51 14) (neg (LimitCodes.between 14 51))
    have x : Seq (p::Γ) p := Seq.top
    have d := Seq.gen 51 (Seq.deny (r.spec.weak.mp x.first) x.second) (fresh (by decide))
    exact Seq.deny d.weak Seq.top
  have b : Seq Γ (neg (maximum 16)) := Seq.deny (k.second.first.second.weak.mp Seq.top) n.weak
  have t : Seq Γ (all 51 (imp (mem 51 16) (LimitCodes.between 16 51))) := by
    let Δ := neg (LimitCodes.between 16 51)::mem 51 16::Γ
    have d : Seq Δ (maximum 16) := Seq.witness 51 (Seq.pair Seq.top.weak Seq.top)
    exact Seq.gen 51 (Seq.intro (Seq.raa d b.weak.weak)) (fresh (by decide))
  have u : Seq Γ (good 16) := Alpha.convert (Seq.pair v t) (by decide)
  have s := Seq.gen 16 u.intro.intro (fresh (by decide))
  exact (Seq.gen 14 s (fresh (by decide))).intro.proof

def tests : Rule seed LimitMotion.tests := by
  have h : Seq [seed] (test 86) := ⟨readTests⟩
  have x := (Seq.mp.liftTree empty).mp h
  have y := (Seq.mp.liftTree between).mp h
  have z := (Seq.mp.liftTree preserve).mp h
  exact (Seq.pair (Seq.pair x y) z).intro.proof

def build : Rule seed limits := LimitIndex.build tests

#check build
#print axioms build
end LTF.C.Hilbert.C2.Geometry.LimitProof
