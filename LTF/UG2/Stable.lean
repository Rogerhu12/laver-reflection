import LTF.UG2.LowerLevels

/-! G18. The two limit stages have the same three closure properties.
Only the graph witnessing the rank and the limit axioms are used here. -/
namespace LTF.UG2.Stable
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Geometry (layered valid)
open Height (tests inSquare cell)
open RankRule (H D G)
open OpenB (low domainStage)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def pairs (u : Nat) := tests u (all 79 (imp (Lift.ordered 79 15 16) (mem 79 u)))
private def subsets (u : Nat) :=
  all 75 (imp (mem 75 u) (all 77 (imp (all 76 (imp (mem 76 77) (mem 76 75))) (mem 77 u))))

def closed (u : Nat) := conj (Endpoint.trans u) (conj (pairs u) (subsets u))

private def base := conj low domainStage

private def trans : Rule base (Endpoint.trans 3) := by
  have h : Seq [base] base := Seq.top
  have t : Seq [base] (Endpoint.trans 1) := Alpha.convert h.first.first.first (by decide +kernel)
  have s := (Seq.mp.liftTree Square.bareGraph).mp h.second
  have g : Seq [base] (Endpoint.atTop 1 3 D G) :=
    (((Seq.mp.liftTree Endpoint.both).inst 1 (by decide +kernel)).inst 3 (by decide +kernel)).spec.inst G
      (by decide +kernel)
  have a : Seq [base] (Endpoint.trans 3) := by
    apply Seq.obtainEx s _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let p := Square.smallGraph 1 3 D G
    have k : Seq [p,ex G p,base] p := Seq.top
    exact ((((g.mp t).weak.weak).mp k.first).mp k.second.second.first).mp k.second.second.second
  exact a.intro.proof

private def preserve : Rule RankCover.input (conj (pairs 31) (subsets 31)) := by
  let p := RankCover.input
  have h : Seq [p] p := Seq.top
  have k : Seq [p] (subsets 31) := Alpha.convert
    ((Seq.mp.liftTree LevelSubset.derive).mp (Seq.pair h.first.first h.first.second.first))
    (by decide +kernel)
  have q : Seq [p] (tests 31 (cell 31)) :=
    Alpha.convert ((Seq.mp.liftTree Square.pairs).mp h) (by decide +kernel)
  have m : Seq [p] (imp (cell 31) (all 123 (imp (Height.pairAt 123) (mem 123 31)))) :=
    (Seq.mp.liftTree (.generalize 30 Square.located)).inst 31 (by decide +kernel)
  have d : Seq [inSquare 31,p] (all 123 (imp (Height.pairAt 123) (mem 123 31))) :=
    m.weak.mp (q.spec.spec.weak.mp Seq.top)
  have a : Seq [p] (pairs 31) := Alpha.convert
    (Seq.gen 15 (Seq.gen 16 d.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))) (by decide +kernel)
  exact (Seq.pair a k).intro.proof

def basic : Rule base (Stable.closed 3) := by
  let p := (RankCover.input.change 30 1).change 31 3
  have h : Seq [base] (ex H p) := ⟨Square.rankInput⟩
  have t : Seq [base] (Endpoint.trans 3) := ⟨trans⟩
  have d : Seq [p,base] (imp p (conj (pairs 3) (subsets 3))) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 31 preserve))).inst 1
      (by decide +kernel)).inst 3 (by decide +kernel)
  have v := Seq.obtainEx h (d.mp Seq.top) (fresh (by decide +kernel)) (by decide +kernel)
  exact (Seq.pair t v).intro.proof

def domain : Rule layered (Stable.closed Height.D) := by
  have q : Seq [] (imp Square.rankData (Stable.closed Height.D)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 basic))).inst 27
      (by decide +kernel)).inst Height.D (by decide +kernel)
  exact LTF.U1.cut Square.fromLayered q.proof

def target : Rule (valid 73 106) (Stable.closed 107) := by
  let v := valid 73 106
  let a := conj (OpenB.read (B.EmbeddingFormula.limit (106 : Fin 120)))
    (OpenB.read (B.EmbeddingFormula.rankStage (106 : Fin 120) 107))
  let b := (base.change 1 106).change 3 107
  have h : Seq [v] v := Seq.top
  have x : Seq [v] a := Seq.pair h.second.first h.second.second.first
  have m : Seq [v] b := (Seq.mp.liftTree (Alpha.sound 64 a b (by decide +kernel))).mp x
  have q : Seq [v] (imp b (Stable.closed 107)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 basic))).inst 106
      (by decide +kernel)).inst 107 (by decide +kernel)
  exact (q.mp m).intro.proof

end LTF.UG2.Stable