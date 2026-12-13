import LTF.C.Overlap

/-! Apply the three-parameter comparison to the two windows supplied
by interpolation and by an arbitrary lookup in the coordinate graph. -/
namespace LTF.C.Hilbert.C2.Geometry.Overlap
open Formula
open Descent (edge)
open Height (D F B gamma pool cell inSquare i)
open CommonRank (piece pieceAt layer)
open IdentityDiagonal (rankData)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def incPair : Rule (sub 126 129) (imp (inSquare 126) (inSquare 129)) := by
  let Γ := [inSquare 126, sub 126 129]
  have t : Seq Γ (sub 126 129) := Seq.top.weak
  have u : Seq Γ (inSquare 126) := Seq.top
  exact (Seq.pair ((t.inst 15 (by decide)).mp u.first)
    ((t.inst 16 (by decide)).mp u.second)).intro.intro.proof

private def large := conj (layer 116 117) (conj (edge F 116 i) (mem gamma i))
private def small := conj (layer 128 126) (inSquare 126)
private def situation := conj large (conj small (inSquare D))
private def rooms := conj (mem 126 D) (mem 117 D)
private def atLayers : Rule rankData (imp situation rooms) := by
  let Γ := [situation,rankData]
  have h : Seq Γ rankData := Seq.top.weak
  have s : Seq Γ situation := Seq.top
  have k := ((Seq.mp.liftTree RankStages.derive).mp h).second.first
  have v : Seq Γ (imp (CommonRank.level 117) (mem 117 D)) := k.inst 117 (by decide +kernel)
  have w : Seq Γ (CommonRank.level 117) := by
    let a := all 128 (neg (layer 128 117))
    have u : Seq (a::Γ) a := Seq.top
    exact Seq.deny s.first.first.weak (u.inst 116 (by decide +kernel))
  exact (Seq.pair (k.spec.mp (Seq.witness 128 s.second.first.first)) (v.mp w)).intro.intro.proof

private def pairImages : Rule stages (imp rooms (imp situation (ex 129 (ex 127 windows)))) := by
  let Γ := [situation,rooms,stages]
  have h : Seq Γ stages := Seq.top.weak.weak
  have m : Seq Γ rooms := Seq.top.weak
  have s : Seq Γ situation := Seq.top
  have v : Seq Γ (imp (layer 116 117) (ex 129 (expands 116 117 129))) :=
    (h.inst 116 (by decide +kernel)).inst 117 (by decide +kernel)
  have w : Seq Γ (ex 127 (expands 116 117 127)) :=
    Alpha.convert (v.mp s.first.first) (by decide)
  have d : Seq Γ (ex 129 (ex 127 windows)) := by
    apply Seq.obtainEx (h.spec.spec.mp s.second.first.first) _ (fresh (by decide +kernel)) (by decide)
    let p := expands 128 126 129
    have x : Seq (p::Γ) p := Seq.top
    have z := ((Seq.mp.liftTree incPair).mp x.second.first).mp s.second.first.second.weak
    apply Seq.obtainEx w.weak _ (fresh (by decide +kernel)) (by decide)
    let Δ := expands 116 117 127::p::Γ
    have y : Seq Δ (expands 116 117 127) := Seq.top
    have j : Seq Δ (imp (edge F 116 i) (imp (mem gamma i) (sub D 127))) :=
      y.second.second.inst i (by decide)
    have g := (j.mp s.first.second.first.weak.weak).mp s.first.second.second.weak.weak
    have u : Seq Δ (imp (sub D 127) (imp (inSquare D) (inSquare 127))) :=
      ((Seq.mp.liftTree (Tree.generalize 126 (Tree.generalize 129 incPair))).inst D
        (by decide)).inst 127 (by decide)
    exact Seq.witness 129 (Seq.witness 127
      (Seq.pair (Seq.pair (Seq.pair m.first.weak.weak x.first.weak) z.weak)
        (Seq.pair (Seq.pair m.second.weak.weak y.first) ((u.mp g).mp s.second.second.weak.weak))))
  exact d.intro.intro.intro.proof

private def edges := conj (edge F 118 B) (edge F 17 18)
private def mapped : Rule rankData (imp rooms (imp both (imp edges outputs))) := by
  let Γ := [edges,both,rooms,rankData]
  have h : Seq Γ rankData := Seq.top.weak.weak.weak
  have m : Seq Γ rooms := Seq.top.weak.weak
  have a : Seq Γ both := Seq.top.weak
  have e : Seq Γ edges := Seq.top
  let t := Tree.generalize 126 (Tree.generalize 125 CoordinateSet.bounded)
  have f : Seq Γ (imp rankData (imp (mem 117 D) (imp (piece 115 117 118) (mem 118 D)))) :=
    ((Seq.mp.liftTree t).inst 117 (by decide +kernel)).inst 118 (by decide +kernel)
  have g : Seq Γ (imp rankData (imp (mem 126 D) (imp (piece 115 126 17) (mem 17 D)))) :=
    (Seq.mp.liftTree (Tree.generalize 125 CoordinateSet.bounded)).inst 17 (by decide +kernel)
  have l := ((f.mp h).mp m.second).mp a.first
  have r := ((g.mp h).mp m.first).mp a.second
  exact (Seq.pair (Seq.pair l e.first) (Seq.pair r e.second)).intro.intro.intro.intro.proof

private def entry := conj rankData (conj stages bounded)
private def test := iff (cell B) (cell 18)
private def point : Rule entry (imp situation (imp both (imp edges test))) := by
  let Γ := [edges,both,situation,entry]
  have h : Seq Γ entry := Seq.top.weak.weak.weak
  have d : Seq Γ situation := Seq.top.weak.weak
  have b : Seq Γ both := Seq.top.weak
  have r := ((Seq.mp.liftTree atLayers).mp h.first).mp d
  have m := ((((Seq.mp.liftTree mapped).mp h.first).mp r).mp b).mp (Seq.top : Seq Γ edges)
  have t := (((Seq.mp.liftTree pairImages).mp h.second.first).mp r).mp d
  have s := (((Seq.mp.liftTree compare).mp h.second.second).mp b).mp m
  have e : Seq (windows::Γ) test := s.weak.mp Seq.top
  exact ((Height.unpack [129,127] e (by decide +kernel)).intro.mp t).intro.intro.intro.intro.proof

private def source := conj (Stage.elt 115) (conj (CommonRank.coords 115)
    (conj (layer 116 117) (conj (piece 115 117 118)
      (conj (edge F 116 i) (edge F 118 B)))))
private def context := conj entry (mem gamma i)
private def localCtx := [Height.available,inSquare D,source,context]

private def onPiece : Seq (CommonRank.together 126::localCtx) test := by
  let Γ := CommonRank.together 126::localCtx
  have h : Seq Γ context := Seq.top.weak.weak.weak.weak
  have s : Seq Γ source := Seq.top.weak.weak.weak
  have v : Seq Γ (inSquare D) := Seq.top.weak.weak
  have a : Seq Γ Height.available := Seq.top.weak
  have u : Seq Γ (CommonRank.together 126) := Seq.top
  apply Seq.obtainEx u.first _ (fresh (by decide +kernel)) (by decide)
  let z := conj (layer 128 126) (piece 115 126 17)
  have t : Seq (z::Γ) z := Seq.top
  have l := s.second.second
  have m := Seq.pair l.first (Seq.pair l.second.second.first h.second)
  have q := Seq.pair m.weak (Seq.pair (Seq.pair t.first u.second.weak) v.weak)
  exact ((((Seq.mp.liftTree point).mp h.first.weak).mp q).mp
    (Seq.pair l.second.first.weak t.second)).mp (Seq.pair l.second.second.second.weak a.second.weak)

private def read : Rule context (imp samePiece Height.compatible) := by
  have h : Seq localCtx context := Seq.top.weak.weak.weak
  have s : Seq localCtx source := Seq.top.weak.weak
  have a : Seq localCtx Height.available := Seq.top
  have k := ((Seq.mp.liftTree RankStages.derive).mp h.first.first).second.second
  have u := ((Seq.mp.liftTree CommonRank.derive).mp s.second.first).mp k
  have p : Seq localCtx test := Seq.obtainEx (u.first.mp a.first) onPiece
    (fresh (by decide +kernel)) (by decide)
  have d : Seq [source,context] Height.compatible := by
    apply Seq.gen 15 _ (fresh (by decide +kernel))
    apply Seq.gen 16 _ (fresh (by decide +kernel))
    apply Seq.intro
    apply Seq.gen 17 _ (fresh (by decide +kernel))
    apply Seq.gen 18 _ (fresh (by decide +kernel))
    exact p.intro
  exact (Height.unpack [115,116,117,118] d (by decide +kernel)).intro.intro.proof

def agree (transfer : Rule carrierData laws) : Rule Before.body Height.compatible := by
  have h : Seq [Before.body] Before.body := Seq.top
  have c := h.first.first
  have a := h.second.second
  have l := ((Seq.mp.liftTree transfer).mp c).spec.mp a.first.first
  have m := a.second.first.second.second.second.first
  have k := Seq.pair (Seq.pair ((Seq.mp.liftTree rank).mp c) l) m
  exact (((Seq.mp.liftTree read).mp k).mp a.second.second.second).intro.proof

#check agree
#print axioms agree
end LTF.C.Hilbert.C2.Geometry.Overlap
