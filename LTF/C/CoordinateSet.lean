import LTF.C.RankRange

/-! Construct the coordinate relation by separation from D itself.
The first coordinate lies in a member of D. A double power bound
puts the second in D. Pair closure then puts the ordered pair in D. -/
namespace LTF.C.Hilbert.CoordinateSet
open Formula Ordered
open CommonRank (layer piece pieceAt below coords)
open Height (D gamma segments)
open IdentityDiagonal (rankData smallLimit smallStage)
open EntryCanon (query)
open Descent (edge)

set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def link (x y : Nat) := ex 126 (conj (pieceAt 115 126 y) (mem x 126))
private def narrow := conj (Height.clean 125)
  (Height.tests D (imp (Height.cell 125) (Height.inSquare 126)))

private def trans : Tree (imp rankData (Endpoint.trans D)) := by
  have h : Seq [rankData] (conj smallLimit smallStage) := ⟨IdentityDiagonal.localRank⟩
  have u : Seq [rankData] (imp (conj smallLimit smallStage) (Endpoint.trans D)) :=
    ((Seq.mp.liftTree (Tree.generalize 1 (Tree.generalize 3 OpenB.transitiveDomain))).inst
      gamma (by decide)).inst D (by decide)
  exact (u.mp h).intro.proof

private def restrictPiece : Tree (imp (piece 115 126 125) narrow) := by
  let Γ := [piece 115 126 125]
  have h : Seq Γ (piece 115 126 125) := Seq.top
  have p : Seq Γ (Height.tests D (imp (Height.cell 125) (Height.inSquare 126))) := by
    apply Seq.gen 15 _ (fresh (by decide))
    apply Seq.gen 16 _ (fresh (by decide))
    apply Seq.intro
    have r := h.second.spec.spec.weak.mp (Seq.top : Seq (Height.inSquare D::Γ) (Height.inSquare D))
    exact Seq.intro (r.first.weak.mp Seq.top).first
  exact (Seq.pair h.first p).intro.proof

private def bounded : Tree (imp rankData (imp (mem 126 D)
    (imp (piece 115 126 125) (mem 125 D)))) := by
  let Γ := [piece 115 126 125,mem 126 D,rankData]
  have h : Seq Γ rankData := Seq.top.weak.weak
  have k := (Seq.mp.liftTree RankRange.closure).mp h
  let g := Tree.generalize 60 (Tree.generalize 17 SegmentRange.contain)
  have b : Seq Γ (imp SegmentRange.powers (imp SegmentRange.subsets
      (imp (conj (mem 126 D) narrow) (mem 125 D)))) :=
    ((Seq.mp.liftTree g).inst 126 (by decide)).inst 125 (by decide)
  have a : Seq Γ narrow := (Seq.mp.liftTree restrictPiece).mp Seq.top
  exact (((b.mp k.first).mp k.second).mp (Seq.pair Seq.top.weak a)).intro.intro.intro.proof

private def typed : Tree (imp rankData (imp below (imp (link 124 125)
    (conj (mem 124 D) (mem 125 D))))) := by
  let Γ := [link 124 125,below,rankData]
  have r : Seq Γ rankData := Seq.top.weak.weak
  have l : Seq Γ below := Seq.top.weak
  have h : Seq Γ (link 124 125) := Seq.top
  have t : Seq Γ (imp (mem 126 D) (all 41 (imp (mem 41 126) (mem 41 D)))) :=
    ((Seq.mp.liftTree trans).mp r).inst 126 (by decide)
  have d : Seq Γ (conj (mem 124 D) (mem 125 D)) := by
    apply Seq.obtainEx h _ (fresh (by decide +kernel)) (by decide)
    let p := conj (pieceAt 115 126 125) (mem 124 126)
    have a : Seq (p::Γ) p := Seq.top
    apply Seq.obtainEx a.first _ (fresh (by decide +kernel)) (by decide)
    let q := conj (layer 128 126) (piece 115 126 125)
    have b : Seq (q::p::Γ) q := Seq.top
    have v := l.spec.weak.weak.mp (Seq.witness 128 b.first)
    have u : Seq (q::p::Γ) (imp (mem 124 126) (mem 124 D)) :=
      (t.weak.weak.mp v).inst 124 (by decide)
    exact Seq.pair (u.mp a.second.weak) ((((Seq.mp.liftTree bounded).mp r.weak.weak).mp v).mp b.second)
  exact d.intro.intro.intro.proof

private def entry (w x y : Nat) := conj (op w x y) (link x y)
private def keep (w : Nat) := ex 37 (ex 38 (entry w 37 38))
private def definition := all 0 (iff (mem 0 segments) (conj (mem 0 D) (keep 0)))

private def raw := (ex (keep 0).subset (keep 0).defining).change (keep 0).domain D
private def collect : Tree raw := by
  let p := keep 0
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  exact (h.inst D (by decide +kernel)).proof

private def separateGraph : Tree (ex segments definition) :=
  Tree.mp (Alpha.sound 4 raw (ex segments definition) (by decide +kernel)) collect

private def inject : Tree (imp (op 16 37 38) (imp (op 16 124 125)
    (conj (eq 37 124) (eq 38 125)))) := by
  let u := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have h : Seq [] (imp (op 16 37 38) (imp (op 16 124 125)
      (conj (eq 37 124) (eq 38 125)))) :=
    (((((Seq.mp.liftTree u).inst 16 (by decide)).inst 37 (by decide)).inst 38 (by decide)).inst
      124 (by decide)).inst 125 (by decide)
  exact h.proof

private def recover : Tree (imp (keep 16) (imp (op 16 124 125) (link 124 125))) := by
  let Γ := [op 16 124 125,keep 16]
  have o : Seq Γ (op 16 124 125) := Seq.top
  have k : Seq Γ (keep 16) := Seq.top.weak
  have d : Seq Γ (link 124 125) := by
    apply Seq.obtainEx k _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let Δ := entry 16 37 38::ex 38 (entry 16 37 38)::Γ
    have a : Seq Δ (entry 16 37 38) := Seq.top
    have e := ((Seq.mp.liftTree inject).mp a.first).mp o.weak.weak
    have m : Seq Δ (link 124 38) := eqMove e.first a.second (by decide +kernel)
    exact eqMove e.second m (by decide +kernel)
  exact d.intro.intro.proof

private def retain : Tree (imp (entry 16 124 125) (keep 16)) := by
  let p := entry 16 124 125
  have a : Seq [p] p := Seq.top
  have f := Alpha.sound 6 (ex 124 (ex 125 p)) (keep 16) (by decide +kernel)
  exact ((Seq.mp.liftTree f).mp (Seq.witness 124 (Seq.witness 125 a))).intro.proof

private def ctx := [definition,below,rankData]
private def test : Seq ctx (iff (mem 16 segments) (conj (mem 16 D) (keep 16))) := by
  have h : Seq ctx definition := Seq.top
  exact h.inst 16 (by decide +kernel)

private def forward : Seq ctx (imp (query segments 124 125) (link 124 125)) := by
  apply Seq.intro
  let q := query segments 124 125
  have h : Seq (q::ctx) q := Seq.top
  apply Seq.obtainEx h _ (fresh (by decide +kernel)) (by decide +kernel)
  let p := conj (mem 16 segments) (op 16 124 125)
  have a : Seq (p::q::ctx) p := Seq.top
  exact ((Seq.mp.liftTree recover).mp (test.first.weak.weak.mp a.first).second).mp a.second

private def reverse : Seq ctx (imp (link 124 125) (query segments 124 125)) := by
  have h : Seq ctx rankData := Seq.top.weak.weak
  have a : Seq ctx below := Seq.top.weak
  have u := ((Seq.mp.liftTree typed).mp h).mp a
  have l : Seq ctx (imp (conj (mem 124 D) (mem 125 D)) (query D 124 125)) :=
    (((Seq.mp.liftTree IdentityDiagonal.cells).mp h).inst 124 (by decide)).inst 125 (by decide)
  apply Seq.intro
  have m : Seq (link 124 125::ctx) (link 124 125) := Seq.top
  apply Seq.obtainEx (l.weak.mp (u.weak.mp m)) _ (fresh (by decide +kernel)) (by decide)
  let p := conj (mem 16 D) (op 16 124 125)
  have b : Seq (p::link 124 125::ctx) p := Seq.top
  have k := (Seq.mp.liftTree retain).mp (Seq.pair b.second m.weak)
  exact Seq.witness 16 (Seq.pair (test.second.weak.weak.mp (Seq.pair b.first k)) b.second)

private def read : Tree (imp rankData (imp below (imp definition (coords 115)))) := by
  let g := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have c : Seq ctx (iff (query segments 124 125) (edge segments 124 125)) :=
    (((Seq.mp.liftTree g).inst segments (by decide)).inst 124 (by decide)).inst 125 (by decide)
  have u := Seq.pair (Seq.intro (forward.weak.mp (c.second.weak.mp Seq.top)))
    (Seq.intro (c.first.weak.mp (reverse.weak.mp Seq.top)))
  have v := Seq.gen 125 u (fresh (by decide +kernel))
  exact (Seq.gen 124 v (fresh (by decide +kernel))).intro.intro.intro.proof

def build : Tree (imp rankData (imp below (ex segments (coords 115)))) := by
  let Γ := [below,rankData]
  have h : Seq Γ rankData := Seq.top.weak
  have d := ((Seq.mp.liftTree read).mp h).mp Seq.top
  have r : Seq Γ (ex segments (coords 115)) := by
    apply Seq.obtainEx (Seq.mp.liftTree separateGraph) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness segments (d.weak.mp Seq.top)
  exact r.intro.intro.proof

#print axioms build
end LTF.C.Hilbert.CoordinateSet
