import LTF.C.GeometryOrbit

/-! Move a diagonal lookup through the coordinate graph, retaining
the same segment image. The temporary coordinate graph is hidden. -/
namespace LTF.C.Hilbert.C2.Geometry.DiagonalLookup
open Formula
open Height (D segments describes)
open Descent (edge)
open Right (F)
open Stage (g)
open CommonRank (pieceAt coords acts)
open IdentityDiagonal (rankData)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def hits := ex 31 (ex 32 (ex 33 (conj (mem 44 31)
  (conj (conj (pieceAt 115 31 32) (edge F 32 33)) (edge 33 44 44)))))
private def same := conj (edge segments 44 17) (edge segments 44 17)
private def one := conj (pieceAt 115 126 17) (conj (mem 44 126) (mem 44 126))
private def agreement := all 17 (iff same (ex 126 one))
private def value := conj (conj same (edge F 17 18)) (edge 18 44 44)
private def readAt := ex 17 (ex 18 value)
private def body := conj (mem 44 126)
  (conj (conj (pieceAt 115 126 17) (edge F 17 18)) (edge 18 44 44))
private def aligned := ex 126 (ex 17 (ex 18 body))

private def align : Tree (imp hits aligned) := Alpha.sound 9 hits aligned (by decide +kernel)
private def unalign : Tree (imp aligned hits) := Alpha.sound 9 aligned hits (by decide +kernel)

private def project : Seq [agreement] (imp readAt hits) := by
  apply Seq.intro
  apply (Seq.mp.liftTree unalign).mp
  have a : Seq [readAt,agreement] readAt := Seq.top
  apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide +kernel)
  apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
  let Γ := [value,ex 18 value,readAt,agreement]
  have h : Seq Γ value := Seq.top
  have k : Seq Γ agreement := Seq.top.weak.weak.weak
  apply Seq.obtainEx (k.spec.first.mp h.first.first) _ (fresh (by decide +kernel)) (by decide +kernel)
  have t : Seq (one::Γ) one := Seq.top
  exact Seq.witness 126 (Seq.witness 17 (Seq.witness 18 (Seq.pair t.second.first
    (Seq.pair (Seq.pair t.first h.first.second.weak) h.second.weak))))

private def restore : Seq [agreement] (imp hits readAt) := by
  apply Seq.intro
  have a : Seq [hits,agreement] aligned := (Seq.mp.liftTree align).mp Seq.top
  apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide)
  apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide)
  apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide)
  let Γ := [body,ex 18 body,ex 17 (ex 18 body),hits,agreement]
  have h : Seq Γ body := Seq.top
  have k : Seq Γ agreement := Seq.top.weak.weak.weak.weak
  have c := k.spec.second.mp (Seq.witness 126 (Seq.pair h.second.first.first (Seq.pair h.first h.first)))
  exact Seq.witness 17 (Seq.witness 18 (Seq.pair (Seq.pair c h.second.first.second) h.second.second))

private def exchange : Tree (imp agreement (iff readAt hits)) := (Seq.pair project restore).intro.proof

private def at44 (p : Formula) := (p.change 15 44).change 16 44
private def ranked := at44 (CommonRank.query g 115)
private def visible := at44 (SegmentQuery.query g)
private def both := conj (mem 44 D) (mem 44 D)

private def diagonal : Tree (imp (acts g 115 112) (imp both (iff (edge 112 44 44) ranked))) := by
  have h : Seq [acts g 115 112] (acts g 115 112) := Seq.top
  have d : Seq [acts g 115 112] (imp both (iff (edge 112 44 44) ranked)) :=
    (h.second.inst 44 (by decide +kernel)).inst 44 (by decide +kernel)
  exact d.intro.proof

private def coordinates : Tree (imp (coords 115) (imp CommonRank.chain (iff ranked visible))) := by
  let Γ := [CommonRank.chain,coords 115]
  have h : Seq Γ (imp (coords 115) (imp CommonRank.chain (all 15 (all 16
      (iff (CommonRank.query g 115) (SegmentQuery.query g)))))) :=
    (Seq.mp.liftTree (Tree.generalize 110 RankQuery.equivalent)).inst g (by decide +kernel)
  have d := (h.mp Seq.top.weak).mp Seq.top
  have r : Seq Γ (iff ranked visible) := (d.inst 44 (by decide +kernel)).inst 44 (by decide +kernel)
  exact r.intro.intro.proof

private def shared : Tree (imp (coords 115) (imp CommonRank.chain agreement)) := by
  let Γ := [CommonRank.chain,coords 115]
  have h := ((Seq.mp.liftTree CommonRank.derive).mp
    (Seq.top.weak : Seq Γ (coords 115))).mp (Seq.top : Seq Γ CommonRank.chain)
  have d := Seq.gen 15 (Seq.gen 16 h (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have t : Seq Γ (iff same (ex 126 one)) := (d.inst 44 (by decide +kernel)).inst 44 (by decide +kernel)
  exact (Seq.gen 17 t (fresh (by decide +kernel))).intro.intro.proof

private def lookup : Tree (imp SegmentQuery.bounds (imp (describes D g F)
    (imp both (iff visible readAt)))) := by
  let Γ := [describes D g F,SegmentQuery.bounds]
  let r := Tree.generalize 3 (Tree.generalize Height.F SegmentQuery.derive)
  have h := (((Seq.mp.liftTree (Δ:=Γ) r).inst g (by decide)).inst F (by decide))
  have a := (h.mp (Seq.top.weak : Seq Γ SegmentQuery.bounds)).mp (Seq.top : Seq Γ (describes D g F))
  have v : Seq Γ (imp both (iff visible readAt)) := (a.inst 44 (by decide)).inst 44 (by decide)
  exact v.intro.intro.proof

private def link {Γ : List Formula} {p q r : Formula} (u : Seq Γ (iff p q))
    (v : Seq Γ (iff q r)) : Seq Γ (iff p r) :=
  Seq.pair (Seq.intro (v.first.weak.mp (u.first.weak.mp Seq.top)))
    (Seq.intro (u.second.weak.mp (v.second.weak.mp Seq.top)))

private def ctx := [mem 44 D,acts g 115 112,describes D g F,rankData]
private def compare : Seq (coords 115::ctx) (iff (edge 112 44 44) hits) := by
  let Γ := coords 115::ctx
  have c : Seq Γ (coords 115) := Seq.top
  have x : Seq Γ (mem 44 D) := Seq.top.weak
  have a : Seq Γ (acts g 115 112) := Seq.top.weak.weak
  have d : Seq Γ (describes D g F) := Seq.top.weak.weak.weak
  have h : Seq Γ rankData := Seq.top.weak.weak.weak.weak
  have r := (Seq.mp.liftTree RankStages.derive).mp h
  have f := (Seq.mp.liftTree IdentityDiagonal.cells).mp h
  have u := (((Seq.mp.liftTree RankRange.rangeLaw).mp h).mp r.second.first).mp c
  have b := ((Seq.mp.liftTree SegmentQuery.fromCells).mp f).mp u
  have t := Seq.pair x x
  have v := ((Seq.mp.liftTree diagonal).mp a).mp t
  have p := ((Seq.mp.liftTree coordinates).mp c).mp r.second.second
  have q := (((Seq.mp.liftTree lookup).mp b).mp d).mp t
  have z := ((Seq.mp.liftTree shared).mp c).mp r.second.second
  exact link (link v p) (link q ((Seq.mp.liftTree exchange).mp z))

def test : Tree (imp rankData (imp (describes D g F) (imp (acts g 115 112)
    (imp (mem 44 D) (iff (edge 112 44 44) hits))))) := by
  have h : Seq ctx rankData := Seq.top.weak.weak.weak
  have v := (Seq.mp.liftTree RankFamily.coordinate).mp h
  have k : Seq ctx (iff (edge 112 44 44) hits) :=
    Seq.obtainEx v compare (fresh (by decide +kernel)) (by decide +kernel)
  exact k.intro.intro.intro.intro.proof

#check test
#print axioms test
end LTF.C.Hilbert.C2.Geometry.DiagonalLookup
