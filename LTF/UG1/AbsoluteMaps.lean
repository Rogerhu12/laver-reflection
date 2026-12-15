import LTF.UG1.AbsoluteLookup

/-! Absoluteness of total, single-valued graphs with a prescribed
domain in a transitive set. The target need not be in that set. -/

namespace LTF.UG1.Absolute.Local
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open AtomicClause (maps)
open LTF.UG1.Fixed (Rel)
open LTF.UG1.Limit (fresh)
set_option maxRecDepth 8192

private def basis := [mem 61 30,mem 60 30,Endpoint.trans 30]
private def body := maps 60 61 62
private def here := Rel body 30
private def total := Coordinate.total 60 61
private def elem := conj (mem 37 61) (op 36 37 38)
private def graph := all 36 (imp (mem 36 60) (ex 37 (ex 38 elem)))
private def bound := all 36 (all 37 (imp (query 60 36 37) (mem 37 62)))
private def out := body::basis
private def inn := here::basis

private def source : Seq basis (imp (mem 36 60) (mem 36 30)) := by
  have t : Seq basis (Endpoint.trans 30) := Seq.top.weak.weak
  have g : Seq basis (imp (mem 60 30) (all 41 (imp (mem 41 60) (mem 41 30)))) :=
    t.inst 60 (by decide +kernel)
  exact (g.mp Seq.top.weak).inst 36 (by decide +kernel)

private def index : Seq basis (imp (mem 36 61) (mem 36 30)) := by
  have t : Seq basis (Endpoint.trans 30) := Seq.top.weak.weak
  have g : Seq basis (imp (mem 61 30) (all 41 (imp (mem 41 61) (mem 41 30)))) :=
    t.inst 61 (by decide +kernel)
  exact (g.mp Seq.top).inst 36 (by decide +kernel)

private def pairLaw : Seq basis (pairAt 36 37 38) := by
  have t : Seq basis (Endpoint.trans 30) := Seq.top.weak.weak
  have k := (Seq.mp.liftTree pairs).mp t
  exact ((k.inst 36 (by decide +kernel)).inst 37 (by decide +kernel)).inst 38 (by decide +kernel)

private def reads (y : Nat) := test (query 60 36 y) 36 y
private def read37 : Seq basis (reads 37) := by
  have t : Seq basis (Endpoint.trans 30) := Seq.top.weak.weak
  have k := (Seq.mp.liftTree entries).mp t
  have v : Seq basis (atEntry 60 36 37) :=
    ((k.inst 60 (by decide +kernel)).inst 36 (by decide +kernel)).inst 37 (by decide +kernel)
  exact v.mp Seq.top.weak

private def read38 : Seq basis (reads 38) := by
  have t : Seq basis (Endpoint.trans 30) := Seq.top.weak.weak
  have k := (Seq.mp.liftTree entries).mp t
  have v : Seq basis (atEntry 60 36 38) :=
    ((k.inst 60 (by decide +kernel)).inst 36 (by decide +kernel)).inst 38 (by decide +kernel)
  exact v.mp Seq.top.weak

private def graphIn : Seq out (Rel graph 30) := by
  have h : Seq out body := Seq.top
  apply Seq.gen 36 _ (fresh (by decide +kernel))
  apply Seq.intro
  apply Seq.intro
  let Δ := mem 36 60::mem 36 30::out
  apply Seq.obtainEx (h.first.first.spec.weak.weak.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
  apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
  let Θ := elem::ex 38 elem::Δ
  have v : Seq Θ elem := Seq.top
  have z := (pairLaw.weak.weak.weak.weak.weak.mp
    (Seq.top.weak.weak.weak : Seq Θ (mem 36 30))).first.mp v.second
  exact wit z.first.first (wit z.first.second (Seq.pair v.first z.second))

private def graphOut : Seq inn graph := by
  have h : Seq inn here := Seq.top
  apply Seq.gen 36 _ (fresh (by decide +kernel))
  apply Seq.intro
  let Δ := mem 36 60::inn
  have a : Seq Δ (mem 36 30) := source.weak.weak.mp Seq.top
  apply unpack ((h.first.first.spec.weak.mp a).mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
  let p := conj (mem 37 30) (Rel (ex 38 elem) 30)
  have v : Seq (p::Δ) p := Seq.top
  apply unpack v.second _ (fresh (by decide +kernel)) (by decide +kernel)
  let q := conj (mem 38 30) (Rel elem 30)
  have w : Seq (q::p::Δ) q := Seq.top
  have z := ((pairLaw.weak.weak.weak.weak.mp a.weak.weak).second.mp
    (Seq.pair v.first.weak w.first)).mp w.second.second
  exact Seq.witness 37 (Seq.witness 38 (Seq.pair w.second.first z))

private def hit := conj (query 60 36 37) (all 38 (imp (query 60 36 38) (eq 37 38)))

private def totalIn : Seq out (Rel total 30) := by
  have h : Seq out body := Seq.top
  apply Seq.gen 36 _ (fresh (by decide +kernel))
  apply Seq.intro
  apply Seq.intro
  let Δ := hit::mem 36 61::mem 36 30::out
  apply Seq.obtainEx (h.first.second.spec.weak.weak.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
  have v : Seq Δ hit := Seq.top
  have z := read37.first.weak.weak.weak.weak.mp v.first
  apply wit z.first.second
  apply Seq.pair z.second
  apply Seq.gen 38 _ (fresh (by decide +kernel))
  apply Seq.intro
  have k := (read38.second.weak.weak.weak.weak.weak.mp
    (Seq.pair z.first.first.weak (Seq.top : Seq (mem 38 30::Δ) (mem 38 30))))
  exact Seq.intro (v.second.spec.weak.weak.mp (k.weak.mp Seq.top))

private def totalOut : Seq inn total := by
  have h : Seq inn here := Seq.top
  apply Seq.gen 36 _ (fresh (by decide +kernel))
  apply Seq.intro
  let Δ := mem 36 61::inn
  have a : Seq Δ (mem 36 30) := index.weak.weak.mp Seq.top
  apply unpack ((h.first.second.spec.weak.mp a).mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
  let q := conj (mem 37 30) (Rel hit 30)
  have v : Seq (q::Δ) q := Seq.top
  have z := (read37.second.weak.weak.weak.mp (Seq.pair a.weak v.first)).mp v.second.first
  apply Seq.witness 37
  apply Seq.pair z
  apply Seq.gen 38 _ (fresh (by decide +kernel))
  apply Seq.intro
  have k := read38.first.weak.weak.weak.weak.mp
    (Seq.top : Seq (query 60 36 38::q::Δ) (query 60 36 38))
  exact (v.second.second.spec.weak.mp k.first.second).mp k.second

private def rangeIn : Seq out (Rel bound 30) := by
  have h : Seq out body := Seq.top
  apply Seq.gen 36 _ (fresh (by decide +kernel))
  apply Seq.intro
  apply Seq.gen 37 _ (fresh (by decide +kernel))
  apply Seq.intro
  let Δ := mem 37 30::mem 36 30::out
  have x : Seq Δ (points 36 37) := Seq.pair Seq.top.weak Seq.top
  have k := read37.second.weak.weak.weak.mp x
  exact Seq.intro (h.second.spec.spec.weak.weak.weak.mp (k.weak.mp Seq.top))

private def rangeOut : Seq inn bound := by
  have h : Seq inn here := Seq.top
  apply Seq.gen 36 _ (fresh (by decide +kernel))
  apply Seq.gen 37 _ (fresh (by decide +kernel))
  apply Seq.intro
  have z := read37.first.weak.weak.mp
    (Seq.top : Seq (query 60 36 37::inn) (query 60 36 37))
  exact ((h.second.spec.weak.mp z.first.first).spec.mp z.first.second).mp z.second

def atMap (s n v : Nat) := imp (mem s 30) (imp (mem n 30)
  (iff (maps s n v) (Rel (maps s n v) 30)))

def mapsAbs : Rule (Endpoint.trans 30) (all 60 (all 61 (all 62 (atMap 60 61 62)))) := by
  have a : Seq basis (imp body here) := (Seq.pair (Seq.pair graphIn totalIn) rangeIn).intro
  have b : Seq basis (imp here body) := (Seq.pair (Seq.pair graphOut totalOut) rangeOut).intro
  have z := Seq.gen 62 (Seq.pair a b).intro.intro (fresh (by decide +kernel))
  exact (Seq.gen 60 (Seq.gen 61 z (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

end LTF.UG1.Absolute.Local
