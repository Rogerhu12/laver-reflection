import LTF.UG1.AbsolutePair


namespace LTF.UG1.Absolute.Local
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open AtomicClause (maps)
open LTF.UG1.Fixed (Rel)
open LTF.UG1.Limit (fresh)
set_option maxRecDepth 8192

def atEntry (f x y : Nat) := imp (mem f 30) (test (query f x y) x y)

private def base := [mem 63 30,Endpoint.trans 30]
private def localPair : Seq base (pairAt 16 64 65) :=
  (((Seq.mp.liftTree pairs).mp Seq.top.weak).inst 16 (by decide +kernel)).spec.spec

def entries : Rule (Endpoint.trans 30) (all 63 (all 64 (all 65 (atEntry 63 64 65)))) := by
  let f := query 63 64 65
  let b := conj (mem 16 63) (op 16 64 65)
  have h : Seq base (Endpoint.trans 30) := Seq.top.weak
  have g : Seq base (imp (mem 63 30) (all 41 (imp (mem 41 63) (mem 41 30)))) :=
    h.inst 63 (by decide +kernel)
  have v : Seq base (imp (mem 16 63) (mem 16 30)) := (g.mp Seq.top).inst 16 (by decide +kernel)
  have x : Seq base (imp f (conj (points 64 65) (Rel f 30))) := by
    apply Seq.intro
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    have k : Seq (b::f::base) b := Seq.top
    have u := v.weak.weak.mp k.first
    have z := (localPair.weak.weak.mp u).first.mp k.second
    exact Seq.pair z.first (wit u (Seq.pair k.first z.second))
  have y : Seq base (imp (points 64 65) (imp (Rel f 30) f)) := by
    let Δ := Rel f 30::points 64 65::base
    let p := conj (mem 16 30) (Rel b 30)
    apply Seq.intro
    apply Seq.intro
    apply unpack (Seq.top : Seq Δ (Rel f 30)) _ (fresh (by decide +kernel)) (by decide +kernel)
    have k : Seq (p::Δ) p := Seq.top
    have u := ((localPair.weak.weak.weak.mp k.first).second.mp Seq.top.weak.weak).mp
      k.second.second
    exact Seq.witness 16 (Seq.pair k.second.first u)
  have t := Seq.gen 65 (Seq.pair x y).intro (fresh (by decide +kernel))
  exact (Seq.gen 63 (Seq.gen 64 t (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

end LTF.UG1.Absolute.Local
