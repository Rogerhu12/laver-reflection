import LTF.UG1.FixedCore

/-! Absolute graph tests for a transitive set. In the external-to-internal
direction all coordinates are recovered by membership descent. -/

namespace LTF.UG1.Absolute.Local
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open AtomicClause (maps)
open LTF.UG1.Fixed (Rel)
open LTF.UG1.Limit (fresh)
set_option maxRecDepth 8192

variable {Γ : List Formula} {p q : Formula} {u i : Nat}

def wit (a : Seq Γ (mem i u)) (b : Seq Γ p) :
    Seq Γ (neg (all i (imp (mem i u) (neg p)))) :=
  Seq.deny b.weak (Seq.top.spec.mp a.weak)

def unpack (a : Seq Γ (neg (all i (imp (mem i u) (neg p)))))
    (d : Seq (conj (mem i u) p::Γ) q) (k : Fresh i Γ) (j : q.occurs i = false) :
    Seq Γ q := by
  have r : Seq (neg q::Γ) (imp (mem i u) (neg p)) :=
    Seq.intro (Seq.deny (d.intro.weak.weak.weak.mp (Seq.pair Seq.top.weak Seq.top))
      Seq.top.weak.weak)
  exact Seq.raa (Seq.gen i r (k.cons j)) a.weak

open Restriction (unordered)
def points (x y : Nat) := conj (mem x 30) (mem y 30)
def test (p : Formula) (x y : Nat) :=
  conj (imp p (conj (points x y) (Rel p 30)))
    (imp (points x y) (imp (Rel p 30) p))

private def un (w x y : Nat) := imp (mem w 30) (test (unordered w x y 19) x y)

private def direct : Rule (Endpoint.trans 30) (imp (mem 60 30)
    (imp (unordered 60 61 62 19) (conj (points 61 62) (Rel (unordered 60 61 62 19) 30)))) := by
  let Δ := [unordered 60 61 62 19,mem 60 30,Endpoint.trans 30]
  have k : Seq Δ (unordered 60 61 62 19) := Seq.top
  have h : Seq Δ (Endpoint.trans 30) := Seq.top.weak.weak
  have d : Seq Δ (imp (mem 60 30) (all 41 (imp (mem 41 60) (mem 41 30)))) :=
    h.inst 60 (by decide +kernel)
  have t := d.mp (Seq.top.weak : Seq Δ (mem 60 30))
  have a : Seq Δ (iff (mem 61 60) (imp (neg (eq 61 61)) (eq 61 62))) :=
    k.inst 61 (by decide +kernel)
  have b : Seq Δ (iff (mem 62 60) (imp (neg (eq 62 61)) (eq 62 62))) :=
    k.inst 62 (by decide +kernel)
  have x : Seq Δ (mem 61 30) := (t.inst 61 (by decide +kernel)).mp
    (a.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 61)) Seq.top)))
  have y : Seq Δ (mem 62 30) := (t.inst 62 (by decide +kernel)).mp
    (b.second.mp (Seq.intro (Seq.ax (.refl 62))))
  have z : Seq Δ (Rel (unordered 60 61 62 19) 30) :=
    Seq.gen 19 k.spec.weak.intro (fresh (by decide +kernel))
  exact (Seq.pair (Seq.pair x y) z).intro.intro.intro.proof

private def converse : Rule (Endpoint.trans 30) (imp (mem 60 30)
    (imp (points 61 62) (imp (Rel (unordered 60 61 62 19) 30) (unordered 60 61 62 19)))) := by
  let Δ := [Rel (unordered 60 61 62 19) 30,points 61 62,mem 60 30,Endpoint.trans 30]
  have k : Seq Δ (Rel (unordered 60 61 62 19) 30) := Seq.top
  have h : Seq Δ (Endpoint.trans 30) := Seq.top.weak.weak.weak
  have d : Seq Δ (imp (mem 60 30) (all 41 (imp (mem 41 60) (mem 41 30)))) :=
    h.inst 60 (by decide +kernel)
  have a : Seq Δ (imp (mem 19 60) (mem 19 30)) :=
    (d.mp Seq.top.weak.weak).inst 19 (by decide +kernel)
  let f := imp (neg (eq 19 61)) (eq 19 62)
  have v : Seq Δ (points 61 62) := Seq.top.weak
  have b : Seq (f::Δ) (mem 19 30) := by
    have e : Seq (neg (mem 19 30)::f::Δ) (neg (eq 19 61)) :=
      Seq.deny v.first.weak.weak.weak (eqMove (Seq.top (p := eq 19 61))
        (Seq.top.weak (p := neg (mem 19 30))) rfl)
    have t : Seq (neg (mem 19 30)::f::Δ) f := Seq.top.weak
    exact Seq.raa v.second.weak.weak (eqMove (t.mp e) (Seq.top (p := neg (mem 19 30))) rfl)
  have m : Seq Δ (unordered 60 61 62 19) := by
    apply Seq.gen 19 _ (fresh (by decide +kernel))
    exact Seq.pair (Seq.intro ((k.spec.weak.mp (a.weak.mp Seq.top)).first.mp Seq.top))
      (Seq.intro ((k.spec.weak.mp b).second.mp Seq.top))
  exact m.intro.intro.intro.intro.proof

private def unorderedAt : Rule (Endpoint.trans 30)
    (all 60 (all 61 (all 62 (un 60 61 62)))) := by
  let Δ := [mem 60 30,Endpoint.trans 30]
  have k : Seq Δ (Endpoint.trans 30) := Seq.top.weak
  have a := ((Seq.mp.liftTree direct).mp k).mp Seq.top
  have b := ((Seq.mp.liftTree converse).mp k).mp Seq.top
  have z := Seq.gen 62 (Seq.pair a b).intro (fresh (by decide +kernel))
  exact (Seq.gen 60 (Seq.gen 61 z (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def pairAt (w x y : Nat) := imp (mem w 30) (test (op w x y) x y)
private def body (w x y : Nat) := conj (unordered 17 x x 19)
  (conj (unordered 18 x y 19) (unordered w 17 18 19))
private def root := [mem 63 30,Endpoint.trans 30]

private def facts : Seq root (conj (un 17 64 64) (conj (un 18 64 65)
    (test (unordered 63 17 18 19) 17 18))) := by
  have t := (Seq.mp.liftTree unorderedAt).mp (Seq.top.weak : Seq root (Endpoint.trans 30))
  have x : Seq root (un 17 64 64) :=
    ((t.inst 17 (by decide +kernel)).inst 64 (by decide +kernel)).inst 64 (by decide +kernel)
  have y : Seq root (un 18 64 65) :=
    ((t.inst 18 (by decide +kernel)).inst 64 (by decide +kernel)).inst 65 (by decide +kernel)
  have z : Seq root (un 63 17 18) :=
    ((t.inst 63 (by decide +kernel)).inst 17 (by decide +kernel)).inst 18 (by decide +kernel)
  exact Seq.pair x (Seq.pair y (z.mp Seq.top))

private def toLocal : Seq root (imp (op 63 64 65)
    (conj (points 64 65) (Rel (op 63 64 65) 30))) := by
  apply Seq.intro
  apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
  apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
  let b := body 63 64 65
  let Δ := b::ex 18 b::op 63 64 65::root
  have h : Seq Δ b := Seq.top
  have z := facts.second.second.first.weak.weak.weak.mp h.second.second
  have x := (facts.first.weak.weak.weak.mp z.first.first).first.mp h.first
  have y := (facts.second.first.weak.weak.weak.mp z.first.second).first.mp h.second.first
  exact Seq.pair y.first (wit z.first.first (wit z.first.second
    (Seq.pair x.second (Seq.pair y.second z.second))))

private def toGlobal : Seq root (imp (points 64 65) (imp (Rel (op 63 64 65) 30)
    (op 63 64 65))) := by
  let b := body 63 64 65
  let Δ := Rel (op 63 64 65) 30::points 64 65::root
  have k : Seq Δ (Rel (op 63 64 65) 30) := Seq.top
  have a : Seq Δ (points 64 65) := Seq.top.weak
  apply Seq.intro
  apply Seq.intro
  apply unpack k _ (fresh (by decide +kernel)) (by decide +kernel)
  let q := conj (mem 17 30) (Rel (ex 18 b) 30)
  have v : Seq (q::Δ) q := Seq.top
  apply unpack v.second _ (fresh (by decide +kernel)) (by decide +kernel)
  have w : Seq (conj (mem 18 30) (Rel b 30)::q::Δ) (conj (mem 18 30) (Rel b 30)) := Seq.top
  have t : Seq (conj (mem 18 30) (Rel b 30)::q::Δ) (conj (un 17 64 64)
      (conj (un 18 64 65) (test (unordered 63 17 18 19) 17 18))) :=
    facts.weak.weak.weak.weak
  have x := ((t.first.mp v.first.weak).second.mp (Seq.pair a.first.weak.weak
    a.first.weak.weak)).mp w.second.first
  have y := ((t.second.first.mp w.first).second.mp a.weak.weak).mp w.second.second.first
  have z := (t.second.second.second.mp (Seq.pair v.first.weak w.first)).mp w.second.second.second
  exact Seq.witness 17 (Seq.witness 18 (Seq.pair x (Seq.pair y z)))

def pairs : Rule (Endpoint.trans 30) (all 63 (all 64 (all 65 (pairAt 63 64 65)))) := by
  have k := Seq.gen 65 (Seq.pair toLocal toGlobal).intro (fresh (by decide +kernel))
  exact (Seq.gen 63 (Seq.gen 64 k (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

end LTF.UG1.Absolute.Local
