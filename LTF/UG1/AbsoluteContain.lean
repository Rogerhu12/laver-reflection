import LTF.UG1.RelIntervals

/-! A member of the ambient limit level bounds every clean truth graph
on a given language and domain. First cover the pairs for assignments,
then repeat with the resulting assignment set and the syntax set. -/
namespace LTF.UG1.Absolute.Truth
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open Junk (clearSlots)
set_option maxRecDepth 16384

open Restriction (unordered)
open RankRule (sub)
open LTF.UG1.Rel.Truth (assignments assign family bounds over clean power pairRule unorderedAt)

def closure (u : Nat) := conj (Endpoint.trans u)
  (conj (RankCover.result.change 31 u) (RankPower.exactPower.change 31 u))
private def space := closure 31
private def inner (x y : Nat) := conj (mem y 31) (power x y)
private def product (x y z : Nat) := conj (mem z 31) (family x y z)
private def join := conj (mem 63 31) (conj (sub 60 63) (sub 61 63))
private def data := [inner 64 65,inner 63 64,join]

private def bound : Seq data (family 60 61 65) := by
  let p := conj (mem 37 60) (conj (mem 38 61) (op 36 37 38))
  let Γ := p::data
  have h : Seq Γ p := Seq.top
  have a : Seq Γ (power 63 64) := Seq.top.weak.weak.second
  have b : Seq Γ (power 64 65) := Seq.top.weak.second
  have u : Seq Γ join := Seq.top.weak.weak.weak
  have l : Seq Γ (imp (mem 37 60) (mem 37 63)) := u.second.first.inst 37 (by decide +kernel)
  have r : Seq Γ (imp (mem 38 61) (mem 38 63)) := u.second.second.inst 38 (by decide +kernel)
  have m := l.mp h.first
  have n := r.mp h.second.first
  have x : Seq Γ (pairRule 63 64 37 37 17) :=
    (((((Seq.mp.liftTree unorderedAt).inst 63 (by decide +kernel)).inst 64 (by decide +kernel)).inst 37
      (by decide +kernel)).inst 37 (by decide +kernel)).inst 17 (by decide +kernel)
  have y : Seq Γ (pairRule 63 64 37 38 18) :=
    (((((Seq.mp.liftTree unorderedAt).inst 63 (by decide +kernel)).inst 64 (by decide +kernel)).inst 37
      (by decide +kernel)).inst 38 (by decide +kernel)).inst 18 (by decide +kernel)
  have z : Seq Γ (pairRule 64 65 17 18 36) :=
    (((((Seq.mp.liftTree unorderedAt).inst 64 (by decide +kernel)).inst 65 (by decide +kernel)).inst 17
      (by decide +kernel)).inst 18 (by decide +kernel)).inst 36 (by decide +kernel)
  have k : Seq Γ (mem 36 65) := by
    apply Seq.obtainEx h.second.second _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let w := conj (unordered 17 37 37 19) (conj (unordered 18 37 38 19) (unordered 36 17 18 19))
    have e : Seq (w::ex 18 w::Γ) w := Seq.top
    have f := (((x.mp a).mp m).mp m).weak.weak.mp e.first
    have g := (((y.mp a).mp m).mp n).weak.weak.mp e.second.first
    exact (((z.mp b).weak.weak.mp f).mp g).mp e.second.second
  have d := Seq.gen 38 k.intro (clearSlots (by decide +kernel))
  exact Seq.gen 36 (Seq.gen 37 d (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))

private def powers : Rule space (all 63 (imp (mem 63 31) (ex 64 (inner 63 64)))) := by
  have h : Seq [space] space := Seq.top
  have e : Seq [space] (all 63 (imp (mem 63 31) (ex 64 (inner 63 64)))) :=
    Alpha.convert h.second.second (by decide +kernel)
  exact e.intro.proof

private def products : Rule space (all 60 (all 61 (imp (mem 60 31)
    (imp (mem 61 31) (ex 65 (product 60 61 65)))))) := by
  let Γ := [mem 61 31,mem 60 31,space]
  have h : Seq Γ space := Seq.top.weak.weak
  have q : Seq Γ (all 60 (all 61 (imp (conj (mem 60 31) (mem 61 31)) (ex 63 join)))) :=
    Alpha.convert h.second.first (by decide +kernel)
  have p := (Seq.mp.liftTree powers).mp h
  have k : Seq Γ (all 64 (imp (mem 64 31) (ex 65 (inner 64 65)))) :=
    Alpha.convert p (by decide +kernel)
  have d : Seq data (product 60 61 65) := Seq.pair Seq.top.first bound
  have z : Seq Γ (ex 65 (product 60 61 65)) := by
    apply Seq.obtainEx (q.spec.spec.mp (Seq.pair Seq.top.weak Seq.top)) _
      (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (p.spec.weak.mp Seq.top.first) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (k.spec.weak.weak.mp Seq.top.first) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    have v := (Seq.mp.liftTree d.intro.intro.intro.proof).mp
      (Seq.top.weak.weak : Seq (inner 64 65::inner 63 64::join::Γ) join)
    exact Seq.witness 65 ((v.mp Seq.top.weak).mp Seq.top)
  have t := Seq.gen 61 z.intro.intro (clearSlots (by decide +kernel))
  exact (Seq.gen 60 t (clearSlots (by decide +kernel))).intro.proof

private def source := conj (mem 100 31) (conj (mem 30 31) (mem 101 31))
private def tuples := conj (mem 66 31) (assignments 30 66)
private def cells := conj (mem 67 31) (bounds 30 67)

private def carriers : Rule space (imp source (ex 67 cells)) := by
  let Γ := [source,space]
  have h : Seq Γ space := Seq.top.weak
  have s : Seq Γ source := Seq.top
  have t := (Seq.mp.liftTree products).mp h
  have a : Seq Γ (imp (mem 100 31) (imp (mem 30 31) (ex 65 (product 100 30 65)))) :=
    (t.inst 100 (by decide +kernel)).inst 30 (by decide +kernel)
  have f : Seq Γ (all 65 (imp (mem 65 31) (ex 66 (inner 65 66)))) :=
    Alpha.convert ((Seq.mp.liftTree powers).mp h) (by decide +kernel)
  have b : Seq Γ (ex 66 tuples) := by
    apply Seq.obtainEx ((a.mp s.first).mp s.second.first) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (f.spec.weak.mp Seq.top.first) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 66 (Seq.pair Seq.top.first
      (((Seq.mp.liftTree assign).mp Seq.top.weak.second).mp Seq.top.second))
  have y : Seq Γ (imp (mem 101 31) (imp (mem 66 31) (ex 67 (product 101 66 67)))) :=
    Alpha.convert ((t.inst 101 (by decide +kernel)).inst 66 (by decide +kernel)) (by decide +kernel)
  have z : Seq Γ (ex 67 cells) := by
    apply Seq.obtainEx b _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx ((y.mp s.second.second).weak.mp Seq.top.first) _
      (clearSlots (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 67 (Seq.pair Seq.top.first
      (((Seq.mp.liftTree over).mp Seq.top.weak.second).mp Seq.top.second))
  exact z.intro.intro.proof

def contains : Rule space (imp source (imp (clean 102) (mem 102 31))) := by
  let Γ := [clean 102,source,space]
  have h : Seq Γ space := Seq.top.weak.weak
  have s : Seq Γ source := Seq.top.weak
  have c : Seq Γ (clean 102) := Seq.top
  have f : Seq Γ (all 67 (imp (mem 67 31) (ex 68 (inner 67 68)))) :=
    Alpha.convert ((Seq.mp.liftTree powers).mp h) (by decide +kernel)
  have y : Seq Γ (imp (mem 68 31) (all 41 (imp (mem 41 68) (mem 41 31)))) :=
    h.first.inst 68 (by decide +kernel)
  have z : Seq Γ (mem 102 31) := by
    apply Seq.obtainEx (((Seq.mp.liftTree carriers).mp h).mp s) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (f.spec.weak.mp Seq.top.first) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let Δ := inner 67 68::cells::Γ
    have g : Seq Δ cells := Seq.top.weak
    have p : Seq Δ (inner 67 68) := Seq.top
    have l : Seq Δ (iff (mem 102 68) (all 37 (imp (mem 37 102) (mem 37 67)))) :=
      p.second.inst 102 (by decide +kernel)
    have r := Seq.gen 0 (Seq.intro (g.second.spec.weak.mp (c.spec.weak.weak.weak.mp Seq.top)))
      (clearSlots (by decide +kernel))
    have m : Seq Δ (imp (mem 102 68) (mem 102 31)) := (y.weak.weak.mp p.first).inst 102 (by decide +kernel)
    exact m.mp (l.second.mp (Alpha.convert r (by decide +kernel)))
  exact z.intro.intro.intro.proof

end LTF.UG1.Absolute.Truth
