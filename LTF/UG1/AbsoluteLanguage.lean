import LTF.UG1.AbsoluteMeet

/-! A smaller pair-closed level contains all syntax, by minimality.
For reverse minimality the tested intersection is a subset of the
internal candidate, so it belongs to the ambient level. -/

namespace LTF.UG1.Absolute.Local
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open AtomicClause (maps)
open LTF.UG1.Fixed (Rel)
open LTF.UG1.Limit (fresh)
set_option maxRecDepth 8192

def base (u : Nat) := conj (ambient u) (conj (LevelSubset.result.change 31 u)
  (ex 67 (conj (mem 67 u) (ambient 67))))
private def small := conj (mem 67 30) (ambient 67)
private def pack (n f : Nat) :=
  conj (grammar n f) (all 62 (imp (grammar n 62) (sub f 62)))
private def ax := [natAt 60,base 30]

private def narrow : Rule (base 30)
    (all 64 (all 65 (imp (mem 64 30) (imp (sub 65 64) (mem 65 30))))) := by
  let Δ := [mem 64 30,base 30]
  have h : Seq Δ (base 30) := Seq.top.weak
  have k : Seq Δ (imp (mem 64 30)
      (all 33 (imp (all 34 (imp (mem 34 33) (mem 34 64))) (mem 33 30)))) :=
    h.second.first.inst 64 (by decide +kernel)
  have s : Seq Δ (imp (sub 65 64) (mem 65 30)) :=
    Alpha.convert ((k.mp Seq.top).inst 65 (by decide +kernel)) (by decide +kernel)
  exact (Seq.gen 64 (Seq.gen 65 s.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

private def contained : Seq ax (imp (pack 60 61) (mem 61 30)) := by
  have h : Seq ax (base 30) := Seq.top.weak
  have w := Tree.generalize 30 natural
  have g := Tree.generalize 30 generated
  have n : Seq ax (imp (conj (Endpoint.trans 67) (omega 67)) (all 6
      (conj (imp (natAt 6) (conj (mem 6 67) (Rel (natAt 6) 67)))
        (imp (mem 6 67) (imp (Rel (natAt 6) 67) (natAt 6)))))) :=
    (Seq.mp.liftTree w).inst 67 (by decide +kernel)
  have y : Seq ax (imp (ambient 67) (all 60 (imp (mem 60 67) (grammar 60 67)))) :=
    (Seq.mp.liftTree g).inst 67 (by decide +kernel)
  have s : Seq ax (imp (mem 67 30) (imp (sub 61 67) (mem 61 30))) :=
    (((Seq.mp.liftTree narrow).mp h).inst 67 (by decide +kernel)).inst 61 (by decide +kernel)
  apply Seq.intro
  apply Seq.obtainEx h.second.second.weak _ (fresh (by decide +kernel)) (by decide +kernel)
  let Δ := small::pack 60 61::ax
  have x : Seq Δ small := Seq.top
  have v : Seq Δ (pack 60 61) := Seq.top.weak
  have t := n.weak.weak.mp (Seq.pair x.second.first x.second.second.first)
  have r : Seq Δ (imp (natAt 60) (conj (mem 60 67) (Rel (natAt 60) 67))) :=
    (t.inst 60 (by decide +kernel)).first
  have j := (y.weak.weak.mp x.second).spec.mp (r.mp Seq.top.weak.weak).first
  have f : Seq Δ (imp (grammar 60 67) (sub 61 67)) := v.second.inst 67 (by decide +kernel)
  exact (s.weak.weak.mp x.first).mp (f.mp j)

private def inside : Seq ax (mem 60 30) := by
  have h : Seq ax (base 30) := Seq.top.weak
  have t := (Seq.mp.liftTree natural).mp (Seq.pair h.first.first h.first.second.first)
  have r : Seq ax (checked (natAt 60) 60) := t.inst 60 (by decide +kernel)
  exact (r.first.mp Seq.top).first

private def move (x : Nat) :=
  imp (mem x 30) (iff (grammar 60 x) (Rel (grammar 60 x) 30))

private def allTests : Seq ax (all 61 (move 61)) := by
  have h : Seq ax (base 30) := Seq.top.weak
  have k := ((Seq.mp.liftTree grammarAbs).mp h.first).spec.spec
  apply Seq.gen 61 _ (fresh (by decide +kernel))
  exact Seq.intro (k.weak.mp (Seq.pair inside.weak Seq.top))

private def forward : Seq ax (imp (pack 60 61)
    (conj (mem 61 30) (Rel (pack 60 61) 30))) := by
  let Δ := pack 60 61::ax
  have h : Seq Δ (pack 60 61) := Seq.top
  have u := contained.weak.mp h
  have z := (allTests.spec.weak.mp u).first.mp h.first
  have r : Seq Δ (move 62) := allTests.weak.inst 62 (by decide +kernel)
  apply Seq.intro
  apply Seq.pair u
  apply Seq.pair z
  apply Seq.gen 62 _ (fresh (by decide +kernel))
  apply Seq.intro
  apply Seq.intro
  let Θ := Rel (grammar 60 62) 30::mem 62 30::Δ
  have k := (r.weak.weak.mp (Seq.top.weak : Seq Θ (mem 62 30))).second.mp Seq.top
  have v := h.second.spec.weak.weak.mp k
  exact Seq.gen 66 v.spec.weak.intro (fresh (by decide +kernel))

private def reverse : Seq ax (imp (mem 61 30) (imp (Rel (pack 60 61) 30) (pack 60 61))) := by
  let Δ := Rel (pack 60 61) 30::mem 61 30::ax
  have h : Seq Δ (Rel (pack 60 61) 30) := Seq.top
  have m : Seq Δ (mem 61 30) := Seq.top.weak
  have k : Seq Δ (base 30) := Seq.top.weak.weak.weak
  have z := (allTests.spec.weak.weak.mp m).second.mp h.first
  have r : Seq Δ (move 63) := allTests.weak.weak.inst 63 (by decide +kernel)
  have s : Seq Δ (imp (sub 63 61) (mem 63 30)) := by
    have l : Seq Δ (imp (mem 61 30) (imp (sub 63 61) (mem 63 30))) :=
      (((Seq.mp.liftTree narrow).mp k).inst 61 (by decide +kernel)).inst 63 (by decide +kernel)
    exact l.mp m
  have t : Seq Δ (imp (mem 61 30) (all 41 (imp (mem 41 61) (mem 41 30)))) :=
    k.first.first.inst 61 (by decide +kernel)
  have e : Seq Δ (imp (mem 66 61) (mem 66 30)) := (t.mp m).inst 66 (by decide +kernel)
  have g : Seq Δ (imp (mem 63 30) (imp (Rel (grammar 60 63) 30)
      (Rel (sub 61 63) 30))) := h.second.inst 63 (by decide +kernel)
  apply Seq.intro
  apply Seq.intro
  apply Seq.pair z
  apply Seq.gen 62 _ (fresh (by decide +kernel))
  apply Seq.intro
  apply Seq.obtainEx (Seq.mp.liftTree meet) _ (fresh (by decide +kernel)) (by decide +kernel)
  let Θ := intersection::grammar 60 62::Δ
  have i : Seq Θ intersection := Seq.top
  have d := (Seq.mp.liftTree parts).mp i
  have c := s.weak.weak.mp d.first
  have p := (Seq.mp.liftTree closedMeet).mp (Seq.pair z.weak.weak (Seq.pair Seq.top.weak i))
  have u := (g.weak.weak.mp c).mp ((r.weak.weak.mp c).first.mp p)
  apply Seq.gen 66 _ (fresh (by decide +kernel))
  exact Seq.intro (d.second.spec.weak.mp ((u.spec.weak.mp (e.weak.weak.weak.mp Seq.top)).mp
    Seq.top))

private def packet : Rule (base 30)
    (all 60 (all 61 (imp (natAt 60) (checked (pack 60 61) 61)))) := by
  have d := Seq.gen 61 (Seq.pair forward reverse).intro (fresh (by decide +kernel))
  exact (Seq.gen 60 d (fresh (by decide +kernel))).intro.proof

def language : Rule (base 30)
    (all 6 (all 7 (imp (natAt 6) (checked AtomicClause.lang 7)))) := by
  have h : Seq [base 30] (all 60 (all 61 (imp (natAt 60) (checked (pack 60 61) 61)))) :=
    ⟨packet⟩
  have a : Seq [base 30] (all 6 (all 7 (imp (natAt 6) (checked AtomicClause.lang 7)))) :=
    Limit.fastRename h (by decide +kernel)
  exact a.intro.proof

end LTF.UG1.Absolute.Local
