import LTF.UG1.AbsoluteUpdate

/-! Transfer the quantified clauses for binary codes. The two input
bounds follow from syntax or arity. Constructor absoluteness supplies
the output bound for the entire formula. -/
namespace LTF.UG1.Absolute.Truth
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open Junk (clearSlots)
set_option maxRecDepth 16384

open Local (points checked atEntry)
open LTF.UG1.Rel.RelSyntax (binary three lookup atomRule arrowRule allRule quantify)

def readAt (i : Nat) := iff (query 86 i 47) (here (query 86 i 47))
def at54 : Seq ctx (imp (mem 54 30) (readAt 54)) := by
  have h : Seq ctx (atEntry 86 54 47) :=
    ((rules.inst 86 (by decide +kernel)).inst 54 (by decide +kernel)).inst 47 (by decide +kernel)
  exact Seq.intro (fromQuery h.weak outer.second.second.second.second.weak Seq.top Seq.top.weak)

def at55 : Seq ctx (imp (mem 55 30) (readAt 55)) := by
  have h : Seq ctx (atEntry 86 55 47) :=
    ((rules.inst 86 (by decide +kernel)).inst 55 (by decide +kernel)).inst 47 (by decide +kernel)
  exact Seq.intro (fromQuery h.weak outer.second.second.second.second.weak Seq.top Seq.top.weak)

def at56 : Seq ctx (imp (mem 56 30) (readAt 56)) := by
  have h : Seq ctx (atEntry 86 56 47) :=
    ((rules.inst 86 (by decide +kernel)).inst 56 (by decide +kernel)).inst 47 (by decide +kernel)
  exact Seq.intro (fromQuery h.weak outer.second.second.second.second.weak Seq.top Seq.top.weak)

def domain (i j : Nat) := imp (mem i j) (mem i 30)
def in54of100 : Seq ctx (domain 54 100) := by
  have a : Seq ctx (imp (mem 100 30) (all 41 (imp (mem 41 100) (mem 41 30)))) :=
    trans.inst 100 (by decide +kernel)
  exact (a.mp outer.second.first).inst 54 (by decide +kernel)

def in55of100 : Seq ctx (domain 55 100) := by
  have a : Seq ctx (imp (mem 100 30) (all 41 (imp (mem 41 100) (mem 41 30)))) :=
    trans.inst 100 (by decide +kernel)
  exact (a.mp outer.second.first).inst 55 (by decide +kernel)

def in54of101 : Seq ctx (domain 54 101) := by
  have a : Seq ctx (imp (mem 101 30) (all 41 (imp (mem 41 101) (mem 41 30)))) :=
    trans.inst 101 (by decide +kernel)
  exact (a.mp outer.second.second.first).inst 54 (by decide +kernel)

def in55of101 : Seq ctx (domain 55 101) := by
  have a : Seq ctx (imp (mem 101 30) (all 41 (imp (mem 41 101) (mem 41 30)))) :=
    trans.inst 101 (by decide +kernel)
  exact (a.mp outer.second.second.first).inst 55 (by decide +kernel)

private def triple (g : Formula) := conj
  (imp g (conj (points 54 55) (conj (mem 56 30) (here g))))
  (imp (points 54 55) (imp (mem 56 30) (imp (here g) g)))
private def guard (i j k : Nat) := conj (mem 54 i) (conj (mem 55 j) (binary k 56 54 55))
private def known (k : Nat) := imp (points 54 55) (checked (binary k 56 54 55) 56)

private def verify {i j k : Nat} (a : Seq ctx (domain 54 i)) (b : Seq ctx (domain 55 j))
    (c : Seq ctx (known k)) : Seq ctx (triple (guard i j k)) := by
  let g := guard i j k
  have d : Seq (g::ctx) g := Seq.top
  have v := Seq.pair (a.weak.mp d.first) (b.weak.mp d.second.first)
  have s := (c.weak.mp v).first.mp d.second.second
  have f : Seq (g::ctx) (here g) := Seq.pair d.first (Seq.pair d.second.first s.second)
  let Δ := here g::mem 56 30::points 54 55::ctx
  have h : Seq Δ (here g) := Seq.top
  have r := ((c.weak.weak.weak.mp Seq.top.weak.weak).second.mp Seq.top.weak).mp h.second.second
  have m : Seq Δ g := Seq.pair h.first (Seq.pair h.second.first r)
  exact Seq.pair (Seq.intro (Seq.pair v (Seq.pair s.first f))) m.intro.intro.intro

private def marked (k : Nat) (h : k ≤ 4) : Seq ctx (known k) := by
  have f := (Seq.mp.liftTree (Local.binaryAbs k h)).mp outer.first.first
  have t : Seq ctx (all 54 (all 55 (all 56 (known k)))) :=
    LTF.UG1.Rel.fastConvert f (by
      have b : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases b with rfl|rfl|rfl|rfl|rfl <;> decide +kernel)
  exact t.spec.spec.spec

private def question (p : Formula) := iff (query 86 56 47) p
private def clause (g p : Formula) := three (imp g (question p))
private def close {g p : Formula} (a : Seq ctx (triple g))
    (b : Seq ctx (imp (points 54 55) (iff p (here p)))) :
    Seq ctx (iff (clause g p) (here (clause g p))) := by
  let c := clause g p
  have l : Seq (c::ctx) (here c) := by
    apply Seq.gen 54 _ ((clearSlots (n := 54) (Γ := ctx) (by decide +kernel)).cons
      (by simp [c,clause,three,occurs]))
    apply Seq.intro
    apply Seq.gen 55 _ ((clearSlots (n := 55) (Γ := ctx) (by decide +kernel)).cons
      (by simp [c,clause,three,occurs]) |>.cons (by decide +kernel))
    apply Seq.intro
    apply Seq.gen 56 _ (((clearSlots (n := 56) (Γ := ctx) (by decide +kernel)).cons
      (by simp [c,clause,three,occurs]) |>.cons (by decide +kernel)) |>.cons (by decide +kernel))
    apply Seq.intro
    apply Seq.intro
    let Δ := here g::mem 56 30::mem 55 30::mem 54 30::c::ctx
    have h : Seq Δ c := Seq.top.weak.weak.weak.weak
    have v : Seq Δ (points 54 55) := Seq.pair Seq.top.weak.weak.weak Seq.top.weak.weak
    have z := ((a.second.weak.weak.weak.weak.weak.mp v).mp Seq.top.weak).mp Seq.top
    have e := equivalent (at56.weak.weak.weak.weak.weak.mp Seq.top.weak)
      (b.weak.weak.weak.weak.weak.mp v)
    exact e.first.mp (h.spec.spec.spec.mp z)
  have r : Seq (here c::ctx) c := by
    apply Seq.gen 54 _ ((clearSlots (n := 54) (Γ := ctx) (by decide +kernel)).cons
      (by simp [c,clause,three,occurs,here,Fixed.Rel]))
    apply Seq.gen 55 _ ((clearSlots (n := 55) (Γ := ctx) (by decide +kernel)).cons
      (by simp [c,clause,three,occurs,here,Fixed.Rel]))
    apply Seq.gen 56 _ ((clearSlots (n := 56) (Γ := ctx) (by decide +kernel)).cons
      (by simp [c,clause,three,occurs,here,Fixed.Rel]))
    apply Seq.intro
    have k : Seq (g::here c::ctx) (here c) := Seq.top.weak
    have u := a.first.weak.weak.mp (Seq.top : Seq (g::here c::ctx) g)
    have z := (((k.spec.mp u.first.first).spec.mp u.first.second).spec.mp u.second.first).mp
      u.second.second
    have e := equivalent (at56.weak.weak.mp u.second.first) (b.weak.weak.mp u.first)
    exact e.second.mp z
  exact Seq.pair l.intro r.intro

def equalValue : Seq ctx (iff (atomRule 47 100 86 0 (eq 45 46))
    (here (atomRule 47 100 86 0 (eq 45 46)))) :=
  close (verify in54of100 in55of100 (marked 0 (by decide +kernel))) (atomicValue (eq 45 46) rfl)

def memberValue : Seq ctx (iff (atomRule 47 100 86 1 (mem 45 46))
    (here (atomRule 47 100 86 1 (mem 45 46)))) :=
  close (verify in54of100 in55of100 (marked 1 (by decide +kernel))) (atomicValue (mem 45 46) rfl)

def arrowValue : Seq ctx (iff (arrowRule 47 101 86) (here (arrowRule 47 101 86))) := by
  have v : Seq (points 54 55::ctx) (points 54 55) := Seq.top
  exact close (verify in54of101 in55of101 (marked 3 (by decide +kernel)))
    (Seq.intro (conditional (at54.weak.mp v.first) (at55.weak.mp v.second)))

def quantifiedValue : Seq ctx (iff (allRule 47 100 101 70 86)
    (here (allRule 47 100 101 70 86))) :=
  close (verify in54of100 in55of101 (marked 4 (by decide +kernel))) (Seq.intro (allValue.weak.mp Seq.top.second))

end LTF.UG1.Absolute.Truth
