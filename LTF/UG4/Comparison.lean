import LTF.UG4.Prefix

/-! A rank graph with its own domain need not have been cut from
the graph at gamma. Compare it with that graph by descending an
index at which one of its levels fails inclusion. -/
namespace LTF.UG4.Comparison
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open EntryCanon (query)
open Prefix (fresh)
set_option maxRecDepth 8192

def sub (x y : Nat) := all 65 (imp (mem 65 x) (mem 65 y))
def atLower (h i x j w : Nat) := conj (mem j i) (conj (query h j w) (sub x w))
def probe (h i x : Nat) := ex 61 (ex 62 (atLower h i x 61 62))
def clause (h i v : Nat) := all 60 (iff (mem 60 v) (probe h i 60))
def hierarchy (h : Nat) :=
  all 63 (all 64 (imp (query h 63 64) (clause h 63 64)))
def total := all 36 (imp (mem 36 27) (ex 37 (query 51 36 37)))
def laws := conj (transitive 27) (conj total (conj (hierarchy 50) (hierarchy 51)))

def failure (i v w x : Nat) := conj (query 50 i v)
  (conj (query 51 i w) (conj (mem x v) (neg (mem x w))))
def bad (i : Nat) := ex 70 (ex 71 (ex 72 (failure i 70 71 72)))
def atIndex (i : Nat) := conj (mem i 27) (bad i)
def step := all 1 (imp (atIndex 1) (ex 2 (conj (mem 2 1) (atIndex 2))))
def absent : Rule step (neg (ex 0 (atIndex 0))) := by
  let p := bad 0
  have hn : p.Names := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have r : Seq [] (imp step (neg (ex 0 (atIndex 0)))) :=
    (Seq.mp.liftTree (Tree.generalize p.domain (Descent.noDescent p hn))).inst 27 (by decide)
  exact r.proof

private def ctx := [failure 1 70 71 72,atIndex 1,laws]
private def low := atLower 50 1 72 2 45
private def goal := ex 2 (conj (mem 2 1) (atIndex 2))
private def inner := query 51 2 46 :: low :: ctx

private def first : Seq ctx (ex 2 (ex 45 low)) := by
  have h : Seq ctx laws := Seq.top.weak.weak
  have d : Seq ctx (failure 1 70 71 72) := Seq.top
  have t : Seq ctx (imp (query 50 1 70) (clause 50 1 70)) :=
    (h.second.second.first.inst 1 (by decide)).inst 70 (by decide)
  have a : Seq ctx (iff (mem 72 70) (probe 50 1 72)) :=
    (t.mp d.first).inst 72 (by decide)
  exact Alpha.convert (a.first.mp d.second.second.first) (by decide)

private def lower : Seq (low::ctx) (mem 2 27) := by
  have h : Seq ctx laws := Seq.top.weak.weak
  have a : Seq ctx (atIndex 1) := Seq.top.weak
  have l : Seq (low::ctx) low := Seq.top
  exact (h.first.spec.mp a.first).spec.weak.mp l.first

private def reject : Seq inner (neg (sub 72 46)) := by
  have h : Seq inner laws := Seq.top.weak.weak.weak.weak
  have t : Seq inner (failure 1 70 71 72) := Seq.top.weak.weak
  have p : Seq inner low := Seq.top.weak
  have k : Seq inner (imp (query 51 1 71) (clause 51 1 71)) :=
    (h.second.second.second.inst 1 (by decide)).inst 71 (by decide)
  have a : Seq inner (iff (mem 72 71) (probe 51 1 72)) :=
    (k.mp t.second.first).inst 72 (by decide)
  have c : Seq (sub 72 46::inner) (atLower 51 1 72 2 46) :=
    Seq.pair p.first.weak (Seq.pair Seq.top.weak Seq.top)
  have w : Seq (sub 72 46::inner) (probe 51 1 72) :=
    Alpha.convert (Seq.witness 2 (Seq.witness 46 c)) (by decide)
  exact Seq.deny (a.second.weak.mp w) t.second.second.second.weak

private def below : Seq inner (bad 2) := by
  have h : Seq inner low := Seq.top.weak
  have e : Seq inner (query 51 2 46) := Seq.top
  have y : Seq [neg (mem 65 46),mem 65 72,neg (bad 2),query 51 2 46,low,
      failure 1 70 71 72,atIndex 1,laws] (failure 2 45 46 65) :=
    Seq.pair h.second.first.weak.weak.weak
      (Seq.pair e.weak.weak.weak (Seq.pair
        (h.second.second.second.spec.weak.weak.weak.mp Seq.top.weak) Seq.top))
  have b : Seq (neg (mem 65 46)::mem 65 72::neg (bad 2)::inner) (bad 2) :=
    Alpha.convert (Seq.witness 45 (Seq.witness 46 (Seq.witness 65 y))) (by decide)
  have f : Seq (mem 65 72::neg (bad 2)::inner) (mem 65 46) := Seq.raa b Seq.top.weak.weak
  have s : Seq (neg (bad 2)::inner) (sub 72 46) := Seq.gen 65 f.intro (fresh (by decide))
  exact Seq.raa s reject.weak

private def descend : Seq (low::ctx) goal := by
  have h : Seq (low::ctx) laws := Seq.top.weak.weak.weak
  have a : Seq (low::ctx) (imp (mem 2 27) (ex 37 (query 51 2 37))) :=
    h.second.first.inst 2 (by decide)
  have v : Seq (low::ctx) (ex 46 (query 51 2 46)) := Alpha.convert (a.mp lower) (by decide)
  have l : Seq (low::ctx) low := Seq.top
  exact Seq.obtainEx v (Seq.witness 2 (Seq.pair l.first.weak (Seq.pair lower.weak below)))
    (fresh (by decide)) (by decide)

def descent : Rule laws step := by
  have r : Seq ctx goal := (Height.unpack [2,45] descend (by decide)).intro.mp first
  have a : Seq [atIndex 1,laws] (atIndex 1) := Seq.top
  have d := (Height.unpack [70,71,72] r (by decide)).intro.mp a.second
  exact (Seq.gen 1 d.intro (fresh (by decide))).intro.proof

def pair := conj (mem 75 27) (conj (query 50 75 31) (query 51 75 52))
def compare : Rule laws (imp pair (sub 31 52)) := by
  let Γ := [mem 65 31,pair,laws]
  have t : Seq Γ pair := Seq.top.weak
  have h : Seq Γ laws := Seq.top.weak.weak
  have c : Seq (neg (mem 65 52)::Γ) (failure 75 31 52 65) :=
    Seq.pair t.second.first.weak (Seq.pair t.second.second.weak (Seq.pair Seq.top.weak Seq.top))
  have b : Seq (neg (mem 65 52)::Γ) (bad 75) :=
    Alpha.convert (Seq.witness 31 (Seq.witness 52 (Seq.witness 65 c))) (by decide)
  have a : Seq (neg (mem 65 52)::Γ) (ex 0 (atIndex 0)) :=
    Alpha.convert (Seq.witness 75 (Seq.pair t.first.weak b)) (by decide)
  have n := (Seq.mp.liftTree (cut descent absent)).mp h
  have m := Seq.raa a n.weak
  exact (Seq.gen 65 m.intro (fresh (by decide))).intro.intro.proof

end LTF.UG4.Comparison
