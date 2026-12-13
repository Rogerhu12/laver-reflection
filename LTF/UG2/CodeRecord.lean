import LTF.UG2.CodeLaws

/-! Each constructor gives one set in the internal language. Four
equations name its two truth tests, in both possible tuple slots. -/
namespace LTF.UG2.CodeRecord
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open AtomicClause (maps)
open EntryCanon (query)
open Relation (fresh)
open CodeLaws

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

abbrev View := Nat → Nat → Nat → Nat → Formula
def item (s v r c : Nat) (p : Formula) :=
  all s (imp (maps s 6 v) (iff (query r c s) p))
def record (c : Nat) (f : View) := conj (mem c 7)
  (conj (item 210 3 8 c (f 210 211 3 8)) (conj (item 211 3 8 c (f 211 210 3 8))
    (conj (item 210 4 9 c (f 210 211 4 9)) (item 211 4 9 c (f 211 210 4 9)))))
def atom (r : Nat → Nat → Formula) (i j : Nat) : View :=
  fun s _ _ _ => TupleAtom.atom r s i j
def n : View := fun s _ _ r => neg (query r 251 s)
def i : View := fun s _ _ r => imp (query r 251 s) (query r 252 s)
def a (x : Nat) : View := fun s t v r => matrix x s t v (query r 252 t)

def equal : Rule laws (imp (conj (mem 251 6) (mem 252 6)) (ex 250 (record 250 (atom eq 251 252)))) := by
  let p := conj (mem 251 6) (mem 252 6)
  let Γ := [atomTag 0,p,laws]
  have h : Seq Γ laws := Seq.top.weak.weak
  have b : Seq Γ p := Seq.top.weak
  have g : Seq Γ (atoms 0) := Seq.pair b.first (Seq.pair b.second Seq.top)
  have f : Seq Γ (mem 250 7) := h.first.first.spec.spec.spec.mp
    (Seq.pair b.first (Seq.pair b.second (Seq.intro (Seq.boom Seq.top.weak Seq.top))))
  have f0 : Seq Γ (item 210 3 8 250 ((atom eq 251 252) 210 211 3 8)) := by
    apply Seq.gen 210 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact (h.second.first.first.weak.spec.mp Seq.top).first.spec.spec.spec.mp g.weak
  have f1 : Seq Γ (item 211 3 8 250 ((atom eq 251 252) 211 210 3 8)) := by
    apply Seq.gen 211 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact (h.second.first.second.weak.spec.mp Seq.top).first.spec.spec.spec.mp g.weak
  have f2 : Seq Γ (item 210 4 9 250 ((atom eq 251 252) 210 211 4 9)) := by
    apply Seq.gen 210 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact (h.second.second.first.weak.spec.mp Seq.top).first.spec.spec.spec.mp g.weak
  have f3 : Seq Γ (item 211 4 9 250 ((atom eq 251 252) 211 210 4 9)) := by
    apply Seq.gen 211 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact (h.second.second.second.weak.spec.mp Seq.top).first.spec.spec.spec.mp g.weak
  have k := Seq.witness 250 (Seq.pair f (Seq.pair f0 (Seq.pair f1 (Seq.pair f2 f3))))
  exact (Seq.obtainEx (Seq.mp.liftTree (bin 0)) k (fresh (by decide +kernel))
    (by simp [Formula.ex,occurs])).intro.intro.proof

def member : Rule laws (imp (conj (mem 251 6) (mem 252 6)) (ex 250 (record 250 (atom mem 251 252)))) := by
  let p := conj (mem 251 6) (mem 252 6)
  let Γ := [atomTag 1,p,laws]
  have h : Seq Γ laws := Seq.top.weak.weak
  have b : Seq Γ p := Seq.top.weak
  have g : Seq Γ (atoms 1) := Seq.pair b.first (Seq.pair b.second Seq.top)
  have f : Seq Γ (mem 250 7) := h.first.first.spec.spec.spec.mp
    (Seq.pair b.first (Seq.pair b.second (Seq.intro Seq.top.weak)))
  have f0 : Seq Γ (item 210 3 8 250 ((atom mem 251 252) 210 211 3 8)) := by
    apply Seq.gen 210 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact (h.second.first.first.weak.spec.mp Seq.top).second.first.spec.spec.spec.mp g.weak
  have f1 : Seq Γ (item 211 3 8 250 ((atom mem 251 252) 211 210 3 8)) := by
    apply Seq.gen 211 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact (h.second.first.second.weak.spec.mp Seq.top).second.first.spec.spec.spec.mp g.weak
  have f2 : Seq Γ (item 210 4 9 250 ((atom mem 251 252) 210 211 4 9)) := by
    apply Seq.gen 210 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact (h.second.second.first.weak.spec.mp Seq.top).second.first.spec.spec.spec.mp g.weak
  have f3 : Seq Γ (item 211 4 9 250 ((atom mem 251 252) 211 210 4 9)) := by
    apply Seq.gen 211 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact (h.second.second.second.weak.spec.mp Seq.top).second.first.spec.spec.spec.mp g.weak
  have k := Seq.witness 250 (Seq.pair f (Seq.pair f0 (Seq.pair f1 (Seq.pair f2 f3))))
  exact (Seq.obtainEx (Seq.mp.liftTree (bin 1)) k (fresh (by decide +kernel))
    (by simp [Formula.ex,occurs])).intro.intro.proof

def negative : Rule laws (imp (mem 251 7) (ex 250 (record 250 (n)))) := by
  let p := mem 251 7
  let Γ := [unary 251 250,p,laws]
  have h : Seq Γ laws := Seq.top.weak.weak
  have b : Seq Γ p := Seq.top.weak
  have g : Seq Γ (notGuard) := Seq.pair b Seq.top
  have f : Seq Γ (mem 250 7) := h.first.second.first.spec.spec.mp
    g
  have f0 : Seq Γ (item 210 3 8 250 ((n) 210 211 3 8)) := by
    apply Seq.gen 210 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact (h.second.first.first.weak.spec.mp Seq.top).second.second.first.spec.spec.mp g.weak
  have f1 : Seq Γ (item 211 3 8 250 ((n) 211 210 3 8)) := by
    apply Seq.gen 211 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact (h.second.first.second.weak.spec.mp Seq.top).second.second.first.spec.spec.mp g.weak
  have f2 : Seq Γ (item 210 4 9 250 ((n) 210 211 4 9)) := by
    apply Seq.gen 210 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact (h.second.second.first.weak.spec.mp Seq.top).second.second.first.spec.spec.mp g.weak
  have f3 : Seq Γ (item 211 4 9 250 ((n) 211 210 4 9)) := by
    apply Seq.gen 211 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact (h.second.second.second.weak.spec.mp Seq.top).second.second.first.spec.spec.mp g.weak
  have k := Seq.witness 250 (Seq.pair f (Seq.pair f0 (Seq.pair f1 (Seq.pair f2 f3))))
  exact (Seq.obtainEx (Seq.mp.liftTree (un)) k (fresh (by decide +kernel))
    (by simp [Formula.ex,occurs])).intro.intro.proof

def arrow : Rule laws (imp (conj (mem 251 7) (mem 252 7)) (ex 250 (record 250 (i)))) := by
  let p := conj (mem 251 7) (mem 252 7)
  let Γ := [atomTag 3,p,laws]
  have h : Seq Γ laws := Seq.top.weak.weak
  have b : Seq Γ p := Seq.top.weak
  have g : Seq Γ (impGuard) := Seq.pair b.first (Seq.pair b.second Seq.top)
  have f : Seq Γ (mem 250 7) := h.first.second.second.first.spec.spec.spec.mp
    g
  have f0 : Seq Γ (item 210 3 8 250 ((i) 210 211 3 8)) := by
    apply Seq.gen 210 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact (h.second.first.first.weak.spec.mp Seq.top).second.second.second.first.spec.spec.spec.mp g.weak
  have f1 : Seq Γ (item 211 3 8 250 ((i) 211 210 3 8)) := by
    apply Seq.gen 211 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact (h.second.first.second.weak.spec.mp Seq.top).second.second.second.first.spec.spec.spec.mp g.weak
  have f2 : Seq Γ (item 210 4 9 250 ((i) 210 211 4 9)) := by
    apply Seq.gen 210 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact (h.second.second.first.weak.spec.mp Seq.top).second.second.second.first.spec.spec.spec.mp g.weak
  have f3 : Seq Γ (item 211 4 9 250 ((i) 211 210 4 9)) := by
    apply Seq.gen 211 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact (h.second.second.second.weak.spec.mp Seq.top).second.second.second.first.spec.spec.spec.mp g.weak
  have k := Seq.witness 250 (Seq.pair f (Seq.pair f0 (Seq.pair f1 (Seq.pair f2 f3))))
  exact (Seq.obtainEx (Seq.mp.liftTree (bin 3)) k (fresh (by decide +kernel))
    (by simp [Formula.ex,occurs])).intro.intro.proof

def quantifier : Rule laws (imp (conj (mem 251 6) (mem 252 7)) (ex 250 (record 250 (a 251)))) := by
  let p := conj (mem 251 6) (mem 252 7)
  let Γ := [atomTag 4,p,laws]
  have h : Seq Γ laws := Seq.top.weak.weak
  have b : Seq Γ p := Seq.top.weak
  have g : Seq Γ (allGuard) := Seq.pair b.first (Seq.pair b.second Seq.top)
  have f : Seq Γ (mem 250 7) := h.first.second.second.second.spec.spec.spec.mp
    g
  have f0 : Seq Γ (item 210 3 8 250 ((a 251) 210 211 3 8)) := by
    apply Seq.gen 210 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact (h.second.first.first.weak.spec.mp Seq.top).second.second.second.second.spec.spec.spec.mp g.weak
  have f1 : Seq Γ (item 211 3 8 250 ((a 251) 211 210 3 8)) := by
    apply Seq.gen 211 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact (h.second.first.second.weak.spec.mp Seq.top).second.second.second.second.spec.spec.spec.mp g.weak
  have f2 : Seq Γ (item 210 4 9 250 ((a 251) 210 211 4 9)) := by
    apply Seq.gen 210 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact (h.second.second.first.weak.spec.mp Seq.top).second.second.second.second.spec.spec.spec.mp g.weak
  have f3 : Seq Γ (item 211 4 9 250 ((a 251) 211 210 4 9)) := by
    apply Seq.gen 211 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact (h.second.second.second.weak.spec.mp Seq.top).second.second.second.second.spec.spec.spec.mp g.weak
  have k := Seq.witness 250 (Seq.pair f (Seq.pair f0 (Seq.pair f1 (Seq.pair f2 f3))))
  exact (Seq.obtainEx (Seq.mp.liftTree (bin 4)) k (fresh (by decide +kernel))
    (by simp [Formula.ex,occurs])).intro.intro.proof

end LTF.UG2.CodeRecord
