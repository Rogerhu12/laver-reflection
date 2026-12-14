import LTF.UG1.LimitLanguage
import LTF.UG1.LimitTuple

namespace LTF.UG1.Limit
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open LTF.U1.Geometry (seed limits)
open EntryCanon (query)
set_option maxRecDepth 8192

open AtomicClause (maps)

def one (v s a : Nat) := conj (maps s 6 v) (query s 20 a)
def two (v s a x : Nat) := conj (maps s 6 v) (conj (query s 20 a) (query s 21 x))

private def keep (i : Nat) := all 37 (imp (query 10 i 37) (query 40 i 37))
private def same (i a : Nat) := conj (mem i 6) (conj (query 10 i a) (query 40 i a))

private def keepNamed : Rule (maps 10 6 50)
    (all 55 (all 56 (imp (same 55 56) (keep 55)))) := by
  let Γ := [query 10 55 37,same 55 56,maps 10 6 50]
  have h : Seq Γ (maps 10 6 50) := Seq.top.weak.weak
  have a : Seq Γ (same 55 56) := Seq.top.weak
  have u : Seq Γ (imp (Coordinate.total 10 6) (Coordinate.single 10 6)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 10 (by decide +kernel)).inst 6 (by decide +kernel)
  have j : Seq Γ (imp (mem 55 6) (Coordinate.singleAt 10 55)) :=
    (u.mp h.first.second).inst 55 (by decide +kernel)
  have k : Seq Γ (imp (query 10 55 56) (imp (query 10 55 37) (eq 56 37))) :=
    ((j.mp a.first).inst 56 (by decide +kernel)).inst 37 (by decide +kernel)
  have q : Seq Γ (query 40 55 37) :=
    eqMove ((k.mp a.second.first).mp Seq.top) a.second.second (by decide +kernel)
  have b := Seq.gen 37 q.intro (fresh (by decide +kernel))
  have c := Seq.gen 56 b.intro (fresh (by decide +kernel))
  exact (Seq.gen 55 c (fresh (by decide +kernel))).intro.proof

private def backwardEq {Γ : List Formula} {p : Formula} {i j : Nat}
    (e : Seq Γ (eq i j)) (d : Seq Γ (p.change i j)) (ok : p.allowed i j = true) :
    Seq Γ p :=
  ((Seq.ax (.classic (p.change i j) p)).mp ((Seq.ax (.eqChange i j (neg p) ok)).mp e)).mp d

private def away (i : Nat) := imp (neg (eq i 55)) (keep i)
private def agree := conj (away 20) (conj (away 21) (away 23))
private def offDomain : Rule slots (imp (maps 10 6 50) (all 55 (imp agree (off 55 10 40)))) := by
  let Γ := [conj (neg (eq 36 55)) (query 10 36 37),agree,maps 10 6 50,slots]
  have h : Seq Γ slots := Seq.top.weak.weak.weak
  have m : Seq Γ (maps 10 6 50) := Seq.top.weak.weak
  have a : Seq Γ agree := Seq.top.weak
  have b : Seq Γ (conj (neg (eq 36 55)) (query 10 36 37)) := Seq.top
  have t := Tree.generalize 30 (Tree.generalize 33 (Tree.generalize 34
    (Tree.generalize 31 (Tree.generalize 32 Tuple.domain))))
  have d : Seq Γ (imp (maps 10 6 50) (imp (query 10 36 37) (mem 36 6))) :=
    (((((Seq.mp.liftTree t).inst 10 (by decide +kernel)).inst 6 (by decide +kernel)).inst
      50 (by decide +kernel)).inst 36 (by decide +kernel)).inst 37 (by decide +kernel)
  have s : Seq Γ (imp (mem 36 6)
      (imp (neg (eq 36 20)) (imp (neg (eq 36 21)) (eq 36 23)))) :=
    h.second.second.second.second.second.second.inst 36 (by decide +kernel)
  have l : Seq Γ (away 36) := by
    let Δ := neg (away 36)::Γ
    have n : Seq Δ (neg (away 36)) := Seq.top
    have x : Seq Δ (neg (eq 36 20)) :=
      Seq.deny (backwardEq Seq.top a.first.weak.weak (by decide +kernel)) n.weak
    have y : Seq Δ (neg (eq 36 21)) :=
      Seq.deny (backwardEq Seq.top a.second.first.weak.weak (by decide +kernel)) n.weak
    have z := (((s.mp ((d.mp m).mp b.second)).weak.mp x).mp y)
    exact Seq.raa (backwardEq z a.second.second.weak (by decide +kernel)) n
  have q := (l.mp b.first).spec.mp b.second
  have e := Seq.gen 36 (Seq.gen 37 q.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact (Seq.gen 55 e.intro (fresh (by decide +kernel))).intro.intro.proof

private def checks (i : Nat) := conj slots (conj (maps 10 6 50)
  (conj (same 20 51) (same i 53)))

private def changeLast : Rule (checks 21) (off 23 10 40) := by
  let Γ := [checks 21]
  have h : Seq Γ (checks 21) := Seq.top
  have d := (Seq.mp.liftTree keepNamed).mp h.second.first
  have a : Seq Γ (imp (same 20 51) (keep 20)) := (d.inst 20 (by decide +kernel)).inst 51 (by decide +kernel)
  have b : Seq Γ (imp (same 21 53) (keep 21)) := (d.inst 21 (by decide +kernel)).inst 53 (by decide +kernel)
  have f := ((Seq.mp.liftTree offDomain).mp h.first).mp h.second.first
  have p := f.inst 23 (by decide +kernel)
  exact (p.mp (Seq.pair (a.mp h.second.second.first).weak.intro
    (Seq.pair (b.mp h.second.second.second).weak.intro
      (Seq.intro (Seq.boom (Seq.ax (.refl 23)) Seq.top))))).intro.proof

private def changeMiddle : Rule (checks 23) (off 21 10 40) := by
  let Γ := [checks 23]
  have h : Seq Γ (checks 23) := Seq.top
  have d := (Seq.mp.liftTree keepNamed).mp h.second.first
  have a : Seq Γ (imp (same 20 51) (keep 20)) := (d.inst 20 (by decide +kernel)).inst 51 (by decide +kernel)
  have b : Seq Γ (imp (same 23 53) (keep 23)) := (d.inst 23 (by decide +kernel)).inst 53 (by decide +kernel)
  have f := ((Seq.mp.liftTree offDomain).mp h.first).mp h.second.first
  have p := f.inst 21 (by decide +kernel)
  exact (p.mp (Seq.pair (a.mp h.second.second.first).weak.intro
    (Seq.pair (Seq.intro (Seq.boom (Seq.ax (.refl 21)) Seq.top))
      (b.mp h.second.second.second).weak.intro))).intro.proof

def readAt := all 55 (imp (mem 55 6) (ex 53 (conj (query 40 55 53) (mem 53 50))))
def readSlot : Rule (maps 40 6 50) readAt := by
  let Γ := [mem 55 6,maps 40 6 50]
  have h : Seq Γ (maps 40 6 50) := Seq.top.weak
  have a : Seq Γ (imp (mem 55 6) (ex 37 (conj (query 40 55 37)
      (all 38 (imp (query 40 55 38) (eq 37 38)))))) :=
    h.first.second.inst 55 (by decide +kernel)
  have b : Seq Γ (imp (query 40 55 37) (mem 37 50)) :=
    (h.second.inst 55 (by decide +kernel)).inst 37 (by decide +kernel)
  have c : Seq Γ (ex 53 (conj (query 40 55 53) (mem 53 50))) := by
    apply Seq.obtainEx (a.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact witnessAt 37 (Seq.pair Seq.top.first (b.weak.mp Seq.top.first)) (by decide +kernel)
  exact (Seq.gen 55 c.intro (fresh (by decide +kernel))).intro.proof

def lastChange := imp slots (imp (two 50 10 51 52) (imp (mem 53 50)
  (ex 40 (conj (updated 23 10 40 50) (tuple 50 40 51 52 53)))))
def midChange := imp slots (imp (one 50 10 51) (imp (mem 52 50)
  (ex 40 (conj (updated 21 10 40 50) (two 50 40 51 52)))))

private def supply40 : Rule supplies
    (imp slots (imp (vals 50 51 52 53) (ex 40 (tuple 50 40 51 52 53)))) := by
  have h : Seq [supplies] supplies := Seq.top
  exact (fastRename (q := imp slots (imp (vals 50 51 52 53)
    (ex 40 (tuple 50 40 51 52 53)))) h (by decide +kernel)).intro.proof

def writeLast : Rule supplies lastChange := by
  let Γ := [mem 53 50,two 50 10 51 52,slots,supplies]
  have h : Seq Γ (two 50 10 51 52) := Seq.top.weak
  have l : Seq Γ slots := Seq.top.weak.weak
  have a : Seq Γ (imp (query 10 20 51) (mem 51 50)) :=
    (h.first.second.inst 20 (by decide +kernel)).inst 51 (by decide +kernel)
  have b : Seq Γ (imp (query 10 21 52) (mem 52 50)) :=
    (h.first.second.inst 21 (by decide +kernel)).inst 52 (by decide +kernel)
  have p := ((Seq.mp.liftTree supply40).mp (Seq.top.weak.weak.weak : Seq Γ supplies)).mp l
  have m : Seq Γ (vals 50 51 52 53) :=
    Seq.pair (a.mp h.second.first) (Seq.pair (b.mp h.second.second) Seq.top)
  have u := Tree.generalize 53 changeLast
  have t : Seq Γ (imp (conj slots (conj (maps 10 6 50)
      (conj (same 20 51) (same 21 52)))) (off 23 10 40)) :=
    (Seq.mp.liftTree u).inst 52 (by decide +kernel)
  have z : Seq Γ (ex 40 (conj (updated 23 10 40 50) (tuple 50 40 51 52 53))) := by
    apply Seq.obtainEx (p.mp m) _ (fresh (by decide +kernel)) (by decide +kernel)
    have w : Seq (tuple 50 40 51 52 53::Γ) (tuple 50 40 51 52 53) := Seq.top
    have s := Seq.pair l.first.weak (Seq.pair h.second.first.weak w.second.first)
    have r := Seq.pair l.second.first.weak (Seq.pair h.second.second.weak w.second.second.first)
    have y := t.weak.mp (Seq.pair l.weak (Seq.pair h.first.weak (Seq.pair s r)))
    exact Seq.witness 40 (Seq.pair (Seq.pair w.first y) w)
  exact z.intro.intro.intro.intro.proof

-- The old value at the last coordinate is obtained existentially.
-- Only the universally quantified supply may cross that elimination.
private def middleFromAll : Rule (all 53 supplies) midChange := by
  let Γ := [mem 52 50,one 50 10 51,slots,all 53 supplies]
  have h : Seq Γ (one 50 10 51) := Seq.top.weak
  have l : Seq Γ slots := Seq.top.weak.weak
  have a : Seq Γ (imp (query 10 20 51) (mem 51 50)) :=
    (h.first.second.inst 20 (by decide +kernel)).inst 51 (by decide +kernel)
  have allValues : Seq Γ (all 53 supplies) := Seq.top.weak.weak.weak
  have p := ((Seq.mp.liftTree supply40).mp allValues.spec).mp l
  have u : Seq Γ (imp (maps 10 6 50) (readAt.change 40 10)) :=
    (Seq.mp.liftTree (Tree.generalize 40 readSlot)).inst 10 (by decide +kernel)
  have v : Seq Γ (imp (mem 23 6) (ex 53 (conj (query 10 23 53) (mem 53 50)))) :=
    (u.mp h.first).inst 23 (by decide +kernel)
  let r := conj (query 10 23 53) (mem 53 50)
  have z : Seq Γ (ex 40 (conj (updated 21 10 40 50) (two 50 40 51 52))) := by
    apply Seq.obtainEx (v.mp l.second.second.first) _ (fresh (by decide +kernel)) (by decide +kernel)
    have y : Seq (r::Γ) r := Seq.top
    have m : Seq (r::Γ) (vals 50 51 52 53) :=
      Seq.pair (a.mp h.second).weak (Seq.pair Seq.top.weak y.second)
    apply Seq.obtainEx (p.weak.mp m) _ (fresh (by decide +kernel)) (by decide +kernel)
    have w : Seq (tuple 50 40 51 52 53::r::Γ) (tuple 50 40 51 52 53) := Seq.top
    have s := Seq.pair l.first.weak.weak (Seq.pair h.second.weak.weak w.second.first)
    have t := Seq.pair l.second.second.first.weak.weak (Seq.pair y.first.weak w.second.second.second)
    have c := (Seq.mp.liftTree changeMiddle).mp
      (Seq.pair l.weak.weak (Seq.pair h.first.weak.weak (Seq.pair s t)))
    exact Seq.witness 40 (Seq.pair (Seq.pair w.first c)
      (Seq.pair w.first (Seq.pair w.second.first w.second.second.first)))
  exact z.intro.intro.intro.intro.proof

def writeMiddle : Rule supplies midChange := by
  have d : Tree midChange := middleFromAll.mp (Tree.generalize 53 getSupply)
  have t : Seq [supplies] midChange := Seq.mp.liftTree d
  exact t.intro.proof

end LTF.UG1.Limit
