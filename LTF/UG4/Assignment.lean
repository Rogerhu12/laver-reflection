import LTF.UG4.Transfer

/-! Append a third slot to the actual graph of an assignment. The first
two values are the point and segment, and may coincide. The appended
slot initially repeats the point. Its value is immaterial to naming. -/
namespace LTF.UG4.Transfer
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open Junk (add clearSlots)
open EntryCanon (query)
open Ordered (op)
open Coordinate (name index inDomain)
open AtomicClause (maps num)
set_option maxRecDepth 8192

namespace Extend
variable {Γ : List Formula} {p q r : Formula} {i j : Nat}

private def splitOr (u : Seq Γ (imp (neg p) q)) (a : Seq (p::Γ) r)
    (b : Seq (q::Γ) r) : Seq Γ r := by
  have n : Seq (neg r::Γ) (neg p) := Seq.deny (a.intro.weak.weak.mp Seq.top) Seq.top.weak
  exact Seq.raa (b.intro.weak.mp (u.weak.mp n)) Seq.top

private def back (e : Seq Γ (eq i j)) (h : Seq Γ (p.change i j)) (ok : p.allowed i j = true) :
    Seq Γ p :=
  ((Seq.ax (.classic (p.change i j) p)).mp ((Seq.ax (.eqChange i j (neg p) ok)).mp e)).mp h

private def existsAt (v : Nat) (h : Seq Γ (p.change i v)) (ok : p.allowed i v = true) :
    Seq Γ (ex i p) := by
  have a : Seq (all i (neg p)::Γ) (all i (neg p)) := Seq.top
  exact Seq.deny h.weak (a.inst v ok)

def small := conj (maps 27 23 3) (name 27 31 32)
def ctx := [add 27 30 10,op 30 23 31,small,add 23 23 6,SlotPair.data,inDomain]
private def newGraph : Seq ctx (add 27 30 10) := Seq.top
private def newPair : Seq ctx (op 30 23 31) := Seq.top.weak
private def old : Seq ctx small := Seq.top.weak.weak
private def more : Seq ctx (add 23 23 6) := Seq.top.weak.weak.weak
private def two : Seq ctx SlotPair.data := Seq.top.weak.weak.weak.weak
private def values : Seq ctx inDomain := Seq.top.weak.weak.weak.weak.weak

private def succ : Seq ctx (succAt 23 6) := by
  have h : Seq ctx (conj (imp (mem 7 23) (mem 7 6))
      (imp (mem 7 6) (imp (neg (mem 7 23)) (eq 7 23)))) :=
    more.second.inst 7 (by decide)
  apply Seq.gen 7 _ (clearSlots (by decide))
  apply Seq.pair h.second
  apply Seq.intro
  apply splitOr Seq.top
  · exact h.first.weak.weak.mp Seq.top
  · exact back (p := mem 7 6) (i := 7) (j := 23) Seq.top more.first.weak.weak rfl

private def nat : Seq ctx num := by
  let n := fun k => LTF.C.Statement.inductiveAtZero.change 0 k
  have s : Seq ctx (Induction.step LTF.C.Statement.inductiveAtZero) :=
    Seq.mp.liftTree Induction.natStep
  have t : Seq ctx (imp (n 23) (all 5 (imp (succAt 23 5) (n 5)))) :=
    s.inst 23 (by decide)
  have u : Seq ctx (imp (succAt 23 6) (n 6)) := (t.mp two.first).inst 6 (by decide)
  exact Alpha.convert (u.mp succ) (by decide)

private def indices : Seq ctx triple := by
  have a : Seq ctx (conj (imp (mem 20 23) (mem 20 6))
      (imp (mem 20 6) (imp (neg (mem 20 23)) (eq 20 23)))) :=
    more.second.inst 20 (by decide)
  have b : Seq ctx (conj (imp (mem 21 23) (mem 21 6))
      (imp (mem 21 6) (imp (neg (mem 21 23)) (eq 21 23)))) :=
    more.second.inst 21 (by decide)
  have z := two.second.first
  exact Seq.pair z (Seq.pair succ (Seq.pair (a.first.mp z.first) (b.first.mp z.second.first)))

private def cleanAt (w : Nat) := ex 37 (ex 38 (conj (mem 37 6) (op w 37 38)))

private def clean : Seq ctx (all 36 (imp (mem 36 10) (cleanAt 36))) := by
  have a : Seq ctx (conj (imp (mem 36 27) (mem 36 10))
      (imp (mem 36 10) (imp (neg (mem 36 27)) (eq 36 30)))) :=
    newGraph.second.inst 36 (by decide)
  have b : Seq ctx (conj (imp (mem 37 23) (mem 37 6))
      (imp (mem 37 6) (imp (neg (mem 37 23)) (eq 37 23)))) :=
    more.second.inst 37 (by decide)
  apply Seq.gen 36 _ (clearSlots (by decide))
  apply Seq.intro
  apply splitOr (a.second.weak.mp Seq.top)
  · let p := conj (mem 37 23) (op 36 37 38)
    have z := old.first.first.first.spec.weak.weak.mp
      (Seq.top : Seq (mem 36 27::mem 36 10::ctx) (mem 36 27))
    apply Seq.obtainEx z _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide)) (by decide)
    have v : Seq (p::ex 38 p::mem 36 27::mem 36 10::ctx) p := Seq.top
    exact Seq.witness 37 (Seq.witness 38
      (Seq.pair (b.first.weak.weak.weak.weak.mp v.first) v.second))
  · have h : Seq ctx (ex 38 (conj (mem 23 6) (op 30 23 38))) :=
      existsAt 31 (Seq.pair more.first newPair) (by decide)
    have k : Seq ctx (cleanAt 30) := existsAt 23 h (by decide)
    exact back (p := cleanAt 36) (i := 36) (j := 30) Seq.top k.weak.weak (by decide)

private def retains : Seq ctx (all 36 (all 37 (imp (query 27 36 37) (query 10 36 37)))) := by
  have a : Seq ctx (conj (imp (mem 16 27) (mem 16 10))
      (imp (mem 16 10) (imp (neg (mem 16 27)) (eq 16 30)))) :=
    newGraph.second.inst 16 (by decide)
  apply Seq.gen 36 _ (clearSlots (by decide))
  apply Seq.gen 37 _ (clearSlots (by decide))
  apply Seq.intro
  apply Seq.obtainEx Seq.top _ (clearSlots (by decide)) (by decide)
  exact Seq.witness 16 (Seq.pair (a.first.weak.weak.mp Seq.top.first) Seq.top.second)

private def extra (i v : Nat) := conj (eq 23 i) (eq 31 v)
private def classAt (i v : Nat) := imp (neg (query 27 i v)) (extra i v)

private def classify : Seq ctx (all 36 (all 37 (imp (query 10 36 37) (classAt 36 37)))) := by
  have a : Seq ctx (conj (imp (mem 16 27) (mem 16 10))
      (imp (mem 16 10) (imp (neg (mem 16 27)) (eq 16 30)))) :=
    newGraph.second.inst 16 (by decide)
  have t := Tree.generalize 31 (Tree.generalize 32 (Tree.generalize 33
    (Tree.generalize 34 Ordered.inject)))
  have b : Seq ctx (imp (op 30 23 31) (imp (op 30 36 37) (extra 36 37))) :=
    ((((Seq.mp.liftTree t).inst 23 (by decide)).inst 31 (by decide)).inst 36
      (by decide)).inst 37 (by decide)
  apply Seq.gen 36 _ (clearSlots (by decide))
  apply Seq.gen 37 _ (clearSlots (by decide))
  apply Seq.intro
  apply Seq.intro
  let p := conj (mem 16 10) (op 16 36 37)
  let Δ := neg (query 27 36 37)::query 10 36 37::ctx
  have q : Seq Δ (query 10 36 37) := Seq.top.weak
  apply Seq.obtainEx q _ (clearSlots (by decide)) (by decide)
  have h : Seq (p::Δ) p := Seq.top
  have n : Seq (p::Δ) (neg (mem 16 27)) :=
    Seq.deny (Seq.witness 16 (Seq.pair Seq.top h.second.weak)) Seq.top.weak.weak
  have e := (a.second.weak.weak.weak.mp h.first).mp n
  have y : Seq (p::Δ) (op 30 36 37) := eqMove e h.second (by decide)
  exact (b.mp newPair).weak.weak.weak.mp y

private def inRange : Seq ctx (all 36 (all 37 (imp (query 10 36 37) (mem 37 3)))) := by
  apply Seq.gen 36 _ (clearSlots (by decide))
  apply Seq.gen 37 _ (clearSlots (by decide))
  apply Seq.intro
  apply splitOr (classify.spec.spec.weak.mp Seq.top)
  · exact old.first.second.spec.spec.weak.weak.mp Seq.top
  · have e : Seq (extra 36 37::query 10 36 37::ctx) (eq 31 37) := Seq.top.second
    exact eqMove e values.first.weak.weak rfl

private def noSelf : Seq ctx (neg (mem 23 23)) :=
  (Seq.mp.liftTree (Tree.generalize 20 CriticalMove.noSelf)).inst 23 (by decide)

private def totalAt (i : Nat) := ex 37 (conj (query 10 i 37)
  (all 38 (imp (query 10 i 38) (eq 37 38))))

private def firstTwo : Seq (mem 36 23::ctx) (totalAt 36) := by
  let p := conj (query 27 36 37) (all 38 (imp (query 27 36 38) (eq 37 38)))
  let Δ := p::mem 36 23::ctx
  have d : Seq (mem 36 23::ctx) (ex 37 p) := old.first.first.second.spec.weak.mp Seq.top
  have a : Seq ctx (imp (query 10 36 38) (classAt 36 38)) :=
    classify.spec.inst 38 (by decide)
  apply Seq.obtainEx d _ (clearSlots (by decide)) (by decide)
  have h : Seq Δ p := Seq.top
  apply Seq.witness 37
  apply Seq.pair (retains.spec.spec.weak.weak.mp h.first)
  apply Seq.gen 38 _ (clearSlots (by decide))
  apply Seq.intro
  apply splitOr (a.weak.weak.weak.mp Seq.top)
  · exact h.second.spec.weak.weak.mp Seq.top
  · let Ω := extra 36 38::query 10 36 38::Δ
    have m : Seq Ω (mem 36 23) := Seq.top.weak.weak.weak
    have e : Seq Ω (eq 23 36) := Seq.top.first
    exact Seq.boom (back (p := mem 23 23) (i := 23) (j := 36) e
      (show Seq Ω (mem 36 36) from eqMove e m rfl) rfl) noSelf.weak.weak.weak.weak

private def third : Seq ctx (totalAt 23) := by
  have v : Seq ctx (query 10 23 31) := existsAt 30 (Seq.pair newGraph.first newPair) (by decide)
  have a : Seq ctx (imp (query 10 23 38) (classAt 23 38)) :=
    (classify.inst 23 (by decide)).inst 38 (by decide)
  have t := Tree.generalize 30 (Tree.generalize 33 (Tree.generalize 34
    (Tree.generalize 31 (Tree.generalize 32 Tuple.domain))))
  have d : Seq ctx (imp (maps 27 23 3) (imp (query 27 23 38) (mem 23 23))) :=
    (((((Seq.mp.liftTree t).inst 27 (by decide)).inst 23 (by decide)).inst 3
      (by decide)).inst 23 (by decide)).inst 38 (by decide)
  have n : Seq ctx (neg (query 27 23 38)) := Seq.deny ((d.mp old.first).weak.mp Seq.top) noSelf.weak
  have u : Seq ctx (all 38 (imp (query 10 23 38) (eq 31 38))) := by
    apply Seq.gen 38 _ (clearSlots (by decide))
    exact Seq.intro ((a.weak.mp Seq.top).mp n.weak).second
  exact existsAt 31 (Seq.pair v u) (by decide)

private def total : Seq ctx (Coordinate.total 10 6) := by
  have a : Seq ctx (conj (imp (mem 36 23) (mem 36 6))
      (imp (mem 36 6) (imp (neg (mem 36 23)) (eq 36 23)))) :=
    more.second.inst 36 (by decide)
  apply Seq.gen 36 _ (clearSlots (by decide))
  apply Seq.intro
  apply splitOr (a.second.weak.mp Seq.top)
  · exact firstTwo.intro.weak.weak.mp Seq.top
  · exact back (p := totalAt 36) (i := 36) (j := 23) Seq.top third.weak.weak (by decide)

private def row : Seq ctx named := by
  have m : Seq ctx (maps 10 6 3) := Seq.pair (Seq.pair clean total) inRange
  have l : Seq ctx (imp (query 27 20 31) (query 10 20 31)) :=
    (retains.inst 20 (by decide)).inst 31 (by decide)
  have r : Seq ctx (imp (query 27 21 32) (query 10 21 32)) :=
    (retains.inst 21 (by decide)).inst 32 (by decide)
  exact Seq.pair nat (Seq.pair indices (Seq.pair m
    (Seq.pair (l.mp old.second.first) (r.mp old.second.second))))

private def extend : Seq [SlotPair.data,inDomain] (ex 6 (ex 10 named)) := by
  let Δ := [SlotPair.data,inDomain]
  have a : Seq Δ (ex 65 (add 23 23 65)) :=
    ((Seq.mp.liftTree Junk.adjoin).inst 23 (by decide)).inst 23 (by decide)
  have u : Seq Δ (ex 6 (add 23 23 6)) := Alpha.convert a (by decide)
  have t := Tree.generalize 33 Tuple.construct
  have b : Seq Δ (imp SlotPair.two (imp inDomain (ex 27 small))) :=
    (Seq.mp.liftTree t).inst 3 (by decide)
  have q : Seq Δ (ex 27 small) := (b.mp Seq.top.second.first).mp Seq.top.weak
  have p := Tree.generalize 31 (Tree.generalize 32 SlotPair.pair)
  have k : Seq Δ (ex 30 (op 30 23 31)) :=
    ((Seq.mp.liftTree p).inst 23 (by decide)).inst 31 (by decide)
  have w : Seq Δ (ex 65 (add 27 30 65)) :=
    ((Seq.mp.liftTree Junk.adjoin).inst 27 (by decide)).inst 30 (by decide)
  have z : Seq Δ (ex 10 (add 27 30 10)) := Alpha.convert w (by decide)
  apply Seq.obtainEx u _ (clearSlots (by decide)) (by decide)
  apply Seq.obtainEx q.weak _ (clearSlots (by decide)) (by decide)
  apply Seq.obtainEx k.weak.weak _ (clearSlots (by decide)) (by decide)
  apply Seq.obtainEx z.weak.weak.weak _ (clearSlots (by decide)) (by decide)
  exact Seq.witness 6 (Seq.witness 10 row)

end Extend

def assignment : Assignment := by
  have h := Seq.witness 20 (Seq.witness 21 (Seq.witness 23 Extend.extend))
  have e := Height.unpack [20,21,23,22] h (by decide)
  exact (e.intro.mp (Seq.mp.liftTree SlotPair.construct)).intro.proof

def fromTests (c : CellTest) (d : ClearTest) :
    Rule Geometry.system Diagonal.transport := transport assignment c d

#check assignment
#print axioms assignment
#print axioms fromTests

end LTF.UG4.Transfer
