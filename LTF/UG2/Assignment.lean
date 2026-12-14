import LTF.UG2.AssignmentGraph

/-! G18. Initial and updated assignments over a set of indices.
Neither the index set nor the assignment is externally enumerated. -/
namespace LTF.UG2.Assignment
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open EntryCanon (query)
open Relation (fresh)
open Coordinate (total)
set_option maxRecDepth 8192

def atIndex : Rule (maps 210 50) (all 211 (all 212 (imp (query 210 211 212) (mem 211 6)))) := by
  have h : Seq [maps 210 50] (imp (maps 210 50) (imp (query 210 211 212) (mem 211 6))) :=
    (((((Seq.mp.liftTree (.generalize 30 (.generalize 31 (.generalize 32
      (.generalize 33 (.generalize 34 Tuple.domain)))))).inst 210 (by decide +kernel)).inst
      211 (by decide +kernel)).inst 212 (by decide +kernel)).inst 6 (by decide +kernel)).inst 50 (by decide +kernel)
  exact (Seq.gen 211 (Seq.gen 212 (h.mp Seq.top) (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def one : Rule (maps 210 50) (all 211 (all 212 (all 213 (imp (query 210 211 212)
    (imp (query 210 211 213) (eq 212 213)))))) := by
  let Γ := [query 210 211 212,maps 210 50]
  have h : Seq Γ (maps 210 50) := Seq.top.weak
  have d := ((Seq.mp.liftTree atIndex).mp h).spec.spec.mp Seq.top
  have u : Seq Γ (imp (total 210 6) (Coordinate.single 210 6)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 210 (by decide +kernel)).inst 6 (by decide +kernel)
  have k : Seq Γ (imp (mem 211 6) (Coordinate.singleAt 210 211)) :=
    (u.mp h.first.second).inst 211 (by decide +kernel)
  have v : Seq Γ (imp (query 210 211 212) (imp (query 210 211 213) (eq 212 213))) :=
    ((k.mp d).inst 212 (by decide +kernel)).inst 213 (by decide +kernel)
  have a := Seq.gen 213 (v.mp Seq.top).intro (fresh (by decide +kernel))
  exact (Seq.gen 211 (Seq.gen 212 a (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

private def uniqueAt (s x y : Nat) :=
  conj (query s x y) (all 38 (imp (query s x 38) (eq y 38)))

def value : Rule (maps 210 50) (all 211 (imp (mem 211 6)
    (ex 212 (conj (mem 212 50) (query 210 211 212))))) := by
  let Γ := [mem 211 6,maps 210 50]
  have h : Seq Γ (maps 210 50) := Seq.top.weak
  have r : Seq Γ (imp (query 210 211 212) (mem 212 50)) :=
    (h.second.inst 211 (by decide +kernel)).inst 212 (by decide +kernel)
  have u : Seq Γ (imp (mem 211 6) (ex 37 (uniqueAt 210 211 37))) :=
    h.first.second.inst 211 (by decide +kernel)
  have v : Seq Γ (ex 212 (uniqueAt 210 211 212)) := Alpha.convert (u.mp Seq.top) (by decide +kernel)
  have a : Seq Γ (ex 212 (conj (mem 212 50) (query 210 211 212))) := by
    apply Seq.obtainEx v _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 212 (Seq.pair (r.weak.mp Seq.top.first) Seq.top.first)
  exact (Seq.gen 211 a.intro (fresh (by decide +kernel))).intro.proof

private def initial (_x y : Nat) := eq 212 y
private def changeAt (x y : Nat) :=
  conj (imp (eq x 211) (eq 212 y)) (imp (neg (eq x 211)) (query 210 x y))

private def initGraph : Tree (ex 23 (data initial)) := by
  have s : Relation.Slots (rel initial) := by constructor <;> rfl
  have h : Seq [] (ex 23 (Relation.separated (rel initial))) :=
    Alpha.convert (Seq.mp.liftTree (Separate.matrixSep (rel initial) (by decide +kernel))) (by decide +kernel)
  exact form initial s h.proof (by decide +kernel)

private def writeGraph : Tree (ex 23 (data changeAt)) := by
  have s : Relation.Slots (rel changeAt) := by constructor <;> rfl
  have h : Seq [] (ex 23 (Relation.separated (rel changeAt))) :=
    Alpha.convert (Seq.mp.liftTree (Separate.matrixSep (rel changeAt) (by decide +kernel))) (by decide +kernel)
  exact form changeAt s h.proof (by decide +kernel)

private def seedTotal : Rule (conj (mem 212 50) (read initial)) (total 23 6) := by
  let p := conj (mem 212 50) (read initial)
  let Γ := [mem 36 6,p]
  have h : Seq Γ p := Seq.top.weak
  have a : Seq Γ (iff (query 23 36 212) (rel initial 36 212)) :=
    (h.second.inst 36 (by decide +kernel)).inst 212 (by decide +kernel)
  have b : Seq Γ (iff (query 23 36 38) (rel initial 36 38)) :=
    (h.second.inst 36 (by decide +kernel)).inst 38 (by decide +kernel)
  have q := a.second.mp (Seq.pair Seq.top (Seq.pair h.first (Seq.ax (.refl 212))))
  have u := Seq.gen 38 (Seq.intro (b.first.weak.mp Seq.top).second.second) (fresh (by decide +kernel))
  have t : Seq Γ (ex 37 (uniqueAt 23 36 37)) :=
    Alpha.convert (Seq.witness 212 (Seq.pair q u)) (by decide +kernel)
  exact (Seq.gen 36 t.intro (fresh (by decide +kernel))).intro.proof

def seed : Rule (mem 212 50) (ex 210 (maps 210 50)) := by
  have h : Seq [data initial,mem 212 50] (data initial) := Seq.top
  have u := (Seq.mp.liftTree seedTotal).mp (Seq.pair Seq.top.weak h.second)
  have q : Seq [data initial,mem 212 50] (maps 23 50) :=
    Seq.pair (Seq.pair h.first.first u) h.first.second
  have v : Seq [mem 212 50] (ex 23 (maps 23 50)) :=
    Seq.obtainEx (Seq.mp.liftTree initGraph) (Seq.witness 23 q) (fresh (by decide +kernel)) (by decide +kernel)
  have z : Seq [mem 212 50] (ex 210 (maps 210 50)) := Alpha.convert v (by decide +kernel)
  exact z.intro.proof

private def input := conj (maps 210 50) (conj (mem 211 6) (mem 212 50))
private def ctx := conj input (read changeAt)

private def changed : Rule ctx (uniqueAt 23 211 212) := by
  have h : Seq [ctx] ctx := Seq.top
  have a : Seq [ctx] (iff (query 23 211 212) (rel changeAt 211 212)) :=
    (h.second.inst 211 (by decide +kernel)).inst 212 (by decide +kernel)
  have b : Seq [ctx] (iff (query 23 211 38) (rel changeAt 211 38)) :=
    (h.second.inst 211 (by decide +kernel)).inst 38 (by decide +kernel)
  have s : Seq [ctx] (changeAt 211 212) := Seq.pair (Seq.intro (Seq.ax (.refl 212)))
    (Seq.intro (Seq.boom (Seq.ax (.refl 211)) Seq.top))
  have q := a.second.mp (Seq.pair h.first.second.first (Seq.pair h.first.second.second s))
  have u := Seq.gen 38 (Seq.intro ((b.first.weak.mp Seq.top).second.second.first.mp
    (Seq.ax (.refl 211)))) (fresh (by decide +kernel))
  exact (Seq.pair q u).intro.proof

private def unchanged : Rule ctx (off 211 210 23) := by
  let p := conj (neg (eq 200 211)) (query 210 200 201)
  let Γ := [p,ctx]
  have h : Seq Γ ctx := Seq.top.weak
  have z : Seq Γ p := Seq.top
  have a : Seq Γ (iff (query 23 200 201) (rel changeAt 200 201)) :=
    (h.second.inst 200 (by decide +kernel)).inst 201 (by decide +kernel)
  have d : Seq Γ (imp (query 210 200 201) (mem 200 6)) :=
    (((Seq.mp.liftTree atIndex).mp h.first.first).inst 200 (by decide +kernel)).inst 201 (by decide +kernel)
  have r : Seq Γ (imp (query 210 200 201) (mem 201 50)) :=
    (h.first.first.second.inst 200 (by decide +kernel)).inst 201 (by decide +kernel)
  have v : Seq Γ (changeAt 200 201) :=
    Seq.pair (Seq.intro (Seq.boom Seq.top z.first.weak)) (Seq.intro z.second.weak)
  have q := a.second.mp (Seq.pair (d.mp z.second) (Seq.pair (r.mp z.second) v))
  exact (Seq.gen 200 (Seq.gen 201 q.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

private def atOther : Rule ctx (imp (mem 36 6) (imp (neg (eq 36 211))
    (ex 37 (uniqueAt 23 36 37)))) := by
  let Γ := [neg (eq 36 211),mem 36 6,ctx]
  have h : Seq Γ ctx := Seq.top.weak.weak
  have n : Seq Γ (neg (eq 36 211)) := Seq.top
  have r : Seq Γ (imp (conj (neg (eq 36 211)) (query 210 36 37)) (query 23 36 37)) :=
    (((Seq.mp.liftTree unchanged).mp h).inst 36 (by decide +kernel)).inst 37 (by decide +kernel)
  have b : Seq Γ (iff (query 23 36 38) (rel changeAt 36 38)) :=
    (h.second.inst 36 (by decide +kernel)).inst 38 (by decide +kernel)
  have t : Seq Γ (ex 37 (uniqueAt 23 36 37)) := by
    apply Seq.obtainEx (h.first.first.first.second.spec.mp Seq.top.weak)
      _ (fresh (by decide +kernel)) (by decide +kernel)
    have u : Seq (uniqueAt 210 36 37::Γ) (uniqueAt 210 36 37) := Seq.top
    have q := r.weak.mp (Seq.pair n.weak u.first)
    have y := (b.first.weak.weak.mp (Seq.top : Seq (query 23 36 38::uniqueAt 210 36 37::Γ)
      (query 23 36 38))).second.second.second.mp n.weak.weak
    have w := Seq.gen 38 (u.second.spec.weak.mp y).intro (fresh (by decide +kernel))
    exact Seq.witness 37 (Seq.pair q w)
  exact t.intro.intro.intro.proof

private def writeTotal : Rule ctx (total 23 6) := by
  let p := ex 37 (uniqueAt 23 36 37)
  let Γ := [mem 36 6,ctx]
  have h : Seq Γ ctx := Seq.top.weak
  have c : Seq Γ (ex 37 (uniqueAt 23 211 37)) :=
    Alpha.convert (Seq.witness 212 ((Seq.mp.liftTree changed).mp h)) (by decide +kernel)
  have a : Seq (eq 36 211::neg p::Γ) (neg (ex 37 (uniqueAt 23 211 37))) :=
    eqMove Seq.top (Seq.top.weak : Seq (eq 36 211::neg p::Γ) (neg p)) (by decide +kernel)
  have n : Seq (neg p::Γ) (neg (eq 36 211)) := Seq.deny c.weak.weak a
  have z := ((Seq.mp.liftTree atOther).mp h).mp Seq.top
  exact (Seq.gen 36 (Seq.raa (z.weak.mp n) Seq.top).intro (fresh (by decide +kernel))).intro.proof

def update : Rule (conj (maps 210 50) (conj (mem 211 6) (mem 212 50))) (ex 213 (conj (maps 213 50)
    (conj (off 211 210 213) (query 213 211 212)))) := by
  let Γ := [data changeAt,input]
  have x : Seq Γ (data changeAt) := Seq.top
  have h : Seq Γ ctx := Seq.pair Seq.top.weak x.second
  have t := (Seq.mp.liftTree writeTotal).mp h
  have f : Seq Γ (maps 23 50) := Seq.pair (Seq.pair x.first.first t) x.first.second
  have s := (Seq.mp.liftTree unchanged).mp h
  have v := ((Seq.mp.liftTree changed).mp h).first
  have z : Seq [input] (ex 23 (conj (maps 23 50) (conj (off 211 210 23) (query 23 211 212)))) :=
    Seq.obtainEx (Seq.mp.liftTree writeGraph) (Seq.witness 23 (Seq.pair f (Seq.pair s v)))
      (fresh (by decide +kernel)) (by decide +kernel)
  have a : Seq [input] (ex 213 (conj (maps 213 50)
      (conj (off 211 210 213) (query 213 211 212)))) := Alpha.convert z (by decide +kernel)
  exact a.intro.proof

end LTF.UG2.Assignment