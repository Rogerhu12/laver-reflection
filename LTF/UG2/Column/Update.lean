/- Adapted for the G14 column construction from LTF/UG3/Update.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.Four
import LTF.UG2.Column.Relation

/-! Seed an assignment with one value and update a single coordinate.
The domain need not have standard length. -/
namespace LTF.UG2.Column.Four
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open AtomicClause (maps)
open Ordered (op)
open Descent (edge)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def casesOnEq {Γ : List Formula} {p q : Formula}
    (yes : Seq (p::Γ) q) (no : Seq (neg p::Γ) q) : Seq Γ q := by
  have n : Seq (neg q::Γ) (neg p) := Seq.deny (yes.intro.weak.weak.mp Seq.top) Seq.top.weak
  exact Seq.raa (no.intro.weak.mp n) Seq.top

private def clean (f : Nat) := all 36 (imp (mem 36 f)
  (ex 37 (ex 38 (conj (mem 37 6) (op 36 37 38)))))
private def atVal (k i y : Nat) := conj (mem i 6) (conj (imp (eq i k) (eq 31 y))
  (imp (neg (eq i k)) (query 45 i y)))
private def seedGraph := conj (clean 45)
  (all 36 (all 37 (iff (query 45 36 37) (conj (mem 36 6) (eq 31 37)))))
private def newGraph := conj (clean 46) (all 36 (all 37 (iff (query 46 36 37) (atVal 20 36 37))))
private def input := conj (maps 45 6 3) (conj (mem 20 6) (mem 31 3))
private def named := all 37 (imp (mem 37 6) (query 45 37 31))
private def off := all 70 (all 71 (imp (conj (neg (eq 70 20)) (query 45 70 71))
  (query 46 70 71)))
private def changed := conj (maps 46 6 3) (conj off (query 46 20 31))

private def initial : Rule (mem 31 3) (imp seedGraph (conj (maps 45 6 3) named)) := by
  let Γ := [seedGraph,mem 31 3]
  have h : Seq Γ seedGraph := Seq.top
  have u : Seq Γ (mem 31 3) := Seq.top.weak
  have r : Seq Γ (iff (query 45 36 31) (conj (mem 36 6) (eq 31 31))) :=
    h.second.spec.inst 31 (by decide)
  have a : Seq Γ (all 36 (imp (mem 36 6) (query 45 36 31))) :=
    Seq.gen 36 (Seq.intro (r.second.weak.mp (Seq.pair Seq.top (Seq.ax (.refl 31)))))
      (fresh (by decide))
  have b : Seq Γ (iff (query 45 36 38) (conj (mem 36 6) (eq 31 38))) :=
    h.second.spec.inst 38 (by decide)
  have i : Seq Γ (all 38 (imp (query 45 36 38) (eq 31 38))) :=
    Seq.gen 38 (Seq.intro (b.first.weak.mp Seq.top).second) (fresh (by decide))
  have w : Seq Γ (Coordinate.total 45 6) := by
    apply Seq.gen 36 _ (fresh (by decide))
    apply Seq.intro
    let n := all 37 (neg (conj (query 45 36 37)
      (all 38 (imp (query 45 36 38) (eq 37 38)))))
    have t : Seq (n::mem 36 6::Γ) n := Seq.top
    exact Seq.deny (Seq.pair (a.spec.weak.weak.mp Seq.top.weak) i.weak.weak)
      (t.inst 31 (by decide))
  have c : Seq (query 45 36 37::Γ) (eq 31 37) := (h.second.spec.spec.first.weak.mp Seq.top).second
  have v : Seq (query 45 36 37::Γ) (mem 37 3) := eqMove c u.weak rfl
  have z := Seq.gen 36 (Seq.gen 37 v.intro (fresh (by decide))) (fresh (by decide))
  have j : Seq Γ named := Alpha.convert a (by decide)
  exact (Seq.pair (Seq.pair (Seq.pair h.first w) z) j).intro.intro.proof

private def total : Rule input (imp newGraph (Coordinate.total 46 6)) := by
  let Γ := [mem 36 6,newGraph,input]
  have h : Seq Γ newGraph := Seq.top.weak
  have b : Seq Γ input := Seq.top.weak.weak
  have d : Seq Γ (mem 36 6) := Seq.top
  have t : Seq Γ (iff (query 46 36 38) (atVal 20 36 38)) := h.second.spec.inst 38 (by decide)
  let good := conj (query 46 36 37) (all 38 (imp (query 46 36 38) (eq 37 38)))
  have a : Seq (eq 36 20::Γ) (ex 37 good) := by
    let Δ := eq 36 20::Γ
    have e : Seq Δ (eq 36 20) := Seq.top
    have p : Seq Δ (iff (query 46 36 31) (atVal 20 36 31)) :=
      h.second.spec.weak.inst 31 (by decide)
    have q := p.second.mp (Seq.pair d.weak (Seq.pair (Seq.intro (Seq.ax (.refl 31)))
      (Seq.intro (Seq.boom e.weak Seq.top))))
    have x : Seq (query 46 36 38::Δ) (eq 31 38) :=
      (t.first.weak.weak.mp Seq.top).second.first.mp e.weak
    let n := all 37 (neg good)
    have f : Seq (n::Δ) n := Seq.top
    exact Seq.deny (Seq.pair q (Seq.gen 38 x.intro (fresh (by decide)))).weak
      (f.inst 31 (by decide))
  have z : Seq (neg (eq 36 20)::Γ) (ex 37 good) := by
    apply Seq.obtainEx (b.first.first.second.spec.mp d).weak _ (fresh (by decide)) (by decide)
    let old := conj (query 45 36 37) (all 38 (imp (query 45 36 38) (eq 37 38)))
    let Δ := old::neg (eq 36 20)::Γ
    have l : Seq Δ old := Seq.top
    have e : Seq Δ (neg (eq 36 20)) := Seq.top.weak
    have q := h.second.spec.spec.second.weak.weak.mp (Seq.pair d.weak.weak
      (Seq.pair (Seq.intro (Seq.boom Seq.top e.weak)) l.first.weak.intro))
    have y : Seq (query 46 36 38::Δ) (query 45 36 38) :=
      (t.first.weak.weak.weak.mp Seq.top).second.second.mp e.weak
    exact Seq.witness 37 (Seq.pair q
      (Seq.gen 38 (l.second.spec.weak.mp y).intro (fresh (by decide))))
  have m := casesOnEq a z
  exact (Seq.gen 36 m.intro (fresh (by decide))).intro.intro.proof

private def inRange : Rule input (imp newGraph (all 36 (all 37
    (imp (query 46 36 37) (mem 37 3))))) := by
  let Γ := [query 46 36 37,newGraph,input]
  have h : Seq Γ newGraph := Seq.top.weak
  have b : Seq Γ input := Seq.top.weak.weak
  have t := h.second.spec.spec.first.mp (Seq.top (p := query 46 36 37))
  have a : Seq (eq 36 20::Γ) (mem 37 3) :=
    eqMove (t.second.first.weak.mp Seq.top) b.second.second.weak rfl
  have z : Seq (neg (eq 36 20)::Γ) (mem 37 3) :=
    b.first.second.spec.spec.weak.mp (t.second.second.weak.mp Seq.top)
  have m := casesOnEq a z
  exact (Seq.gen 36 (Seq.gen 37 m.intro (fresh (by decide)))
    (fresh (by decide))).intro.intro.proof

private def offIndex : Rule input (imp newGraph off) := by
  let Γ := [conj (neg (eq 70 20)) (query 45 70 71),newGraph,input]
  have h : Seq Γ newGraph := Seq.top.weak
  have b : Seq Γ input := Seq.top.weak.weak
  have a : Seq Γ (conj (neg (eq 70 20)) (query 45 70 71)) := Seq.top
  have t : Seq Γ (imp (maps 45 6 3) (imp (query 45 70 71) (mem 70 6))) :=
    (((((Seq.mp.liftTree (.generalize 30 (.generalize 31 (.generalize 32 (.generalize 33
      (.generalize 34 Tuple.domain)))))).inst 45 (by decide)).inst 70 (by decide)).inst 71
      (by decide)).inst 6 (by decide)).inst 3 (by decide)
  have m := (t.mp b.first).mp a.second
  have p : Seq Γ (iff (query 46 70 71) (atVal 20 70 71)) :=
    (h.second.inst 70 (by decide)).inst 71 (by decide)
  have q := p.second.mp (Seq.pair m (Seq.pair (Seq.intro (Seq.boom Seq.top a.first.weak))
    a.second.weak.intro))
  exact (Seq.gen 70 (Seq.gen 71 q.intro (fresh (by decide)))
    (fresh (by decide))).intro.intro.proof

private def updateAt : Rule input (imp newGraph changed) := by
  let Γ := [newGraph,input]
  have h : Seq Γ newGraph := Seq.top
  have b : Seq Γ input := Seq.top.weak
  have t : Seq Γ (iff (query 46 20 31) (atVal 20 20 31)) :=
    (h.second.inst 20 (by decide)).inst 31 (by decide)
  have x := t.second.mp (Seq.pair b.second.first (Seq.pair (Seq.intro (Seq.ax (.refl 31)))
    (Seq.intro (Seq.boom (Seq.ax (.refl 20)) Seq.top))))
  have a := ((Seq.mp.liftTree total).mp b).mp h
  have y := ((Seq.mp.liftTree inRange).mp b).mp h
  have z := ((Seq.mp.liftTree offIndex).mp b).mp h
  exact (Seq.pair (Seq.pair (Seq.pair h.first a) y) (Seq.pair z x)).intro.intro.proof

private def constantAt (i y : Nat) := conj (mem i 6) (eq 31 y)

private def seedBound : Rule (mem 31 3) (Relation.boundLaw (constantAt 110 111) 6 3) := by
  let Γ := [constantAt 110 111,mem 31 3]
  have h : Seq Γ (constantAt 110 111) := Seq.top
  have q : Seq Γ (mem 111 3) := eqMove h.second (Seq.top (p := mem 31 3)).weak rfl
  have u := Seq.pair h.first q
  exact (Seq.gen 110 (Seq.gen 111 u.intro (fresh (by decide))) (fresh (by decide))).intro.proof

private def editBound : Rule input (Relation.boundLaw (atVal 20 110 111) 6 3) := by
  let Γ := [atVal 20 110 111,input]
  have h : Seq Γ (atVal 20 110 111) := Seq.top
  have b : Seq Γ input := Seq.top.weak
  have t : Seq Γ (imp (query 45 110 111) (mem 111 3)) :=
    (b.first.second.inst 110 (by decide)).inst 111 (by decide)
  have a : Seq (eq 110 20::Γ) (mem 111 3) :=
    eqMove (h.second.first.weak.mp Seq.top) b.second.second.weak rfl
  have z : Seq (neg (eq 110 20)::Γ) (mem 111 3) :=
    t.weak.mp (h.second.second.weak.mp Seq.top)
  have u := Seq.pair h.first (casesOnEq a z)
  exact (Seq.gen 110 (Seq.gen 111 u.intro (fresh (by decide))) (fresh (by decide))).intro.proof

private def initGraph : Rule (mem 31 3) (ex 45 seedGraph) := by
  let p := constantAt 110 111
  let r := conj (Relation.clean p 45) (Relation.reading p 45)
  let Γ := [r,(mem 31 3)]
  have q : Seq [(mem 31 3)] (Relation.boundLaw p 6 3) := (Seq.mp.liftTree seedBound).mp Seq.top
  have x : Seq [(mem 31 3)] (ex 45 r) :=
    (Seq.mp.liftTree (Relation.buildClean p 6 3 45 (by constructor <;> rfl))).mp q
  have h : Seq Γ r := Seq.top
  have c : Seq Γ (clean 45) := by
    have v : Seq (mem 205 45::Γ) (ex 203 (ex 204
        (conj (mem 203 6) (op 205 203 204)))) := by
      apply Seq.obtainEx (h.first.spec.weak.mp Seq.top) _ (fresh (by decide)) (by decide)
      apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
      let s := conj (op 205 203 204) (constantAt 203 204)
      have t : Seq (s::ex 204 s::mem 205 45::Γ) s := Seq.top
      exact Seq.witness 203 (Seq.witness 204 (Seq.pair t.second.first t.first))
    exact Alpha.convert (Seq.gen 205 v.intro (fresh (by decide))) (by decide)
  have a : Seq Γ (iff (query 45 110 111) (edge 45 110 111)) :=
    (((Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22
      EntryCanon.canonical)))).inst 45 (by decide)).inst 110 (by decide)).inst 111 (by decide)
  have b : Seq Γ (iff (query 45 110 111) p) := Seq.pair
    (Seq.intro (h.second.spec.spec.first.weak.mp (a.first.weak.mp Seq.top)))
    (Seq.intro (a.second.weak.mp (h.second.spec.spec.second.weak.mp Seq.top)))
  have t : Seq Γ (all 36 (all 37 (iff (query 45 36 37) (constantAt 36 37)))) :=
    Alpha.convert (Seq.gen 110 (Seq.gen 111 b (fresh (by decide))) (fresh (by decide))) (by decide)
  have u : Seq Γ seedGraph := Seq.pair c t
  exact (Seq.obtainEx x (Seq.witness 45 u) (fresh (by decide)) (by decide)).intro.proof

def seed : Rule (mem 31 3) (ex 45 (conj (maps 45 6 3)
    (all 37 (imp (mem 37 6) (query 45 37 31))))) := by
  have h : Seq [(mem 31 3)] (mem 31 3) := Seq.top
  have t := (Seq.mp.liftTree initGraph).mp h
  have b := (Seq.mp.liftTree initial).mp h
  exact (Seq.obtainEx t (Seq.witness 45 (b.weak.mp Seq.top))
    (fresh (by decide)) (by decide)).intro.proof

private def editGraph : Rule input (ex 46 newGraph) := by
  let p := atVal 20 110 111
  let r := conj (Relation.clean p 46) (Relation.reading p 46)
  let Γ := [r,input]
  have q : Seq [input] (Relation.boundLaw p 6 3) := (Seq.mp.liftTree editBound).mp Seq.top
  have x : Seq [input] (ex 46 r) :=
    (Seq.mp.liftTree (Relation.buildClean p 6 3 46 (by constructor <;> rfl))).mp q
  have h : Seq Γ r := Seq.top
  have c : Seq Γ (clean 46) := by
    have v : Seq (mem 205 46::Γ) (ex 203 (ex 204
        (conj (mem 203 6) (op 205 203 204)))) := by
      apply Seq.obtainEx (h.first.spec.weak.mp Seq.top) _ (fresh (by decide)) (by decide)
      apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
      let s := conj (op 205 203 204) (atVal 20 203 204)
      have t : Seq (s::ex 204 s::mem 205 46::Γ) s := Seq.top
      exact Seq.witness 203 (Seq.witness 204 (Seq.pair t.second.first t.first))
    exact Alpha.convert (Seq.gen 205 v.intro (fresh (by decide))) (by decide)
  have a : Seq Γ (iff (query 46 110 111) (edge 46 110 111)) :=
    (((Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22
      EntryCanon.canonical)))).inst 46 (by decide)).inst 110 (by decide)).inst 111 (by decide)
  have b : Seq Γ (iff (query 46 110 111) p) := Seq.pair
    (Seq.intro (h.second.spec.spec.first.weak.mp (a.first.weak.mp Seq.top)))
    (Seq.intro (a.second.weak.mp (h.second.spec.spec.second.weak.mp Seq.top)))
  have t : Seq Γ (all 36 (all 37 (iff (query 46 36 37) (atVal 20 36 37)))) :=
    Alpha.convert (Seq.gen 110 (Seq.gen 111 b (fresh (by decide))) (fresh (by decide))) (by decide)
  have u : Seq Γ newGraph := Seq.pair c t
  exact (Seq.obtainEx x (Seq.witness 46 u) (fresh (by decide)) (by decide)).intro.proof

def update : Rule (conj (maps 45 6 3) (conj (mem 20 6) (mem 31 3)))
    (ex 46 (conj (maps 46 6 3) (conj (all 70 (all 71
      (imp (conj (neg (eq 70 20)) (query 45 70 71)) (query 46 70 71))))
      (query 46 20 31)))) := by
  have h : Seq [input] input := Seq.top
  have t := (Seq.mp.liftTree editGraph).mp h
  have b := (Seq.mp.liftTree updateAt).mp h
  exact (Seq.obtainEx t (Seq.witness 46 (b.weak.mp Seq.top))
    (fresh (by decide)) (by decide)).intro.proof

end LTF.UG2.Column.Four
