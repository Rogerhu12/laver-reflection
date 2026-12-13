import LTF.C.RankPair

/-! Directedness for two rank indices. The height assumptions are
the transitivity, linearity and no-last-element parts of the limit
formula. No choice of bounds as a function is required. -/
namespace LTF.C.Hilbert.LimitPair
open Formula
open RankPair (directed limitPoint)
open Endpoint (trans)

def inside := conj (mem 34 30) (mem 35 30)
def forward := imp (neg (mem 34 35)) (eq 34 35)
def linear := all 34 (all 35 (imp inside (imp (neg forward) (mem 35 34))))
def down := all 36 (imp (mem 36 30) (trans 36))
def over (i : Nat) := conj (mem 36 30) (mem i 36)
def step := all 34 (imp (mem 34 30) (ex 36 (over 34)))
def limit := conj down (conj linear step)
def bound := ex 36 (limitPoint 34 35 36)

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def left : Seq [over 34,mem 35 34,inside,limit] bound := by
  let Γ := [over 34,mem 35 34,inside,limit]
  have d : Seq Γ limit := Seq.top.weak.weak.weak
  have h : Seq Γ (over 34) := Seq.top
  have f : Seq Γ (imp (mem 34 36) (all 41 (imp (mem 41 34) (mem 41 36)))) :=
    (d.first.spec.mp h.first).inst 34 (by decide)
  have u : Seq Γ (imp (mem 35 34) (mem 35 36)) := (f.mp h.second).inst 35 (by decide)
  exact Seq.witness 36 (Seq.pair h.first (Seq.pair h.second (u.mp Seq.top.weak)))

private def right : Seq [over 35,forward,inside,limit] bound := by
  let Γ := [over 35,forward,inside,limit]
  have d : Seq Γ limit := Seq.top.weak.weak.weak
  have h : Seq Γ (over 35) := Seq.top
  have r : Seq Γ forward := Seq.top.weak
  have f : Seq Γ (imp (mem 35 36) (all 41 (imp (mem 41 35) (mem 41 36)))) :=
    (d.first.spec.mp h.first).inst 35 (by decide)
  have u : Seq Γ (imp (mem 34 35) (mem 34 36)) := (f.mp h.second).inst 34 (by decide)
  have n : Seq (neg (mem 34 36)::Γ) (neg (mem 34 35)) :=
    Seq.deny (u.weak.weak.mp Seq.top) Seq.top.weak
  have y : Seq (neg (mem 34 36)::Γ) (neg (mem 35 36)) :=
    eqMove (r.weak.mp n) Seq.top (by decide)
  exact Seq.witness 36 (Seq.pair h.first (Seq.pair (Seq.raa h.second.weak y) h.second))

def derive : Tree (imp limit directed) := by
  let Γ := [inside,limit]
  have d : Seq Γ limit := Seq.top.weak
  have p : Seq Γ inside := Seq.top
  have t := d.second.second
  have u := t.spec.mp p.first
  have f : Seq Γ (imp (mem 35 30) (ex 36 (over 35))) := t.inst 35 (by decide)
  have v := f.mp p.second
  have a : Seq Γ (imp (mem 35 34) bound) :=
    Seq.intro (Seq.obtainEx u.weak left (fresh (by decide)) (by decide))
  have b : Seq Γ (imp forward bound) :=
    Seq.intro (Seq.obtainEx v.weak right (fresh (by decide)) (by decide))
  have k := d.second.first.spec.spec.mp p
  have n : Seq (neg bound::Γ) (neg forward) :=
    Seq.deny (b.weak.weak.mp Seq.top) Seq.top.weak
  have q := Seq.raa (a.weak.mp (k.weak.mp n)) Seq.top
  exact (Seq.gen 34 (Seq.gen 35 q.intro (fresh (by decide))) (fresh (by decide))).intro.proof

def input := conj RankBridge.raw (conj (RankPair.layer 30 31) (conj RankPair.total limit))
def fromLimit : Tree (imp input RankPair.result) := by
  have h : Seq [input] input := Seq.top
  have d := (Seq.mp.liftTree derive).mp h.second.second.second
  have v : Seq [input] RankPair.input :=
    Seq.pair h.first (Seq.pair h.second.first (Seq.pair h.second.second.first d))
  exact ((Seq.mp.liftTree RankPair.derive).mp v).intro.proof

end LTF.C.Hilbert.LimitPair
