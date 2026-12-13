import LTF.C.SegmentFill

/-! When the same right segment is returned for two query points,
one of its presenting layers contains both points. -/
namespace LTF.C.Hilbert.SegmentCoherence
open Formula
open Height (segments D gamma cell tests pairAt inSquare)
open Descent (edge)
open RankRule (sub)
open SegmentGraph (right below segment keep law atLevel)
open SegmentFill (both)

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def other := conj (mem 31 gamma) (EntryCanon.query RankRule.H 31 32)
def comparable := all 24 (all 25 (all 31 (all 32
  (imp (conj below other) (imp (neg (sub 25 32)) (sub 32 25))))))
def same := iff (cell 17) (cell right)
def coherent := tests D (all 17 (imp both same))

def visible : Tree (imp (segment 25 17) (imp (inSquare 25) same)) := by
  let Γ := [inSquare 25,segment 25 17]
  have d : Seq Γ (segment 25 17) := Seq.top.weak
  have p : Seq Γ (inSquare 25) := Seq.top
  have e : Seq Γ (iff (mem 7 17) (conj (mem 7 right) (keep 25 7))) :=
    d.inst 7 (by decide)
  have u : Seq Γ same := by
    apply Seq.pair
    · apply Seq.intro
      have h : Seq (cell 17::Γ) (cell 17) := Seq.top
      apply Seq.obtainEx h _ (fr (by decide)) (by decide)
      let a := conj (mem 7 17) (pairAt 7)
      have z : Seq (a::cell 17::Γ) a := Seq.top
      exact Seq.witness 7 (Seq.pair (e.first.weak.weak.mp z.first).first z.second)
    · apply Seq.intro
      have h : Seq (cell right::Γ) (cell right) := Seq.top
      apply Seq.obtainEx h _ (fr (by decide)) (by decide)
      let a := conj (mem 7 right) (pairAt 7)
      have z : Seq (a::cell right::Γ) a := Seq.top
      have k := Seq.witness 15 (Seq.witness 16 (Seq.pair p.weak.weak z.second))
      exact Seq.witness 7 (Seq.pair (e.second.weak.weak.mp (Seq.pair z.first k)) z.second)
  exact u.intro.intro.proof

private def left := atLevel 15 17
private def rightLevel := conj other (conj (mem 16 32) (segment 32 17))
private def ctx := [both,inSquare D,law segments,comparable]
private def witnesses := rightLevel::ex 32 rightLevel::left::ex 25 left::ctx

private def read : Seq witnesses same := by
  have r : Seq witnesses rightLevel := Seq.top
  have l : Seq witnesses left := Seq.top.weak.weak
  have c : Seq witnesses comparable := Seq.top.weak.weak.weak.weak.weak.weak.weak
  have k := c.spec.spec.spec.spec.mp (Seq.pair l.first r.first)
  have a : Seq witnesses (imp (inSquare 25) same) :=
    (Seq.mp.liftTree visible).mp l.second.second
  have b : Seq witnesses (imp (inSquare 32) same) :=
    ((Seq.mp.liftTree (Tree.generalize 25 visible)).inst 32
      (by decide +kernel)).mp r.second.second
  have u : Seq witnesses (imp (sub 25 32) same) := by
    have h : Seq (sub 25 32::witnesses) (sub 25 32) := Seq.top
    have t : Seq (sub 25 32::witnesses) (imp (mem 15 25) (mem 15 32)) :=
      h.inst 15 (by decide)
    exact Seq.intro (b.weak.mp (Seq.pair (t.mp l.second.first.weak) r.second.first.weak))
  have v : Seq witnesses (imp (sub 32 25) same) := by
    have h : Seq (sub 32 25::witnesses) (sub 32 25) := Seq.top
    exact Seq.intro (a.weak.mp (Seq.pair l.second.first.weak (h.spec.mp r.second.first.weak)))
  have n : Seq (neg same::witnesses) (neg (sub 25 32)) :=
    Seq.deny (u.weak.weak.mp Seq.top) Seq.top.weak
  exact Seq.raa (v.weak.mp (k.weak.mp n)) Seq.top

private def point : Seq ctx same := by
  have h : Seq ctx (law segments) := Seq.top.weak.weak
  have p : Seq ctx both := Seq.top
  have l : Seq ctx (ex 24 (ex 25 left)) := (h.spec.spec.first.mp p.first).second
  have a : Seq ctx (iff (edge segments 16 17) (SegmentGraph.eligible 16 17)) :=
    (h.inst 16 (by decide +kernel)).spec
  have r : Seq ctx (ex 31 (ex 32 rightLevel)) :=
    Alpha.convert (a.first.mp p.second).second (by decide +kernel)
  apply Seq.obtainEx l _ (fr (by decide +kernel)) (by decide)
  apply Seq.obtainEx Seq.top _ (fr (by decide +kernel)) (by decide)
  apply Seq.obtainEx r.weak.weak _ (fr (by decide +kernel)) (by decide)
  exact Seq.obtainEx Seq.top read (fr (by decide +kernel)) (by decide)

def derive : Tree (imp comparable (imp (law segments) coherent)) := by
  have h := Seq.gen 17 point.intro (fr (by decide +kernel))
  have u := Seq.gen 16 h.intro (fr (by decide +kernel))
  exact (Seq.gen 15 u (fr (by decide +kernel))).intro.intro.proof

#check derive
#print axioms derive

end LTF.C.Hilbert.SegmentCoherence
