import LTF.C.SegmentGraph
import LTF.C.PairEnvelope
import LTF.C.RankPower
import LTF.C.PairExt

/-!
The right factor may be outside D.  For any earlier layer V in D,
two successive power bounds above V contain all pairs of points of V.
Hence the actual restriction of the right factor to V squared lies
in D.  One such restriction supplies both queries of a common segment.
-/
namespace LTF.C.Hilbert.SegmentFill
open Formula
open EntryCanon (query)
open Ordered (op)
open Descent (edge)
open RankRule (sub)
open RankPower (cover)
open Height (segments D cell tests pairAt inSquare)
open SegmentGraph (right segment keep law eligible below)

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def domain := conj (LevelQuery.cells D)
  (conj (RankPower.result.change 31 D) (BoundedGraph.subsetClosed.change 31 D))
def small := conj (mem 25 D) (sub 25 D)
def restriction := ex 17 (conj (mem 17 D) (segment 25 17))

private def chain := conj (cover 25 61) (cover 61 62)
private def coords := conj (mem 37 25) (mem 38 25)
private def ctx := [coords,chain,sub 25 D,LevelQuery.cells D]

private def pairBound : Tree (imp chain (imp coords (imp (op 16 37 38) (mem 16 62)))) := by
  let u := Tree.generalize 60 (Tree.generalize 34 PairEnvelope.boundPair)
  have t : Seq [] (imp chain (imp coords (imp (op 16 37 38) (mem 16 62)))) :=
    ((Seq.mp.liftTree u).inst 25 (by decide)).inst 16 (by decide)
  exact t.proof

private def inside : Seq ctx (query 62 37 38) := by
  have v : Seq ctx coords := Seq.top
  have p : Seq ctx chain := Seq.top.weak
  have b : Seq ctx (sub 25 D) := Seq.top.weak.weak
  have h : Seq ctx (LevelQuery.cells D) := Seq.top.weak.weak.weak
  have z : Seq ctx (query D 37 38) :=
    ((h.inst 37 (by decide)).inst 38 (by decide)).mp
      (Seq.pair ((b.inst 37 (by decide)).mp v.first) ((b.inst 38 (by decide)).mp v.second))
  have k := ((Seq.mp.liftTree pairBound).mp p).mp v
  apply Seq.obtainEx z _ (fr (by decide +kernel)) (by decide)
  let a := conj (mem 16 D) (op 16 37 38)
  have w : Seq (a::ctx) a := Seq.top
  exact Seq.witness 16 (Seq.pair (k.weak.mp w.second) w.second)

private def pairs : Tree (imp (LevelQuery.cells D) (imp (sub 25 D)
    (imp chain (tests 25 (cell 62))))) := by
  let u := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have e : Seq ctx (iff (query 62 37 38) (edge 62 37 38)) :=
    (((Seq.mp.liftTree u).inst 62 (by decide)).inst 37 (by decide)).inst 38 (by decide)
  let Γ := [chain,sub 25 D,LevelQuery.cells D]
  have y := Seq.gen 38 (e.first.mp inside).intro (fr (by decide))
  have g := Seq.gen 37 y (fr (by decide))
  have t : Seq Γ (imp (inSquare 25) (cell 62)) :=
    (g.inst 15 (by decide)).inst 16 (by decide)
  have a := Seq.gen 15 (Seq.gen 16 t (fr (by decide))) (fr (by decide))
  exact a.intro.intro.intro.proof

/-- A pair recovered from a restriction agrees with the pair inside
the upper bound, by extensional uniqueness of the pair object. -/
private def member : Tree (imp (tests 25 (cell 62))
    (imp (keep 25 13) (mem 13 62))) := by
  let Γ := [keep 25 13,tests 25 (cell 62)]
  have h : Seq Γ (tests 25 (cell 62)) := Seq.top.weak
  have d : Seq Γ (mem 13 62) := by
    apply Seq.obtainEx Seq.top _ (fr (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fr (by decide)) (by decide)
    let p := conj (inSquare 25) (pairAt 13)
    let Δ := p::ex 16 p::Γ
    have a : Seq Δ p := Seq.top
    have b := h.weak.weak.spec.spec.mp a.first
    apply Seq.obtainEx b _ (fr (by decide)) (by decide)
    let w := conj (mem 7 62) (pairAt 7)
    have z : Seq (w::Δ) w := Seq.top
    have e := ((Seq.mp.liftTree PairExt.unique).mp z.second).mp a.second.weak
    exact eqMove e z.first rfl
  exact d.intro.intro.proof

private def separate : Tree (ex 29 (segment 25 29)) := by
  let p := keep 25 0
  let q := all p.domain (ex p.subset p.defining)
  have d : Seq [] q := ⟨Tree.omitBind q q.bound (.leaf (.separation p))⟩
  have s : Seq [] (ex 29 (segment 25 29)) := d.inst right (by decide)
  exact s.proof

private def included : Tree (imp (tests 25 (cell 62)) (imp (segment 25 29)
    (all 34 (imp (mem 34 29) (mem 34 62))))) := by
  let Γ := [segment 25 29,tests 25 (cell 62)]
  have h : Seq Γ (segment 25 29) := Seq.top
  have d : Seq Γ (iff (mem 13 29) (conj (mem 13 right) (keep 25 13))) :=
    h.inst 13 (by decide)
  have a : Seq Γ (imp (keep 25 13) (mem 13 62)) :=
    (Seq.mp.liftTree member).mp Seq.top.weak
  have b : Seq Γ (imp (mem 13 29) (mem 13 62)) :=
    Seq.intro (a.weak.mp (d.first.weak.mp Seq.top).second)
  have g := Seq.gen 13 b (fr (by decide))
  exact (Seq.gen 34 (g.inst 34 (by decide)) (fr (by decide))).intro.intro.proof

private def firstBound := conj (mem 61 D) (cover 25 61)
private def secondBound := conj (mem 62 D) (cover 61 62)

private def again : Tree (imp domain (imp (mem 61 D) (ex 62 secondBound))) := by
  have a : Seq [domain] domain := Seq.top
  have b : Seq [domain] (imp (mem 60 D) (ex 62 (conj (mem 62 D) (cover 60 62)))) :=
    Alpha.convert a.second.first.spec (by decide +kernel)
  have t : Seq [domain] (imp (mem 61 D) (ex 62 secondBound)) :=
    (Seq.gen 60 b (fr (by decide))).inst 61 (by decide)
  exact t.intro.proof

private def enter : Seq [secondBound,firstBound,small,domain] restriction := by
  let Γ := [secondBound,firstBound,small,domain]
  have a : Seq Γ secondBound := Seq.top
  have b : Seq Γ firstBound := Seq.top.weak
  have s : Seq Γ small := Seq.top.weak.weak
  have h : Seq Γ domain := Seq.top.weak.weak.weak
  have k := (((Seq.mp.liftTree pairs).mp h.first).mp s.second).mp
    (Seq.pair b.second a.second)
  have inc := (Seq.mp.liftTree included).mp k
  have subtest : Seq Γ (imp (all 34 (imp (mem 34 29) (mem 34 62))) (mem 29 D)) :=
    ((h.second.second.inst 62 (by decide)).mp a.first).inst 29 (by decide)
  apply Seq.obtainEx (Seq.mp.liftTree separate) _ (fr (by decide +kernel)) (by decide)
  have u : Seq (segment 25 29::Γ) (segment 25 29) := Seq.top
  have w := Seq.pair (subtest.weak.mp (inc.weak.mp u)) u
  let n := all 17 (neg (conj (mem 17 D) (segment 25 17)))
  have z : Seq (n::segment 25 29::Γ) n := Seq.top
  exact Seq.deny w.weak (z.inst 29 (by decide))

/-- The witness is a set in D and is exactly the prescribed restriction. -/
def restrict : Tree (imp domain (imp small restriction)) := by
  have d : Seq [small,domain] restriction := by
    have h : Seq [small,domain] domain := Seq.top.weak
    have s : Seq [small,domain] small := Seq.top
    have t : Seq [small,domain] (ex 61 firstBound) :=
      (h.second.first.inst 25 (by decide)).mp s.first
    apply Seq.obtainEx t _ (fr (by decide)) (by decide)
    have w : Seq [firstBound,small,domain] firstBound := Seq.top
    exact Seq.obtainEx (((Seq.mp.liftTree again).mp h.weak).mp w.first)
      enter (fr (by decide)) (by decide)
  exact d.intro.intro.proof

def window := conj below (conj small (inSquare 25))
def common := tests D (ex 24 (ex 25 window))
def both := conj (edge segments 15 17) (edge segments 16 17)
def filled := tests D (ex 17 both)

private def twoEdges : Seq [conj (mem 17 D) (segment 25 17),window,
    ex 25 window,inSquare D,common,law segments,domain] both := by
  let Γ := [conj (mem 17 D) (segment 25 17),window,
    ex 25 window,inSquare D,common,law segments,domain]
  have s : Seq Γ (conj (mem 17 D) (segment 25 17)) := Seq.top
  have w : Seq Γ window := Seq.top.weak
  have p : Seq Γ (inSquare D) := Seq.top.weak.weak.weak
  have r : Seq Γ (law segments) := Seq.top.weak.weak.weak.weak.weak
  have x : Seq Γ (eligible 15 17) := Seq.pair (Seq.pair p.first s.first)
    (Seq.witness 24 (Seq.witness 25
      (Seq.pair w.first (Seq.pair w.second.second.first s.second))))
  have y : Seq Γ (eligible 16 17) := Seq.pair (Seq.pair p.second s.first)
    (Seq.witness 24 (Seq.witness 25
      (Seq.pair w.first (Seq.pair w.second.second.second s.second))))
  have t : Seq Γ (iff (edge segments 16 17) (eligible 16 17)) :=
    (r.inst 16 (by decide +kernel)).spec
  exact Seq.pair (r.spec.spec.second.mp x) (t.second.mp y)

def fill : Tree (imp domain (imp (law segments) (imp common filled))) := by
  have d : Seq [common,law segments,domain] filled := by
    apply Seq.gen 15 _ (fr (by decide +kernel))
    apply Seq.gen 16 _ (fr (by decide +kernel))
    apply Seq.intro
    let Γ := [inSquare D,common,law segments,domain]
    have e : Seq Γ common := Seq.top.weak
    have h : Seq Γ domain := Seq.top.weak.weak.weak
    apply Seq.obtainEx (e.spec.spec.mp Seq.top) _ (fr (by decide +kernel)) (by decide)
    apply Seq.obtainEx Seq.top _ (fr (by decide +kernel)) (by decide)
    have w : Seq (window::ex 25 window::Γ) window := Seq.top
    have t := ((Seq.mp.liftTree restrict).mp h.weak.weak).mp w.second.first
    exact Seq.obtainEx t (Seq.witness 17 twoEdges) (fr (by decide +kernel)) (by decide)
  exact d.intro.intro.intro.proof

def result := ex segments
  (conj (law segments) (conj (SegmentGraph.bounded segments) filled))

def derive : Tree (imp domain (imp common result)) := by
  have d : Seq [common,domain] result := by
    have a : Seq [common,domain] domain := Seq.top.weak
    have t := (Seq.mp.liftTree SegmentGraph.derive).mp a.first
    apply Seq.obtainEx t _ (fr (by decide +kernel)) (by decide +kernel)
    let p := conj (law segments) (SegmentGraph.bounded segments)
    have b : Seq [p,common,domain] p := Seq.top
    have z := (((Seq.mp.liftTree fill).mp a.weak).mp b.first).mp Seq.top.weak
    exact Seq.witness segments (Seq.pair b.first (Seq.pair b.second z))
  exact d.intro.intro.proof

#check restrict
#print axioms restrict
#check derive
#print axioms derive

end LTF.C.Hilbert.SegmentFill
