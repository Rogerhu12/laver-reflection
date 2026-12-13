import LTF.UG4.Points

/-! At the empty index use the actual next link of the full chain.
The next link need not be present in the restricted graph U. -/
namespace LTF.UG4.Initial
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.U1.Geometry (seed powers prefixP prefixU carrierData)
open LTF.C.Hilbert.Formula
open Descent (edge)
open EntryCanon (query)
open LTF.UG4.Prefix (canon fresh inLevel restriction subrange single)
set_option maxRecDepth 8192

def origin := conj Prefix.initial (conj single subrange)
def base : Rule seed origin := by
  have h : Seq [seed] seed := Seq.top
  have c := h.second.second.second.first
  have q : Seq [seed] (iff (query 87 88 89) (edge 87 88 89)) :=
    (((Seq.mp.liftTree canon).inst 87 (by decide)).inst 88 (by decide)).inst 89 (by decide)
  have z : Seq [seed] Prefix.initial := Seq.pair c.second.first (q.second.mp c.second.second.first)
  have u : Seq [seed] single := ⟨Prefix.unique⟩
  have s : Seq [seed] subrange := ⟨Prefix.sub⟩
  exact (Seq.pair z (Seq.pair u s)).intro.proof

def cell (x y : Nat) := conj (edge 53 x y) (mem x y)
def test (x : Nat) := iff (edge 50 x x) (ex 42 (cell x 42))
def describe := Height.describes 30 50 53
private def diagonal : Rule describe (all 44 (imp (mem 44 30) (test 44))) := by
  have h : Seq [describe] describe := Seq.top
  have t : Seq [describe] (imp (conj (mem 44 30) (mem 44 30))
      (iff (edge 50 44 44) (ex 18 (cell 44 18)))) :=
    (h.inst 44 (by decide)).inst 44 (by decide)
  have u : Seq [mem 44 30,describe] (test 44) :=
    Alpha.convert (t.weak.mp (Seq.pair Seq.top Seq.top)) (by decide)
  exact (Seq.gen 44 u.intro (fresh (by decide))).intro.proof

def links := conj origin (conj (succAt 80 81) (conj Prefix.law Prefix.increases))
def reads := conj inLevel (conj restriction (all 44 (imp (mem 44 30) (test 44))))
def access := conj links (conj reads (conj (transitive 27)
  (conj (Coordinate.single 53 30) (all 20 (imp (mem 20 89) (query 86 20 20))))))

def get : Rule powers access := by
  have h : Seq [powers] powers := Seq.top
  have c : Seq [powers] carrierData := h.first.first.first.first.first.first
  have s : Seq [powers] seed := ⟨Prefix.extracted⟩
  have a : Seq [powers] links := Seq.pair ((Seq.mp.liftTree base).mp s)
    (Seq.pair s.first.second.second.first (Seq.pair ((Seq.mp.liftTree Prefix.seqData).mp s)
    ((Seq.mp.liftTree Prefix.grow).mp s)))
  have g : Seq [powers] describe := c.second.second.second.second.second.second
  have d : Seq [powers] reads := Seq.pair ⟨Prefix.inside⟩
    (Seq.pair ⟨Prefix.restrictRule⟩ ((Seq.mp.liftTree diagonal).mp g))
  have r := c.first.first.first
  have tr : Seq [powers] (transitive 27) := Alpha.convert r.first.second.first.first.first.first (by decide)
  have t : Seq [powers] (Coordinate.total 53 30) :=
    Alpha.convert r.second.second.first.second (by decide)
  have u : Seq [powers] (imp (Coordinate.total 53 30) (Coordinate.single 53 30)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 53 (by decide)).inst 30 (by decide)
  have f := ((Seq.mp.liftTree Prefix.motion).mp s).second.second.first
  exact (Seq.pair a (Seq.pair d (Seq.pair tr (Seq.pair (u.mp t) f)))).intro.proof

private def nextLink := conj (succAt 88 32) (conj (query 87 88 33)
  (conj (query 87 32 34) (query 86 33 34)))
private def live := [mem 89 27,mem 88 80,access]
private def larger := conj (query 86 89 34) (mem 89 34)
private def grow : Seq (nextLink::live) larger := by
  have h : Seq live access := Seq.top.weak.weak
  have l := h.first
  have b := l.first
  have p : Seq (nextLink::live) nextLink := Seq.top
  have s : Seq live (imp (mem 88 80) (mem 88 93)) := b.second.second.inst 88 (by decide)
  have i := s.mp Seq.top.weak
  have u : Seq live (imp (mem 88 93) (Coordinate.singleAt 87 88)) :=
    b.second.first.inst 88 (by decide)
  have w : Seq live (imp (query 87 88 33) (imp (query 87 88 89) (eq 33 89))) :=
    ((u.mp i).inst 33 (by decide)).inst 89 (by decide)
  have z := (w.weak.mp p.second.first).mp b.first.second.weak
  have j : Seq (nextLink::live) (query 86 89 34) := eqMove z p.second.second.second (by decide)
  have v := l.second.second
  have r : Seq live (imp (query 87 32 34) (mem 34 82)) :=
    (v.first.second.second.first.inst 32 (by decide)).inst 34 (by decide)
  have n : Seq live (imp (vacuous 88) (Prefix.nat 88)) :=
    (Seq.mp.liftTree Induction.natBase).inst 88 (by decide)
  have t : Seq live (imp (Prefix.nat 88) (Prefix.grows 88)) := v.second.inst 88 (by decide)
  have a : Seq live (imp (query 87 88 89) (all 28 (imp (mem 28 82)
      (imp (query 86 89 28) (mem 89 28))))) :=
    ((t.mp (n.mp b.first.first)).mp i).inst 89 (by decide)
  have k : Seq live (imp (mem 34 82) (imp (query 86 89 34) (mem 89 34))) :=
    (a.mp b.first.second).inst 34 (by decide)
  exact Seq.pair j ((k.weak.mp (r.weak.mp p.second.second.first)).mp j)

private def hit : Seq live (edge 50 89 89) := by
  have h : Seq live access := Seq.top.weak.weak
  have d := h.second.first
  have c : Seq live (imp (mem 89 27) (mem 89 30)) := d.first.inst 89 (by decide)
  have m := c.mp Seq.top
  have f : Seq live (imp (mem 89 30) (all 96 (iff (edge 53 89 96) (edge 86 89 96)))) :=
    d.second.first.inst 89 (by decide)
  have t : Seq live (iff (edge 53 89 34) (edge 86 89 34)) := (f.mp m).inst 34 (by decide)
  have g : Seq live (imp (mem 89 30) (test 89)) := d.second.second.inst 89 (by decide)
  have q : Seq live (iff (query 86 89 34) (edge 86 89 34)) :=
    (((Seq.mp.liftTree canon).inst 86 (by decide)).inst 89 (by decide)).inst 34 (by decide)
  have b := Seq.pair (t.second.weak.mp (q.first.weak.mp grow.first)) grow.second
  have w : Seq (nextLink::live) (ex 42 (cell 89 42)) :=
    Alpha.convert (Seq.witness 34 b) (by decide)
  have a : Seq live (iff (mem 88 81) (imp (neg (mem 88 80)) (eq 88 80))) :=
    h.first.second.first.inst 88 (by decide)
  have x : Seq live (mem 88 80) := Seq.top.weak
  have y := a.second.mp (Seq.intro (Seq.boom x.weak Seq.top))
  have v : Seq live (imp (mem 88 81) (Height.block [32,33,34] nextLink)) :=
    h.first.second.second.first.second.second.second.inst 88 (by decide)
  exact (g.mp m).second.mp ((Height.unpack [32,33,34] w (by decide)).intro.mp (v.mp y))

private def earlier := mem 44 89 :: live
private def miss : Seq earlier (neg (edge 50 44 44)) := by
  have h : Seq earlier access := Seq.top.weak.weak.weak
  have d := h.second.first
  have l := h.second.second
  have tr : Seq earlier (imp (mem 89 27) (all 2 (imp (mem 2 89) (mem 2 27)))) :=
    l.first.inst 89 (by decide)
  have t : Seq earlier (imp (mem 44 89) (mem 44 27)) := (tr.mp Seq.top.weak).inst 44 (by decide)
  have c : Seq earlier (imp (mem 44 27) (mem 44 30)) := d.first.inst 44 (by decide)
  have m := c.mp (t.mp Seq.top)
  have f : Seq earlier (imp (mem 44 30) (all 96 (iff (edge 53 44 96) (edge 86 44 96)))) :=
    d.second.first.inst 44 (by decide)
  have a : Seq earlier (iff (edge 53 44 44) (edge 86 44 44)) := (f.mp m).inst 44 (by decide)
  have q : Seq earlier (iff (query 86 44 44) (edge 86 44 44)) :=
    (((Seq.mp.liftTree canon).inst 86 (by decide)).inst 44 (by decide)).inst 44 (by decide)
  have b : Seq earlier (imp (mem 44 89) (query 86 44 44)) := l.second.second.inst 44 (by decide)
  have e := a.second.mp (q.first.mp (b.mp Seq.top))
  have s : Seq earlier (imp (mem 44 30) (Coordinate.singleAt 53 44)) :=
    l.second.first.inst 44 (by decide)
  have u : Seq earlier (imp (query 53 44 42) (imp (query 53 44 44) (eq 42 44))) :=
    ((s.mp m).inst 42 (by decide)).inst 44 (by decide)
  have i : Seq earlier (iff (query 53 44 44) (edge 53 44 44)) :=
    (((Seq.mp.liftTree canon).inst 53 (by decide)).inst 44 (by decide)).inst 44 (by decide)
  have j : Seq earlier (iff (query 53 44 42) (edge 53 44 42)) :=
    (((Seq.mp.liftTree canon).inst 53 (by decide)).inst 44 (by decide)).inst 42 (by decide)
  have p : Seq (cell 44 42::earlier) (cell 44 42) := Seq.top
  have z := (u.weak.mp (j.second.weak.mp p.first)).mp (i.second.mp e).weak
  have bad : Seq (cell 44 42::earlier) (mem 44 44) := eqMove z p.second (by decide)
  have loop := Height.unpack [42] bad (by decide)
  have r := (d.second.second.spec.mp m).first
  have n : Seq earlier (neg (mem 44 44)) :=
    (Seq.mp.liftTree (Tree.generalize 20 CriticalMove.noSelf)).inst 44 (by decide)
  exact Seq.deny (loop.intro.weak.mp (r.weak.mp Seq.top)) n.weak

private def crit : Rule access (imp (mem 88 80) (imp (mem 89 27) (Right.critical 50 89))) := by
  have t := Seq.gen 44 miss.intro (fresh (by decide))
  have u : Seq live (Right.earlier 50 89) := Alpha.convert t (by decide)
  have a : Seq live (Right.critical 50 89) := Seq.pair Seq.top (Seq.pair hit u)
  exact a.intro.intro.intro.proof

private def premise := conj access (conj Right.below (conj prefixU prefixP))
private def ctx := [Right.entries 4 15 26,vacuous 4,premise]
private def readInitial : Seq ctx (Right.critical 15 26) := by
  have p : Seq ctx premise := Seq.top.weak.weak
  have h : Seq ctx (Right.entries 4 15 26) := Seq.top
  have b := p.first.first.first
  have a : Seq ctx (iff (edge 51 4 26) (conj (mem 4 80) (edge 87 4 26))) :=
    (p.second.second.first.inst 4 (by decide)).inst 26 (by decide)
  have v := a.first.mp h.second
  have e : Seq ctx (imp (vacuous 88) (imp (vacuous 4) (eq 88 4))) :=
    (Seq.mp.liftTree (Tree.generalize 8 emptyUnique)).inst 88 (by decide)
  have f := (e.mp b.first.first).mp Seq.top.weak
  have eqn : Seq ctx (eq 4 88) := by
    have g : Seq ctx (imp (vacuous 4) (imp (vacuous 88) (eq 4 88))) :=
      ((Seq.mp.liftTree (Tree.generalize 4 (Tree.generalize 8 emptyUnique))).inst 88 (by decide)).inst 4 (by decide)
    exact (g.mp Seq.top.weak).mp b.first.first
  have i : Seq ctx (mem 88 80) := eqMove eqn v.first (by decide)
  have r : Seq ctx (imp (mem 4 80) (mem 4 93)) := b.second.second.inst 4 (by decide)
  have s : Seq ctx (imp (mem 4 93) (Coordinate.singleAt 87 4)) := b.second.first.inst 4 (by decide)
  have u : Seq ctx (imp (query 87 4 89) (imp (query 87 4 26) (eq 89 26))) :=
    ((s.mp (r.mp v.first)).inst 89 (by decide)).inst 26 (by decide)
  have j : Seq ctx (query 87 4 89) := eqMove f b.first.second (by decide)
  have q : Seq ctx (iff (query 87 4 26) (edge 87 4 26)) :=
    (((Seq.mp.liftTree canon).inst 87 (by decide)).inst 4 (by decide)).inst 26 (by decide)
  have z := (u.mp j).mp (q.second.mp v.second)
  have t : Seq ctx (imp (edge 51 4 26) (mem 26 27)) :=
    (p.second.first.inst 4 (by decide)).inst 26 (by decide)
  have k := ((Seq.mp.liftTree crit).mp p.first).mp i
  have w : Seq ctx (imp (mem 26 27) (Right.critical 50 26)) := eqMove z k (by decide)
  have g := ((p.second.second.second.first.spec.mp Seq.top.weak).second.spec).mp h.first
  have n : Seq (neg (Right.critical 15 26)::ctx) (neg (Right.critical 15 26)) := Seq.top
  have v' : Seq (neg (Right.critical 15 26)::ctx) (neg (Right.critical 50 26)) :=
    eqMove g.weak n (by decide)
  exact Seq.raa (w.mp (t.mp h.second)).weak v'

private def out : Rule premise Right.start := by
  have a := Seq.gen 15 (Seq.gen 26 readInitial.intro (fresh (by decide))) (fresh (by decide))
  have b := Seq.gen 4 a.intro (fresh (by decide))
  have z : Seq [premise] Right.start := Alpha.convert b (by decide)
  exact z.intro.proof

def initialRule : Rule powers Right.start := by
  have h : Seq [powers] powers := Seq.top
  have x : Seq [powers] access := ⟨get⟩
  have y : Seq [powers] Right.below := ⟨LTF.UG4.below⟩
  exact ((Seq.mp.liftTree out).mp (Seq.pair x (Seq.pair y h.second))).intro.proof

end LTF.UG4.Initial

namespace LTF.UG4
open LTF.C.Hilbert LTF.U1 LTF.U1.Geometry

def start : Rule powers Right.start := Initial.initialRule
end LTF.UG4
