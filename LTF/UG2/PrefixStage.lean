import LTF.UG2.Fibres

/-! G17b. Turn an entry of the original hierarchy at a smaller ordinal
into a stage certificate. The new hierarchy has domain the successor
of the smaller ordinal. The rule is proved at every edge, including the
assertion that its first coordinate belongs to this domain. -/
namespace LTF.UG2.PrefixStage
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open EntryCanon (query)
open Truncated (definition agrees clean)
open RankRule (sub)
open Ordered (op)
open Relation (fresh)
set_option maxRecDepth 8192

/-- Adapted from TruncatedMap.exactDomain, retaining the old edge too. -/
private def restricts : Rule definition (imp (query 53 1 3)
    (conj (mem 1 51) (query 52 1 3))) := by
  let Γ := [query 53 1 3,definition]
  let t := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have k : Seq Γ (imp (op 16 37 38) (imp (op 16 1 3) (conj (eq 37 1) (eq 38 3)))) :=
    (((((Seq.mp.liftTree t).inst 16 (by decide +kernel)).inst 37 (by decide +kernel)).inst 38
      (by decide +kernel)).inst 1 (by decide +kernel)).inst 3 (by decide +kernel)
  have m : Seq Γ definition := Seq.top.weak
  have v : Seq Γ (iff (mem 16 53) (conj (mem 16 52) (Truncated.keep 16))) := m.inst 16 (by decide +kernel)
  have d : Seq Γ (conj (mem 1 51) (query 52 1 3)) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let q := conj (mem 16 53) (op 16 1 3)
    have h : Seq (q::Γ) q := Seq.top
    have b := v.first.weak.mp h.first
    have a := Seq.witness 16 (Seq.pair b.first h.second)
    apply Seq.obtainEx b.second _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let c := Truncated.coordinate 16
    have g : Seq (c::ex 38 c::q::Γ) c := Seq.top
    have w := (k.weak.weak.weak.mp g.second).mp h.second.weak.weak
    exact Seq.pair (eqMove w.first g.first rfl) a.weak.weak
  exact d.intro.intro.proof

private def earlier (f : Nat) :=
  conj (mem 2 1) (conj (query f 2 13) (sub 15 13))
private def test (f : Nat) := ex 2 (ex 13 (earlier f))
private def side := conj (transitive 51) (conj (mem 1 51) agrees)

private def same : Rule side (iff (test 52) (test 53)) := by
  have x : Seq [side] side := Seq.top
  have a : Seq [side] (imp (mem 2 51)
      (all 38 (iff (query 53 2 38) (query 52 2 38)))) :=
    x.second.second.inst 2 (by decide +kernel)
  have u := (x.first.spec.mp x.second.first).spec
  have b : Seq [earlier 52,side] (earlier 52) := Seq.top
  have c : Seq [earlier 53,side] (earlier 53) := Seq.top
  have l : Seq [earlier 52,side] (iff (query 53 2 13) (query 52 2 13)) :=
    (a.weak.mp (u.weak.mp b.first)).inst 13 (by decide +kernel)
  have r : Seq [earlier 53,side] (iff (query 53 2 13) (query 52 2 13)) :=
    (a.weak.mp (u.weak.mp c.first)).inst 13 (by decide +kernel)
  have f : Seq [earlier 52,side] (test 53) :=
    Seq.witness 2 (Seq.witness 13 (Seq.pair b.first
      (Seq.pair (l.second.mp b.second.first) b.second.second)))
  have g : Seq [earlier 53,side] (test 52) :=
    Seq.witness 2 (Seq.witness 13 (Seq.pair c.first
      (Seq.pair (r.first.mp c.second.first) c.second.second)))
  exact (Seq.pair (Height.unpack [2,13] f (by decide +kernel)).intro
    (Height.unpack [2,13] g (by decide +kernel)).intro).intro.proof

private def data := conj (Endpoint.rule 52) (conj (transitive 51) definition)
private def rule : Rule data (Endpoint.rule 53) := by
  let Γ := [query 53 1 3,data]
  have h : Seq Γ data := Seq.top.weak
  have d := ((Seq.mp.liftTree restricts).mp h.second.second).mp (Seq.top : Seq Γ (query 53 1 3))
  have v := (Seq.mp.liftTree Truncated.lookup).mp h.second.second
  have a := (h.first.spec.spec.mp d.second).spec
  have b := (Seq.mp.liftTree same).mp (Seq.pair h.second.first (Seq.pair d.first v))
  have s := Seq.pair (Seq.intro (b.first.weak.mp (a.first.weak.mp Seq.top)))
    (Seq.intro (a.second.weak.mp (b.second.weak.mp Seq.top)))
  have w := Seq.gen 15 s (fresh (by decide +kernel))
  exact (Seq.gen 1 (Seq.gen 3 w.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def raw (f : Nat) := conj (Endpoint.trans 27) (conj (LimitPair.down.change 30 27)
  (conj (Endpoint.rule f) (Coordinate.total f 27)))
def chosen (f : Nat) := conj (mem 128 27) (query f 128 121)
private def atCut := conj (raw 52) (conj (chosen 52) (succAt 128 51))
private def core := conj (succAt 128 51) (conj (conj clean (Coordinate.total 53 51))
  (conj (query 53 128 121) (Endpoint.rule 53)))

private def available : Rule atCut (Coordinate.total 52 51) := by
  let Γ := [mem 36 51,atCut]
  have h : Seq Γ atCut := Seq.top.weak
  have s : Seq Γ (iff (mem 36 51) (imp (neg (mem 36 128)) (eq 36 128))) :=
    h.second.second.inst 36 (by decide +kernel)
  have a : Seq Γ (imp (mem 128 27) (all 41 (imp (mem 41 128) (mem 41 27)))) :=
    h.first.first.inst 128 (by decide +kernel)
  have b : Seq Γ (imp (mem 36 128) (mem 36 27)) :=
    (a.mp h.second.first.first).inst 36 (by decide +kernel)
  have n : Seq (neg (mem 36 27)::Γ) (neg (mem 36 128)) :=
    Seq.deny (b.weak.weak.mp Seq.top) Seq.top.weak
  have t : Seq (neg (mem 36 27)::Γ) (neg (mem 128 27)) :=
    eqMove ((s.first.mp Seq.top).weak.mp n) Seq.top rfl
  have d := h.first.second.second.second.spec.mp (Seq.raa h.second.first.first.weak t)
  exact (Seq.gen 36 d.intro (fresh (by decide +kernel))).intro.proof

private def certificate : Rule atCut (imp definition core) := by
  let Γ := [definition,atCut]
  have h : Seq Γ atCut := Seq.top.weak
  have d : Seq Γ definition := Seq.top
  have t : Seq Γ (imp (mem 128 27) (Endpoint.trans 128)) :=
    h.first.second.first.inst 128 (by decide +kernel)
  have b : Seq Γ (transitive 128) := Alpha.convert (t.mp h.second.first.first) (by decide +kernel)
  have z : Seq Γ (imp (transitive 128) (imp (succAt 128 51)
      (conj (transitive 51) (mem 128 51)))) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize RankRule.D SuccTrans.transfer))).inst
      128 (by decide +kernel)).inst 51 (by decide +kernel)
  have v := (z.mp b).mp h.second.second
  have c : Seq Γ clean := by
    apply Seq.gen 36 _ (fresh (by decide +kernel))
    have f : Seq Γ (iff (mem 36 53) (conj (mem 36 52) (Truncated.keep 36))) := d.inst 36 (by decide +kernel)
    exact Seq.intro (f.first.weak.mp Seq.top).second
  have a := (Seq.mp.liftTree Truncated.lookup).mp d
  have u : Seq Γ (imp (mem 128 51) (all 38 (iff (query 53 128 38) (query 52 128 38)))) :=
    a.inst 128 (by decide +kernel)
  have y : Seq Γ (iff (query 53 128 121) (query 52 128 121)) :=
    (u.mp v.second).inst 121 (by decide +kernel)
  have m := ((Seq.mp.liftTree TruncatedMap.preserves).mp a).mp ((Seq.mp.liftTree available).mp h)
  have r := (Seq.mp.liftTree rule).mp (Seq.pair h.first.second.second.first (Seq.pair v.first d))
  exact (Seq.pair h.second.second (Seq.pair (Seq.pair c m)
    (Seq.pair (y.second.mp h.second.first.second) r))).intro.intro.proof

private def stage := OpenB.read (LTF.B.EmbeddingFormula.rankStage (128 : Fin 140) 121)

def certify : Rule (conj (raw 52) (chosen 52)) (Geometry.layer 128 121) := by
  let p := conj (raw 52) (chosen 52)
  have s : Seq [p] (ex 51 (succAt 128 51)) := Alpha.convert
    ((Seq.mp.liftTree (.generalize 90 Fibres.successor)).inst 128 (by decide +kernel)) (by decide +kernel)
  have h : Seq [p] p := Seq.top
  have d : Seq [p] (ex 51 (ex 53 core)) := by
    apply Seq.obtainEx s _ (fresh (by decide +kernel)) (by decide +kernel)
    have a : Seq [succAt 128 51,p] atCut :=
      Seq.pair h.first.weak (Seq.pair h.second.weak Seq.top)
    have f := (Seq.mp.liftTree certificate).mp a
    apply Seq.obtainEx (Seq.mp.liftTree Truncated.separate) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 51 (Seq.witness 53 (f.weak.mp Seq.top))
  have r := (Seq.mp.liftTree (Alpha.sound 96 (ex 51 (ex 53 core)) stage (by decide +kernel))).mp d
  exact (Seq.pair h.second.first r).intro.proof

end LTF.UG2.PrefixStage
