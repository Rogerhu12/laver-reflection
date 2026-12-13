import LTF.UG2.Space
import LTF.UG2.Relation
import LTF.C.RankPower

/-! G14. The successor of an arbitrary set is covered by a common
bound for that set and its singleton. Two further power covers put an
entire rectangle in a single member of the rank. -/
namespace LTF.UG2.Absolute
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.U1.Geometry (layered valid)
open RankRule (sub H)
open LTF.UG2.Relation (fresh)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def args := conj (mem 51 31) (mem 54 31)
private def upper := conj (mem 60 31) (conj (sub 51 60) (sub 54 60))
private def first := conj (mem 61 31) (RankPower.cover 60 61)
private def second := conj (mem 62 31) (RankPower.cover 61 62)
private def result := ex 62 (conj (mem 62 31) (covers 51 54 62))

private def group : Rule (conj (conj (sub 51 60) (sub 54 60)) Relation.caps)
    (covers 51 54 62) := by
  let p := conj (conj (sub 51 60) (sub 54 60)) Relation.caps
  let a := conj (mem 110 51) (mem 112 54)
  have h : Seq [a,p] p := Seq.top.weak
  have l : Seq [a,p] (imp (mem 110 51) (mem 110 60)) := h.first.first.inst 110 (by decide)
  have r : Seq [a,p] (imp (mem 112 54) (mem 112 60)) := h.first.second.inst 112 (by decide)
  have e := ((Seq.mp.liftTree Relation.inside).mp h.second).mp
    (Seq.pair (l.mp Seq.top.first) (r.mp Seq.top.second))
  have d : Seq [a,p] (ex 16 (Ordered.op 16 110 112)) :=
    Alpha.convert (((Seq.mp.liftTree (.generalize 31 (.generalize 32 SlotPair.pair))).inst
      110 (by decide)).inst 112 (by decide)) (by decide)
  have q : Seq [a,p] (EntryCanon.query 62 110 112) := by
    apply Seq.obtainEx d _ (fresh (by decide)) (by decide)
    exact Seq.witness 16 (Seq.pair (e.weak.mp Seq.top) Seq.top)
  have g := Seq.gen 110 (Seq.gen 112 q.intro (fresh (by decide))) (fresh (by decide))
  have t : Seq [p] (covers 51 54 62) := Alpha.convert g (by decide)
  exact t.intro.proof

private def product : Rule RankCover.input (rectangles 31) := by
  let p := RankCover.input
  let Γ := [second,first,upper,args,p]
  have a : Seq Γ upper := Seq.top.weak.weak
  have b : Seq Γ first := Seq.top.weak
  have c : Seq Γ second := Seq.top
  have u := (Seq.mp.liftTree group).mp (Seq.pair a.second (Seq.pair b.second c.second))
  have x : Seq Γ result := Seq.witness 62 (Seq.pair c.first u)
  have h : Seq [args,p] p := Seq.top.weak
  have f := (Seq.mp.liftTree RankPower.derive).mp h.first
  have z : Seq [args,p] (imp (mem 61 31) (ex 62 second)) :=
    (Alpha.convert f (q := all 60 (imp (mem 60 31) (ex 62
      (conj (mem 62 31) (RankPower.cover 60 62))))) (by decide)).inst 61 (by decide)
  have v : Seq [args,p] result := by
    apply Seq.obtainEx (((Seq.mp.liftTree RankCover.derive).mp h).spec.spec.mp Seq.top)
      _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx (f.spec.weak.mp Seq.top.first) _ (fresh (by decide)) (by decide)
    exact Seq.obtainEx (z.weak.weak.mp Seq.top.first) x (fresh (by decide)) (by decide)
  have k := Seq.gen 51 (Seq.gen 54 v.intro (fresh (by decide))) (fresh (by decide))
  have t : Seq [p] (rectangles 31) := Alpha.convert k (by decide)
  exact t.intro.proof

private def single := conj (Restriction.unordered 54 51 51 16) (mem 54 31)
private def hypothesis := conj RankCover.input (Stable.closed 31)
private def ctx := [upper,single,succAt 51 52,mem 51 31,hypothesis]

private def below : Seq ctx (sub 52 60) := by
  have u : Seq ctx upper := Seq.top
  have v : Seq ctx single := Seq.top.weak
  have h : Seq ctx (succAt 51 52) := Seq.top.weak.weak
  have m : Seq ctx (iff (mem 16 52) (imp (neg (mem 16 51)) (eq 16 51))) :=
    h.inst 16 (by decide)
  have n : Seq ctx (imp (eq 16 51) (mem 16 54)) :=
    Seq.intro (v.first.spec.second.weak.mp (Seq.intro Seq.top.weak))
  apply Seq.gen 16 _ (fresh (by decide))
  apply Seq.intro
  have e := m.first.weak.mp Seq.top
  refine Seq.raa (q := mem 16 60) ?_ Seq.top
  have no : Seq (neg (mem 16 60)::mem 16 52::ctx) (neg (mem 16 51)) :=
    Seq.deny (u.second.first.spec.weak.weak.weak.mp Seq.top) Seq.top.weak
  exact u.second.second.spec.weak.weak.mp (n.weak.weak.mp (e.weak.mp no))

private def adjacent : Rule hypothesis (successors 31) := by
  have h : Seq ctx hypothesis := Seq.top.weak.weak.weak.weak
  have u : Seq ctx upper := Seq.top
  have f : Seq ctx (imp (mem 60 31) (all 77 (imp (sub 77 60) (mem 77 31)))) :=
    Alpha.convert (h.second.second.second.inst 60 (by decide)) (by decide)
  have y : Seq ctx (imp (sub 52 60) (mem 52 31)) := (f.mp u.first).inst 52 (by decide)
  let Δ := [succAt 51 52,mem 51 31,hypothesis]
  have t : Seq Δ hypothesis := Seq.top.weak.weak
  have a : Seq Δ (mem 51 31) := Seq.top.weak
  have j : Seq Δ (imp (conj (mem 51 31) (mem 51 31)) (ex 54 single)) :=
    Alpha.convert ((((Seq.mp.liftTree RankPair.derive).mp t.first.first).inst
      51 (by decide)).inst 51 (by decide)) (by decide)
  have p : Seq Δ (mem 52 31) := by
    apply Seq.obtainEx (j.mp (Seq.pair a a)) _ (fresh (by decide)) (by decide)
    have q := (Seq.mp.liftTree RankCover.derive).mp t.first
    exact Seq.obtainEx (q.spec.spec.weak.mp (Seq.pair a.weak Seq.top.second))
      (y.mp below) (fresh (by decide)) (by decide)
  have r := Seq.gen 51 (Seq.gen 52 p.intro (fresh (by decide))).intro (fresh (by decide))
  have s : Seq [hypothesis] (successors 31) := Alpha.convert r (by decide)
  exact s.intro.proof

private def base := conj OpenB.low OpenB.domainStage

def provide : Rule base (space 3) := by
  have d : Seq [hypothesis] hypothesis := Seq.top
  have r : Rule hypothesis (space 31) :=
    (Seq.pair d.second (Seq.pair ((Seq.mp.liftTree adjacent).mp d)
      ((Seq.mp.liftTree product).mp d.first))).intro.proof
  let m := (RankCover.input.change 30 1).change 31 3
  have h : Seq [base] (ex H m) := ⟨Square.rankInput⟩
  have c : Seq [base] (Stable.closed 3) := ⟨Stable.basic⟩
  have e : Seq [m,base] (imp (conj m (Stable.closed 3)) (space 3)) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 31 r))).inst 1 (by decide)).inst 3 (by decide)
  exact (Seq.obtainEx h (e.mp (Seq.pair Seq.top c.weak)) (fresh (by decide)) (by decide)).intro.proof

def domain : Rule layered (space Height.D) := by
  have q : Seq [] (imp Square.rankData (space Height.D)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 provide))).inst 27
      (by decide)).inst Height.D (by decide)
  exact LTF.U1.cut Square.fromLayered q.proof

def target : Rule (valid 73 106) (space 107) := by
  let v := valid 73 106
  let a := conj (OpenB.read (B.EmbeddingFormula.limit (106 : Fin 120)))
    (OpenB.read (B.EmbeddingFormula.rankStage (106 : Fin 120) 107))
  let b := (base.change 1 106).change 3 107
  have h : Seq [v] v := Seq.top
  have x : Seq [v] a := Seq.pair h.second.first h.second.second.first
  have m : Seq [v] b := (Seq.mp.liftTree (Alpha.sound 64 a b (by decide))).mp x
  have q : Seq [v] (imp b (space 107)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 provide))).inst 106
      (by decide)).inst 107 (by decide)
  exact (q.mp m).intro.proof

end LTF.UG2.Absolute
