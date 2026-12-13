import LTF.C.Truncated
import LTF.C.Tuple

/-! Functionality and exact domain of the restricted graph. The
original graph only needs to be total and single-valued at the
indices in 51. The target bound 54 need not be the pair-closed
set used for the rank estimate. -/
namespace LTF.C.Hilbert.TruncatedMap
open Formula EntryCanon Ordered Coordinate Truncated
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def rangeOn := all 37 (imp (mem 37 51) (all 38 (imp (query 52 37 38) (mem 38 54))))
def input := conj context (conj (total 52 51) rangeOn)
def output := ex 53 (conj result (Tuple.maps 53 51 54))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def exactDomain : Tree (imp clean
    (imp (query 53 36 39) (mem 36 51))) := by
  let t := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  let Δ := [query 53 36 39,clean]
  have k : Seq Δ (imp (op 16 37 38) (imp (op 16 36 39) (conj (eq 37 36) (eq 38 39)))) :=
    (((((Seq.mp.liftTree t).inst 16 (by decide)).inst 37 (by decide)).inst 38 (by decide)).inst
      36 (by decide)).inst 39 (by decide)
  have m : Seq Δ clean := Seq.top.weak
  have u : Seq Δ (imp (mem 16 53) (keep 16)) := m.inst 16 (by decide)
  have z : Seq Δ (mem 36 51) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let q := conj (mem 16 53) (op 16 36 39)
    have h : Seq (q::Δ) q := Seq.top
    apply Seq.obtainEx (u.weak.mp h.first) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have g : Seq (Truncated.coordinate 16::ex 38 (Truncated.coordinate 16)::q::Δ) (Truncated.coordinate 16) := Seq.top
    have w := (k.weak.weak.weak.mp g.second).mp h.second.weak.weak
    exact eqMove w.first g.first rfl
  exact z.intro.intro.proof

private def target : Tree (imp clean (imp agrees (imp rangeOn
    (all 36 (all 37 (imp (query 53 36 37) (mem 37 54))))))) := by
  let Δ := [query 53 36 39,rangeOn,agrees,clean]
  have r : Seq Δ rangeOn := Seq.top.weak
  have a : Seq Δ agrees := Seq.top.weak.weak
  have x := ((Seq.mp.liftTree exactDomain).mp (Seq.top.weak.weak.weak : Seq Δ clean)).mp Seq.top
  have u : Seq Δ (imp (mem 36 51) (all 38 (iff (query 53 36 38) (query 52 36 38)))) :=
    a.inst 36 (by decide)
  have v : Seq Δ (imp (mem 36 51) (all 38 (imp (query 52 36 38) (mem 38 54)))) :=
    r.inst 36 (by decide)
  have p : Seq Δ (iff (query 53 36 39) (query 52 36 39)) := (u.mp x).inst 39 (by decide)
  have q : Seq Δ (imp (query 52 36 39) (mem 39 54)) := (v.mp x).inst 39 (by decide)
  have h := q.mp (p.first.mp Seq.top)
  have j := Seq.gen 36 (Seq.gen 39 h.intro (fresh (by decide))) (fresh (by decide))
  have g : Seq [rangeOn,agrees,clean] (all 36 (all 37 (imp (query 53 36 37) (mem 37 54)))) :=
    Alpha.convert j (by decide)
  exact g.intro.intro.intro.proof

def preserves : Tree (imp agrees (imp (total 52 51) (total 53 51))) := by
  let Γ := [mem 36 51,total 52 51,agrees]
  have a : Seq Γ agrees := Seq.top.weak.weak
  have t : Seq Γ (total 52 51) := Seq.top.weak
  have z : Seq Γ (imp (mem 36 51) (all 38 (iff (query 53 36 38) (query 52 36 38)))) :=
    a.inst 36 (by decide)
  have w := z.mp Seq.top
  have c : Seq Γ (iff (query 53 36 37) (query 52 36 37)) := w.inst 37 (by decide)
  let value := fun f => conj (query f 36 37) (all 38 (imp (query f 36 38) (eq 37 38)))
  have u : Seq Γ (ex 37 (value 53)) := by
    apply Seq.obtainEx (t.spec.mp Seq.top) _ (fresh (by decide)) (by decide)
    have h : Seq (value 52::Γ) (value 52) := Seq.top
    have v := Seq.intro (h.second.spec.weak.mp (w.spec.first.weak.weak.mp Seq.top))
    exact Seq.witness 37 (Seq.pair (c.second.weak.mp h.first) (Seq.gen 38 v (fresh (by decide))))
  exact (Seq.gen 36 u.intro (fresh (by decide))).intro.intro.proof

/-- Here the rank estimate is independent of the functionality argument. -/
def fromDefinition : Tree (imp definition (imp (mem 53 31)
    (imp (total 52 51) (imp rangeOn (conj result (Tuple.maps 53 51 54)))))) := by
  let Γ := [rangeOn,total 52 51,mem 53 31,definition]
  have d : Seq Γ definition := Seq.top.weak.weak.weak
  have a := (Seq.mp.liftTree lookup).mp d
  have c : Seq Γ clean := by
    apply Seq.gen 36 _ (fresh (by decide))
    apply Seq.intro
    have i : Seq Γ (iff (mem 36 53) (conj (mem 36 52) (keep 36))) := d.inst 36 (by decide)
    exact (i.first.weak.mp Seq.top).second
  have r : Seq Γ result := Seq.pair d (Seq.pair Seq.top.weak.weak (Seq.pair c a))
  have t := ((Seq.mp.liftTree preserves).mp a).mp Seq.top.weak
  have y := (((Seq.mp.liftTree target).mp c).mp a).mp Seq.top
  exact (Seq.pair r (Seq.pair (Seq.pair c t) y)).intro.intro.intro.intro.proof

def derive : Tree (imp input output) := by
  have h : Seq [input] input := Seq.top
  have z : Seq [input] output := by
    apply Seq.obtainEx ((Seq.mp.liftTree Truncated.derive).mp h.first) _ (fresh (by decide)) (by decide)
    have r : Seq [result,input] result := Seq.top
    have f := ((Seq.mp.liftTree fromDefinition).mp r.first).mp r.second.first
    exact Seq.witness 53 ((f.mp h.second.first.weak).mp h.second.second.weak)
  exact z.intro.proof

def closedProof : Tree (closed (imp input output)) := Tree.bindAll derive
end LTF.C.Hilbert.TruncatedMap
