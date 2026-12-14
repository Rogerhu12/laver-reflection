import LTF.UG2.LowerLevels
import LTF.C.FastAlpha
import LTF.UG2.PrefixStage

/-! G18. The hierarchy witnessing A supplies a lower stage B
containing x as a subset. Every subset of B lies in A, including B
itself. The witness for B is the restricted hierarchy from G17b. -/
namespace LTF.UG2.Descending
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Geometry (layered layer)
open RankRule (H D sub)
open EntryCanon (query)
open Relation (fresh)
open PrefixStage (raw)
set_option maxRecDepth 8192

private def renameWide {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (h : FastAlpha.agrees (max p.bound q.bound) p q) : Seq Γ q :=
  (Seq.mp.liftTree (FastAlpha.convert (max p.bound q.bound) p q h)).mp d


private def small := Square.smallGraph 128 121 D H
private def down := LimitPair.down.change 30 128
private def sliceData := conj (Endpoint.trans 128) down
private def ctx := conj sliceData small
private def cutRaw := (raw H).change 27 128

private def inherited : Rule layered (imp (mem 128 27) sliceData) := by
  let Γ := [mem 128 27,layered]
  have h : Seq Γ layered := Seq.top.weak
  have t : Seq Γ (Endpoint.trans 27) :=
    Alpha.convert h.second.first.first.first.first (by decide +kernel)
  have d : Seq Γ (LimitPair.down.change 30 27) :=
    Alpha.convert h.second.first.first.first.second.first (by decide +kernel)
  have e : Seq Γ (imp (mem 128 27) (Endpoint.trans 128)) := d.inst 128 (by decide +kernel)
  have a : Seq Γ (imp (mem 128 27) (all 41 (imp (mem 41 128) (mem 41 27)))) :=
    t.inst 128 (by decide +kernel)
  have b : Seq Γ (imp (mem 36 128) (mem 36 27)) := (a.mp Seq.top).inst 36 (by decide +kernel)
  have z := Seq.gen 36 (Seq.intro (d.spec.weak.mp (b.weak.mp Seq.top))) (fresh (by decide +kernel))
  exact (Seq.pair (e.mp Seq.top) z).intro.intro.proof

private def trim : Rule ctx cutRaw := by
  have h : Seq [ctx] ctx := Seq.top
  have s : Seq [ctx] (iff (mem 36 D) (imp (neg (mem 36 128)) (eq 36 128))) :=
    h.second.first.inst 36 (by decide +kernel)
  have u : Seq [mem 36 128,ctx] (mem 36 D) :=
    s.second.weak.mp (Seq.intro (Seq.boom Seq.top.weak Seq.top))
  have t := Seq.gen 36 (h.second.second.first.spec.weak.mp u).intro (fresh (by decide +kernel))
  exact (Seq.pair h.first.first (Seq.pair h.first.second
    (Seq.pair h.second.second.second.second t))).intro.proof

private def hit := RankPair.earlier 128 74 129 75
private def cover := all 77 (imp (sub 77 75) (mem 77 121))
private def result := ex 75 (conj (ex 128 (layer 128 75))
  (conj (mem 75 121) (conj (sub 74 75) cover)))
private def middle := conj (mem 128 27) (conj (Endpoint.trans 27) ctx)
private def prev := (layer 129 75).change 27 128

private def certificate : Rule middle (imp hit (ex 128 (layer 128 75))) := by
  let Γ := [hit,middle]
  have h : Seq Γ middle := Seq.top.weak
  have x : Seq Γ hit := Seq.top
  have r := (Seq.mp.liftTree trim).mp h.second.second
  have p : Seq Γ (imp (conj cutRaw (conj (mem 129 128) (query H 129 75))) prev) :=
    ((((Seq.mp.liftTree (.generalize 52 (.generalize 128 (.generalize 121
      (.generalize 27 PrefixStage.certify))))).inst H (by decide +kernel)).inst
      129 (by decide +kernel)).inst 75 (by decide +kernel)).inst 128 (by decide +kernel)
  have s := p.mp (Seq.pair r (Seq.pair x.first x.second.first))
  have t : Seq Γ (imp (mem 128 27) (all 41 (imp (mem 41 128) (mem 41 27)))) :=
    h.second.first.inst 128 (by decide +kernel)
  have v : Seq Γ (imp (mem 129 128) (mem 129 27)) := (t.mp h.first).inst 129 (by decide +kernel)
  have a : Seq Γ (ex 129 (layer 129 75)) :=
    Seq.witness 129 (Seq.pair (v.mp x.first) s.second)
  have b : Seq Γ (ex 128 (layer 128 75)) := Alpha.convert a (by decide +kernel)
  exact b.intro.intro.proof

private def rule : Rule middle (RankPair.rule 128 121) := by
  have h : Seq [middle] middle := Seq.top
  have g := h.second.second.second.second.second
  have a : Seq [middle] (imp (query H 128 121) (RankPair.rule 128 121)) :=
    (g.second.inst 128 (by decide +kernel)).inst 121 (by decide +kernel)
  exact (a.mp g.first).intro.proof

private def powers : Rule middle (imp hit cover) := by
  let Γ := [sub 77 75,hit,middle]
  have h : Seq Γ middle := Seq.top.weak.weak
  have x : Seq Γ hit := Seq.top.weak
  have a : Seq Γ (iff (mem 77 121) (RankPair.test 128 77)) :=
    ((Seq.mp.liftTree rule).mp h).inst 77 (by decide +kernel)
  have k : Seq Γ (ex 129 (ex 75 (RankPair.earlier 128 77 129 75))) :=
    Seq.witness 129 (Seq.witness 75 (Seq.pair x.first (Seq.pair x.second.first Seq.top)))
  have b := a.second.mp (Alpha.convert k (by decide +kernel))
  exact (Seq.gen 77 b.intro (fresh (by decide +kernel))).intro.intro.proof

private def descend : Rule middle (imp (mem 74 121) result) := by
  let Γ := [mem 74 121,middle]
  have h : Seq Γ middle := Seq.top.weak
  have a : Seq Γ (iff (mem 74 121) (RankPair.test 128 74)) :=
    ((Seq.mp.liftTree rule).mp h).inst 74 (by decide +kernel)
  have w : Seq Γ (ex 129 (ex 75 hit)) := Alpha.convert (a.first.mp Seq.top) (by decide +kernel)
  have y : Seq (hit::Γ) hit := Seq.top
  have b := ((Seq.mp.liftTree powers).mp h.weak).mp y
  have c : Seq (hit::Γ) (imp (sub 75 75) (mem 75 121)) := b.inst 75 (by decide +kernel)
  have d := c.mp (Seq.gen 16 (Seq.self _) (fresh (by decide +kernel)))
  have t := ((Seq.mp.liftTree certificate).mp h.weak).mp y
  have z : Seq (hit::Γ) result :=
    Seq.witness 75 (Seq.pair t (Seq.pair d (Seq.pair y.second.second b)))
  exact ((Height.unpack [129,75] z (by decide +kernel)).intro.mp w).intro.intro.proof

private def inside : Rule layered (all 121 (imp (ex 128 (layer 128 121))
    (all 74 (imp (mem 74 121) result)))) := by
  let Γ := [ex 128 (layer 128 121),layered]
  have h : Seq Γ layered := Seq.top.weak
  have t : Seq Γ (Endpoint.trans 27) :=
    Alpha.convert h.second.first.first.first.first (by decide +kernel)
  have a : Seq Γ (imp (mem 74 121) result) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    have x : Seq (layer 128 121::Γ) (layer 128 121) := Seq.top
    have d := ((Seq.mp.liftTree inherited).mp h.weak).mp x.first
    have v : Seq (layer 128 121::Γ) (ex D (ex H small)) :=
      renameWide ((Seq.mp.liftTree Square.graphAt).mp x) (by decide +kernel)
    apply Seq.obtainEx v _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    exact (Seq.mp.liftTree descend).mp (Seq.pair x.first.weak.weak
      (Seq.pair t.weak.weak.weak (Seq.pair d.weak.weak Seq.top)))
  exact (Seq.gen 121 (Seq.gen 74 a (fresh (by decide +kernel))).intro (fresh (by decide +kernel))).intro.proof

def links : Rule layered (all 81 (imp (ex 128 (layer 128 81))
    (all 74 (imp (mem 74 81) (ex 75 (conj (ex 128 (layer 128 75))
      (conj (mem 75 81) (conj (all 76 (imp (mem 76 74) (mem 76 75)))
        (all 77 (imp (all 76 (imp (mem 76 77) (mem 76 75))) (mem 77 81))))))))))) := by
  have h : Seq [layered] (all 121 (imp (ex 128 (layer 128 121))
      (all 74 (imp (mem 74 121) result)))) := ⟨inside⟩
  exact (renameWide h
    (q := all 81 (imp (ex 128 (layer 128 81))
      (all 74 (imp (mem 74 81) (ex 75 (conj (ex 128 (layer 128 75))
        (conj (mem 75 81) (conj (all 76 (imp (mem 76 74) (mem 76 75)))
          (all 77 (imp (all 76 (imp (mem 76 77) (mem 76 75))) (mem 77 81)))))))))))
    (by decide +kernel)).intro.proof

end LTF.UG2.Descending
