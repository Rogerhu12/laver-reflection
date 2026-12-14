import LTF.UG1.LimitParts

namespace LTF.UG1.Limit
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open LTF.U1.Geometry (seed limits)
open EntryCanon (query)
set_option maxRecDepth 8192

private def baseData := conj (backward 86) (conj first fixes)
private def far := [query 86 89 28,mem 28 82,baseData]

/-- The point κ itself supplies the extension in j(κ) of every point
fixed below κ. For nonemptiness use the query j(κ) at itself. -/
private def critical : Seq far (full 89) := by
  have h : Seq far baseData := Seq.top.weak.weak
  have e : Seq far (query 86 89 28) := Seq.top
  have b := (h.second.first.spec.mp Seq.top.weak).mp e
  have u : Seq far (imp (conj (query 86 89 28) (query 86 89 28))
      (imp (extend 28 28) (extend 89 89))) :=
    (((h.first.inst 89 (by decide +kernel)).spec.inst 89 (by decide +kernel)).inst 28 (by decide +kernel))
  have n : Seq far (neg (mem 28 28)) :=
    (Seq.mp.liftTree (Tree.generalize 20 CriticalMove.noSelf)).inst 28 (by decide +kernel)
  have d : Seq far (extend 28 28) :=
    witnessAt 89 (Seq.pair b (Seq.intro (Seq.boom Seq.top n.weak))) (by decide +kernel)
  have someValue := (u.mp (Seq.pair e e)).mp d
  have v : Seq far (imp (conj (query 86 89 28) (query 86 71 71))
      (imp (extend 71 28) (extend 71 89))) :=
    ((h.first.inst 89 (by decide +kernel)).spec.inst 71 (by decide +kernel)).inst 71 (by decide +kernel)
  have fx : Seq far (imp (mem 71 89) (query 86 71 71)) := h.second.second.inst 71 (by decide +kernel)
  have pos : Seq (mem 71 89::far) (extend 71 89) := by
    apply (v.weak.mp (Seq.pair e.weak (fx.weak.mp Seq.top))).mp
    exact witnessAt 89 (Seq.pair b.weak (Seq.intro Seq.top.weak)) (by decide +kernel)
  have val : Seq far (extend 71 89) := by
    let Δ := neg (extend 71 89)::far
    have x : Seq Δ (neg (mem 71 89)) := Seq.deny (pos.intro.weak.weak.mp Seq.top) Seq.top.weak
    apply Seq.raa _ Seq.top
    apply Seq.obtainEx someValue.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 72 (Seq.pair Seq.top.first (Seq.intro (Seq.boom Seq.top x.weak.weak)))
  exact Seq.gen 71 val (fresh (by decide +kernel))

private def base : Rule baseData
    (imp (conj initial single) (Induction.base (test 0))) := by
  let Γ := [query 87 4 26,mem 4 93,vacuous 4,conj initial single,baseData]
  have h : Seq Γ (conj initial single) := Seq.top.weak.weak.weak
  have a : Seq Γ (imp (vacuous 88) (imp (vacuous 4) (eq 88 4))) :=
    (Seq.mp.liftTree (Tree.generalize 8 emptyUnique)).inst 88 (by decide +kernel)
  have z : Seq Γ (query 87 4 89) :=
    eqMove ((a.mp h.first.first).mp Seq.top.weak.weak) h.first.second (by decide +kernel)
  have r : Seq Γ (imp (mem 4 93) (Coordinate.singleAt 87 4)) := h.second.inst 4 (by decide +kernel)
  have m : Seq Γ (imp (query 87 4 89) (imp (query 87 4 26) (eq 89 26))) :=
    ((r.mp Seq.top.weak).inst 89 (by decide +kernel)).inst 26 (by decide +kernel)
  have u := Seq.gen 28 critical.intro.intro (fresh (by decide +kernel))
  have t : Seq Γ (all 28 (imp (mem 28 82) (imp (query 86 89 28) (full 89)))) :=
    u.weak.weak.weak.weak
  have v : Seq Γ (all 28 (imp (mem 28 82) (imp (query 86 26 28) (full 26)))) :=
    eqMove ((m.mp z).mp Seq.top) t (by decide +kernel)
  have w := Seq.gen 26 v.intro (fresh (by decide +kernel))
  exact (Seq.gen 4 w.intro.intro (fresh (by decide +kernel))).intro.intro.proof

private def previous := conj (query 87 24 27) (query 86 27 26)
private def step := all 24 (imp (test 24) (all 25 (imp (succAt 24 25) (test 25))))

private def advance : Rule (forward 86) (imp (conj pred ranged) step) := by
  let Γ := [query 87 25 26,mem 25 93,succAt 24 25,test 24,conj pred ranged,forward 86]
  have h : Seq Γ (conj pred ranged) := Seq.top.weak.weak.weak.weak
  have f : Seq Γ (forward 86) := Seq.top.weak.weak.weak.weak.weak
  have p : Seq Γ (test 24) := Seq.top.weak.weak.weak
  have t := (h.first.spec.spec.mp Seq.top.weak.weak).mp Seq.top.weak
  have a : Seq Γ (imp (query 87 25 26) (mem 26 82)) :=
    (h.second.inst 25 (by decide +kernel)).inst 26 (by decide +kernel)
  have v : Seq Γ (imp (query 87 24 27)
      (all 28 (imp (mem 28 82) (imp (query 86 27 28) (full 27))))) :=
    (p.mp t.first).inst 27 (by decide +kernel)
  have u : Seq Γ (imp (query 86 27 26) (imp (full 27) (full 26))) :=
    (f.inst 27 (by decide +kernel)).inst 26 (by decide +kernel)
  have y : Seq Γ (full 26) := by
    apply Seq.obtainEx (t.second.spec.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    have b : Seq (previous::Γ) previous := Seq.top
    have w : Seq (previous::Γ) (imp (mem 26 82) (imp (query 86 27 26) (full 27))) :=
      (v.weak.mp b.first).inst 26 (by decide +kernel)
    exact (u.weak.mp b.second).mp ((w.mp (a.weak.mp Seq.top.weak)).mp b.second)
  have d : Seq Γ (all 28 (imp (mem 28 82) (imp (query 86 26 28) (full 26)))) :=
    Seq.gen 28 y.weak.weak.intro.intro (fresh (by decide +kernel))
  have z := Seq.gen 26 d.intro (fresh (by decide +kernel))
  have g := Seq.gen 25 z.intro.intro (fresh (by decide +kernel))
  exact (Seq.gen 24 g.intro (fresh (by decide +kernel))).intro.intro.proof

def along : Rule (conj (transfer 86) input) conclusion := by
  let Γ := [conj (transfer 86) input]
  have h : Seq Γ (conj (transfer 86) input) := Seq.top
  have u := ((Seq.mp.liftTree base).mp (Seq.pair h.first.second h.second.first)).mp
    h.second.second.first
  have v : Seq Γ (Induction.step (test 0)) :=
    fastRename (((Seq.mp.liftTree advance).mp h.first.first).mp h.second.second.second)
      (by decide +kernel)
  have k := Induction.proof (test 0) ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact (((Seq.mp.liftTree k).mp u).mp v).intro.proof

end LTF.UG1.Limit
