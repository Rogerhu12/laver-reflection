import LTF.UG3.Generate

/-! Minimality is tested against sets internal to the rank. For
an arbitrary closed set G use F ∩ G, where F is the candidate
language. This intersection belongs to the rank by the power bound. -/
namespace LTF.UG3.Syntax
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Three (tag notCode)
open RankRule (sub)
open CodeClosure (fresh)
open Natural (hypotheses)
open TruthBound (stage)
set_option maxRecDepth 8192

def subsetBound : Rule stage (all 60 (all 55 (imp (mem 60 200)
    (imp (sub 55 60) (mem 55 200))))) := by
  let Γ := [sub 55 60,mem 60 200,stage]
  have t : Seq Γ (imp stage (Endpoint.trans 200)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 OpenB.transitiveDomain))).inst 201
      (by decide)).inst 200 (by decide)
  have h : Seq Γ stage := Seq.top.weak.weak
  have u := t.mp h
  have v : Seq Γ (transitive 200) := Alpha.convert u (by decide)
  have s := Inward.space u v (by decide) (by decide) (by decide) (by decide)
  have k := ((Seq.mp.liftTree TruthBound.facts).mp h).second.spec.mp Seq.top.weak
  have a : Seq Γ (mem 55 200) := by
    apply Seq.obtainEx k _ (fresh (by decide)) (by decide)
    have z : Seq (conj (mem 61 200) (RankPower.cover 60 61)::Γ)
        (conj (mem 61 200) (RankPower.cover 60 61)) := Seq.top
    exact (s.weak.down z.first).mp (z.second.spec.mp Seq.top.weak)
  exact (Seq.gen 60 (Seq.gen 55 a.intro.intro (fresh (by decide)))
    (fresh (by decide))).intro.proof

def meet := all 0 (iff (mem 0 9) (conj (mem 0 7) (mem 0 8)))
def intersection : Tree (ex 9 meet) := by
  let p := mem 0 8
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  let q := ex p.subset (all 0 (iff (mem 0 p.subset) (conj (mem 0 7) p)))
  have d : Seq [] q := h.inst 7 (by decide)
  exact (Alpha.convert d (q := ex 9 meet) (by decide)).proof

def common := conj meet (conj (generated 7) (generated 8))

private def base : Rule common (clause 6 6 9 atom) := by
  let Γ := [guard 6 6 atom,common]
  have w : Seq Γ (guard 6 6 atom) := Seq.top
  have h : Seq Γ common := Seq.top.weak
  have m : Seq Γ (iff (mem 52 9) (conj (mem 52 7) (mem 52 8))) := h.first.inst 52 (by decide)
  have a := h.second.first.first.spec.spec.spec.mp (w)
  have b := h.second.second.first.spec.spec.spec.mp (w)
  have t := Seq.gen 52 (m.second.mp (Seq.pair a b)).intro (fresh (by decide))
  have i := Seq.gen 51 t (fresh (by decide))
  exact (Seq.gen 50 i (fresh (by decide))).intro.proof

private def negative : Rule common (unary 9) := by
  let Γ := [conj (mem 51 9) notCode,common]
  have w : Seq Γ (conj (mem 51 9) notCode) := Seq.top
  have h : Seq Γ common := Seq.top.weak
  have m : Seq Γ (iff (mem 52 9) (conj (mem 52 7) (mem 52 8))) := h.first.inst 52 (by decide)
  have g : Seq Γ (iff (mem 51 9) (conj (mem 51 7) (mem 51 8))) := h.first.inst 51 (by decide)
  have y := g.first.mp w.first
  have a := h.second.first.second.first.spec.spec.mp (Seq.pair y.first w.second)
  have b := h.second.second.second.first.spec.spec.mp (Seq.pair y.second w.second)
  have t := Seq.gen 52 (m.second.mp (Seq.pair a b)).intro (fresh (by decide))
  have i := Seq.gen 51 t (fresh (by decide))
  exact i.intro.proof

private def arrow : Rule common (clause 9 9 9 (tag 3 52 50 51)) := by
  let Γ := [guard 9 9 (tag 3 52 50 51),common]
  have w : Seq Γ (guard 9 9 (tag 3 52 50 51)) := Seq.top
  have h : Seq Γ common := Seq.top.weak
  have m : Seq Γ (iff (mem 52 9) (conj (mem 52 7) (mem 52 8))) := h.first.inst 52 (by decide)
  have f : Seq Γ (iff (mem 50 9) (conj (mem 50 7) (mem 50 8))) := h.first.inst 50 (by decide)
  have x := f.first.mp w.first
  have g : Seq Γ (iff (mem 51 9) (conj (mem 51 7) (mem 51 8))) := h.first.inst 51 (by decide)
  have y := g.first.mp w.second.first
  have a := h.second.first.second.second.first.spec.spec.spec.mp (Seq.pair x.first (Seq.pair y.first w.second.second))
  have b := h.second.second.second.second.first.spec.spec.spec.mp (Seq.pair x.second (Seq.pair y.second w.second.second))
  have t := Seq.gen 52 (m.second.mp (Seq.pair a b)).intro (fresh (by decide))
  have i := Seq.gen 51 t (fresh (by decide))
  exact (Seq.gen 50 i (fresh (by decide))).intro.proof

private def bind : Rule common (clause 6 9 9 (tag 4 52 50 51)) := by
  let Γ := [guard 6 9 (tag 4 52 50 51),common]
  have w : Seq Γ (guard 6 9 (tag 4 52 50 51)) := Seq.top
  have h : Seq Γ common := Seq.top.weak
  have m : Seq Γ (iff (mem 52 9) (conj (mem 52 7) (mem 52 8))) := h.first.inst 52 (by decide)
  have g : Seq Γ (iff (mem 51 9) (conj (mem 51 7) (mem 51 8))) := h.first.inst 51 (by decide)
  have y := g.first.mp w.second.first
  have a := h.second.first.second.second.second.spec.spec.spec.mp (Seq.pair w.first (Seq.pair y.first w.second.second))
  have b := h.second.second.second.second.second.spec.spec.spec.mp (Seq.pair w.first (Seq.pair y.second w.second.second))
  have t := Seq.gen 52 (m.second.mp (Seq.pair a b)).intro (fresh (by decide))
  have i := Seq.gen 51 t (fresh (by decide))
  exact (Seq.gen 50 i (fresh (by decide))).intro.proof

def closedMeet : Rule common (generated 9) :=
  LTF.U1.both base (LTF.U1.both negative (LTF.U1.both arrow bind))

def minimal := all 8 (imp (generated 8) (sub 7 8))
def raw := conj (generated 7) minimal

private def intersect : Rule meet (conj (sub 9 7) (imp (sub 7 9) (sub 7 8))) := by
  have h : Seq [meet] meet := Seq.top
  have m : Seq [meet] (iff (mem 16 9) (conj (mem 16 7) (mem 16 8))) := h.inst 16 (by decide)
  have u : Seq [mem 16 9,meet] (mem 16 7) := (m.first.weak.mp Seq.top).first
  have e : Seq [mem 16 7,sub 7 9,meet] (sub 7 9) := Seq.top.weak
  have d := (m.first.weak.weak.mp (e.spec.mp Seq.top)).second
  exact (Seq.pair (Seq.gen 16 u.intro (fresh (by decide)))
    (Seq.gen 16 d.intro (fresh (by decide))).intro).intro.proof

def enough : Rule stage (imp (mem 7 200) (imp (generated 7)
    (Relativize.cover 200 8 (imp (generated 8) (sub 7 8))))) := by
  let checks := Relativize.inside 200 8 (imp (generated 8) (sub 7 8))
  let Γ := [generated 8,checks,generated 7,mem 7 200,stage]
  have h : Seq Γ stage := Seq.top.weak.weak.weak.weak
  have a : Seq Γ checks := Seq.top.weak
  have t : Seq Γ (imp (mem 9 200) (imp (generated 9) (sub 7 9))) := a.inst 9 (by decide)
  have p := (Seq.mp.liftTree subsetBound).mp h
  have f : Seq Γ (imp (mem 7 200) (imp (sub 9 7) (mem 9 200))) :=
    (p.inst 7 (by decide)).inst 9 (by decide)
  have k : Seq Γ (sub 7 8) := by
    apply Seq.obtainEx (Seq.mp.liftTree intersection) _ (fresh (by decide)) (by decide)
    have e := (Seq.mp.liftTree (Δ:=meet::Γ) intersect).mp Seq.top
    have g := (Seq.mp.liftTree (Δ:=meet::Γ) closedMeet).mp
      (Seq.pair Seq.top (Seq.pair Seq.top.weak.weak.weak Seq.top.weak))
    have w := (f.weak.mp Seq.top.weak.weak.weak.weak).mp e.first
    exact e.second.mp ((t.weak.mp w).mp g)
  exact (Seq.gen 8 k.intro (fresh (by decide +kernel))).intro.intro.intro.intro.proof

end LTF.UG3.Syntax
