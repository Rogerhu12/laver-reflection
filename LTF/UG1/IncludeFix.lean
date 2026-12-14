import LTF.UG1.IncludeDefs
import LTF.UG1.Stage
import LTF.UG1.Fixed
import LTF.UG1.FixedHere

/-! An ordinal fixed by the ambient map gives a fixed rank. To fix
members of the next rank we also need transfer of the subset test.
Foundation on the ordinals below the critical point gives the induction. -/
namespace LTF.UG1.Include
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open LTF.U1.Geometry (restricted)
open EntryCanon (query)
open RankRule (sub)
open LTF.UG1.Stage (stage)
open Limit (fresh fastRename)
set_option maxRecDepth 16384

namespace Fix

private def context := ((Fixed.context.change 3 84).change 4 85).change 5 86
private def pairs := conj (query 86 64 65) (query 86 66 66)
private def preserves := all 64 (all 65 (all 66 (imp pairs (imp (sub 64 66) (sub 65 66)))))
private def members := CriticalMove.members.change 5 86
private def total := all 64 (imp (mem 64 84) (ex 65 (query 86 64 65)))
private def source := imp (query 86 66 66) (mem 66 84)
private def subsetTest := all 102 (imp (mem 102 100) (mem 102 101))
private def relSub (v a b : Nat) := all 102 (imp (mem 102 v) (imp (mem 102 a) (mem 102 b)))

private def relative : Rule context (imp pairs (iff (relSub 84 64 66) (relSub 85 65 66))) := by
  have t := Tree.generalize 3 (Tree.generalize 4 (Tree.generalize 5
    (Tree.generalize 31 (Tree.generalize 32 (Tree.generalize 41 (Tree.generalize 42
      (Fixed.move subsetTest (by decide +kernel))))))))
  have u : Seq [] (imp context (imp pairs (iff (relSub 84 64 66) (relSub 85 65 66)))) :=
    (((((((Seq.mp.liftTree t).inst 84 (by decide +kernel)).inst 85 (by decide +kernel)).inst 86
      (by decide +kernel)).inst 64 (by decide +kernel)).inst 66 (by decide +kernel)).inst 65
      (by decide +kernel)).inst 66 (by decide +kernel)
  exact u.proof

private def mapSub : Rule context preserves := by
  let Γ := [sub 64 66,pairs,context]
  have c : Seq Γ context := Seq.top.weak.weak
  have a : Seq Γ pairs := Seq.top.weak
  have f : Seq Γ (AtomicClause.maps 86 84 85) := fastRename c.second.second.first (by decide +kernel)
  have r : Seq Γ (imp (query 86 64 65) (mem 65 85)) :=
    (f.second.inst 64 (by decide +kernel)).inst 65 (by decide +kernel)
  have tr : Seq Γ (imp (mem 102 65) (mem 102 85)) :=
    ((c.second.first.inst 65 (by decide +kernel)).mp (r.mp a.first)).inst 102 (by decide +kernel)
  have m : Seq Γ (sub 64 66) := Seq.top
  have s : Seq Γ (relSub 84 64 66) :=
    Seq.gen 102 (Seq.intro (m.inst 102 (by decide +kernel)).weak) (fresh (by decide +kernel))
  have h := (((Seq.mp.liftTree relative).mp c).mp a).first.mp s
  have y : Seq Γ (all 102 (imp (mem 102 65) (mem 102 66))) :=
    Seq.gen 102 (Seq.intro ((h.spec.weak.mp (tr.weak.mp Seq.top)).mp Seq.top))
      (fresh (by decide +kernel))
  have z : Seq Γ (sub 65 66) := Alpha.convert y (by decide +kernel)
  have v := Seq.gen 66 z.intro.intro (fresh (by decide +kernel))
  exact (Seq.gen 64 (Seq.gen 65 v (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

private def localFacts := conj (Endpoint.trans 84) (conj total (conj members preserves))
private def prepare : Rule context localFacts := by
  have h : Seq [context] context := Seq.top
  have m : Seq [context] (AtomicClause.maps 86 84 85) :=
    fastRename h.second.second.first (by decide +kernel)
  have d := Tree.generalize 3 (Tree.generalize 4 (Tree.generalize 5 MemberTest.members))
  have t : Seq [context] (imp Limit.elementary members) :=
    (((Seq.mp.liftTree d).inst 84 (by decide +kernel)).inst 85
      (by decide +kernel)).inst 86 (by decide +kernel)
  have a : Seq [context] total := by
    apply Seq.gen 64 _ (fresh (by decide +kernel))
    apply Seq.intro
    have u : Seq [context] (imp (mem 64 84) (ex 37 (conj (query 86 64 37)
        (all 38 (imp (query 86 64 38) (eq 37 38)))))) := m.first.second.inst 64 (by decide +kernel)
    apply Seq.obtainEx (u.weak.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Limit.witnessAt 37 Seq.top.first (by decide +kernel)
  exact (Seq.pair h.first (Seq.pair a (Seq.pair (t.mp h.second.second)
    ((Seq.mp.liftTree mapSub).mp h)))).intro.proof

private def setFix : Tree (imp localFacts (imp (pointwise 66) (imp (query 86 66 66)
    (imp (sub 64 66) (imp (query 86 64 65) (eq 64 65)))))) := by
  let Γ := [query 86 64 65,sub 64 66,query 86 66 66,pointwise 66,localFacts]
  have h : Seq Γ localFacts := Seq.top.weak.weak.weak.weak
  have f : Seq Γ (pointwise 66) := Seq.top.weak.weak.weak
  have q : Seq Γ (query 86 64 65) := Seq.top
  have a : Seq Γ (sub 64 66) := Seq.top.weak
  have b := (h.second.second.second.spec.spec.spec.mp (Seq.pair q Seq.top.weak.weak)).mp a
  have c : Seq Γ (imp (conj (query 86 2 2) (query 86 64 65))
      (iff (mem 2 64) (mem 2 65))) :=
    (((h.second.second.first.inst 2 (by decide +kernel)).inst 64 (by decide +kernel)).inst 2
      (by decide +kernel)).inst 65 (by decide +kernel)
  have p : Seq Γ (imp (mem 2 66) (query 86 2 2)) := f.inst 2 (by decide +kernel)
  have u : Seq Γ (imp (mem 2 64) (mem 2 66)) := a.inst 2 (by decide +kernel)
  have v : Seq Γ (imp (mem 2 65) (mem 2 66)) := b.inst 2 (by decide +kernel)
  have i : Seq Γ (imp (mem 2 64) (mem 2 65)) :=
    Seq.intro ((c.weak.mp (Seq.pair (p.weak.mp (u.weak.mp Seq.top)) q.weak)).first.mp Seq.top)
  have j : Seq Γ (imp (mem 2 65) (mem 2 64)) :=
    Seq.intro ((c.weak.mp (Seq.pair (p.weak.mp (v.weak.mp Seq.top)) q.weak)).second.mp Seq.top)
  have ext : Seq Γ (imp (all 2 (iff (mem 2 64) (mem 2 65))) (eq 64 65)) :=
    ((Seq.ax .ext).inst 64 (by decide +kernel)).inst 65 (by decide +kernel)
  exact (ext.mp (Seq.gen 2 (Seq.pair i j) (fresh (by decide +kernel)))).intro.intro.intro.intro.intro.proof

private def fix : Tree (imp localFacts (imp (pointwise 66) (imp (query 86 66 66)
    (imp (sub 64 66) (imp (mem 64 84) (query 86 64 64)))))) := by
  let Γ := [mem 64 84,sub 64 66,query 86 66 66,pointwise 66,localFacts]
  have h : Seq Γ localFacts := Seq.top.weak.weak.weak.weak
  have t := ((((Seq.mp.liftTree setFix).mp h).mp Seq.top.weak.weak.weak).mp
    Seq.top.weak.weak).mp Seq.top.weak
  have d : Seq Γ (query 86 64 64) := by
    apply Seq.obtainEx (h.second.first.spec.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    have e := t.weak.mp (Seq.top (p := query 86 64 65) (Γ := Γ))
    have e' : Seq (query 86 64 65::Γ) (eq 65 64) := by
      exact Seq.raa (Seq.ax (.refl 65)) (eqMove e.weak Seq.top (by decide +kernel))
    exact eqMove e' (Seq.top (p := query 86 64 65)) (by decide +kernel)
  exact d.intro.intro.intro.intro.intro.proof

private def fixedStage := all 62 (all 66 (imp (mem 62 89) (imp (stage 62 66)
  (conj (mem 66 84) (query 86 66 66)))))
private def controls := conj (transitive 89) (conj (all 60 (imp (mem 60 89)
  (transitive 60))) (conj fixedStage localFacts))

private def stages : Rule restricted fixedStage := by
  have h : Seq [restricted] restricted := Seq.top
  have c := h.first.first.second.second.second.first.second.second.second.first
  have l := (Seq.mp.liftTree Limit.prepare).mp h.first.first
  have t : Seq [restricted] (transitive 82) :=
    fastRename h.first.first.second.first.first.first.first (by decide +kernel)
  have r : Seq [restricted] (imp (mem 62 89) (mem 62 82)) :=
    ((t.inst 89 (by decide +kernel)).mp c.first).inst 62 (by decide +kernel)
  have k : Seq [restricted] (imp (mem 62 89) (query 86 62 62)) :=
    l.first.second.inst 62 (by decide +kernel)
  have f : Seq [restricted] (AtomicClause.maps 86 84 85) :=
    fastRename h.first.first.second.second.first.first (by decide +kernel)
  have u := Tree.generalize 30 (Tree.generalize 33 (Tree.generalize 34
    (Tree.generalize 31 (Tree.generalize 32 Tuple.domain))))
  have v : Seq [restricted] (imp (AtomicClause.maps 86 84 85) source) :=
    (((((Seq.mp.liftTree u).inst 86 (by decide +kernel)).inst 84 (by decide +kernel)).inst 85
      (by decide +kernel)).inst 66 (by decide +kernel)).inst 66 (by decide +kernel)
  have i := (Seq.mp.liftTree LTF.UG1.Stage.transfer).mp h
  have j : Seq [restricted] (imp (conj (mem 62 82) (conj (stage 62 66)
      (conj (mem 62 82) (conj (stage 62 66) (query 86 62 62))))) (query 86 66 66)) := by
    have a : Seq [restricted] (all 70 (all 71 (all 72 (all 73
        (imp (conj (mem 70 82) (conj (stage 70 71) (conj (mem 72 82)
          (conj (stage 72 73) (query 86 70 72))))) (query 86 71 73)))))) :=
      fastRename i (by decide +kernel)
    exact (((a.inst 62 (by decide +kernel)).inst 66 (by decide +kernel)).inst 62 (by decide +kernel)).inst 66 (by decide +kernel)
  let Γ := [stage 62 66,mem 62 89,restricted]
  have m : Seq Γ (mem 62 82) := r.weak.weak.mp Seq.top.weak
  have q : Seq Γ (query 86 66 66) := j.weak.weak.mp (Seq.pair m
    (Seq.pair Seq.top (Seq.pair m (Seq.pair Seq.top (k.weak.weak.mp Seq.top.weak)))))
  have y := Seq.pair ((v.mp f).weak.weak.mp q) q
  exact (Seq.gen 62 (Seq.gen 66 y.intro.intro (fresh (by decide +kernel)))
    (fresh (by decide +kernel))).intro.proof

private def inputs : Rule restricted controls := by
  have h : Seq [restricted] restricted := Seq.top
  have k := h.first.first.second.second.second.first.second.second.second.first.second.first
  have a : Seq [restricted] (transitive 89) := fastRename k.first (by decide +kernel)
  have b : Seq [restricted] (all 60 (imp (mem 60 89) (transitive 60))) :=
    fastRename k.second.first (by decide +kernel)
  have d := (Seq.mp.liftTree (U1.cut Fixed.contextHere prepare)).mp h
  exact (Seq.pair a (Seq.pair b (Seq.pair ((Seq.mp.liftTree stages).mp h) d))).intro.proof

private def good (i : Nat) :=
  all 61 (imp (conj (mem 61 84) (stage i 61)) (pointwise 61))
private def prior (i : Nat) := all 62 (imp (mem 62 i) (conj (mem 62 89) (good 62)))
private def cut (i v : Nat) := conj (query 52 i v)
  (conj (all 36 (imp (mem 36 i) (ex 37 (query 52 36 37)))) (Endpoint.rule 52))
private def lower := conj (mem 62 60) (conj (query 52 62 66) (sub 64 66))

private def down : Tree (imp (transitive 60) (imp (cut 60 61) (imp lower (stage 62 66)))) := by
  let Γ := [lower,cut 60 61,transitive 60]
  have l : Seq Γ lower := Seq.top
  have c : Seq Γ (cut 60 61) := Seq.top.weak
  have t : Seq Γ (transitive 60) := Seq.top.weak.weak
  have r : Seq Γ (imp (mem 36 62) (mem 36 60)) :=
    ((t.inst 62 (by decide +kernel)).mp l.first).inst 36 (by decide +kernel)
  have a := Seq.gen 36 (Seq.intro (c.second.first.spec.weak.mp (r.weak.mp Seq.top)))
    (fresh (by decide +kernel))
  exact (Seq.witness 52 (Seq.pair l.second.first (Seq.pair a c.second.second))).intro.intro.intro.proof

private def step : Tree (imp controls (imp (transitive 60) (imp (prior 60) (good 60)))) := by
  let Γ := [prior 60,transitive 60,controls]
  have h : Seq Γ controls := Seq.top.weak.weak
  have p : Seq Γ (prior 60) := Seq.top
  have f := h.second.second.second
  have k : Seq Γ (good 60) := by
    apply Seq.gen 61 _ (fresh (by decide +kernel))
    apply Seq.intro
    let m := conj (mem 61 84) (stage 60 61)
    have y : Seq (m::Γ) m := Seq.top
    apply Seq.obtainEx y.second _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.gen 64 _ (fresh (by decide +kernel))
    apply Seq.intro
    let Δ := mem 64 61::cut 60 61::m::Γ
    have c : Seq Δ (cut 60 61) := Seq.top.weak
    have d : Seq Δ (imp (mem 64 61) (mem 64 84)) :=
      ((f.first.weak.weak.weak.inst 61 (by decide +kernel)).mp y.first.weak.weak).inst 64 (by decide +kernel)
    have t : Seq Δ (iff (mem 64 61) (ex 2 (ex 13
        (conj (mem 2 60) (conj (query 52 2 13) (sub 64 13)))))) :=
      (((c.second.second.inst 60 (by decide +kernel)).inst 61 (by decide +kernel)).mp c.first).inst 64 (by decide +kernel)
    have a : Seq Δ (ex 62 (ex 66 lower)) := fastRename (t.first.mp Seq.top) (by decide +kernel)
    have z : Seq Δ (imp lower (stage 62 66)) :=
      ((Seq.mp.liftTree down).mp Seq.top.weak.weak.weak.weak).mp c
    apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let Ω := lower::ex 66 lower::Δ
    have l : Seq Ω lower := Seq.top
    have v := z.weak.weak.mp l
    have q := p.spec.weak.weak.weak.weak.weak.mp l.first
    have g := (h.second.second.first.spec.spec.weak.weak.weak.weak.weak.mp q.first).mp v
    have b : Seq Ω (imp (conj (mem 66 84) (stage 62 66)) (pointwise 66)) :=
      q.second.inst 66 (by decide +kernel)
    have u := b.mp (Seq.pair g.first v)
    exact (((((Seq.mp.liftTree fix).mp f.weak.weak.weak.weak.weak).mp u).mp g.second).mp
      l.second.second).mp (d.mp Seq.top).weak.weak
  exact k.intro.intro.intro.proof

private def bad := neg (good 0)
private def failure := ex 0 (conj (mem 0 89) bad)
private def least := conj (conj (mem 60 89) (neg (good 60)))
  (all 62 (imp (mem 62 60) (neg (neg (good 62)))))

private def reject : Rule controls (neg failure) := by
  have h : Seq [controls] controls := Seq.top
  have n : bad.Names := ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  let s := all bad.domain (imp (transitive bad.domain) (imp bad.inhabited bad.firstIn))
  have t : Tree s := Tree.omitBind s s.bound (transitiveMinimumProof bad n)
  have a : Seq [controls] (imp (transitive 89) (imp failure (ex 1
      (conj (conj (mem 1 89) (neg (good 1))) (all 2 (imp (mem 2 1) (neg (neg (good 2))))))))) :=
    (Seq.mp.liftTree t).inst 89 (by decide +kernel)
  have b : Seq [failure,controls] (ex 60 least) :=
    fastRename ((a.mp h.first).weak.mp Seq.top) (by decide +kernel)
  have u : Seq [controls] (all 60 (neg least)) := by
    let Γ := [least,controls]
    have k : Seq Γ least := Seq.top
    have l := h.second.first.spec.weak.mp k.first.first
    have r : Seq Γ (imp (mem 62 60) (mem 62 89)) :=
      ((h.first.weak.inst 60 (by decide +kernel)).mp k.first.first).inst 62 (by decide +kernel)
    have p : Seq Γ (prior 60) :=
      Seq.gen 62 (Seq.intro (Seq.pair (r.weak.mp Seq.top)
        (Seq.dne (k.second.spec.weak.mp Seq.top)))) (fresh (by decide +kernel))
    have g := (((Seq.mp.liftTree step).mp h.weak).mp l).mp p
    exact Seq.gen 60 (Seq.deny g k.first.second) (fresh (by decide +kernel))
  exact (Seq.deny u.weak b).intro.proof

def critical : Rule restricted (good 89) := by
  have h : Seq [controls] controls := Seq.top
  have n := (Seq.mp.liftTree reject).mp h
  have p : Seq [controls] (prior 89) := by
    apply Seq.gen 62 _ (fresh (by decide +kernel))
    apply Seq.intro
    apply Seq.pair Seq.top
    have b : Seq [neg (good 62),mem 62 89,controls] failure :=
      Limit.witnessAt 62 (Seq.pair Seq.top.weak Seq.top) (by decide +kernel)
    exact Seq.raa b n.weak.weak
  have g : Seq [controls] (imp (transitive 89) (imp (prior 89) (good 89))) :=
    (Seq.gen 60 ((Seq.mp.liftTree step).mp h) (fresh (by decide +kernel))).inst 89 (by decide +kernel)
  exact U1.cut inputs ((g.mp h.first).mp p).intro.proof

end Fix

def atCritical : Rule restricted (all 61 (imp (conj (mem 61 84) (stage 89 61))
    (pointwise 61))) := Fix.critical

end LTF.UG1.Include
