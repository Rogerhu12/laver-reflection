import LTF.UG3.Ascent

/-! A recorded level must contain the corresponding genuine level.
A first failure would already include the power sets needed to
construct every one of its missing members. -/
namespace LTF.UG3.Ascent
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open RankRule (H sub)
open EntryCanon (query)
open Projection (reads fresh unpack)
open Relative (model subsets)
set_option maxRecDepth 8192

private def base := conj RankBridge.raw (model 107)
private def state := conj base (conj (transitive 70)
  (conj (mem 70 107) (rises 107 75 70)))
private def inputs (i a b : Nat) := conj (query H i a) (conj (mem b 107) (reads 107 75 i b))
private def good (i : Nat) := all 51 (all 52 (imp (inputs i 51 52) (sub 51 52)))
private def earlier (i : Nat) := all 2 (imp (mem 2 i) (neg (neg (good 2))))
private def bad := neg (good 0)
private theorem names : bad.Names := ⟨by decide,by decide,by decide,by decide,by decide⟩
private def failure := ex 0 (conj (mem 0 70) bad)
private def firstFailure := conj (conj (mem 1 70) (neg (good 1))) (earlier 1)
private def test := RankPair.earlier 1 67 2 13
private def child := conj (mem 69 107)
  (conj (reads 107 75 2 69) (subsets 107 69 52))

private def previousRow : Rule base (imp (mem 1 107) (imp (row 107 75 1)
    (imp (inputs 1 51 52) (imp test (ex 69 child))))) := by
  let Γ := [test,inputs 1 51 52,row 107 75 1,mem 1 107,base]
  have h : Seq Γ base := Seq.top.weak.weak.weak.weak
  have r : Seq Γ (row 107 75 1) := Seq.top.weak.weak
  have p : Seq Γ (inputs 1 51 52) := Seq.top.weak
  have e : Seq Γ test := Seq.top
  have t : Seq Γ (imp (mem 1 107) (all 41 (imp (mem 41 1) (mem 41 107)))) :=
    h.second.first.inst 1 (by decide)
  have v : Seq Γ (imp (mem 2 1) (mem 2 107)) :=
    (t.mp Seq.top.weak.weak.weak).inst 2 (by decide)
  have a : Seq Γ (imp (mem 52 107) (imp (reads 107 75 1 52)
      (all 68 (imp (mem 68 107) (imp (mem 68 1) (upward 107 75 68 52)))))) :=
    r.inst 52 (by decide)
  have b : Seq Γ (imp (mem 2 107) (imp (mem 2 1) (upward 107 75 2 52))) :=
    ((a.mp p.second.first).mp p.second.second).inst 2 (by decide)
  have m := (b.mp (v.mp e.first)).mp e.first
  exact (unpack m (fresh (by decide))).intro.intro.intro.intro.intro.proof

private def includeAt : Rule base (imp (earlier 1) (imp test (imp child (mem 67 52)))) := by
  let Γ := [child,test,earlier 1,base]
  have h : Seq Γ base := Seq.top.weak.weak.weak
  have r : Seq Γ (earlier 1) := Seq.top.weak.weak
  have e : Seq Γ test := Seq.top.weak
  have u : Seq Γ child := Seq.top
  have g := Seq.dne (r.spec.mp e.first)
  have v : Seq Γ (imp (inputs 2 13 69) (sub 13 69)) :=
    (g.inst 13 (by decide)).inst 69 (by decide)
  have a := v.mp (Seq.pair e.second.first (Seq.pair u.first u.second.first))
  have b : Seq Γ (sub 67 69) := Seq.gen 16
    (Seq.intro (a.spec.weak.mp (e.second.second.spec.weak.mp Seq.top))) (fresh (by decide))
  have s : Seq Γ (imp (Endpoint.trans 107) (imp (conj (Relative.closedUnder 107) (mem 69 107))
      (iff (RankImage.power 69 52) (subsets 107 69 52)))) :=
    (((Seq.mp.liftTree Relative.powerTest).inst 107 (by decide)).inst 69 (by decide)).inst 52
      (by decide)
  have k := ((s.mp h.second.first).mp (Seq.pair h.second.second u.first)).second.mp u.second.second
  have w : Seq Γ (imp (sub 67 69) (mem 67 52)) := k.inst 67 (by decide)
  exact (w.mp b).intro.intro.intro.intro.proof

private def includeAll : Rule base (imp (mem 1 107) (imp (row 107 75 1)
    (imp (earlier 1) (imp (inputs 1 51 52) (imp (mem 67 51) (mem 67 52)))))) := by
  let Γ := [mem 67 51,inputs 1 51 52,earlier 1,row 107 75 1,mem 1 107,base]
  have h : Seq Γ base := Seq.top.weak.weak.weak.weak.weak
  have r : Seq Γ (row 107 75 1) := Seq.top.weak.weak.weak
  have p : Seq Γ (inputs 1 51 52) := Seq.top.weak
  have a : Seq Γ (imp (query H 1 51) (RankPair.rule 1 51)) := h.first.spec.inst 51 (by decide)
  have b : Seq Γ (iff (mem 67 51) (RankPair.test 1 67)) := (a.mp p.first).inst 67 (by decide)
  have v := ((((Seq.mp.liftTree previousRow).mp h).mp Seq.top.weak.weak.weak.weak).mp r).mp p
  have u := ((Seq.mp.liftTree includeAt).mp h).mp Seq.top.weak.weak
  have z : Seq Γ (mem 67 52) := by
    apply Seq.obtainEx (b.first.mp Seq.top) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx (v.weak.weak.mp Seq.top) _ (fresh (by decide)) (by decide)
    exact (u.weak.weak.mp Seq.top).weak.mp Seq.top
  exact z.intro.intro.intro.intro.intro.intro.proof

private def common : Rule base (all 1 (imp (mem 1 107) (imp (row 107 75 1)
    (imp (earlier 1) (good 1))))) := by
  let Γ := [earlier 1,row 107 75 1,mem 1 107,base]
  have h : Seq Γ base := Seq.top.weak.weak.weak
  have z := ((((Seq.mp.liftTree includeAll).mp h).mp Seq.top.weak.weak).mp Seq.top.weak).mp Seq.top
  have u : Seq (inputs 1 51 52::Γ) (sub 51 52) :=
    Alpha.convert (Seq.gen 67 (z.weak.mp Seq.top) (fresh (by decide))) (by decide)
  have b := Seq.gen 51 (Seq.gen 52 u.intro (fresh (by decide))) (fresh (by decide))
  exact (Seq.gen 1 b.intro.intro.intro (fresh (by decide))).intro.proof

private def noFailure : Rule state (neg failure) := by
  let Γ := [firstFailure,state]
  have f : Seq Γ firstFailure := Seq.top
  have h : Seq Γ state := Seq.top.weak
  have v := h.second.second
  have t : Seq Γ (imp (mem 70 107) (all 41 (imp (mem 41 70) (mem 41 107)))) :=
    h.first.second.first.inst 70 (by decide)
  have a : Seq Γ (imp (mem 1 70) (mem 1 107)) := (t.mp v.first).inst 1 (by decide)
  have m := a.mp f.first.first
  have b : Seq Γ (imp (mem 1 107) (imp (mem 1 70) (row 107 75 1))) :=
    v.second.second.inst 1 (by decide)
  have r := ((Seq.mp.liftTree common).mp h.first).spec.mp m
  have k := (r.mp ((b.mp m).mp f.first.first)).mp f.second
  have n := Seq.gen 1 (Seq.deny k f.first.second) (fresh (by decide))
  let s := all bad.domain (imp (transitive bad.domain) (imp bad.inhabited bad.firstIn))
  have w := Tree.omitBind s s.bound (transitiveMinimumProof bad names)
  have u : Seq [state] (imp (transitive 70) (imp failure (ex 1 firstFailure))) :=
    (Seq.mp.liftTree w).inst 70 (by decide)
  have d : Seq [state] state := Seq.top
  exact (Seq.deny n.weak ((u.mp d.second.first).weak.mp Seq.top)).intro.proof

def lowerBound : Rule RankBridge.raw (imp (model 107) (imp (transitive 70)
    (imp (conj (mem 70 107) (mem 73 107)) (imp (rises 107 75 70)
      (imp (reads 107 75 70 73) (imp (query H 70 76) (sub 76 73))))))) := by
  have d : Seq [state] state := Seq.top
  have g : Seq [state] (earlier 70) := by
    apply Seq.gen 2 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.deny _ ((Seq.mp.liftTree noFailure).mp d.weak.weak)
    have h : Seq [bad.change 0 2,mem 2 70,state] (conj (mem 2 70) (neg (good 2))) :=
      Seq.pair Seq.top.weak Seq.top
    apply Seq.deny h.weak
    exact (Seq.top (p:=all 0 (neg (conj (mem 0 70) bad)))).inst 2 (by decide)
  have b : Seq [state] (imp (mem 70 107) (imp (row 107 75 70)
      (imp (earlier 70) (good 70)))) :=
    ((Seq.mp.liftTree common).mp d.first).inst 70 (by decide)
  have y := ((b.mp d.second.second.first).mp d.second.second.second.first).mp g
  have z : Seq [state] (imp (inputs 70 76 73) (sub 76 73)) :=
    (y.inst 76 (by decide)).inst 73 (by decide)
  let loc := conj (mem 70 107) (mem 73 107)
  let Γ := [query H 70 76,reads 107 75 70 73,rises 107 75 70,loc,
    transitive 70,model 107,RankBridge.raw]
  have a : Seq Γ loc := Seq.top.weak.weak.weak
  have r : Seq Γ state := Seq.pair (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak
    Seq.top.weak.weak.weak.weak.weak) (Seq.pair Seq.top.weak.weak.weak.weak
    (Seq.pair a.first Seq.top.weak.weak))
  have t := ((Seq.mp.liftTree z.intro.proof).mp r).mp (Seq.pair Seq.top
    (Seq.pair a.second Seq.top.weak))
  exact t.intro.intro.intro.intro.intro.intro.intro.proof

end LTF.UG3.Ascent
