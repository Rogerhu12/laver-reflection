import LTF.UG1.IncludeTests

/-! Both directions of absoluteness of the inclusion sentence. -/

namespace LTF.UG1.Include
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open LTF.U1.Geometry (restricted)
open LTF.UG1.Limit (fresh)
open LTF.UG1.Absolute
open LTF.UG1.Fixed (Rel useAt)
set_option maxRecDepth 32768
set_option maxHeartbeats 5600000

private def both := evidence 60 61
private def body := ex 103 (ex 104 (ex 105 both))
private def lower := [natTest,frame]

private def down : Seq lower (imp body (Rel body 30)) := by
  let Δ := both::ex 105 both::ex 104 (ex 105 both)::body::lower
  have v : Seq Δ both := Seq.top
  have m : Seq Δ natTest := Seq.top.weak.weak.weak.weak
  have h : Seq Δ frame := Seq.top.weak.weak.weak.weak.weak
  have n := ((Seq.mp.liftTree numbers).mp h).first.mp m
  have g := (((Seq.mp.liftTree codes).mp h).mp m).first.mp v.first
  have t := ((Seq.mp.liftTree tests).mp h).mp (Seq.pair n.first g.first)
  have s := t.first.first.mp v.second.first
  have w := t.second.first.first.mp v.second.second.first
  have u := (t.second.second.mp (Seq.pair s.first w.first)).first.mp v.second.second.second
  have r : Seq Δ (Rel both 30) :=
    Seq.pair g.second (Seq.pair s.second (Seq.pair w.second u))
  apply Seq.intro
  apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
  apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
  apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
  exact Local.wit g.first (Local.wit s.first (Local.wit w.first r))

private def up : Seq lower (imp (Rel body 30) body) := by
  let c := conj (mem 103 30) (Rel (ex 104 (ex 105 both)) 30)
  let d := conj (mem 104 30) (Rel (ex 105 both) 30)
  let e := conj (mem 105 30) (Rel both 30)
  let Δ := e::d::c::Rel body 30::lower
  have g : Seq Δ c := Seq.top.weak.weak
  have s : Seq Δ d := Seq.top.weak
  have w : Seq Δ e := Seq.top
  have v := w.second
  have m : Seq Δ natTest := Seq.top.weak.weak.weak.weak
  have h : Seq Δ frame := Seq.top.weak.weak.weak.weak.weak
  have n := ((Seq.mp.liftTree numbers).mp h).first.mp m
  have l := ((((Seq.mp.liftTree codes).mp h).mp m).second.mp g.first).mp v.first
  have t := ((Seq.mp.liftTree tests).mp h).mp (Seq.pair n.first g.first)
  have x := (t.first.second.mp s.first).mp v.second.first
  have y := (t.second.first.second.mp w.first).mp v.second.second.first
  have u := (t.second.second.mp (Seq.pair s.first w.first)).second.mp v.second.second.second
  have r : Seq Δ both := Seq.pair l (Seq.pair x (Seq.pair y u))
  apply Seq.intro
  apply Local.unpack (Seq.top : Seq (Rel body 30::lower) (Rel body 30)) _
    (fresh (by decide +kernel)) (by decide +kernel)
  apply Local.unpack (Seq.top (p := c)).second _ (fresh (by decide +kernel)) (by decide +kernel)
  apply Local.unpack (Seq.top (p := d)).second _ (fresh (by decide +kernel)) (by decide +kernel)
  exact Seq.witness 103 (Seq.witness 104 (Seq.witness 105 r))

private def forward : Seq [frame] (imp (raw 60 61) (Rel (raw 60 61) 30)) := by
  let Δ := Rel natTest 30::mem 102 30::raw 60 61::[frame]
  have h : Seq Δ frame := Seq.top.weak.weak.weak
  have m : Seq Δ (raw 60 61) := Seq.top.weak.weak
  have n := (((Seq.mp.liftTree numbers).mp h).second.mp Seq.top.weak).mp Seq.top
  have v := (down.intro.weak.weak.weak.mp n).mp (m.spec.mp n)
  exact Seq.intro (Seq.gen 102 v.intro.intro (fresh (by decide +kernel)))

private def reverse : Seq [frame] (imp (Rel (raw 60 61) 30) (raw 60 61)) := by
  let Δ := natTest::Rel (raw 60 61) 30::[frame]
  have h : Seq Δ frame := Seq.top.weak.weak
  have m : Seq Δ (Rel (raw 60 61) 30) := Seq.top.weak
  have n := ((Seq.mp.liftTree numbers).mp h).first.mp Seq.top
  have v := (up.intro.weak.weak.mp Seq.top).mp ((m.spec.mp n.first).mp n.second)
  exact Seq.intro (Seq.gen 102 v.intro (fresh (by decide +kernel)))

def law (u v w : Nat) := imp (conj (Truth.available u) (conj (mem v u) (mem w u)))
  (iff (raw v w) (Rel (raw v w) u))

def absolute : Tree (all 30 (all 60 (all 61 (law 30 60 61)))) :=
  .generalize _ (.generalize _ (.generalize _ (Seq.pair forward reverse).intro.proof))

end LTF.UG1.Include
