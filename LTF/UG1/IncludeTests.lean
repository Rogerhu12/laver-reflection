import LTF.UG1.AbsoluteAgreement
import LTF.UG1.AbsoluteTruth
import LTF.UG1.AbsoluteReady
import LTF.UG1.FixedQuant

/-! The individual absolute tests at the slots of the inclusion
sentence. The two truth predicates use exactly the same language. -/

namespace LTF.UG1.Include
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open LTF.U1.Geometry (restricted)
open LTF.UG1.Limit (fresh)
open LTF.UG1.Absolute
open LTF.UG1.Fixed (Rel useAt)
set_option maxRecDepth 32768

def frame := conj (Truth.available 30) (Local.points 60 61)
def under := conj (mem 102 30) (mem 103 30)
def synced := conj (mem 104 30) (mem 105 30)
def localTests := conj (Local.checked (truth 60 104) 104)
  (conj (Local.checked (truth 61 105) 105) (imp synced (iff (agree 60) (Rel (agree 60) 30))))

private def convert {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (u : FastAlpha.agrees (max p.bound q.bound) p q) : Seq Γ q :=
  (Seq.mp.liftTree (FastAlpha.convert (max p.bound q.bound) p q u)).mp d

def numbers : Rule frame (Local.checked natTest 102) := by
  have h : Seq [frame] frame := Seq.top
  have a := h.first.second.first.first
  have t : Seq [frame] (Local.checked natTest 102) :=
    ((Seq.mp.liftTree Local.natural).mp (Seq.pair a.first a.second.first)).inst 102 (by decide +kernel)
  exact t.intro.proof

def codes : Rule frame (imp natTest (Local.checked lang 103)) := by
  have h : Seq [frame] frame := Seq.top
  have d := (Seq.mp.liftTree Local.language).mp h.first.second.second
  have t : Seq [frame] (imp natTest (Local.checked lang 103)) :=
    convert ((d.inst 102 (by decide +kernel)).inst 103 (by decide +kernel)) (by decide +kernel)
  exact t.intro.proof

private def context := [under,frame]
private def left : Seq context (Local.checked (truth 60 104) 104) := by
  have h : Seq context frame := Seq.top.weak
  have k : Seq context under := Seq.top
  have a := (Seq.mp.liftTree Truth.contained).mp h.first.first
  have b := (Seq.mp.liftTree Truth.absolute).mp h.first.second.first
  have d := ((a.spec.spec.mp k.first).mp k.second).mp h.second.first
  have t := ((b.spec.spec.mp k.first).mp k.second).mp h.second.first
  have x := d.weak.mp (Seq.top : Seq (truth 60 104::context) (truth 60 104))
  exact Seq.pair (Seq.pair x ((t.weak.mp x).first.mp Seq.top)).intro
    (Seq.intro (t.weak.mp Seq.top).second)

private def right : Seq context (Local.checked (truth 61 105) 105) := by
  have h : Seq context frame := Seq.top.weak
  have k : Seq context under := Seq.top
  have a := (Seq.mp.liftTree Truth.contained).mp h.first.first
  have b := (Seq.mp.liftTree Truth.absolute).mp h.first.second.first
  have r : Seq context (imp (mem 102 30) (imp (mem 103 30) (imp (mem 61 30)
      (imp (truth 61 105) (mem 105 30))))) :=
    (a.inst 61 (by decide +kernel)).inst 105 (by decide +kernel)
  have s : Seq context (imp (mem 102 30) (imp (mem 103 30) (imp (mem 61 30)
      (imp (mem 105 30) (iff (truth 61 105) (Rel (truth 61 105) 30)))))) :=
    (b.inst 61 (by decide +kernel)).inst 105 (by decide +kernel)
  have d := ((r.mp k.first).mp k.second).mp h.second.second
  have t := ((s.mp k.first).mp k.second).mp h.second.second
  have x := d.weak.mp (Seq.top : Seq (truth 61 105::context) (truth 61 105))
  exact Seq.pair (Seq.pair x ((t.weak.mp x).first.mp Seq.top)).intro
    (Seq.intro (t.weak.mp Seq.top).second)

private def allTuples : Seq context (imp synced (iff (agree 60) (Rel (agree 60) 30))) := by
  let Δ := synced::context
  have h : Seq Δ frame := Seq.top.weak.weak
  have k : Seq Δ under := Seq.top.weak
  have a := h.first.second.first
  let s := conj (Endpoint.trans 30) (conj (Envelope.allCuts 30)
    (conj (mem 60 30) (conj (mem 102 30) (conj (mem 103 30) synced))))
  have v : Seq Δ s := Seq.pair a.first.first (Seq.pair a.second
    (Seq.pair h.second.first (Seq.pair k.first (Seq.pair k.second Seq.top))))
  have t := Tree.generalize 3 (Tree.generalize 6 (Tree.generalize 7
    (Tree.generalize 8 (Tree.generalize 9 Local.abstain))))
  have m := (((((Seq.mp.liftTree (Δ := Δ) t).inst 60 (by decide +kernel)).inst
    102 (by decide +kernel)).inst 103 (by decide +kernel)).inst
    104 (by decide +kernel)).inst 105 (by decide +kernel)
  have z : Seq Δ (iff (agree 60) (Rel (agree 60) 30)) :=
    convert (m.mp v) (by decide +kernel)
  exact z.intro

def tests : Rule frame (imp under localTests) :=
  (Seq.pair left (Seq.pair right allTuples)).intro.intro.proof

end LTF.UG1.Include
