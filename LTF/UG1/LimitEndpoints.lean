import LTF.UG1.LimitParts

namespace LTF.UG1.Limit
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open LTF.U1.Geometry (seed limits)
open EntryCanon (query)
set_option maxRecDepth 8192

private def canon := Tree.generalize 20 (Tree.generalize 21
  (Tree.generalize 22 EntryCanon.canonical))

def endpoints : Rule endInput endData := by
  have h : Seq [endInput] endInput := Seq.top
  have s := h.first.first
  have t := h.first.second.second.second.second
  have r := h.second.second.first.second.second.second
  have c := h.second.second.second
  have f := h.second.first.first
  have u : Seq [endInput] (iff (mem 0 80) (imp (neg (mem 0 0)) (eq 0 0))) :=
    s.second.first.inst 0 (by decide +kernel)
  have v : Seq [endInput] (iff (mem 0 81) (imp (neg (mem 0 80)) (eq 0 80))) :=
    s.second.second.first.inst 0 (by decide +kernel)
  have w : Seq [endInput] (iff (mem 0 93) (imp (neg (mem 0 81)) (eq 0 81))) :=
    s.second.second.second.first.inst 0 (by decide +kernel)
  have i := u.second.mp (Seq.intro (Seq.ax (.refl 0)))
  have j := v.second.mp (Seq.intro (Seq.boom i.weak Seq.top))
  have k := w.second.mp (Seq.intro (Seq.boom j.weak Seq.top))
  have a : Seq [endInput] (iff (query 87 0 95) (Descent.edge 87 0 95)) :=
    (((Seq.mp.liftTree canon).inst 87 (by decide +kernel)).inst 0 (by decide +kernel)).inst 95 (by decide +kernel)
  have b : Seq [endInput] (iff (query 87 80 27) (Descent.edge 87 80 27)) :=
    (((Seq.mp.liftTree canon).inst 87 (by decide +kernel)).inst 80 (by decide +kernel)).inst 27 (by decide +kernel)
  have d : Seq [endInput] (iff (query 87 81 90) (Descent.edge 87 81 90)) :=
    (((Seq.mp.liftTree canon).inst 87 (by decide +kernel)).inst 81 (by decide +kernel)).inst 90 (by decide +kernel)
  have p : Seq [endInput] (iff (query 86 95 27) (Descent.edge 86 95 27)) :=
    (((Seq.mp.liftTree canon).inst 86 (by decide +kernel)).inst 95 (by decide +kernel)).inst 27 (by decide +kernel)
  have q : Seq [endInput] (iff (query 86 27 90) (Descent.edge 86 27 90)) :=
    (((Seq.mp.liftTree canon).inst 86 (by decide +kernel)).inst 27 (by decide +kernel)).inst 90 (by decide +kernel)
  have x := a.second.mp t.first
  have y := b.second.mp t.second.first
  have z := d.second.mp t.second.second.first
  have l := p.second.mp t.second.second.second.second.second.first
  have m := q.second.mp t.second.second.second.second.second.second
  have rx : Seq [endInput] (imp (query 87 0 95) (mem 95 82)) :=
    (r.inst 0 (by decide +kernel)).inst 95 (by decide +kernel)
  have ry : Seq [endInput] (imp (query 87 80 27) (mem 27 82)) :=
    (r.inst 80 (by decide +kernel)).inst 27 (by decide +kernel)
  have rz : Seq [endInput] (imp (query 87 81 90) (mem 90 82)) :=
    (r.inst 81 (by decide +kernel)).inst 90 (by decide +kernel)
  have ord := ry.mp y
  have old : Seq [endInput] (imp (query 87 0 95)
      (all 28 (imp (mem 28 82) (imp (query 86 95 28) (full 95))))) :=
    ((c.spec.mp s.first).mp k).inst 95 (by decide +kernel)
  have val : Seq [endInput] (imp (mem 27 82) (imp (query 86 95 27) (full 95))) :=
    (old.mp x).inst 27 (by decide +kernel)
  have a1 : Seq [endInput] (imp (query 86 95 27) (imp (full 95) (full 27))) :=
    (f.inst 95 (by decide +kernel)).inst 27 (by decide +kernel)
  have a2 : Seq [endInput] (imp (query 86 27 90) (imp (full 27) (full 90))) :=
    (f.inst 27 (by decide +kernel)).inst 90 (by decide +kernel)
  have f1 := (val.mp ord).mp l
  have f2 := (a1.mp l).mp f1
  have f3 := (a2.mp m).mp f2
  exact (Seq.pair (rx.mp x) (Seq.pair ord (Seq.pair (rz.mp z)
    (Seq.pair f1 (Seq.pair f2 f3))))).intro.proof

end LTF.UG1.Limit
