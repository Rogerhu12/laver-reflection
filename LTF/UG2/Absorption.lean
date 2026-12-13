import LTF.UG2.Relation
import LTF.UG2.GuardedDrop
import LTF.C.NoCycles

/-! G17. Left multiplication sends idempotents to idempotents.
The descent theorem rules out every nonidentity idempotent. This
obtains right absorption without assuming pointwise fixation by an
arbitrary elementary embedding or a simultaneous choice of heights. -/
namespace LTF.UG2.Absorption
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Descent (I A)
open Stage (elt mul)
open LTF.U1 (Rule)
open LTF.U1.Geometry (carrierData ready acts)
open LTF.UG2.Relation (fresh)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def left := all 41 (imp (elt 41) (mul I 41 41))
private def value := conj (elt 43) (conj (mul 41 I 43)
  (all 44 (imp (mul 41 I 44) (eq 43 44))))
private def data := conj (elt I) (conj left (conj Stage.total (conj Stage.ld NoCycles.one)))
private def ctx := [value,elt 41,data]

private def square : Seq ctx (mul 43 43 43) := by
  have h : Seq ctx data := Seq.top.weak.weak
  have x : Seq ctx (elt 41) := Seq.top.weak
  have w : Seq ctx value := Seq.top
  have u : Seq ctx (imp (elt I) (mul I I I)) := h.second.first.inst I (by decide)
  have d : Seq ctx (imp (conj (elt 41) (conj (elt I) (elt I)))
      (all 44 (all 45 (all 46 (imp
        (conj (mul 41 I 44) (conj (mul 41 I 45) (mul I I 46)))
        (all 47 (imp (mul 41 46 47) (mul 44 45 47)))))))) :=
    ((h.second.second.second.first.spec.inst I (by decide))).inst I (by decide)
  have a := d.mp (Seq.pair x (Seq.pair h.first h.first))
  have b : Seq ctx (imp (conj (mul 41 I 43) (conj (mul 41 I 43) (mul I I I)))
      (all 47 (imp (mul 41 I 47) (mul 43 43 47)))) :=
    ((a.inst 43 (by decide)).inst 43 (by decide)).inst I (by decide)
  have k := b.mp (Seq.pair w.second.first (Seq.pair w.second.first (u.mp h.first)))
  have r : Seq ctx (imp (mul 41 I 43) (mul 43 43 43)) := k.inst 43 (by decide)
  exact r.mp w.second.first

private def unique : Seq ctx (eq 43 I) := by
  have h : Seq ctx data := Seq.top.weak.weak
  have w : Seq ctx value := Seq.top
  have n : Seq ctx (imp (elt 43) (imp (neg (eq 43 I))
      (imp (elt 43) (neg (mul 43 43 43))))) :=
    (h.second.second.second.second.inst 43 (by decide)).inst 43 (by decide)
  exact Seq.raa square.weak (((n.mp w.first).weak.mp Seq.top).mp w.first.weak)

def derive : Rule data Stage.units := by
  have h : Seq [elt 41,data] data := Seq.top.weak
  have v : Seq [elt 41,data] (imp (conj (elt 41) (elt I)) (ex 43 value)) :=
    h.second.second.first.spec.inst I (by decide)
  have w : Seq ctx value := Seq.top
  have d : Seq ctx (mul 41 I I) := eqMove unique w.second.first (by decide)
  have r := Seq.obtainEx (v.mp (Seq.pair Seq.top h.first)) d (fresh (by decide)) (by decide)
  exact (Seq.gen 41 (Seq.pair (h.second.first.spec.mp Seq.top) r).intro
    (fresh (by decide))).intro.proof

def trans : Rule carrierData (transitive A) := by
  have h : Seq [carrierData] carrierData := Seq.top
  have l : Seq [carrierData] U1.Geometry.layered := h.first.first.first.first
  have t : Seq [carrierData] (transitive 90) :=
    Alpha.convert l.second.first.second.second.first.first (by decide)
  have s : Seq [carrierData] (imp (transitive 90)
      (imp (succAt 90 A) (conj (transitive A) (mem 90 A)))) :=
    ((Seq.mp.liftTree (Tree.generalize 30 (Tree.generalize RankRule.D SuccTrans.transfer))).inst
      90 (by decide)).inst A (by decide)
  exact ((s.mp t).mp h.second.second.second.first).first.intro.proof

def leftRule (unit : Rule carrierData (elt I))
    (actsLeft : Rule carrierData (all 41 (imp (elt 41) (acts I 41 41)))) :
    Rule ready left := by
  have h : Seq [ready] ready := Seq.top
  have u := (Seq.mp.liftTree unit).mp h.first.first
  have a := (Seq.mp.liftTree actsLeft).mp h.first.first
  have v : Seq [ready] (imp (conj (elt I) (elt 41))
      (all 112 (iff (mul I 41 112) (acts I 41 112)))) :=
    (h.first.second.inst I (by decide)).inst 41 (by decide)
  have d : Seq [elt 41,ready] (iff (mul I 41 41) (acts I 41 41)) :=
    (v.weak.mp (Seq.pair u.weak Seq.top)).inst 41 (by decide)
  have e := d.second.mp (a.spec.weak.mp Seq.top)
  exact (Seq.gen 41 e.intro (fresh (by decide))).intro.proof

def units (a : GuardedDrop.Inputs)
    (unit : Rule carrierData (elt I))
    (cover : Rule carrierData Stage.covered)
    (total : Rule ready Stage.total)
    (leftUnit : Rule ready left)
    (readings : Rule ready Distribution.readings) : Rule ready Stage.units := by
  have h : Seq [ready] ready := Seq.top
  have c := h.first.first
  have t := (Seq.mp.liftTree total).mp h
  have x := (Seq.mp.liftTree unit).mp c
  have y := (Seq.mp.liftTree leftUnit).mp h
  have b := (Seq.mp.liftTree trans).mp c
  have u := (Seq.mp.liftTree cover).mp c
  have v := (Seq.mp.liftTree (GuardedDrop.allDrops a)).mp h
  have k := (Seq.mp.liftTree HeightInduction.derive).mp (Seq.pair t (Seq.pair b (Seq.pair u v)))
  have n := (Seq.mp.liftTree NoCycles.oneFromInduction).mp (Seq.pair x (Seq.pair t k))
  have r := (Seq.mp.liftTree readings).mp h
  have d := ((Seq.mp.liftTree Distribution.derive).mp t).mp r
  exact ((Seq.mp.liftTree derive).mp
    (Seq.pair x (Seq.pair y (Seq.pair t (Seq.pair d n))))).intro.proof

end LTF.UG2.Absorption
