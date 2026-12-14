import LTF.U1.Geometry
import LTF.U1.Adjunction

/-! G18, identity left argument. All intermediate graph entries come
from the actual triangle. No range guard on their outputs is assumed. -/
namespace LTF.UG2
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.U1.Junk (clearSlots)
open Stage (mul elt)
open Descent (I)
set_option maxRecDepth 8192

namespace IdProduct
def base := conj Stage.total (all 41 (imp (elt 41) (mul I 41 41)))
private def pair := conj (elt I) (elt 50)
private def result := conj (elt 43) (conj (mul I 50 43)
  (all 44 (imp (mul I 50 44) (eq 43 44))))
private def equation := all 50 (imp pair (all 51 (imp (mul I 50 51) (eq 51 50))))

private def exactUnit : Rule base equation := by
  have h : Seq [base] base := Seq.top
  have t : Seq [base] (imp pair (ex 43 result)) :=
    (h.first.inst I (by decide +kernel)).inst 50 (by decide +kernel)
  have r : Seq [base] (imp (elt 50) (mul I 50 50)) := h.second.inst 50 (by decide +kernel)
  have u : Seq [pair,base] (all 51 (imp (mul I 50 51) (eq 51 50))) := by
    apply Seq.obtainEx (t.weak.mp Seq.top) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let Γ := [result,pair,base]
    have z : Seq Γ result := Seq.top
    have a : Seq Γ (imp (mul I 50 50) (eq 43 50)) := z.second.second.inst 50 (by decide +kernel)
    have b : Seq Γ (imp (mul I 50 51) (eq 43 51)) := z.second.second.inst 51 (by decide +kernel)
    have j : Seq Γ pair := Seq.top.weak
    have e := a.mp (r.weak.weak.mp j.second)
    apply Seq.gen 51 _ (clearSlots (by decide +kernel))
    exact Seq.intro (eqMove (b.weak.mp Seq.top) e.weak rfl)
  exact (Seq.gen 50 u.intro (clearSlots (by decide +kernel))).intro.proof

private def ctx := [eq 41 I,mul 41 46 47,Stage.triangle,Distribution.args,base]

def resolve : Seq ctx (mul 44 45 47) := by
  have h : Seq ctx base := Seq.top.weak.weak.weak.weak
  have d : Seq ctx Distribution.args := Seq.top.weak.weak.weak
  have m : Seq ctx Stage.triangle := Seq.top.weak.weak
  have t : Seq ctx (mul 41 46 47) := Seq.top.weak
  have y : Seq ctx (eq 41 I) := Seq.top
  have z : Seq ctx (elt I) := eqMove y d.first rfl
  have v := (Seq.mp.liftTree exactUnit).mp h
  have a : Seq ctx (imp (conj (elt I) (elt 42)) (all 51 (imp (mul I 42 51) (eq 51 42)))) :=
    v.inst 42 (by decide +kernel)
  have b : Seq ctx (imp (conj (elt I) (elt 43)) (all 51 (imp (mul I 43 51) (eq 51 43)))) :=
    v.inst 43 (by decide +kernel)
  have c : Seq ctx (imp (conj (elt I) (elt 46)) (all 51 (imp (mul I 46 51) (eq 51 46)))) :=
    v.inst 46 (by decide +kernel)
  have u : Seq ctx (all 50 (all 51 (imp (conj (elt 50) (elt 51))
      (all 49 (imp (mul 50 51 49) (elt 49)))))) :=
    Alpha.convert ((Seq.mp.liftTree Distribution.outputs).mp h.first).second (by decide +kernel)
  have k : Seq ctx (imp (conj (elt 42) (elt 43)) (all 49 (imp (mul 42 43 49) (elt 49)))) :=
    (u.inst 42 (by decide +kernel)).inst 43 (by decide +kernel)
  have l : Seq ctx (imp (mul 42 43 46) (elt 46)) := (k.mp d.second).inst 46 (by decide +kernel)
  have p : Seq ctx (imp (mul I 42 44) (eq 44 42)) :=
    (a.mp (Seq.pair z d.second.first)).inst 44 (by decide +kernel)
  have q : Seq ctx (imp (mul I 43 45) (eq 45 43)) :=
    (b.mp (Seq.pair z d.second.second)).inst 45 (by decide +kernel)
  have r : Seq ctx (imp (mul I 46 47) (eq 47 46)) :=
    (c.mp (Seq.pair z (l.mp m.second.second))).inst 47 (by decide +kernel)
  have e := p.mp (eqMove y m.first (by decide +kernel))
  have f := q.mp (eqMove y m.second.first (by decide +kernel))
  have g := r.mp (eqMove y t (by decide +kernel))
  apply Seq.raa m.second.second.weak
  have n : Seq (neg (mul 44 45 47)::ctx) (neg (mul 44 45 47)) := Seq.top
  have n₁ : Seq (neg (mul 44 45 47)::ctx) (neg (mul 42 45 47)) := eqMove e.weak n (by decide +kernel)
  have n₂ : Seq (neg (mul 44 45 47)::ctx) (neg (mul 42 43 47)) := eqMove f.weak n₁ (by decide +kernel)
  exact eqMove g.weak n₂ (by decide +kernel)

end IdProduct

def idProduct : Rule (conj Stage.total (all 41 (imp (elt 41) (mul I 41 41))))
    (Distribution.forProducts (imp (eq 41 I) (mul 44 45 47))) := by
  have h : Seq [IdProduct.base] (Distribution.forProducts (imp (eq 41 I) (mul 44 45 47))) := by
    apply Seq.gen 41 _ (clearSlots (by decide +kernel))
    apply Seq.gen 42 _ (clearSlots (by decide +kernel))
    apply Seq.gen 43 _ (clearSlots (by decide +kernel))
    apply Seq.intro
    apply Seq.gen 44 _ (clearSlots (by decide +kernel))
    apply Seq.gen 45 _ (clearSlots (by decide +kernel))
    apply Seq.gen 46 _ (clearSlots (by decide +kernel))
    apply Seq.intro
    apply Seq.gen 47 _ (clearSlots (by decide +kernel))
    exact IdProduct.resolve.intro.intro
  exact h.intro.proof

end LTF.UG2
