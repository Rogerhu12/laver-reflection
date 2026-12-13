import LTF.C.Idempotent
import LTF.C.IdentityAction

/-! Left distributivity implies that x * I is idempotent. It must
therefore be I by height descent on a singleton. This avoids a separate
transfer theorem for absorption. -/
namespace LTF.C.Hilbert.C2.Geometry
open Formula
open Descent (I)
open Stage (mul elt)

namespace Absorb

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def laws := conj Stage.ld (conj (elt I) (mul I I I))
private def inputs := conj laws (conj Stage.total Idempotent.only)

private def distribute : Rule laws (imp (elt 41) (imp (mul 41 I 43) (mul 43 43 43))) := by
  let Γ := [mul 41 I 43,elt 41,laws]
  have h : Seq Γ laws := Seq.top.weak.weak
  have m : Seq Γ (mul 41 I 43) := Seq.top
  have d := ((h.first.spec.inst I (by decide)).inst I (by decide)).mp
    (Seq.pair (Seq.top.weak : Seq Γ (elt 41)) (Seq.pair h.second.first h.second.first))
  have c : Seq Γ (imp (conj (mul 41 I 43) (conj (mul 41 I 43) (mul I I I)))
      (all 47 (imp (mul 41 I 47) (mul 43 43 47)))) :=
    ((d.inst 43 (by decide)).inst 43 (by decide)).inst I (by decide)
  have f := c.mp (Seq.pair m (Seq.pair m h.second.second))
  exact ((f.inst 43 (by decide)).mp m).intro.intro.intro.proof

def clause := all 41 (imp (elt 41) (mul 41 I I))

def derive : Rule inputs clause := by
  let Γ := [elt 41,inputs]
  have e : Seq Γ (elt 41) := Seq.top
  have h : Seq Γ inputs := Seq.top.weak
  have k := ((Seq.mp.liftTree distribute).mp h.first).mp e
  have t := (h.second.first.spec.inst I (by decide)).mp (Seq.pair e h.first.second.first)
  have u : Seq Γ (imp (elt 43) (imp (mul 43 43 43) (eq 43 I))) :=
    h.second.second.inst 43 (by decide)
  have d : Seq Γ (mul 41 I I) := by
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    let p := conj (elt 43) (conj (mul 41 I 43) (all 44 (imp (mul 41 I 44) (eq 43 44))))
    have a : Seq (p::Γ) p := Seq.top
    have v := (u.weak.mp a.first).mp (k.weak.mp a.second.first)
    exact eqMove v a.second.first (by decide)
  exact (Seq.gen 41 d.intro (fresh (by decide))).intro.proof

def both : Rule (all 41 (imp (elt 41) (mul I 41 41))) (imp clause Stage.units) := by
  let l := all 41 (imp (elt 41) (mul I 41 41))
  have a : Seq [clause,l] l := Seq.top.weak
  have b : Seq [clause,l] clause := Seq.top
  have m := Seq.pair (a.spec.weak.mp (Seq.top : Seq [elt 41,clause,l] (elt 41)))
    (b.spec.weak.mp Seq.top)
  exact (Seq.gen 41 m.intro (fresh (by decide))).intro.intro.proof

end Absorb

def units (readings : Rule ready Distribution.readings) (interpolate : Rule ticket request)
    (agree : Rule interpolationBody Height.compatible) : Rule ready Stage.units := by
  have h : Seq [ready] ready := Seq.top
  have c := h.first.first
  have t := (Seq.mp.liftTree total).mp h
  have l := (Seq.mp.liftTree IdAction.leftUnit).mp h.first
  have e := (Seq.mp.liftTree unit).mp c
  have o := (l.inst I (by decide)).mp e
  have a := (Seq.mp.liftTree trans).mp c
  have b := (Seq.mp.liftTree cover).mp c
  have f := (Seq.mp.liftTree (familyStep interpolate agree)).mp h
  have v := (Seq.mp.liftTree Idempotent.derive).mp (Seq.pair a (Seq.pair b (Seq.pair t f)))
  have d := ((Seq.mp.liftTree Distribution.derive).mp t).mp ((Seq.mp.liftTree readings).mp h)
  have u := (Seq.mp.liftTree Absorb.derive).mp
    (Seq.pair (Seq.pair d (Seq.pair e o)) (Seq.pair t v))
  exact (((Seq.mp.liftTree Absorb.both).mp l).mp u).intro.proof

#check units
#print axioms units
end LTF.C.Hilbert.C2.Geometry
