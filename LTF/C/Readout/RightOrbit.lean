import LTF.C.Readout.Closure
import LTF.C.Readout.Right

/-! Every actual right power at a natural index lies on the same left
orbit Q. No enumeration of carrier elements outside this orbit is used. -/
namespace LTF.C.Hilbert.Readout.RightOrbit
open Formula
open Descent (edge I)
open Stage (g mul elt)
open Right (P L)
open OrbitClosure (hit)

def included (i : Nat) := all 15 (imp (edge P i 15) (hit 15))
def result := Induction.result (included 0)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def initial : Seq [Reduction.data] (Induction.base (included 0)) := by
  change Seq [Reduction.data] (all 4 (imp (vacuous 4) (included 4)))
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 15 _ (fresh (by decide))
  apply Seq.intro
  let Γ := [edge P 4 15,vacuous 4,Reduction.data]
  have d : Seq Γ Reduction.data := Seq.top.weak.weak
  have o := d.second.second.second.first.first.second.second
  have e := (o.spec.mp (Seq.top.weak : Seq Γ (vacuous 4))).second.second.spec.mp
    (Seq.top : Seq Γ (edge P 4 15))
  apply Seq.raa ((Seq.mp.liftTree OrbitClosure.generator).mp d).weak
  have a : Seq (neg (hit 15)::Γ) (neg (hit 15)) := Seq.top
  exact eqMove e.weak a (by decide)

private def ctx := [edge P 5 15,succAt 4 5,included 4,Reduction.data]
private def prev := conj (edge P 4 14) (edge L 14 15)

/-- The original predecessor binder 13 is also the bound index in hit.
Move the predecessor to 14 before instantiating the induction hypothesis. -/
private def predecessor : Seq ctx (ex 14 prev) := by
  have d : Seq ctx Reduction.data := Seq.top.weak.weak.weak
  have r := d.second.second.second.first.second.second.second
  have h := (r.spec.spec.mp (Seq.top.weak : Seq ctx (succAt 4 5))).spec.mp
    (Seq.top : Seq ctx (edge P 5 15))
  apply Seq.deny _ h.weak
  have u : Seq (all 14 (neg prev)::ctx) (all 14 (neg prev)) := Seq.top
  exact Seq.gen 13 (u.inst 13 (by decide)) (fresh (by decide))

private def follow : Seq (prev::ctx) (hit 15) := by
  let Γ := prev::ctx
  have d : Seq Γ Reduction.data := Seq.top.weak.weak.weak.weak
  have p : Seq Γ prev := Seq.top
  have t : Seq Γ (included 4) := Seq.top.weak.weak.weak
  have old : Seq Γ (imp (edge P 4 14) (hit 14)) := t.inst 14 (by decide)
  have row : Seq Γ (imp (edge L 14 15) (conj (elt 14) (mul g 14 15))) :=
    (d.second.second.second.first.first.second.first.inst 14 (by decide)).inst 15 (by decide)
  have c := (Seq.mp.liftTree OrbitClosure.derive).mp d
  have product : Seq Γ (imp (hit g) (imp (hit 14) (imp (mul g 14 15) (hit 15)))) :=
    ((c.inst g (by decide)).inst 14 (by decide)).inst 15 (by decide)
  have start := (Seq.mp.liftTree OrbitClosure.generator).mp d
  exact ((product.mp start).mp (old.mp p.first)).mp (row.mp p.second).second

private def step : Seq [Reduction.data] (Induction.step (included 0)) := by
  change Seq [Reduction.data] (all 4 (imp (included 4) (all 5 (imp (succAt 4 5) (included 5)))))
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 5 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 15 _ (fresh (by decide))
  apply Seq.intro
  exact Seq.obtainEx predecessor follow (fresh (by decide)) (by decide)

def derive : Tree (imp Reduction.data result) := by
  have h := Induction.proof (included 0)
    ⟨by decide,by decide,by decide,by decide,by decide⟩
  exact (((Seq.mp.liftTree h).mp initial).mp step).intro.proof

def endpoint := ex 15 (conj (edge P 0 15)
  (conj (RightPower.single 0 15) (conj (hit 15) (neg (eq 15 I)))))

def last : Tree (imp Reduction.data endpoint) := by
  have h : Seq [Reduction.data] Reduction.data := Seq.top
  have s := ((Seq.mp.liftTree RightPower.fromData).mp h).spec.mp h.first
  have b := ((Seq.mp.liftTree derive).mp h).spec.mp h.first
  have k : Seq [Reduction.data] endpoint := by
    apply Seq.obtainEx h.second.second.second.second.second _ (fresh (by decide)) (by decide)
    have x : Seq [conj (edge P 0 15) (neg (eq 15 I)),Reduction.data]
        (conj (edge P 0 15) (neg (eq 15 I))) := Seq.top
    exact Seq.witness 15 (Seq.pair x.first (Seq.pair (s.spec.weak.mp x.first).second.first
      (Seq.pair (b.spec.weak.mp x.first) x.second)))
  exact k.intro.proof

end LTF.C.Hilbert.Readout.RightOrbit
