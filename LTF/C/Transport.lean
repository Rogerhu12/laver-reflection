import LTF.C.Minimum

/-! The witnesses chosen by infinity are transported to arbitrary
empty sets or successors by extensionality and equality substitution. -/
namespace LTF.C.Hilbert
open Formula

variable {Γ : List Formula}

def eqMove {x y : Nat} {p : Formula} (e : Seq Γ (eq x y)) (h : Seq Γ p)
    (ok : p.allowed x y = true) : Seq Γ (p.change x y) :=
  ((Seq.ax (.eqChange x y p ok)).mp e).mp h

def vacuous (x : Nat) := all 7 (neg (mem 7 x))

def emptyUnique : Tree (imp (vacuous 8) (imp (vacuous 4) (eq 8 4))) := by
  let Δ := [vacuous 4,vacuous 8]
  have a : Seq Δ (vacuous 4) := Seq.top
  have b : Seq Δ (vacuous 8) := Seq.top.weak
  have u : Seq Δ (neg (mem 2 4)) := a.inst 2 (by decide)
  have v : Seq Δ (neg (mem 2 8)) := b.inst 2 (by decide)
  have same : Seq Δ (all 2 (iff (mem 2 8) (mem 2 4))) :=
    Seq.gen 2 (Seq.pair (Seq.intro (Seq.boom Seq.top v.weak))
      (Seq.intro (Seq.boom Seq.top u.weak))) (by simp [Fresh,Δ,vacuous,occurs])
  have ext : Seq Δ (imp (all 2 (iff (mem 2 8) (mem 2 4))) (eq 8 4)) :=
    ((Seq.ax .ext).inst 8 (by decide)).inst 4 (by decide)
  exact (ext.mp same).intro.intro.proof

def succUnique : Tree (imp (succAt 4 8) (imp (succAt 4 5) (eq 8 5))) := by
  let Δ := [succAt 4 5,succAt 4 8]
  let rhs := imp (neg (mem 2 4)) (eq 2 4)
  have a : Seq Δ (succAt 4 5) := Seq.top
  have b : Seq Δ (succAt 4 8) := Seq.top.weak
  have u : Seq Δ (iff (mem 2 5) rhs) := a.inst 2 (by decide)
  have v : Seq Δ (iff (mem 2 8) rhs) := b.inst 2 (by decide)
  have same : Seq Δ (all 2 (iff (mem 2 8) (mem 2 5))) :=
    Seq.gen 2 (Seq.pair (Seq.intro (u.second.weak.mp (v.first.weak.mp Seq.top)))
      (Seq.intro (v.second.weak.mp (u.first.weak.mp Seq.top))))
      (by simp [Fresh,Δ,succAt,iff,conj,occurs])
  have ext : Seq Δ (imp (all 2 (iff (mem 2 8) (mem 2 5))) (eq 8 5)) :=
    ((Seq.ax .ext).inst 8 (by decide)).inst 5 (by decide)
  exact (ext.mp same).intro.intro.proof

private def transport {a b : Formula} {y : Nat} (d : Tree (imp a (imp b (eq 8 y)))) :
    Tree (imp a (imp b (imp (mem 8 6) (mem y 6)))) := by
  let Δ := [mem 8 6,b,a]
  have e : Seq Δ (eq 8 y) := ((Seq.mp.liftTree d).mp Seq.top.weak.weak).mp Seq.top.weak
  have u : Seq Δ (mem 8 6) := Seq.top
  have v : Seq Δ (mem y 6) := eqMove e u rfl
  exact v.intro.intro.intro.proof

def emptyTransport : Tree (imp (vacuous 8) (imp (vacuous 4) (imp (mem 8 6) (mem 4 6)))) :=
  transport emptyUnique

def succTransport : Tree (imp (succAt 4 8) (imp (succAt 4 5) (imp (mem 8 6) (mem 5 6)))) :=
  transport succUnique

end LTF.C.Hilbert

