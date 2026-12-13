import LTF.UD1.Scale
import LTF.UD1.Bounds
import LTF.UD1.MulOrder

/-! Positivity of an actual product. A positive second operand admits
the empty ordinal as an earlier index in the multiplication history. -/
namespace LTF.UD1.PowPositive
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def inhabited : Rule (naturalAt 142) (imp (mem 146 142) (pos 142)) := by
  let Γ := [vacuous 157,mem 146 142,naturalAt 142]
  have n : Seq Γ (naturalAt 142) := Seq.top.weak.weak
  have m : Seq Γ (mem 146 142) := Seq.top.weak
  have z : Seq Γ (vacuous 157) := Seq.top
  have p : Seq Γ (imp (naturalAt 142) (down 142)) :=
    (Seq.mp.liftTree membersNatural).inst 142 (by decide +kernel)
  have f : Seq Γ (imp (mem 146 142) (naturalAt 146)) :=
    (p.mp n).inst 146 (by decide +kernel)
  have b : Seq Γ (imp (naturalAt 146) (OrbitCover.interval 146)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 146 (by decide +kernel)
  have d : Seq Γ (imp (vacuous 157) (le 157 146)) :=
    (b.mp (f.mp m)).first.inst 157 (by decide +kernel)
  have t : Seq Γ (imp (naturalAt 142) (transitive 142)) :=
    (Seq.mp.liftTree (Tree.generalize 0 NatTrans.derive)).inst 142 (by decide +kernel)
  have v : Seq Γ (imp (mem 146 142) (all 2 (imp (mem 2 146) (mem 2 142)))) :=
    (t.mp n).inst 146 (by decide +kernel)
  have k : Seq Γ (imp (mem 157 146) (mem 157 142)) := (v.mp m).inst 157 (by decide +kernel)
  have w : Seq Γ (mem 157 142) := by
    let Δ := neg (mem 157 142)::Γ
    have r : Seq Δ (neg (mem 157 142)) := Seq.top
    have e := (d.mp z).weak.mp (Seq.deny (k.weak.weak.mp Seq.top) r.weak)
    exact Seq.raa m.weak (eqMove e r rfl)
  have e : Seq [mem 146 142,naturalAt 142] (ex 157 (vacuous 157)) :=
    Alpha.convert (Seq.ax .empty) (by decide +kernel)
  exact (Seq.obtainEx e (Seq.witness 157 (Seq.pair z w)) (fresh (by decide +kernel))
    (by decide +kernel)).intro.intro.proof

private def data := conj (pos 140) (conj (pos 141) MulOrder.graph)
private def history := conj (conj MulOrder.fields (MulOrder.earlier 141 142)) MulOrder.entries

def product : Rule data (pos 142) := by
  have h : Seq [data] data := Seq.top
  have n : Seq [data] (naturalAt 142) := (Seq.mp.liftTree MulOrder.lastNatural).mp h.second.second
  have d : Seq [data] (pos 142) := by
    apply Seq.obtainEx ((Seq.mp.liftTree MulOrder.supply).mp h.second.second) _
      (fresh (by decide +kernel)) (by decide +kernel)
    have k : Seq [history,data] history := Seq.top
    have a : Seq [history,data] (ex 145 (conj (vacuous 145) (mem 145 141))) :=
      Alpha.convert h.second.first.weak (by decide +kernel)
    apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (k.second.spec.weak.mp Seq.top.second) _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ := [conj (MulOrder.slot 145 146) (MulOrder.grows 146 142),
      conj (vacuous 145) (mem 145 141),history,data]
    have u : Seq Γ (MulOrder.grows 146 142) := Seq.top.second
    have w := u.second.mp h.first.weak.weak.weak
    exact ((Seq.mp.liftTree inhabited).mp n.weak.weak.weak).mp w
  exact d.intro.proof

def actual := OpenB.read (B.ArithGraph.multiplication (146 : Fin 165) 140 144)
private def fixed := OpenB.read (B.ArithGraph.multiplication (146 : Fin 160) 140 144)


private def exactAt {Γ : List Formula} {p q : Formula} (d : Seq Γ p) (e : p = q) :
    Seq Γ q := by
  rw [← e]
  exact d

def productStep : Rule (conj (pos 146) (conj (pos 140) actual)) (pos 144) := by
  let r := conj (pos 146) (conj (pos 140) actual)
  have h : Seq [r] r := Seq.top
  have l : Seq [r] (imp actual fixed) :=
    exactAt ((((Seq.mp.liftTree Scale.lowerMul).inst 146 (by decide +kernel)).inst 140 (by decide +kernel)).inst 144 (by decide +kernel)) (by decide +kernel)
  have u : Seq [r] (imp (conj (pos 146) (conj (pos 140) fixed)) (pos 144)) :=
    exactAt ((((Seq.mp.liftTree (Tree.generalize 140 (Tree.generalize 141 (Tree.generalize 142
      product)))).inst 146 (by decide +kernel)).inst 140 (by decide +kernel)).inst 144 (by decide +kernel)) (by decide +kernel)
  exact (u.mp (Seq.pair h.first (Seq.pair h.second.first
    (l.mp h.second.second)))).intro.proof

end LTF.UD1.PowPositive
