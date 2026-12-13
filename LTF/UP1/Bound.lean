import LTF.UP1.Propagate

/-! P09. Recover the actual threshold power. The zero case uses
positivity of the first row period. In the successor case the first row
is the live image at one and its remaining length is the predecessor of k. -/
namespace LTF.UP1
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.UP1.Append (natural)
open LTF.UP1.Add (iteration)

namespace Threshold

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def convert {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (h : Alpha.check 112 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound _ _ _ h)).mp d

private def atIndex : Rule (premise 124) (imp (natural 125) (invariant 125 124)) := by
  have h : Seq [premise 124] (premise 124) := Seq.top
  have a : Seq [premise 124] (imp (natural 125) (invariant 125 124)) :=
    recast (((Seq.mp.liftTree propagate).mp h).inst 125 (by decide +kernel)) (by decide +kernel)
  exact a.intro.proof

private def positiveData := conj (natural 0) (conj (all 115 firstRow) (premise 0))
private def predIndex := conj (natural 125) (succAt 125 0)
private def ctx := [succAt 156 155,vacuous 156,predIndex,positiveData]

private def gapAtOne : Seq ctx (conj (gap 155 125 0) (mem 156 0)) := by
  have h : Seq ctx positiveData := Seq.top.weak.weak.weak
  have p : Seq ctx predIndex := Seq.top.weak.weak
  have z : Seq ctx (vacuous 156) := Seq.top.weak
  have s : Seq ctx (succAt 156 155) := Seq.top
  have a : Seq ctx (imp (vacuous 156) (natural 156)) :=
    (Seq.mp.liftTree Induction.natBase).inst 156 (by decide)
  have n := a.mp z
  have k : Seq ctx (imp (succAt 156 155) (natural 155)) :=
    (((Seq.mp.liftTree Induction.natStep).inst 156 (by decide)).mp n).inst 155 (by decide)
  have u : Seq ctx (imp (conj (vacuous 156) (natural 0)) (iteration 156 0 0)) :=
    ((Seq.mp.liftTree (Tree.generalize 152 (Tree.generalize 113 Add.diagonalResult))).inst
      156 (by decide)).inst 0 (by decide)
  have t := u.mp (Seq.pair z h.first)
  have j := Tree.generalize 121 (Tree.generalize 122 (Tree.generalize 123
    (Tree.generalize 124 Shift.derive)))
  have m : Seq ctx (imp (conj (natural 156) (conj (natural 0) (conj (succAt 156 155)
      (conj (natural 125) (conj (succAt 125 0) (iteration 156 0 0))))))
      (conj (iteration 155 125 0) (mem 156 0))) :=
    recast (((((Seq.mp.liftTree j).inst 156 (by decide +kernel)).inst 155 (by decide +kernel)).inst 0
      (by decide +kernel)).inst 0 (by decide +kernel)) (by decide +kernel)
  have w := m.mp (Seq.pair n (Seq.pair h.first (Seq.pair s (Seq.pair p.first (Seq.pair p.second t)))))
  exact Seq.pair (Seq.pair (k.mp s) w.first) w.second

private def atOne : Seq ctx (reaches 0 71) := by
  have h : Seq ctx positiveData := Seq.top.weak.weak.weak
  have p : Seq ctx predIndex := Seq.top.weak.weak
  have m : Seq ctx (imp (premise 0) (imp (natural 125) (invariant 125 0))) :=
    recast ((Seq.mp.liftTree (Tree.generalize 124 atIndex)).inst 0 (by decide +kernel)) (by decide +kernel)
  have i := (m.mp h.second.second).mp p.first
  have t : Seq ctx (imp (succAt 125 0) (all 115 (imp (gap 115 125 0) (allLive 0 115)))) :=
    recast (i.inst 0 (by decide +kernel)) (by decide +kernel)
  have u : Seq ctx (imp (gap 155 125 0) (allLive 0 155)) :=
    recast ((t.mp p.second).inst 155 (by decide +kernel)) (by decide +kernel)
  have d : Seq ctx (imp (liveImage 155 112 71) (reaches 0 71)) :=
    recast (((u.mp gapAtOne.first).inst 112 (by decide +kernel)).inst 71
      (by decide +kernel)) (by decide +kernel)
  have e : Seq ctx (imp (conj (vacuous 156) (conj (mem 156 0) (succAt 156 155)))
      (ex 112 (liveImage 155 112 71))) :=
    (h.second.first.inst 156 (by decide)).inst 155 (by decide)
  have y := e.mp (Seq.pair Seq.top.weak (Seq.pair gapAtOne.second Seq.top))
  exact Seq.obtainEx y (d.weak.mp Seq.top) (fresh (by decide +kernel)) (by decide +kernel)

private def positive : Rule (conj positiveData (neg (vacuous 0))) (reaches 0 71) := by
  have z : Seq [positiveData] (ex 156 (vacuous 156)) :=
    convert (Seq.ax .empty) (by decide)
  have k : Seq [positiveData] (imp (vacuous 156) (natural 156)) :=
    (Seq.mp.liftTree Induction.natBase).inst 156 (by decide)
  have a : Seq [positiveData] (imp (natural 156) (ex 5 (succAt 156 5))) :=
    (Seq.mp.liftTree (Tree.generalize 0 Orbit.successorExists)).inst 156 (by decide)
  have r : Seq [predIndex,positiveData] (reaches 0 71) := by
    apply Seq.obtainEx z.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    have b : Seq [vacuous 156,predIndex,positiveData] (ex 155 (succAt 156 155)) :=
      convert (a.weak.weak.mp (k.weak.weak.mp Seq.top)) (by decide)
    exact Seq.obtainEx b atOne (fresh (by decide +kernel)) (by decide +kernel)
  have d : Seq [positiveData] (imp (ex 125 predIndex) (reaches 0 71)) :=
    Seq.intro (Seq.obtainEx Seq.top (r.intro.weak.weak.mp Seq.top)
      (fresh (by decide +kernel)) (by decide +kernel))
  let p := conj positiveData (neg (vacuous 0))
  have h : Seq [p] p := Seq.top
  have v := (Seq.mp.liftTree Live.predecessor).mp (Seq.pair h.first.first h.second)
  have t : Seq [p] (ex 125 predIndex) := convert v (by decide)
  exact (((Seq.mp.liftTree d.intro.proof).mp h.first).mp t).intro.proof

private def zero : Rule (conj period (vacuous 0)) (ex 72 threshold) := by
  let p := conj period (vacuous 0)
  have h : Seq [p] p := Seq.top
  have m : Seq [p] (mem 0 71) := by
    apply Seq.obtainEx h.first.second.first _ (fresh (by decide +kernel)) (by decide +kernel)
    let q := conj (vacuous 157) (mem 157 71)
    have w : Seq [q,p] q := Seq.top
    have u : Seq [q,p] (imp (vacuous 157) (imp (vacuous 0) (eq 157 0))) :=
      ((Seq.mp.liftTree (Tree.generalize 8 (Tree.generalize 4 emptyUnique))).inst
        157 (by decide)).inst 0 (by decide)
    exact eqMove ((u.mp w.first).mp h.second.weak) w.second (by decide)
  have y : Seq [p] (imp (vacuous 0) Statement.inductiveAtZero) :=
    (Seq.mp.liftTree Induction.natBase).inst 0 (by decide)
  have e : Seq [p] (ex 72 (succAt 0 72)) :=
    convert ((Seq.mp.liftTree Orbit.successorExists).mp (y.mp h.second)) (by decide)
  have a : Seq [p] (imp (conj (vacuous 0) (succAt 0 72)) (pow2 0 72)) :=
    recast (((Seq.mp.liftTree (Tree.generalize 156 (Tree.generalize 111 ZeroPower.build))).inst 0
      (by decide +kernel)).inst 72 (by decide +kernel)) (by decide +kernel)
  have b : Seq [p] (imp (natural 71) (imp (succAt 0 72) (imp (mem 0 71) (le 72 71)))) :=
    (((Seq.mp.liftTree (Tree.generalize 0 (Tree.generalize 115 (Tree.generalize 116
      RowImage.successorBound)))).inst 71 (by decide)).inst 0 (by decide)).inst 72 (by decide)
  have t : Seq [p] (ex 72 threshold) := by
    apply Seq.obtainEx e _ (fresh (by decide +kernel)) (by decide +kernel)
    have x : Seq [succAt 0 72,p] (succAt 0 72) := Seq.top
    have v := ((b.mp h.first.first).weak.mp x).mp m.weak
    exact Seq.witness 72 (Seq.pair (a.weak.mp (Seq.pair h.second.weak x)) v)
  exact t.intro.proof

private def unpack : Rule (reaches 0 71) (ex 72 threshold) := by
  let p := reaches 0 71
  have d : Seq [p] (ex 72 threshold) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ := [atValue 0 71 130,p]
    have h : Seq Γ (atValue 0 71 130) := Seq.top
    apply Seq.deny h.second.weak
    let q := all 72 (neg threshold)
    exact recast ((Seq.top : Seq (q::Γ) q).inst 130 (by decide +kernel)) (by decide +kernel)
  exact d.intro.proof

def derive : Rule measured (ex 72 threshold) := by
  have h : Seq [measured] measured := Seq.top
  have c := h.first.first
  have d := c.first.first.first
  have a : Seq [measured] (premise 0) := by
    rw [premise,Formula.change_same]
    exact Seq.pair ((Seq.mp.liftTree nonunitRule).mp d) h.second.second.second
  have y : Seq [measured] positiveData := Seq.pair d.first (Seq.pair h.second.second.first a)
  have r : Seq [measured] (ex 72 threshold) := by
    let Γ := [neg (ex 72 threshold),measured]
    have n : Seq Γ (neg (ex 72 threshold)) := Seq.top
    have z : Seq Γ (neg (vacuous 0)) :=
      Seq.deny ((Seq.mp.liftTree zero).mp (Seq.pair c.second.second.first.weak.weak Seq.top)) n.weak
    have v := (Seq.mp.liftTree positive).mp (Seq.pair y.weak z)
    exact Seq.raa ((Seq.mp.liftTree unpack).mp v) n
  exact r.intro.proof

end Threshold

def bound : Rule (conj measured level) (ex 72 sized) := by
  let p := conj measured level
  have h : Seq [p] p := Seq.top
  have a := (Seq.mp.liftTree Threshold.derive).mp h.first
  have d : Seq [threshold,p] sized := Seq.pair h.first.weak (Seq.pair h.second.weak Seq.top)
  exact (Seq.obtainEx a (Seq.witness 72 d)
      (Threshold.fresh (by decide +kernel)) (by decide +kernel)).intro.proof

end LTF.UP1
