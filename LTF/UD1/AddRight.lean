import LTF.UD1.AddOrder

/-! The right argument is at most the sum. Equality holds at
zero on the left. The induction uses only the actual history entries. -/
namespace LTF.UD1.AddRight
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open OpenB (read)
open Statement (inductiveAtZero)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

open AddOrder (atIndex path history previous lowerIndex)

private abbrev slot := atIndex 165
private abbrev inputs := path 165 162 150
def resultAt (a i x : Nat) := conj (inductiveAtZero.change 0 x)
  (conj (le i x) (imp (vacuous a) (eq i x)))
private def progress (i : Fin 169) := imp (le i.val 140)
  (all 151 (imp (slot i 151) (resultAt 162 i.val 151)))

private def firstValue : Rule inputs (Induction.base (progress 0)) := by
  let Γ := [slot 4 151,le 4 140,vacuous 4,inputs]
  have h : Seq Γ inputs := Seq.top.weak.weak.weak
  have v : Seq Γ (vacuous 4) := Seq.top.weak.weak
  have p : Seq Γ (slot 4 151) := Seq.top
  have e := ((h.second.first.spec.mp v).mp Seq.top.weak).spec.mp p
  have n : Seq Γ (inductiveAtZero.change 0 151) := eqMove (x := 162) (y := 151) (p := inductiveAtZero.change 0 162) e h.first.second (by decide)
  have b : Seq Γ (imp (inductiveAtZero.change 0 151) (OrbitCover.interval 151)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 151 (by decide)
  have c : Seq Γ (imp (vacuous 4) (le 4 151)) := (b.mp n).first.inst 4 (by decide)
  have w : Seq Γ (imp (vacuous 162) (eq 4 151)) := by
    have u := Tree.generalize 4 (Tree.generalize 8 emptyUnique)
    have a : Seq Γ (imp (vacuous 4) (imp (vacuous 151) (eq 4 151))) :=
      ((Seq.mp.liftTree u).inst 151 (by decide)).inst 4 (by decide)
    have z : Seq (vacuous 162::Γ) (vacuous 151) := eqMove e.weak Seq.top (by decide)
    exact Seq.intro ((a.mp v).weak.mp z)
  have y := Seq.pair n (Seq.pair (c.mp v) w)
  have k := Seq.gen 151 y.intro (fresh (by decide))
  exact (Seq.gen 4 k.intro.intro (fresh (by decide))).intro.proof

private def localData := conj (resultAt 162 4 167) (conj (succAt 4 5) (succAt 167 151))

private def equality : Rule localData (imp (eq 4 167) (eq 5 151)) := by
  let Γ := [eq 4 167,localData]
  have h : Seq Γ localData := Seq.top.weak
  have a : Seq Γ (succAt 167 5) := eqMove Seq.top h.second.first (by decide)
  have u := Tree.generalize 4 (Tree.generalize 5 (Tree.generalize 8 succUnique))
  have w : Seq Γ (imp (succAt 167 5) (imp (succAt 167 151) (eq 5 151))) :=
    (((Seq.mp.liftTree u).inst 167 (by decide)).inst 151 (by decide)).inst 5 (by decide)
  exact ((w.mp a).mp h.second.second).intro.intro.proof

private def strict : Rule localData (imp (mem 4 167) (mem 5 151)) := by
  let Γ := [mem 4 167,localData]
  have h : Seq Γ localData := Seq.top.weak
  have b : Seq Γ (imp (inductiveAtZero.change 0 167) (OrbitCover.interval 167)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 167 (by decide)
  have c : Seq Γ (imp (mem 4 167) (imp (succAt 4 5) (le 5 167))) :=
    ((b.mp h.first.first).second.inst 4 (by decide)).inst 5 (by decide)
  have w : Seq Γ (iff (mem 5 151) (le 5 167)) := h.second.second.inst 5 (by decide)
  exact (w.second.mp ((c.mp Seq.top).mp h.second.first)).intro.intro.proof

private def rise : Rule localData (resultAt 162 5 151) := by
  have h : Seq [localData] localData := Seq.top
  have u := (Seq.mp.liftTree equality).mp h
  have v := (Seq.mp.liftTree strict).mp h
  have t : Seq [localData] (le 5 151) := by
    have n : Seq [neg (mem 5 151),localData] (neg (mem 4 167)) :=
      Seq.deny (v.weak.weak.mp Seq.top) Seq.top.weak
    exact Seq.intro (u.weak.mp (h.first.second.first.weak.mp n))
  have k : Seq [localData] (imp (inductiveAtZero.change 0 167)
      (all 5 (imp (succAt 167 5) (inductiveAtZero.change 0 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 167 (by decide)
  have r : Seq [localData] (imp (succAt 167 151) (inductiveAtZero.change 0 151)) :=
    (k.mp h.first.first).inst 151 (by decide)
  have b : Seq [localData] (imp (vacuous 162) (eq 5 151)) :=
    Seq.intro (u.weak.mp (h.first.second.second.weak.mp Seq.top))
  exact (Seq.pair (r.mp h.second.second) (Seq.pair t b)).intro.proof

private def context := [slot 5 151,le 5 140,succAt 4 5,progress 4,inputs]

private def below : Seq context (mem 4 140) := by
  have h : Seq context inputs := Seq.top.weak.weak.weak.weak
  exact lowerIndex h.first.first Seq.top.weak Seq.top.weak.weak

private def successor : Rule inputs (Induction.step (progress 0)) := by
  have h : Seq context inputs := Seq.top.weak.weak.weak.weak
  have p : Seq context (progress 4) := Seq.top.weak.weak.weak
  have e := ((h.second.second.first.spec.mp below).spec.mp Seq.top.weak.weak).spec.mp Seq.top
  have t : Seq context (le 4 140) := Seq.intro (Seq.boom below.weak Seq.top)
  have c : Seq context (imp (slot 4 167) (resultAt 162 4 167)) := (p.mp t).inst 167 (by decide)
  have y : Seq context (resultAt 162 5 151) := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    have a : Seq (previous 165 167 151::context) (previous 165 167 151) := Seq.top
    have v := c.weak.mp a.first
    exact (Seq.mp.liftTree rise).mp (Seq.pair v (Seq.pair Seq.top.weak.weak.weak a.second))
  have j := Seq.gen 151 y.intro (fresh (by decide))
  have k := Seq.gen 5 j.intro.intro (fresh (by decide))
  exact (Seq.gen 4 k.intro (fresh (by decide))).intro.proof

def along : Rule inputs (Induction.result (progress 0)) := by
  have h : Seq [inputs] inputs := Seq.top
  have t := Induction.unrestricted (progress 0) ⟨by decide,by decide,by decide,by decide⟩
  have a := (Seq.mp.liftTree firstValue).mp h
  have b := (Seq.mp.liftTree successor).mp h
  exact (((Seq.mp.liftTree t).mp a).mp b).intro.proof

private def finish : Rule inputs (resultAt 162 140 150) := by
  have h : Seq [inputs] inputs := Seq.top
  have p : Seq [inputs] (imp (inductiveAtZero.change 0 140) (progress 140)) :=
    ((Seq.mp.liftTree along).mp h).inst 140 (by decide)
  have u := (p.mp h.first.first).mp (Seq.intro (Seq.ax (.refl 140)))
  have w : Seq [inputs] (imp (slot 140 150) (resultAt 162 140 150)) := u.inst 150 (by decide)
  exact (w.mp h.second.second.second).intro.proof

def estimate : Rule (history 162 150) (resultAt 162 140 150) :=
  forgetOne 165 (by decide) finish

def shifted : Rule (history 158 149) (resultAt 158 140 149) := by
  have t := Tree.generalize 162 (Tree.generalize 150 estimate)
  have d : Seq [] (imp (history 158 149) (resultAt 158 140 149)) :=
    ((Seq.mp.liftTree t).inst 158 (by decide)).inst 149 (by decide)
  exact d.proof

def derive : Rule AddOrder.graph (resultAt 162 140 150) :=
  cut AddOrder.extract estimate

#print axioms estimate
#print axioms shifted
#print axioms derive

end LTF.UD1.AddRight
