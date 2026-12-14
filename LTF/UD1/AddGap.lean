import LTF.UD1.AddMono
import LTF.UD1.AddRight

/-! Separation of adjacent blocks. Given r < b and a natural p,
compare r+p with p+b. The first summation history is held fixed.
At each predecessor i we request one i+b and use the comparison
of consecutive initial entries in the other two histories. -/
namespace LTF.UD1.AddGap
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open Statement (inductiveAtZero)
open AddOrder (atIndex previous route history)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def table := all 162 (imp (inductiveAtZero.change 0 162) (ex 150 (history 162 150)))
private abbrev leftPath := route 165 139 141 151
private def inputs := conj table (conj (mem 139 140) leftPath)
private def row (i x : Nat) := all 158 (imp (eq i 158)
  (all 149 (imp (history 158 149) (mem x 149))))
private abbrev slot := atIndex 165
private def progress (i : Fin 169) := imp (le i.val 141)
  (all 154 (imp (slot i 154) (row i.val 154)))

private def firstValue : Rule inputs (Induction.base (progress 0)) := by
  let Γ := [history 158 149,eq 4 158,slot 4 154,le 4 141,vacuous 4,inputs]
  have h : Seq Γ inputs := Seq.top.weak.weak.weak.weak.weak
  have v : Seq Γ (vacuous 4) := Seq.top.weak.weak.weak.weak
  have w : Seq Γ (imp (slot 4 154) (eq 139 154)) :=
    ((h.second.second.second.first.spec.mp v).mp Seq.top.weak.weak.weak).inst 154 (by decide)
  have p := w.mp Seq.top.weak.weak
  have z : Seq Γ (vacuous 158) := eqMove Seq.top.weak v (by decide)
  have b : Seq Γ (history 158 149) := Seq.top
  have e := ((Seq.mp.liftTree AddRight.shifted).mp b).second.second.mp z
  have a : Seq Γ (mem 154 140) := eqMove p h.second.first rfl
  have y : Seq Γ (mem 154 149) := eqMove e a rfl
  have j := Seq.gen 149 y.intro (fresh (by decide))
  have k := Seq.gen 158 j.intro (fresh (by decide))
  have r := Seq.gen 154 k.intro (fresh (by decide))
  exact (Seq.gen 4 r.intro.intro (fresh (by decide))).intro.proof

private def rising := conj AddMono.combined (conj (succAt 162 158)
  (conj (succAt 167 154) (mem 167 150)))

private def rise : Rule rising (mem 154 149) := by
  have h : Seq [rising] rising := Seq.top
  have d := (Seq.mp.liftTree AddMono.compare).mp h.first
  have e := d.second.second.second.mp h.second.first
  have n := ((Seq.mp.liftTree AddRight.estimate).mp h.first.first).first
  have b : Seq [rising] (imp (inductiveAtZero.change 0 150) (OrbitCover.interval 150)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 150 (by decide)
  have c : Seq [rising] (imp (mem 167 150) (imp (succAt 167 154) (le 154 150))) :=
    ((b.mp n).second.inst 167 (by decide)).inst 154 (by decide)
  have v : Seq [rising] (iff (mem 154 149) (le 154 150)) := e.inst 154 (by decide)
  exact (v.second.mp ((c.mp h.second.second.second).mp h.second.second.first)).intro.proof

private def indexData (i : Nat) :=
  conj (inductiveAtZero.change 0 i) (conj (le 5 i) (succAt 4 5))

private def shorter : Rule (indexData 141) (mem 4 141) := by
  have h : Seq [indexData 140] (indexData 140) := Seq.top
  have d := AddOrder.lowerIndex h.first h.second.first h.second.second
  have r : Seq [] (imp (indexData 141) (mem 4 141)) :=
    (Seq.mp.liftTree (Tree.generalize 140 d.intro.proof)).inst 141 (by decide)
  exact r.proof

private def context := [slot 5 154,le 5 141,succAt 4 5,progress 4,
  inductiveAtZero.change 0 4,inputs]

private def below : Seq context (mem 4 141) := by
  have h : Seq context inputs := Seq.top.weak.weak.weak.weak.weak
  exact (Seq.mp.liftTree shorter).mp
    (Seq.pair h.second.second.first.first (Seq.pair Seq.top.weak Seq.top.weak.weak))

private def back : Seq context (ex 167 (previous 165 167 154)) := by
  have h : Seq context inputs := Seq.top.weak.weak.weak.weak.weak
  have w : Seq context (imp (slot 5 154) (ex 167 (previous 165 167 154))) :=
    ((h.second.second.second.second.first.spec.mp below).spec.mp Seq.top.weak.weak).inst 154 (by decide)
  exact w.mp Seq.top

private def useEarlier : Seq context (imp (slot 4 167) (row 4 167)) := by
  have h : Seq context (progress 4) := Seq.top.weak.weak.weak
  have v : Seq context (le 4 141) := Seq.intro (Seq.boom below.weak Seq.top)
  exact (h.mp v).inst 167 (by decide)

/-- Use an alias so the induction parameter is not captured by the
bound predecessor name within the second history. -/
private def replacement : Seq context (ex 162 (eq 4 162)) := by
  have n : Seq (all 162 (neg (eq 4 162))::context) (all 162 (neg (eq 4 162))) := Seq.top
  exact Seq.deny (Seq.ax (.refl 4)) (n.inst 4 (by decide))

private def request : Seq (eq 4 162::context) (ex 150 (history 162 150)) := by
  have h : Seq context inputs := Seq.top.weak.weak.weak.weak.weak
  have n : Seq context (inductiveAtZero.change 0 4) := Seq.top.weak.weak.weak.weak
  have a : Seq (eq 4 162::context) (inductiveAtZero.change 0 162) :=
    eqMove (x := 4) (y := 162) (p := inductiveAtZero.change 0 4) Seq.top n.weak (by decide)
  exact h.first.spec.weak.mp a

private def chosen := history 162 150::eq 4 162::context
private def prior := previous 165 167 154::chosen
private def pairData := history 158 149::eq 5 158::prior

private def earlier : Seq prior (mem 167 150) := by
  have h : Seq prior (previous 165 167 154) := Seq.top
  have p := useEarlier.weak.weak.weak.mp h.first
  have w : Seq prior (imp (eq 4 162) (all 149 (imp (history 162 149) (mem 167 149)))) :=
    p.inst 162 (by decide)
  have c : Seq prior (imp (history 162 150) (mem 167 150)) :=
    (w.mp Seq.top.weak.weak).inst 150 (by decide)
  exact c.mp Seq.top.weak

private def paired : Seq pairData (mem 154 149) := by
  have h : Seq prior (previous 165 167 154) := Seq.top
  have s : Seq context (succAt 4 5) := Seq.top.weak.weak
  have a : Seq prior (succAt 162 5) :=
    eqMove Seq.top.weak.weak s.weak.weak.weak (by decide)
  have b : Seq pairData (succAt 162 158) := eqMove Seq.top.weak a.weak.weak (by decide)
  have p : Seq pairData AddMono.combined := Seq.pair Seq.top.weak.weak.weak Seq.top
  exact (Seq.mp.liftTree rise).mp (Seq.pair p
    (Seq.pair b (Seq.pair h.second.weak.weak earlier.weak.weak)))

private def successor : Rule inputs (Induction.onNaturals (progress 0)) := by
  have v : Seq context (row 5 154) := by
    apply Seq.obtainEx replacement _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx request _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx back.weak.weak _ (fresh (by decide)) (by decide)
    have j := Seq.gen 149 paired.intro (fresh (by decide))
    exact Seq.gen 158 j.intro (fresh (by decide))
  have r := Seq.gen 154 v.intro (fresh (by decide))
  have k := Seq.gen 5 r.intro.intro (fresh (by decide))
  exact (Seq.gen 4 k.intro.intro (fresh (by decide))).intro.proof

def along : Rule inputs (Induction.result (progress 0)) := by
  have h : Seq [inputs] inputs := Seq.top
  have t := Induction.guardedProof (progress 0) ⟨by decide,by decide,by decide,by decide⟩
  have a := (Seq.mp.liftTree firstValue).mp h
  have b := (Seq.mp.liftTree successor).mp h
  exact (((Seq.mp.liftTree t).mp a).mp b).intro.proof

private def finish : Rule inputs (imp (history 141 149) (mem 151 149)) := by
  have h : Seq [inputs] inputs := Seq.top
  have p : Seq [inputs] (imp (inductiveAtZero.change 0 141) (progress 141)) :=
    ((Seq.mp.liftTree along).mp h).inst 141 (by decide)
  have u := (p.mp h.second.second.first.first).mp (Seq.intro (Seq.ax (.refl 141)))
  have w : Seq [inputs] (imp (slot 141 151) (row 141 151)) := u.inst 151 (by decide)
  have c : Seq [inputs] (imp (eq 141 141) (all 149 (imp (history 141 149) (mem 151 149)))) :=
    (w.mp h.second.second.second.second.second).inst 141 (by decide)
  exact (c.mp (Seq.ax (.refl 141))).spec.intro.proof

def sums := conj table (conj (mem 139 140) (conj (ex 165 leftPath) (history 141 149)))
def gap : Rule sums (mem 151 149) := by
  have h : Seq [sums] sums := Seq.top
  have v : Seq [sums] (mem 151 149) := by
    apply Seq.obtainEx h.second.second.first _ (fresh (by decide)) (by decide)
    have p : Seq [leftPath,sums] inputs :=
      Seq.pair h.first.weak (Seq.pair h.second.first.weak Seq.top)
    exact ((Seq.mp.liftTree finish).mp p).mp h.second.second.second.weak
  exact v.intro.proof

#print axioms along
#print axioms gap

end LTF.UD1.AddGap
