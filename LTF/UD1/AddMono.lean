import LTF.UD1.Inst
import LTF.UD1.AddOrder

/-! Simultaneous comparison of two addition histories. The right
argument is shared. Strict inequalities, equalities and successor steps
between the two initial entries persist up to the common endpoint. -/
namespace LTF.UD1.AddMono
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open Statement (inductiveAtZero)
open AddOrder (history path atIndex previous lowerIndex)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def compareAt (x y : Nat) := conj (inductiveAtZero.change 0 y)
  (conj (imp (mem 162 158) (mem x y))
    (conj (imp (eq 162 158) (eq x y)) (imp (succAt 162 158) (succAt x y))))

private def inputs := conj (path 165 162 150) (path 164 158 149)
private def pairAt (i x y : Fin 169) := conj (atIndex 165 i x) (atIndex 164 i y)
private def progress (i : Fin 169) := imp (le i.val 140)
  (all 151 (all 152 (imp (pairAt i 151 152) (compareAt 151 152))))

private def firstValue : Rule inputs (Induction.base (progress 0)) := by
  let Γ := [pairAt 4 151 152,le 4 140,vacuous 4,inputs]
  have h : Seq Γ inputs := Seq.top.weak.weak.weak
  have v : Seq Γ (vacuous 4) := Seq.top.weak.weak
  have y : Seq Γ (le 4 140) := Seq.top.weak
  have u : Seq Γ (pairAt 4 151 152) := Seq.top
  have x := ((h.first.second.first.spec.mp v).mp y).spec.mp u.first
  have t : Seq Γ (imp (atIndex 164 4 152) (eq 158 152)) :=
    ((h.second.second.first.spec.mp v).mp y).inst 152 (by decide)
  have z := t.mp u.second
  have n : Seq Γ (inductiveAtZero.change 0 152) := eqMove (x := 158) (y := 152) (p := inductiveAtZero.change 0 158) z h.second.first.second (by decide)
  have a : Seq Γ (imp (mem 162 158) (mem 151 152)) := by
    have b : Seq (mem 162 158::Γ) (mem 151 158) := eqMove x.weak Seq.top rfl
    exact Seq.intro (eqMove z.weak b rfl)
  have b : Seq Γ (imp (eq 162 158) (eq 151 152)) := by
    have c : Seq (eq 162 158::Γ) (eq 151 158) := eqMove x.weak Seq.top rfl
    exact Seq.intro (eqMove z.weak c rfl)
  have c : Seq Γ (imp (succAt 162 158) (succAt 151 152)) := by
    have d : Seq (succAt 162 158::Γ) (succAt 151 158) := eqMove x.weak Seq.top (by decide)
    exact Seq.intro (eqMove z.weak d (by decide))
  have r : Seq Γ (compareAt 151 152) := Seq.pair n (Seq.pair a (Seq.pair b c))
  have k := Seq.gen 151 (Seq.gen 152 r.intro (fresh (by decide))) (fresh (by decide))
  exact (Seq.gen 4 k.intro.intro (fresh (by decide))).intro.proof

private def localData := conj (compareAt 167 168) (conj (succAt 167 151) (succAt 168 152))

private def strict : Rule localData (imp (mem 162 158) (mem 151 152)) := by
  let Γ := [mem 162 158,localData]
  have h : Seq Γ localData := Seq.top.weak
  have b : Seq Γ (imp (inductiveAtZero.change 0 168) (OrbitCover.interval 168)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 168 (by decide)
  have w : Seq Γ (imp (mem 167 168) (imp (succAt 167 151) (le 151 168))) :=
    ((b.mp h.first.first).second.inst 167 (by decide)).inst 151 (by decide)
  have u := (w.mp (h.first.second.first.mp Seq.top)).mp h.second.first
  have e : Seq Γ (iff (mem 151 152) (le 151 168)) := h.second.second.inst 151 (by decide)
  exact (e.second.mp u).intro.intro.proof

private def unique := Tree.generalize 4 (Tree.generalize 8 (Tree.generalize 5 succUnique))

private def equal : Rule localData (imp (eq 162 158) (eq 151 152)) := by
  let Γ := [eq 162 158,localData]
  have h : Seq Γ localData := Seq.top.weak
  have v : Seq Γ (succAt 168 151) :=
    eqMove (h.first.second.second.first.mp Seq.top) h.second.first (by decide)
  have w : Seq Γ (imp (succAt 168 151) (imp (succAt 168 152) (eq 151 152))) :=
    (((Seq.mp.liftTree unique).inst 168 (by decide)).inst 151 (by decide)).inst 152 (by decide)
  exact ((w.mp v).mp h.second.second).intro.intro.proof

private def consecutive : Rule localData (imp (succAt 162 158) (succAt 151 152)) := by
  let Γ := [succAt 162 158,localData]
  have h : Seq Γ localData := Seq.top.weak
  have u := h.first.second.second.second.mp Seq.top
  have w : Seq Γ (imp (succAt 167 168) (imp (succAt 167 151) (eq 168 151))) :=
    (((Seq.mp.liftTree unique).inst 167 (by decide)).inst 168 (by decide)).inst 151 (by decide)
  have v : Seq Γ (succAt 151 152) := eqMove ((w.mp u).mp h.second.first) h.second.second (by decide)
  exact v.intro.intro.proof

private def rise : Rule localData (compareAt 151 152) := by
  have h : Seq [localData] localData := Seq.top
  have k : Seq [localData] (imp (inductiveAtZero.change 0 168)
      (all 5 (imp (succAt 168 5) (inductiveAtZero.change 0 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 168 (by decide)
  have r : Seq [localData] (imp (succAt 168 152) (inductiveAtZero.change 0 152)) :=
    (k.mp h.first.first).inst 152 (by decide)
  have d := (Seq.mp.liftTree (both strict (both equal consecutive))).mp h
  exact (Seq.pair (r.mp h.second.second) d).intro.proof

private def context := [pairAt 5 151 152,le 5 140,succAt 4 5,progress 4,inputs]

private def bound : Seq context (mem 4 140) := by
  have h : Seq context inputs := Seq.top.weak.weak.weak.weak
  exact lowerIndex h.first.first.first Seq.top.weak Seq.top.weak.weak

private def firstPrior : Seq context (ex 167 (previous 165 167 151)) := by
  have h : Seq context inputs := Seq.top.weak.weak.weak.weak
  have p : Seq context (pairAt 5 151 152) := Seq.top
  exact ((h.first.second.second.first.spec.mp bound).spec.mp Seq.top.weak.weak).spec.mp p.first

private def secondPrior : Seq context (ex 168 (previous 164 168 152)) := by
  have h : Seq context inputs := Seq.top.weak.weak.weak.weak
  have p : Seq context (pairAt 5 151 152) := Seq.top
  have w : Seq context (imp (atIndex 164 5 152) (ex 167 (previous 164 167 152))) :=
    ((h.second.second.second.first.spec.mp bound).spec.mp Seq.top.weak.weak).inst 152 (by decide)
  apply Seq.obtainEx (w.mp p.second) _ (fresh (by decide)) (by decide)
  let t := previous 164 167 152
  let s := previous 164 168 152
  have n : Seq (all 168 (neg s)::t::context) (all 168 (neg s)) := Seq.top
  exact Seq.deny Seq.top.weak (n.inst 167 (by decide))

private def previousPair : Seq context (imp (pairAt 4 167 168) (compareAt 167 168)) := by
  have h : Seq context (progress 4) := Seq.top.weak.weak.weak
  have w := h.mp (Seq.intro (Seq.boom bound.weak Seq.top))
  exact (w.inst 167 (by decide)).inst 168 (by decide)

private def successor : Rule inputs (Induction.step (progress 0)) := by
  have d : Seq context (compareAt 151 152) := by
    apply Seq.obtainEx firstPrior _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx secondPrior.weak _ (fresh (by decide)) (by decide)
    let Γ := previous 164 168 152::previous 165 167 151::context
    have h : Seq Γ (previous 165 167 151) := Seq.top.weak
    have t : Seq Γ (previous 164 168 152) := Seq.top
    have e := previousPair.weak.weak.mp (Seq.pair h.first t.first)
    exact (Seq.mp.liftTree rise).mp (Seq.pair e (Seq.pair h.second t.second))
  have k := Seq.gen 151 (Seq.gen 152 d.intro (fresh (by decide))) (fresh (by decide))
  have j := Seq.gen 5 k.intro.intro (fresh (by decide))
  exact (Seq.gen 4 j.intro (fresh (by decide))).intro.proof

def along : Rule inputs (Induction.result (progress 0)) := by
  have h : Seq [inputs] inputs := Seq.top
  have t := Induction.unrestricted (progress 0) ⟨by decide,by decide,by decide,by decide⟩
  have a := (Seq.mp.liftTree firstValue).mp h
  have b := (Seq.mp.liftTree successor).mp h
  exact (((Seq.mp.liftTree t).mp a).mp b).intro.proof

private def finish : Rule inputs (compareAt 150 149) := by
  have h : Seq [inputs] inputs := Seq.top
  have p : Seq [inputs] (imp (inductiveAtZero.change 0 140) (progress 140)) :=
    ((Seq.mp.liftTree along).mp h).inst 140 (by decide)
  have u := (p.mp h.first.first.first).mp (Seq.intro (Seq.ax (.refl 140)))
  have w : Seq [inputs] (imp (pairAt 140 150 149) (compareAt 150 149)) :=
    (u.inst 150 (by decide)).inst 149 (by decide)
  exact (w.mp (Seq.pair h.first.second.second.second h.second.second.second.second)).intro.proof

private def renameSecond : Rule (history 158 149) (ex 164 (path 164 158 149)) := by
  let H := history 158 149
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (ex 164 (path 164 158 149)) := by
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    let p := path 165 158 149
    let q := path 164 158 149
    have n : Seq [all 164 (neg q),p,H] (all 164 (neg q)) := Seq.top
    exact Seq.deny Seq.top.weak (n.inst 165 (by decide))
  exact d.intro.proof

def combined := conj (history 162 150) (history 158 149)
def compare : Rule combined (compareAt 150 149) := by
  have h : Seq [combined] combined := Seq.top
  have t := (Seq.mp.liftTree renameSecond).mp h.second
  have d : Seq [combined] (compareAt 150 149) := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx t.weak _ (fresh (by decide)) (by decide)
    exact (Seq.mp.liftTree finish).mp (Seq.pair Seq.top.weak Seq.top)
  exact d.intro.proof

def secondGraph := OpenB.read (B.ArithGraph.addition (158 : Fin 165) 140 149)
private def shifted := OpenB.read (B.ArithGraph.addition (158 : Fin 165) 140 150)

private def shiftX : Rule shifted (history 158 150) := by
  have d : Seq [] (imp shifted (history 158 150)) :=
    Inst.atName (Seq.mp.liftTree (Tree.generalize 162 AddOrder.extract)) 158 (by decide) (by decide +kernel)
  exact d.proof

private def shiftZ : Rule secondGraph (history 158 149) := by
  have d : Seq [] (imp secondGraph (history 158 149)) :=
    Inst.atName (Seq.mp.liftTree (Tree.generalize 150 shiftX)) 149 (by decide) (by decide +kernel)
  exact d.proof

def derive : Rule (conj AddOrder.graph secondGraph) (compareAt 150 149) := by
  let H := conj AddOrder.graph secondGraph
  have h : Seq [H] H := Seq.top
  have a := (Seq.mp.liftTree AddOrder.extract).mp h.first
  have b := (Seq.mp.liftTree shiftZ).mp h.second
  exact ((Seq.mp.liftTree compare).mp (Seq.pair a b)).intro.proof

#print axioms along
#print axioms compare
#print axioms derive

end LTF.UD1.AddMono
