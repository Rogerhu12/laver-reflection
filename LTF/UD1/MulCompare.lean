import LTF.UD1.AddMono
import LTF.UD1.MulOrder

/-! Two multiplication histories agree throughout their common domain.
Only the consistency of two additions with the same arguments is used
at the successor step, supplied by simultaneous internal induction. -/
namespace LTF.UD1.MulCompare
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open Statement (inductiveAtZero)
open MulOrder (pathAt atIndex previousAt)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def upper := conj (le 145 141) (pathAt 160 141 142)
private def inputs := conj upper (pathAt 159 145 143)
private def pairAt (i x y : Fin 164) := conj (atIndex 160 i x) (atIndex 159 i y)
private def progress (i : Fin 164) := imp (le i.val 145)
  (all 150 (all 149 (imp (pairAt i 150 149) (eq 150 149))))

private def firstValue : Rule inputs (Induction.base (progress 0)) := by
  let Γ := [pairAt 4 150 149,le 4 145,vacuous 4,inputs]
  have h : Seq Γ inputs := Seq.top.weak.weak.weak
  have v : Seq Γ (vacuous 4) := Seq.top.weak.weak
  have p : Seq Γ (pairAt 4 150 149) := Seq.top
  have a := (h.first.second.second.first.spec.mp v).spec.mp p.first
  have b : Seq Γ (imp (atIndex 159 4 149) (vacuous 149)) :=
    (h.second.second.first.spec.mp v).inst 149 (by decide)
  have u := Tree.generalize 8 (Tree.generalize 4 emptyUnique)
  have w : Seq Γ (imp (vacuous 150) (imp (vacuous 149) (eq 150 149))) :=
    ((Seq.mp.liftTree u).inst 150 (by decide)).inst 149 (by decide)
  have r := (w.mp a).mp (b.mp p.second)
  have k := Seq.gen 150 (Seq.gen 149 r.intro (fresh (by decide))) (fresh (by decide))
  exact (Seq.gen 4 k.intro.intro (fresh (by decide))).intro.proof

private def context := [pairAt 5 150 149,le 5 145,succAt 4 5,progress 4,inputs]

private def bound : Seq context (mem 4 145) := by
  have h : Seq context inputs := Seq.top.weak.weak.weak.weak
  have t : Seq context (imp (conj (inductiveAtZero.change 0 145)
      (conj (le 5 145) (succAt 4 5))) (mem 4 145)) :=
    Inst.atName (Seq.mp.liftTree (Tree.generalize 141 MulOrder.lowerIndex)) 145 (by decide +kernel) (by decide +kernel)
  exact t.mp (Seq.pair h.second.first (Seq.pair Seq.top.weak Seq.top.weak.weak))

private def longer : Seq context (mem 4 141) := by
  have h : Seq context inputs := Seq.top.weak.weak.weak.weak
  have t : Seq context (imp (inductiveAtZero.change 0 141) (transitive 141)) :=
    (Seq.mp.liftTree AddOrder.trans).inst 141 (by decide)
  have b : Seq context (imp (mem 145 141) (all 2 (imp (mem 2 145) (mem 2 141)))) :=
    (t.mp h.first.second.first).inst 145 (by decide)
  have r : Seq (mem 145 141::context) (imp (mem 4 145) (mem 4 141)) :=
    (b.weak.mp Seq.top).inst 4 (by decide)
  have n : Seq (neg (mem 4 141)::context) (neg (mem 145 141)) :=
    Seq.deny ((r.intro.weak.weak.mp Seq.top).mp bound.weak.weak) Seq.top.weak
  exact Seq.raa (eqMove (h.first.first.weak.mp n) bound.weak rfl) Seq.top

private def firstPrior : Seq context (ex 162 (previousAt 160 162 150)) := by
  have h : Seq context inputs := Seq.top.weak.weak.weak.weak
  have p : Seq context (pairAt 5 150 149) := Seq.top
  have w := h.first.second.second.second.first.spec.mp longer
  exact (w.spec.mp Seq.top.weak.weak).spec.mp p.first

private def secondPrior : Seq context (ex 158 (previousAt 159 158 149)) := by
  have h : Seq context inputs := Seq.top.weak.weak.weak.weak
  have p : Seq context (pairAt 5 150 149) := Seq.top
  have w : Seq context (imp (atIndex 159 5 149) (ex 162 (previousAt 159 162 149))) :=
    ((h.second.second.second.first.spec.mp bound).spec.mp Seq.top.weak.weak).inst 149 (by decide)
  apply Seq.obtainEx (w.mp p.second) _ (fresh (by decide)) (by decide)
  let t := previousAt 159 162 149
  let s := previousAt 159 158 149
  have n : Seq (all 158 (neg s)::t::context) (all 158 (neg s)) := Seq.top
  exact Seq.deny Seq.top.weak (n.inst 162 (by decide))

private def previousPair : Seq context (imp (pairAt 4 162 158) (eq 162 158)) := by
  have h : Seq context (progress 4) := Seq.top.weak.weak.weak
  have w := h.mp (Seq.intro (Seq.boom bound.weak Seq.top))
  exact (w.inst 162 (by decide)).inst 158 (by decide)

private def successor : Rule inputs (Induction.step (progress 0)) := by
  have d : Seq context (eq 150 149) := by
    apply Seq.obtainEx firstPrior _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx secondPrior.weak _ (fresh (by decide)) (by decide)
    let Γ := previousAt 159 158 149::previousAt 160 162 150::context
    have h : Seq Γ (previousAt 160 162 150) := Seq.top.weak
    have t : Seq Γ (previousAt 159 158 149) := Seq.top
    have e := previousPair.weak.weak.mp (Seq.pair h.first t.first)
    have c := (Seq.mp.liftTree AddMono.compare).mp (Seq.pair h.second t.second)
    exact c.second.second.first.mp e
  have k := Seq.gen 150 (Seq.gen 149 d.intro (fresh (by decide))) (fresh (by decide))
  have j := Seq.gen 5 k.intro.intro (fresh (by decide))
  exact (Seq.gen 4 j.intro (fresh (by decide))).intro.proof

def along : Rule inputs (Induction.result (progress 0)) := by
  have h : Seq [inputs] inputs := Seq.top
  have t := Induction.unrestricted (progress 0) ⟨by decide,by decide,by decide,by decide⟩
  have a := (Seq.mp.liftTree firstValue).mp h
  have b := (Seq.mp.liftTree successor).mp h
  exact (((Seq.mp.liftTree t).mp a).mp b).intro.proof

def agrees := all 150 (imp (atIndex 160 145 150) (eq 150 143))

private def finish : Rule inputs agrees := by
  have h : Seq [inputs] inputs := Seq.top
  have p : Seq [inputs] (imp (inductiveAtZero.change 0 145) (progress 145)) :=
    ((Seq.mp.liftTree along).mp h).inst 145 (by decide)
  have u := (p.mp h.second.first).mp (Seq.intro (Seq.ax (.refl 145)))
  have w : Seq [inputs] (imp (pairAt 145 150 143) (eq 150 143)) :=
    u.spec.inst 143 (by decide)
  have d : Seq [atIndex 160 145 150,inputs] (eq 150 143) :=
    w.weak.mp (Seq.pair Seq.top h.second.second.second.second.weak)
  exact (Seq.gen 150 d.intro (fresh (by decide))).intro.proof

def shortPath := ex 160 (pathAt 160 145 143)

private def renameSecond : Rule shortPath (ex 159 (pathAt 159 145 143)) := by
  have h : Seq [shortPath] shortPath := Seq.top
  have d : Seq [shortPath] (ex 159 (pathAt 159 145 143)) := by
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    let p := pathAt 160 145 143
    let q := pathAt 159 145 143
    have n : Seq [all 159 (neg q),p,shortPath] (all 159 (neg q)) := Seq.top
    exact Seq.deny Seq.top.weak (n.inst 160 (by decide))
  exact d.intro.proof

def compare : Rule (conj upper shortPath) agrees := by
  let H := conj upper shortPath
  have h : Seq [H] H := Seq.top
  have t := (Seq.mp.liftTree renameSecond).mp h.second
  have d : Seq [H] agrees := by
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    exact (Seq.mp.liftTree finish).mp (Seq.pair h.first.weak Seq.top)
  exact d.intro.proof

def shortGraph := OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) 145 143)
private def shifted := OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) 145 142)

private def shiftY : Rule shifted (ex 160 (pathAt 160 145 142)) := by
  have d : Seq [] (imp shifted (ex 160 (pathAt 160 145 142))) :=
    Inst.atName (Seq.mp.liftTree (Tree.generalize 141 MulOrder.extract)) 145 (by decide +kernel) (by decide +kernel)
  exact d.proof

def extract : Rule shortGraph shortPath := by
  have d : Seq [] (imp shortGraph shortPath) :=
    Inst.atName (Seq.mp.liftTree (Tree.generalize 142 shiftY)) 143 (by decide +kernel) (by decide +kernel)
  exact d.proof

def derive : Rule (conj upper shortGraph) agrees := by
  let H := conj upper shortGraph
  have h : Seq [H] H := Seq.top
  exact ((Seq.mp.liftTree compare).mp (Seq.pair h.first
    ((Seq.mp.liftTree extract).mp h.second))).intro.proof

def equalIndices := conj (eq 145 141) (conj shortGraph MulOrder.graph)
def equalProduct : Rule equalIndices (eq 142 143) := by
  have h : Seq [equalIndices] equalIndices := Seq.top
  have e := (Seq.mp.liftTree MulOrder.extract).mp h.second.second
  have d : Seq [equalIndices] (eq 142 143) := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    let Γ := [pathAt 160 141 142,equalIndices]
    have a : Seq Γ (pathAt 160 141 142) := Seq.top
    have v : Seq Γ (eq 145 141) := h.first.weak
    have k : Seq Γ upper := Seq.pair v.weak.intro a
    have t := (Seq.mp.liftTree derive).mp (Seq.pair k h.second.first.weak)
    have w : Seq Γ (imp (atIndex 160 145 142) (eq 142 143)) :=
      t.inst 142 (by decide)
    have n : Seq (neg (atIndex 160 145 142)::Γ) (neg (atIndex 160 145 142)) := Seq.top
    exact w.mp (Seq.raa a.second.second.second.weak (eqMove v.weak n (by decide)))
  exact d.intro.proof

#print axioms equalProduct
#print axioms compare
#print axioms extract
#print axioms derive

end LTF.UD1.MulCompare
