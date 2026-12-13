/- Adapted for the G14 column construction from LTF/UG3/Transfer.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.FourAtom
import LTF.UG2.Column.FourBind
import LTF.UG2.Column.FourTuple

/-! Fixed formulas with four slots are transferred using the actual
    comparison of assignments and the two Tarski relations. All
    intermediate syntax, assignments and truth witnesses are hidden. -/
namespace LTF.UG2.Column.Three
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open EntryCanon (query)
open AtomicClause (maps comparison agree)
set_option maxRecDepth 8192

def translated (q : Formula) := (((q.change 31 41).change 32 42).change 33 43).change 34 44
private def other (q : Formula) := all 11 (all 41 (all 42 (all 43 (all 44
  (imp target (iff (query 9 52 11) (translated q)))))))
private def result (p q : Formula) := iff p (translated q)
private def record := conj natural Four.axes
private def contextData := conj system agree

structure Safe (p q : Formula) : Prop where
  high : Alpha.check 5 (evalAt 4 9 52 q) (other q) = true
  code : (result p q).occurs 52 = false
  src : (result p q).occurs 10 = false
  dst : (result p q).occurs 11 = false
  truth : [7,8,9].all (fun i => !(result p q).occurs i) = true
  slots : [20,21,23,24,6].all (fun i => !(result p q).occurs i) = true

private def atCode {p q : Formula} (ok : Safe p q) :
    Rule movement (imp (coded p q) (result p q)) := by
  let Γ := [coded p q,movement]
  have h : Seq Γ movement := Seq.top.weak
  have x := (Seq.mp.liftTree move).mp h
  have y := h.second.second.first
  have a : Seq Γ (imp (mem 52 7) (iff (query 8 52 10) (query 9 52 11))) :=
    h.second.second.second.second.second.inst 52 (by decide)
  have z : Seq Γ (result p q) := by
    apply Seq.obtainEx (Seq.top (p := coded p q)) _ (Fresh.cons (fresh (by decide)) (by simp [coded,ex,occurs])) ok.code
    have d : Seq (codeAt 52 p q::Γ) (codeAt 52 p q) := Seq.top
    have u := d.second.first.spec.spec.spec.spec.spec.mp y.weak
    have v := (changeBinders d.second.second ok.high).spec.spec.spec.spec.spec.mp x.weak
    exact chain (Seq.pair u.second u.first) (chain (a.weak.mp d.first) v)
  exact z.intro.intro.proof

private def base := conj given Four.axes

private def atMaps {p q : Formula} (a : Proves p q) (ok : Safe p q) :
    Rule base (imp contextData (result p q)) := by
  let Γ := [contextData,base]
  have h : Seq Γ base := Seq.top.weak
  have d : Seq Γ contextData := Seq.top
  have t := (Seq.mp.liftTree a).mp (Seq.pair h.second d.first)
  have v := (Seq.mp.liftTree inputs).mp h.first
  have y := (Seq.mp.liftTree assign).mp (Seq.pair h.second v)
  have z : Seq Γ (result p q) := by
    apply Seq.obtainEx y _ (fresh (by decide)) ok.src
    have e : Seq (env 3 10::Γ) (env 3 10) := Seq.top
    apply Seq.obtainEx (d.second.spec.weak.mp e.first) _ (fresh (by decide)) ok.dst
    have m : Seq (comparison::env 3 10::Γ) movement :=
      Seq.pair h.first.weak.weak (Seq.pair h.second.weak.weak (Seq.pair e.weak Seq.top))
    exact ((Seq.mp.liftTree (atCode ok)).mp m).mp t.weak.weak
  exact z.intro.intro.proof

private theorem bothFresh {vs : List Nat} {p q : Formula}
    (d : vs.all (fun i => !p.occurs i) = true)
    (e : vs.all (fun i => !q.occurs i) = true) :
    vs.all (fun i => [p,q].all (fun t => !t.occurs i)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have x := List.all_eq_true.mp d i hi
  have y := List.all_eq_true.mp e i hi
  simp [x,y]

private def finiteCase {p q : Formula} (a : Proves p q) (ok : Safe p q) :
    Rule (conj small pairs) (imp record (result p q)) := by
  let j := conj small pairs
  let Γ := [record,j]
  have h : Seq Γ j := Seq.top.weak
  have d : Seq Γ record := Seq.top
  have y := h.first.second.spec.mp d.first
  have t : Seq [contextData,base] (result p q) := ⟨atMaps a ok⟩
  have z := Height.unpack [7,8,9] t (bothFresh ok.truth (by decide))
  have b := Seq.pair (Seq.pair h.first.first h.second) d.second
  exact (((Seq.mp.liftTree z.intro.intro.proof).mp b).mp y).intro.intro.proof

def transfer {p q : Formula} (a : Proves p q) (ok : Safe p q) :
    Rule (conj OpenB.elementary pairs) (iff p (translated q)) := by
  let x := conj small pairs
  have t : Seq [record,x] (result p q) := ⟨finiteCase a ok⟩
  have z := Height.unpack [20,21,23,24,6] t (bothFresh ok.slots (by decide))
  let j := conj OpenB.elementary pairs
  have h : Seq [j] j := Seq.top
  have u := Seq.pair ((Seq.mp.liftTree exposeAll).mp h.first) h.second
  exact (((Seq.mp.liftTree z.intro.intro.proof).mp u).mp (Seq.mp.liftTree Four.construct)).intro.proof

end LTF.UG2.Column.Three
