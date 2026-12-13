import LTF.C.IterationDefs

namespace LTF.C.Hilbert.C2.Geometry.Iteration.Domain
open Formula Ordered
open EntryCanon (query)
open Descent (edge)
open Stage (g elt)
open Statement (inductiveAtZero)
set_option maxRecDepth 8192

private theorem freshDomain {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def source := conj (baseAt 55) (conj (forwardAt 55 22) (conj (rangeAt 55) (entireAt 22)))
private def hasEntry := ex 3 (edge 55 0 3)

private def zero : Rule source (Induction.base hasEntry) := by
  let Γ := [vacuous 4,source]
  have h : Seq Γ source := Seq.top.weak
  have a : Seq Γ (ex 3 (edge 55 4 3)) :=
    Alpha.convert (Seq.witness g (h.first.spec.mp Seq.top)) (by decide)
  exact (Seq.gen 4 a.intro (freshDomain (by decide +kernel))).intro.proof

private def input := [edge 55 4 13,succAt 4 5,source]

private def succValue : Seq input (ex 3 (edge 55 5 3)) := by
  have h : Seq input source := Seq.top.weak.weak
  have e : Seq input (edge 55 4 13) := Seq.top
  have t := (((h.second.second.first.inst 4 (by decide)).inst 13 (by decide)).mp e).second
  have k := (h.second.first.spec.spec.mp Seq.top.weak).spec.mp e
  have w : Seq input (ex 15 (edge 55 5 15)) := by
    apply Seq.obtainEx (h.second.second.second.spec.mp t) _ (freshDomain (by decide +kernel)) (by decide)
    exact Seq.witness 15 (k.spec.weak.mp Seq.top)
  exact Alpha.convert w (by decide)

private def succ : Rule source (Induction.step hasEntry) := by
  let Γ := [succAt 4 5,ex 3 (edge 55 4 3),source]
  have a : Seq Γ (ex 3 (edge 55 4 3)) := Seq.top.weak
  have b : Seq Γ (ex 13 (edge 55 4 13)) := Alpha.convert a (by decide)
  have d : Seq Γ (ex 3 (edge 55 5 3)) := by
    apply Seq.obtainEx b _ (freshDomain (by decide +kernel)) (by decide)
    have t : Seq (edge 55 4 13::Γ) source := Seq.top.weak.weak.weak
    exact (((Seq.mp.liftTree succValue.intro.intro.intro.proof).mp t).mp Seq.top.weak).mp Seq.top
  have v := Seq.gen 5 d.intro (freshDomain (by decide +kernel))
  exact (Seq.gen 4 v.intro (freshDomain (by decide +kernel))).intro.proof

def indices : Rule source Orbit.indices := by
  have z : Seq [source] (Induction.base hasEntry) := ⟨zero⟩
  have s : Seq [source] (Induction.step hasEntry) := ⟨succ⟩
  have p := Induction.proof hasEntry ⟨by decide,by decide,by decide,by decide,by decide⟩
  have a := ((Seq.mp.liftTree p).mp z).mp s
  have b : Seq [hasEntry,source] inductiveAtZero := by
    apply Seq.obtainEx Seq.top _ (freshDomain (by decide +kernel)) (by decide)
    have h : Seq [edge 55 0 3,hasEntry,source] source := Seq.top.weak.weak
    exact (h.second.second.first.spec.spec.mp Seq.top).first
  exact (Seq.gen 0 (Seq.pair a.spec b.intro) (freshDomain (by decide +kernel))).intro.proof

private def rawValues := ex 100 (edge 55 100 0)
private def raw := (ex rawValues.subset rawValues.defining).change rawValues.domain Stage.carrier
private def hasEntryAt := ex 0 (edge 55 0 3)
private def law := all 3 (iff (mem 3 Descent.X) (conj (elt 3) hasEntryAt))

private def separate : Tree (ex Descent.X law) := by
  let p := rawValues
  let s := all p.domain (ex p.subset p.defining)
  have h : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have t : Seq [] raw := h.inst Stage.carrier (by decide)
  exact (Alpha.convert t (q:=ex Descent.X law) (by decide +kernel)).proof

private def inRange : Rule (rangeAt 55) (imp law Orbit.values) := by
  let Γ := [law,rangeAt 55]
  have l : Seq Γ law := Seq.top
  have r : Seq Γ (rangeAt 55) := Seq.top.weak
  have a : Seq (hasEntryAt::Γ) (elt 3) := by
    apply Seq.obtainEx Seq.top _ (freshDomain (by decide)) (by decide)
    exact (r.spec.spec.weak.weak.mp Seq.top).second
  have f := Seq.intro (l.spec.first.weak.mp Seq.top).second
  have d := Seq.intro (l.spec.second.weak.mp (Seq.pair a Seq.top))
  exact (Seq.gen 3 (Seq.pair f d) (freshDomain (by decide))).intro.intro.proof

def values : Rule (rangeAt 55) (ex Descent.X Orbit.values) := by
  have h : Seq [rangeAt 55] (imp law Orbit.values) := ⟨inRange⟩
  have d : Seq [rangeAt 55] (ex Descent.X Orbit.values) := by
    apply Seq.obtainEx (Seq.mp.liftTree separate) _ (freshDomain (by decide)) (by decide)
    exact Seq.witness Descent.X (h.weak.mp Seq.top)
  exact d.intro.proof

#print axioms indices
#print axioms values
end LTF.C.Hilbert.C2.Geometry.Iteration.Domain
