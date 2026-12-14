import LTF.UG2.Canonical
import LTF.C.FastAlpha
import LTF.U1.Boundary
import LTF.U1.Adjunction
import LTF.C.MemberTest
import LTF.C.Tuple

/-! Totality and atomic transfer on the actual map witnessing eligibility.
The two graph presentations use different pair tests, bridged by the
same entry conversion for all coordinates. -/
namespace LTF.UG2.RegularMap
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.U1.Geometry (valid)
open LTF.U1.Junk (clearSlots)
open Descent (edge)
open EntryCanon (query)
open Height (D)
set_option maxRecDepth 16384

private def align {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (h : FastAlpha.agrees (max p.bound q.bound) p q) : Seq Γ q :=
  (Seq.mp.liftTree (FastAlpha.convert (max p.bound q.bound) p q h)).mp d

private def entries : Tree (all 21 (all 22 (iff (query 73 21 22) (edge 73 21 22)))) := by
  have h : Seq [] (all 20 (all 21 (all 22 (iff (query 20 21 22) (edge 20 21 22))))) :=
    ⟨.generalize 20 (.generalize 21 (.generalize 22 EntryCanon.canonical))⟩
  exact (h.inst 73 (by decide +kernel)).proof

private def point := conj (query 73 82 85) (all 86 (imp (query 73 82 86) (eq 85 86)))
private def main := all 82 (imp (mem 82 D) (ex 85 (conj (mem 82 D)
  (conj (edge 73 82 85) (all 18 (imp (edge 73 82 18) (eq 18 85)))))))

private def values : Rule (Coordinate.total 73 D) main := by
  let Γ := [point,mem 82 D,Coordinate.total 73 D]
  have h : Seq [Coordinate.total 73 D] (all 82 (imp (mem 82 D) (ex 85 point))) :=
    align (Seq.top : Seq [Coordinate.total 73 D] (Coordinate.total 73 D)) (by decide +kernel)
  have w : Seq Γ point := Seq.top
  have a : Seq Γ (iff (query 73 82 85) (edge 73 82 85)) :=
    ((Seq.mp.liftTree entries).inst 82 (by decide +kernel)).inst 85 (by decide +kernel)
  have b : Seq Γ (iff (query 73 82 86) (edge 73 82 86)) :=
    ((Seq.mp.liftTree entries).inst 82 (by decide +kernel)).inst 86 (by decide +kernel)
  have u : Seq Γ (all 86 (imp (edge 73 82 86) (eq 86 85))) := by
    apply Seq.gen 86 _ (clearSlots (by decide +kernel))
    apply Seq.intro
    have e := w.second.spec.weak.mp (b.second.weak.mp Seq.top)
    exact ((Seq.ax (.classic (eq 86 86) (eq 86 85))).mp
      ((Seq.ax (.eqChange 85 86 (neg (eq 86 85)) rfl)).mp e)).mp (Seq.ax (.refl 86))
  have r : Seq Γ (all 18 (imp (edge 73 82 18) (eq 18 85))) := align u (by decide +kernel)
  have d : Seq [Coordinate.total 73 D] main := by
    apply Seq.gen 82 _ (clearSlots (by decide +kernel))
    apply Seq.intro
    apply Seq.obtainEx (h.spec.weak.mp Seq.top) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 85 (Seq.pair Seq.top.weak (Seq.pair (a.first.mp w.first) r))
  exact d.intro.proof

def total : Rule (valid 73 106) (all 82 (imp (mem 82 D) (ex 85 (conj (mem 82 D)
    (conj (edge 73 82 85) (all 18 (imp (edge 73 82 18) (eq 18 85)))))))) := by
  have v : Seq [valid 73 106] (valid 73 106) := Seq.top
  have h : Seq [valid 73 106] (Coordinate.total 73 D) :=
    align v.second.second.second.first.first.first.second (by decide +kernel)
  exact ((Seq.mp.liftTree values).mp h).intro.proof

private def source := ((OpenB.elementary.change 5 73).change 3 30).change 4 107
private def target := CriticalMove.members.change 5 73
private def embedding := OpenB.read (B.EmbeddingFormula.elementary (73 : Fin 120) 30 107)

private def renameMap : Rule embedding source := Canonical.verified embedding source (by decide +kernel) (by decide +kernel) (by decide +kernel)

def elementary : Rule (valid 73 106) (((OpenB.elementary.change 5 73).change 3 D).change 4 107) := by
  have v : Seq [valid 73 106] (valid 73 106) := Seq.top
  exact ((Seq.mp.liftTree renameMap).mp v.second.second.second.first).intro.proof

private def atomic : Rule (valid 73 106) target := by
  have e : Seq [valid 73 106] source := (Seq.mp.liftTree elementary).mp Seq.top
  have m : Seq [valid 73 106] (imp source target) :=
    (((Seq.mp.liftTree (Tree.generalize 5 (Tree.generalize 3 (Tree.generalize 4
      MemberTest.members)))).inst 73 (by decide +kernel)).inst 30 (by decide +kernel)).inst 107 (by decide +kernel)
  exact (m.mp e).intro.proof

private def transport := all 62 (all 61 (all 66 (all 70
  (imp (edge 73 62 66) (imp (edge 73 61 70) (imp (mem 62 61) (mem 66 70)))))))

private def forward : Rule target transport := by
  have a : Seq [target] target := Seq.top
  have m : Seq [target] (imp (conj (query 73 62 66) (query 73 61 70))
      (iff (mem 62 61) (mem 66 70))) :=
    (((a.inst 62 (by decide +kernel)).inst 61 (by decide +kernel)).inst 66 (by decide +kernel)).inst 70 (by decide +kernel)
  have u : Seq [target] (iff (query 73 62 66) (edge 73 62 66)) :=
    ((Seq.mp.liftTree entries).inst 62 (by decide +kernel)).inst 66 (by decide +kernel)
  have v : Seq [target] (iff (query 73 61 70) (edge 73 61 70)) :=
    ((Seq.mp.liftTree entries).inst 61 (by decide +kernel)).inst 70 (by decide +kernel)
  have d : Seq [target] transport := by
    apply Seq.gen 62 _ (clearSlots (by decide +kernel))
    apply Seq.gen 61 _ (clearSlots (by decide +kernel))
    apply Seq.gen 66 _ (clearSlots (by decide +kernel))
    apply Seq.gen 70 _ (clearSlots (by decide +kernel))
    apply Seq.intro
    apply Seq.intro
    exact (m.weak.weak.mp (Seq.pair (u.second.weak.weak.mp Seq.top.weak)
      (v.second.weak.weak.mp Seq.top))).first
  exact d.intro.proof

def members : Rule (valid 73 106) (all 62 (all 61 (all 66 (all 70 (imp (edge 73 62 66)
    (imp (edge 73 61 70) (imp (mem 62 61) (mem 66 70)))))))) :=
  U1.cut atomic forward


private def types := all 62 (all 66 (imp (edge 73 62 66) (conj (mem 62 D) (mem 66 107))))

private def typedMap : Rule (Tuple.maps 73 D 107) types := by
  let p := Tuple.maps 73 D 107
  have m : Seq [p] p := Seq.top
  have t := Tree.generalize 30 (Tree.generalize 33 (Tree.generalize 34
    (Tree.generalize 31 (Tree.generalize 32 Tuple.domain))))
  have h : Seq [p] (imp p (imp (query 73 62 66) (mem 62 D))) :=
    (((((Seq.mp.liftTree t).inst 73 (by decide +kernel)).inst D (by decide +kernel)).inst
      107 (by decide +kernel)).inst 62 (by decide +kernel)).inst 66 (by decide +kernel)
  have a : Seq [p] (imp (query 73 62 66) (mem 66 107)) :=
    (m.second.inst 62 (by decide +kernel)).inst 66 (by decide +kernel)
  have b : Seq [p] (iff (query 73 62 66) (edge 73 62 66)) :=
    ((Seq.mp.liftTree entries).inst 62 (by decide +kernel)).inst 66 (by decide +kernel)
  have z := b.second.weak.mp Seq.top
  have d := Seq.pair ((h.mp m).weak.mp z) (a.weak.mp z)
  exact (Seq.gen 62 (Seq.gen 66 d.intro (clearSlots (by decide +kernel)))
    (clearSlots (by decide +kernel))).intro.proof

def typed : Rule (valid 73 106) (all 62 (all 66
    (imp (edge 73 62 66) (conj (mem 62 D) (mem 66 107))))) := by
  have v : Seq [valid 73 106] (valid 73 106) := Seq.top
  have h : Seq [valid 73 106] (Tuple.maps 73 D 107) :=
    align v.second.second.second.first.first (by decide +kernel)
  exact ((Seq.mp.liftTree typedMap).mp h).intro.proof

end LTF.UG2.RegularMap
