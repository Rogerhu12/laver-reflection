import LTF.C.Admission

/-! The identity and the restricted generator both admit extensions at
height eta. Their visible traces therefore belong to the carrier. -/
namespace LTF.C.Hilbert.C2.Geometry.Admission
open Formula
open Descent (edge I)
open Stage (g elt)
open Height (D pool describes tests cell clean inSquare memberOfValue)
open IdentityDiagonal (rankData)
set_option maxRecDepth 8192

private theorem free {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def seedId := conj rankData identity
private def movedId := conj (mem 101 100) (neg (edge 92 101 101))
private def cutAt := imp (neg (mem 100 27)) (eq 100 27)
private def impossible : Rule seedId (escapes 92) := by
  let Γ := [movedId,cutAt,seedId]
  have h : Seq Γ seedId := Seq.top.weak.weak
  have b : Seq Γ cutAt := Seq.top.weak
  have p : Seq Γ movedId := Seq.top
  have t := ((Seq.mp.liftTree RankStages.orderProof).mp h.first).first
  have u : Seq Γ (imp (mem 100 27) (all 2 (imp (mem 2 100) (mem 2 27)))) := t.inst 100 (by decide)
  have m : Seq (mem 100 27::Γ) (mem 101 27) :=
    ((u.weak.mp Seq.top).inst 101 (by decide)).mp p.first.weak
  have v : Seq (neg (mem 101 27)::Γ) (neg (mem 100 27)) :=
    Seq.deny (m.intro.weak.weak.mp Seq.top) Seq.top.weak
  have k : Seq Γ (mem 101 27) := Seq.raa (eqMove (b.weak.mp v) p.first.weak (by decide)) Seq.top
  have l : Seq Γ (imp (mem 101 27) (mem 101 D)) :=
    ((Seq.mp.liftTree IdentityDiagonal.level).mp h.first).inst 101 (by decide)
  have z : Seq Γ (imp (mem 101 D) (edge 92 101 101)) := h.second.second.inst 101 (by decide)
  let goal := ex 102 (ex 103 (conj (mem 102 100) (conj (edge 92 102 103) (neg (mem 103 100)))))
  have d : Seq Γ goal := Seq.boom (z.mp (l.mp k)) p.second
  exact (Seq.gen 100 (Height.unpack [101] d (by decide +kernel)).intro.intro (free (by decide +kernel))).intro.proof

private def available := all 115 (imp mapCase (admitted 115))
private def atBoth : Rule carrierData available := by
  have h : Seq [carrierData] basis := ⟨fromCarrier⟩
  exact (Seq.gen 115 ((Seq.mp.liftTree extend).mp h) (free (by decide +kernel))).intro.proof

private def one := imp (conj inclusion (escapes 92)) (admitted 92)
private def two := imp (conj elementarity (escapes 53)) (admitted 53)
private def applyAt (i : Nat) := (imp mapCase (admitted 115)).change 115 i
private theorem convertId : FastAlpha.agrees 256 (applyAt 92) one := by decide +kernel
private theorem convertGen : FastAlpha.agrees 256 (applyAt 53) two := by decide +kernel

def both : Rule carrierData (conj (admitted 92) (admitted 53)) := by
  have h : Seq [carrierData] carrierData := Seq.top
  have a : Seq [carrierData] available := ⟨atBoth⟩
  have frameH : Seq [carrierData] frame := h.first.first
  have u := (Seq.mp.liftTree (FastAlpha.convert 256 (applyAt 92) one convertId)).mp
    (a.inst 92 (by decide +kernel))
  have v := (Seq.mp.liftTree (FastAlpha.convert 256 (applyAt 53) two convertGen)).mp
    (a.inst 53 (by decide +kernel))
  have t := (Seq.mp.liftTree impossible).mp (Seq.pair ((Seq.mp.liftTree rank).mp h) frameH.first.second.first)
  exact (Seq.pair (u.mp (Seq.pair frameH.second.first t)) (v.mp frameH.second.second)).intro.proof

private def values : Rule (agrees 114 115) (imp (mem 15 D)
    (iff (memberOfValue 114) (memberOfValue 115))) := by
  let Γ := [mem 15 D,agrees 114 115]
  have a : Seq Γ (agrees 114 115) := Seq.top.weak
  have d : Seq Γ (iff (edge 114 15 18) (edge 115 15 18)) :=
    ((a.inst 15 (by decide)).mp Seq.top).inst 18 (by decide)
  have f : Seq (memberOfValue 114::Γ) (memberOfValue 115) := by
    apply Seq.obtainEx Seq.top _ (free (by decide)) (by decide)
    exact Seq.witness 18 (Seq.pair (d.first.weak.weak.mp Seq.top.first) Seq.top.second)
  have b : Seq (memberOfValue 115::Γ) (memberOfValue 114) := by
    apply Seq.obtainEx Seq.top _ (free (by decide)) (by decide)
    exact Seq.witness 18 (Seq.pair (d.second.weak.weak.mp Seq.top.first) Seq.top.second)
  exact (Seq.pair f.intro b.intro).intro.intro.proof

private def liftTrace : Rule (agrees 114 115) (imp (describes D 116 115) (describes D 116 114)) := by
  let Γ := [inSquare D,describes D 116 115,agrees 114 115]
  have c : Seq Γ (inSquare D) := Seq.top
  have a : Seq Γ (agrees 114 115) := Seq.top.weak.weak
  have f : Seq Γ (describes D 116 115) := Seq.top.weak
  have e := f.spec.spec.mp c
  have b := ((Seq.mp.liftTree values).mp a).mp c.first
  have d := Seq.pair (Seq.intro (b.second.weak.mp (e.first.weak.mp Seq.top)))
    (Seq.intro (e.second.weak.mp (b.first.weak.mp Seq.top)))
  have v := Seq.gen 16 d.intro (free (by decide))
  exact (Seq.gen 15 v (free (by decide))).intro.intro.proof

def member : Rule traces (imp (admitted 115)
    (imp (conj (clean 116) (describes D 116 115)) (elt 116))) := by
  let Γ := [conj (clean 116) (describes D 116 115),admitted 115,traces]
  have h : Seq Γ traces := Seq.top.weak.weak
  have m : Seq Γ (admitted 115) := Seq.top.weak
  have t : Seq Γ (conj (clean 116) (describes D 116 115)) := Seq.top
  let r := Tree.generalize 3 (Tree.generalize Height.F ColumnProof.carried)
  have u : Seq Γ (imp traces (imp (conj (clean 116)
      (conj (mem 114 pool) (describes D 116 114))) (elt 116))) :=
    ((Seq.mp.liftTree r).inst 116 (by decide)).inst 114 (by decide)
  have d : Seq Γ (elt 116) := by
    apply Seq.obtainEx m _ (free (by decide)) (by decide)
    have y : Seq (conj (mem 114 pool) (agrees 114 115)::Γ) (conj (mem 114 pool) (agrees 114 115)) := Seq.top
    have p := ((Seq.mp.liftTree liftTrace).mp y.second).mp t.second.weak
    exact (u.weak.mp h.weak).mp (Seq.pair t.first.weak (Seq.pair y.first p))
  exact d.intro.intro.intro.proof

end LTF.C.Hilbert.C2.Geometry.Admission

namespace LTF.C.Hilbert.C2.Geometry
open Formula
open Stage (elt g)
open Descent (I)
open Admission (admitted)

def carrierEnds : Rule carrierData (conj (elt I) (elt g)) := by
  have c : Seq [carrierData] carrierData := Seq.top
  have p := (Seq.mp.liftTree Admission.both).mp c
  have z : Seq [carrierData] generators := c.second.second.second.second
  let f := Tree.generalize 115 (Tree.generalize 116 Admission.member)
  have u : Seq [carrierData] (imp traces (imp (admitted 92)
      (imp (conj (Height.clean I) (Height.describes Height.D I 92)) (elt I)))) :=
    ((Seq.mp.liftTree f).inst 92 (by decide)).inst I (by decide)
  have v : Seq [carrierData] (imp traces (imp (admitted 53)
      (imp (conj (Height.clean g) (Height.describes Height.D g 53)) (elt g)))) :=
    ((Seq.mp.liftTree f).inst 53 (by decide)).inst g (by decide)
  exact (Seq.pair (((u.mp c.second.first).mp p.first).mp z.first)
    (((v.mp c.second.first).mp p.second).mp z.second)).intro.proof

def unit : Rule carrierData (elt I) := by
  have c : Seq [carrierData] (conj (elt I) (elt g)) := ⟨carrierEnds⟩
  exact c.first.intro.proof
def generator : Rule carrierData (elt g) := by
  have c : Seq [carrierData] (conj (elt I) (elt g)) := ⟨carrierEnds⟩
  exact c.second.intro.proof

#check carrierEnds
#print axioms carrierEnds
end LTF.C.Hilbert.C2.Geometry
