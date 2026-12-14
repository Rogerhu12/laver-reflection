import LTF.UD1.SmallTerms

/-! D10. The strict bound in packed is used without changing either
the code in 2 or the level in 1. Only local graph temporaries are hidden. -/
namespace LTF.UD1.Small
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private theorem freeScoped {i : Nat} (p : B.ArithGraph.Scoped 3) (h : 3 ≤ i) :
    (fromB p.body).occurs i = false := by
  rw [← occurs_toB,roundtrip]
  exact p.bounded i h

private theorem freeAtom {i : Nat} (h : 3 ≤ i) : Witness.smallCode.occurs i = false := by
  unfold Witness.smallCode Witness.read
  apply freeScoped
  exact h

private def inputs := conj (nat 70) (conj (pow2 1 70) addLaw)
private def record := conj (succAt 70 134) (conj fixedMul (conj fixedLimit (mem 2 136)))
private def ctx := [record,one,inputs]

private def build (a : Conversions) : Seq ctx Witness.smallCode := by
  have h : Seq ctx inputs := Seq.top.weak.weak
  have r : Seq ctx record := Seq.top
  have o : Seq ctx one := Seq.top.weak
  have u := (((Seq.mp.liftTree AddOne.atSize).mp h.second.second).mp h.first).mp o
  have e := (Seq.mp.liftTree (levelValue a)).mp h.second.first
  have b := (Seq.mp.liftTree (radixValue a)).mp (Seq.pair e (Seq.pair o (u.second.mp r.first)))
  have c := (Seq.mp.liftTree (squareValue a)).mp (Seq.pair e r.second.first)
  have t := (Seq.mp.liftTree (limitValue a)).mp (Seq.pair b (Seq.pair c r.second.second.first))
  exact (Seq.mp.liftTree introduce).mp (Seq.pair t r.second.second.second)

private def bound (a : Conversions) : Rule inputs (imp small Witness.smallCode) := by
  have t := OpenB.hide 136 (build a) (fresh (by decide)) (freeAtom (by decide))
  have u := OpenB.hide 135 t (fresh (by decide)) (freeAtom (by decide))
  have v := OpenB.hide 134 u (fresh (by decide)) (freeAtom (by decide))
  have d : Seq [small,inputs] Witness.smallCode := by
    have z : Seq [small,inputs] (ex 124 one) := Seq.mp.liftTree AddOne.oneExists
    apply Seq.obtainEx z _ (fresh (by decide)) (freeAtom (by decide))
    exact (v.intro.intro.weak.weak.mp Seq.top).mp Seq.top.weak
  exact d.intro.intro.proof

def fromConversions (a : Conversions) : Rule packed Witness.smallCode := by
  have h : Seq [packed] packed := Seq.top
  have s := h.first.first.first
  have t : Seq [packed] inputs := Seq.pair s.first.first.first.second.first.first
    (Seq.pair s.second.first.second.second h.first.second.first)
  exact (((Seq.mp.liftTree (bound a)).mp t).mp h.second.second.first).intro.proof

#print axioms fromConversions
end LTF.UD1.Small
