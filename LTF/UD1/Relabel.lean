import LTF.UD1.CellRead
import LTF.UD1.AddOne
import LTF.UD1.Inst
import LTF.UD1.PackingPrefix

/-! Identify the radix and the row-major address seen inside the
previous lookup with the radix and address of the prefix extension.
The old power witness is reused, without recomputing its value. -/
namespace LTF.UD1.Earlier
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open PackingPrefix (address)
open CellRead (add mul pow observation rawFrame)
open Statement (inductiveAtZero)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def baseSameInputs := conj addLaw
  (conj (add 70 90 91) (add 70 90 134))

private def baseSame : Rule baseSameInputs (eq 91 134) := by
  let H := baseSameInputs
  have h : Seq [H] H := Seq.top
  let v := conj (nat 142) (conj (add 70 90 142)
    (all 143 (imp (add 70 90 143) (eq 142 143))))
  have t : Seq [H] (imp (conj (nat 70) (nat 90)) (ex 142 v)) :=
    Inst.atPair h.first 70 90 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have a := h.second.first
  have d : Seq [H] (eq 91 134) := by
    apply Seq.obtainEx (t.mp (Seq.pair a.first a.second.first)) _
      (fresh (by decide +kernel)) (by decide)
    have b : Seq [v,H] v := Seq.top
    have u : Seq [v,H] (imp (add 70 90 91) (eq 142 91)) :=
      Inst.atName b.second.second 91 (by decide +kernel) (by decide +kernel)
    have r : Seq [v,H] (imp (add 70 90 134) (eq 142 134)) :=
      Inst.atName b.second.second 134 (by decide +kernel) (by decide +kernel)
    exact eqMove (u.mp h.second.first.weak) (r.mp h.second.second.weak) rfl
  exact d.intro.proof

private def offsetSameInputs := conj mulLaw
  (conj (mul 70 120 92) (mul 70 120 127))

private def offsetSame : Rule offsetSameInputs (eq 92 127) := by
  let H := offsetSameInputs
  have h : Seq [H] H := Seq.top
  let v := conj (nat 142) (conj (mul 70 120 142)
    (all 143 (imp (mul 70 120 143) (eq 142 143))))
  have t : Seq [H] (imp (conj (nat 70) (nat 120)) (ex 142 v)) :=
    Inst.atPair h.first 70 120 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have a := h.second.first
  have d : Seq [H] (eq 92 127) := by
    apply Seq.obtainEx (t.mp (Seq.pair a.first a.second.first)) _
      (fresh (by decide +kernel)) (by decide)
    have b : Seq [v,H] v := Seq.top
    have u : Seq [v,H] (imp (mul 70 120 92) (eq 142 92)) :=
      Inst.atName b.second.second 92 (by decide +kernel) (by decide +kernel)
    have r : Seq [v,H] (imp (mul 70 120 127) (eq 142 127)) :=
      Inst.atName b.second.second 127 (by decide +kernel) (by decide +kernel)
    exact eqMove (u.mp h.second.first.weak) (r.mp h.second.second.weak) rfl
  exact d.intro.proof

private def indexSameInputs := conj addLaw
  (conj (add 121 127 93) (add 121 127 128))

private def indexSame : Rule indexSameInputs (eq 93 128) := by
  let H := indexSameInputs
  have h : Seq [H] H := Seq.top
  let v := conj (nat 142) (conj (add 121 127 142)
    (all 143 (imp (add 121 127 143) (eq 142 143))))
  have t : Seq [H] (imp (conj (nat 121) (nat 127)) (ex 142 v)) :=
    Inst.atPair h.first 121 127 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have a := h.second.first
  have d : Seq [H] (eq 93 128) := by
    apply Seq.obtainEx (t.mp (Seq.pair a.first a.second.first)) _
      (fresh (by decide +kernel)) (by decide)
    have b : Seq [v,H] v := Seq.top
    have u : Seq [v,H] (imp (add 121 127 93) (eq 142 93)) :=
      Inst.atName b.second.second 93 (by decide +kernel) (by decide +kernel)
    have r : Seq [v,H] (imp (add 121 127 128) (eq 142 128)) :=
      Inst.atName b.second.second 128 (by decide +kernel) (by decide +kernel)
    exact eqMove (u.mp h.second.first.weak) (r.mp h.second.second.weak) rfl
  exact d.intro.proof

private def identify := conj laws (conj (succAt 70 134) (conj address rawFrame))

private def base : Rule identify (eq 91 134) := by
  have h : Seq [identify] identify := Seq.top
  have r := h.second.second.second.first
  have v : Seq [identify] (imp addLaw
      (imp (nat 70) (imp (GraphForm.unitAt 90) (iff (add 70 90 134) (succAt 70 134))))) :=
    Inst.atName (Seq.mp.liftTree (Tree.generalize 124 AddOne.atSize)) 90
      (by decide +kernel) (by decide +kernel)
  have q := (((v.mp h.first.first).mp r.second.first).mp r.first).second.mp h.second.first
  exact ((Seq.mp.liftTree baseSame).mp (Seq.pair h.first.first (Seq.pair r.second q))).intro.proof

private def position : Rule identify (eq 93 128) := by
  have h : Seq [identify] identify := Seq.top
  have p := h.second.second.second.second.first
  have d : Seq [identify] (eq 93 128) := by
    apply Seq.obtainEx h.second.second.first _ (fresh (by decide +kernel)) (by decide)
    let H := conj (mul 70 120 127) (add 121 127 128)
    have b : Seq [H,identify] H := Seq.top
    have e := (Seq.mp.liftTree offsetSame).mp
      (Seq.pair h.first.second.first.weak (Seq.pair p.first.weak b.first))
    have t : Seq [H,identify] (add 121 127 93) :=
      Inst.substitute e p.second.weak (by decide +kernel) (by decide +kernel)
    exact (Seq.mp.liftTree indexSame).mp (Seq.pair h.first.first.weak (Seq.pair t b.second))
  exact d.intro.proof

def side := conj laws (conj (succAt 70 134) address)

def oldAt (j : Fin 160) := conj (mul 134 110 95) (conj (add 122 95 126)
  (conj (mul j 126 96) (add 129 96 2)))
def seen (j : Fin 160) := conj (inductiveAtZero.change 0 129)
  (conj (pow 134 128 j) (conj (mem 122 134) (conj (mem 129 j) (oldAt j))))

private def power : Rule identify (pow 134 128 94) := by
  have h : Seq [identify] identify := Seq.top
  have b := (Seq.mp.liftTree base).mp h
  have i := (Seq.mp.liftTree position).mp h
  have t : Seq [identify] (pow 134 93 94) :=
    Inst.substitute b h.second.second.second.second.second (by decide +kernel) (by decide +kernel)
  exact (Inst.substitute (q:=pow 134 128 94) i t (by decide +kernel) (by decide +kernel)).intro.proof

private def keep : Rule (conj observation side) (seen 94) := by
  let H := conj observation side
  have h : Seq [H] H := Seq.top
  have a : Seq [H] identify := Seq.pair h.second.first (Seq.pair h.second.second.first
    (Seq.pair h.second.second.second h.first.first))
  have t := (Seq.mp.liftTree power).mp a
  have e := (Seq.mp.liftTree base).mp a
  have u := h.first.second.second
  have d : Seq [H] (mem 122 134) := eqMove e u.first rfl
  have w := u.second.second
  have m : Seq [H] (mul 134 110 95) :=
    Inst.substitute e w.second.first (by decide +kernel) (by decide +kernel)
  have v : Seq [H] (oldAt 94) := Seq.pair m (Seq.pair w.second.second w.first)
  exact (Seq.pair h.first.second.first
    (Seq.pair t (Seq.pair d (Seq.pair u.second.first v)))).intro.proof

def relabel : Rule (conj observation side) (ex 131 (seen 131)) := by
  let H := conj observation side
  have h : Seq [H] (seen 94) := ⟨keep⟩
  have d : Seq [H] (ex 131 (seen 131)) := by
    apply Seq.deny h.weak
    have n : Seq [all 131 (neg (seen 131)),H] (all 131 (neg (seen 131))) := Seq.top
    exact Inst.atName n 94 (by decide +kernel) (by decide +kernel)
  exact d.intro.proof

#print axioms relabel

end LTF.UD1.Earlier
