import LTF.UD1.Canonical
import LTF.UD1.StepCell

namespace LTF.UD1.StepValue
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.C.Hilbert.Readout
open OpenB (read)
open View
private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def input := conj packed (mem 120 70)
def candidate := ex 124 (ex 125 (ex 126 facts))

def choose : Rule input candidate := by
  have h : Seq [input] input := Seq.top
  have v := (Seq.mp.liftTree sizeFacts).mp h.first
  have g : Seq [input] (imp (naturalAt 70) (down 70)) :=
    (Seq.mp.liftTree membersNatural).inst 70 (by decide +kernel)
  have x := (g.mp (Alpha.convert v.first (by decide +kernel))).spec.mp h.second
  have y : Seq [input] (nat 120) := Alpha.convert x (by decide +kernel)
  have t : Seq [input] (imp (naturalAt 120) (ex 5 (succAt 120 5))) :=
    (Seq.mp.liftTree (Tree.generalize 0 Orbit.successorExists)).inst 120 (by decide +kernel)
  have u : Seq [input] (ex 126 (succAt 120 126)) := Alpha.convert (t.mp x) (by decide +kernel)
  have w : Seq [input] (ex 125 zero) := Alpha.convert (Seq.ax .empty) (by decide +kernel)
  have d : Seq [input] candidate := by
    apply Seq.obtainEx (Seq.mp.liftTree AddOne.oneExists) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx w.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx u.weak.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ := [succAt 120 126,zero,one,input]
    have s : Seq Γ (succAt 120 126) := Seq.top
    have a : Seq Γ one := Seq.top.weak.weak
    have f := ((Seq.mp.liftTree AddOne.atRow).mp h.first.first.second.first).mp y
    have k := (f.weak.weak.weak.mp a).second.mp s
    have z : Seq Γ given := Seq.pair v.weak.weak.weak
      (Seq.pair a (Seq.pair Seq.top.weak (Seq.pair s k)))
    exact Seq.witness 124 (Seq.witness 125 (Seq.witness 126
      (Seq.pair h.second.weak.weak.weak (Seq.pair h.first.weak.weak.weak z))))
  exact d.intro.proof

def close : Rule candidate branches :=
  forgetOne 124 (by decide +kernel) (forgetOne 125 (by decide +kernel) (forgetOne 126 (by decide +kernel) asTerms))

def translated : Rule packed (universal 120 branches) := by
  have h : Seq [mem 120 70,packed] packed := Seq.top.weak
  have t := (Seq.mp.liftTree (cut choose close)).mp (Seq.pair h Seq.top)
  have u : Rule packed (every 120 branches) := (Seq.gen 120 t.intro (fresh (by decide +kernel))).intro.proof
  exact withData u (strengthen sizeFacts
    (underUniversal 120 (by decide +kernel) read120 (same branches)))

private theorem leftHeight : Canonical.height (universal 120 branches) ≤ 300 := by decide +kernel

private theorem rightHeight : Canonical.height Witness.generator ≤ 300 := by decide +kernel

private theorem leftBound : (universal 120 branches).bound ≤ 300 := by decide +kernel

private theorem rightBound : Witness.generator.bound ≤ 300 := by decide +kernel

private theorem sameNames : Canonical.norm id 300 (universal 120 branches) = Canonical.norm id 300 Witness.generator := by decide +kernel

def generator : Rule packed Witness.generator :=
  cut translated (Canonical.convert _ _ leftHeight rightHeight leftBound rightBound sameNames)

#print axioms choose
#print axioms generator
end LTF.UD1.StepValue
