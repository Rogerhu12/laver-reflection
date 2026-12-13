import LTF.UD1.BoundView
import LTF.UD1.AddOne

/-! Evaluate a+1 at the chosen successor. The reverse observation
applies to every graph accepting an output for that term. -/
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

def G (a b z : Nat) := read (B.ArithGraph.addition (slot a) (slot b) (slot z))
def fields (z : Nat) := conj (eq 120 150) (conj (lit 1 151) (G 150 151 z))
def term (z : Nat) := ex 150 (ex 151 (fields z))
def given := conj sizeHyp (conj one (conj zero
  (conj (succAt 120 126) (AddOne.add 120 126))))

def up : Rule (AddOne.add 120 126) (G 120 124 126) :=
  Alpha.sound 300 _ _ (by decide +kernel)

def downGraph : Rule (G 120 124 146) (AddOne.add 120 146) :=
  Alpha.sound 300 _ _ (by decide +kernel)

def chosen : Rule given (term 126) := by
  have h : Seq [given] given := Seq.top
  have a := (Seq.mp.liftTree up).mp h.second.second.second.second
  let p := conj (eq 120 120) (conj (lit 1 151) (G 120 151 126))
  have u : Seq [given] (ex 151 p) := by
    apply Seq.deny (Seq.pair (Seq.ax (.refl 120)) (Seq.pair h.second.first a)).weak
    let k := all 151 (neg p)
    exact recast ((Seq.top : Seq [k,given] k).inst 124 (by decide +kernel)) (by decide +kernel)
  have v : Seq [given] (term 126) := by
    apply Seq.deny u.weak
    let k := all 150 (neg (ex 151 (fields 126)))
    exact recast ((Seq.top : Seq [k,given] k).inst 120 (by decide +kernel)) (by decide +kernel)
  exact v.intro.proof

def compare : Map given (term 146) (eq 146 126) := by
  let Γ := [fields 146,ex 151 (fields 146),term 146,given]
  have t : Seq Γ given := Seq.top.weak.weak.weak
  have a : Seq Γ (fields 146) := Seq.top
  have o : Seq Γ (imp (lit 1 151) (imp one (eq 151 124))) :=
    ((Seq.mp.liftTree AddOne.oneUnique).inst 151 (by decide +kernel)).inst 124 (by decide +kernel)
  have e := (o.mp a.second.first).mp t.second.first
  have g : Seq Γ (G 150 124 146) := recast (eqMove e a.second.second (by decide +kernel)) (by decide +kernel)
  have k : Seq Γ (G 120 124 146) := by
    have n : Seq (neg (G 120 124 146)::Γ) (neg (G 150 124 146)) :=
      recast (eqMove a.first.weak (Seq.top (p:=neg (G 120 124 146))) (by decide +kernel)) (by decide +kernel)
    exact Seq.raa g.weak n
  have s : Seq Γ (imp one (imp (AddOne.add 120 146) (succAt 120 146))) :=
    recast (((Seq.mp.liftTree (Tree.generalize 140 (Tree.generalize 142 AddOne.forward))).inst
      120 (by decide +kernel)).inst 146 (by decide +kernel)) (by decide +kernel)
  have u := (s.mp t.second.first).mp ((Seq.mp.liftTree downGraph).mp k)
  have b : Seq Γ (imp (succAt 120 146) (imp (succAt 120 126) (eq 146 126))) :=
    (((Seq.mp.liftTree (Tree.generalize 4 (Tree.generalize 8 (Tree.generalize 5
      succUnique)))).inst 120 (by decide +kernel)).inst 146 (by decide +kernel)).inst 126 (by decide +kernel)
  have d : Seq [term 146,given] (eq 146 126) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    exact (b.mp u).mp t.second.second.second.first
  exact d.intro.intro.proof

def guardAt (r : Nat → Nat → Formula) := ex 146 (ex 144
  (conj (term 146) (conj (evalAt 1 144) (r 146 144))))

def normal : Map given (guardAt mem) (mem 126 70) := by
  let p := conj (term 146) (conj (evalAt 1 144) (mem 146 144))
  have d : Seq [guardAt mem,given] (mem 126 70) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ := [p,ex 144 p,guardAt mem,given]
    have h : Seq Γ given := Seq.top.weak.weak.weak
    have a : Seq Γ p := Seq.top
    have e := ((Seq.mp.liftTree compare).mp h).mp a.first
    have f := ((Seq.mp.liftTree sizeBack).mp h.first).mp a.second.first
    have u : Seq Γ (mem 126 144) := eqMove e a.second.second rfl
    exact eqMove f u rfl
  exact d.intro.intro.proof

def wrap : Map given (guardAt eq) (eq 126 70) := by
  let p := conj (term 146) (conj (evalAt 1 144) (eq 146 144))
  have d : Seq [guardAt eq,given] (eq 126 70) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ := [p,ex 144 p,guardAt eq,given]
    have h : Seq Γ given := Seq.top.weak.weak.weak
    have a : Seq Γ p := Seq.top
    have e := ((Seq.mp.liftTree compare).mp h).mp a.first
    have f := ((Seq.mp.liftTree sizeBack).mp h.first).mp a.second.first
    have u : Seq Γ (eq 126 144) := eqMove e a.second.second rfl
    exact eqMove f u rfl
  exact d.intro.intro.proof

#print axioms chosen
#print axioms compare
end LTF.UD1.StepValue
