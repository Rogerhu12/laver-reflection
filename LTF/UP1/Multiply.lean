import LTF.UP1.ZeroLeft

/-!
# The graph of multiplication by the ordinal two

Start the accumulator at the empty set, append the original input, and
then append its double. The two transitions are respectively the zero
addition theorem and the addition graph given in the hypothesis.
-/
namespace LTF.UP1
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Append (natural state)
open OpenB (read)

namespace Multiply

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def convert {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (h : Alpha.check 160 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound _ _ _ h)).mp d

private def p := vacuous 162
private def r := read (B.ArithGraph.addition (163 : Fin 170) 123 164)
private def fromTo (x y : Nat) := all 163 (all 164 (imp (eq 163 x) (imp (eq 164 y) r)))
private def run (i z : Nat) := ex 65 (state p r 65 i z)
private def stored (i z : Nat) := ex 60 (state p r 60 i z)
private def addZero := read (B.ArithGraph.addition (120 : Fin 170) 123 123)
private def addTwice := read (B.ArithGraph.addition (123 : Fin 170) 123 111)
private def two := read (B.ArithGraph.numeral 2 (158 : Fin 160))
private def product (a : Fin 165) := read (B.ArithGraph.multiplication a 158 111)

private theorem clear : Append.Clear p r := by constructor <;> decide

private def zero : Rule (conj (vacuous 120) (natural 120)) (run 120 120) := by
  let a := conj (vacuous 120) (natural 120)
  have h : Seq [a] a := Seq.top
  have b : Seq [a] (all 162 (imp (eq 162 120) p)) := by
    apply Seq.gen 162 _ (fresh (by decide))
    apply Seq.intro
    let Γ := [neg p,eq 162 120,a]
    have x : Seq Γ (eq 162 120) := Seq.top.weak
    have n : Seq Γ (neg p) := Seq.top
    exact Seq.raa h.first.weak.weak (eqMove x n (by decide))
  let t := Tree.generalize 156 (Tree.generalize 111 (Append.base p r clear))
  have k : Seq [a] (imp (conj (vacuous 120) (conj (natural 120) (all 162 (imp (eq 162 120) p))))
      (run 120 120)) :=
    ((Seq.mp.liftTree t).inst 120 (by decide)).inst 120 (by decide)
  exact (k.mp (Seq.pair h.first (Seq.pair h.second b))).intro.proof

private def firstLink : Rule (conj (vacuous 120) (natural 123)) (fromTo 120 123) := by
  let t := Tree.generalize 156 (Tree.generalize 113 Add.zeroLeft)
  let a := conj (vacuous 120) (natural 123)
  have d : Seq [a] (imp a (read (B.ArithGraph.addition (120 : Fin 160) 123 123))) :=
    ((Seq.mp.liftTree t).inst 120 (by decide)).inst 123 (by decide)
  have k : Seq [a] addZero := convert (d.mp Seq.top) (by decide)
  let Γ := [neg r,eq 164 123,eq 163 120,a]
  have x : Seq Γ (eq 163 120) := Seq.top.weak.weak
  have y : Seq Γ (eq 164 123) := Seq.top.weak
  have n : Seq Γ (neg r) := Seq.top
  have u : Seq Γ (neg (read (B.ArithGraph.addition (120 : Fin 170) 123 164))) :=
    eqMove x n (by decide)
  have v : Seq Γ (neg addZero) := eqMove y u (by decide)
  have w := Seq.raa k.weak.weak.weak v
  have b := Seq.gen 164 w.intro.intro (fresh (by decide))
  exact (Seq.gen 163 b (fresh (by decide))).intro.proof

private def secondLink : Rule (twice 123 111) (fromTo 123 111) := by
  let a := twice 123 111
  have k : Seq [a] addTwice := convert (Seq.top : Seq [a] a) (by decide)
  let Γ := [neg r,eq 164 111,eq 163 123,a]
  have x : Seq Γ (eq 163 123) := Seq.top.weak.weak
  have y : Seq Γ (eq 164 111) := Seq.top.weak
  have n : Seq Γ (neg r) := Seq.top
  have u : Seq Γ (neg (read (B.ArithGraph.addition (123 : Fin 170) 123 164))) :=
    eqMove x n (by decide)
  have v : Seq Γ (neg addTwice) := eqMove y u (by decide)
  have w := Seq.raa k.weak.weak.weak v
  have b := Seq.gen 164 w.intro.intro (fresh (by decide))
  exact (Seq.gen 163 b (fresh (by decide))).intro.proof

private def step := Tree.generalize 156 (Tree.generalize 155 (Tree.generalize 113
  (Tree.generalize 111 (Append.append p r clear))))

private def firstStep : Tree (imp (conj (natural 120) (conj (succAt 120 121)
    (conj (natural 123) (conj (fromTo 120 123) (stored 120 120))))) (run 121 123)) := by
  have a : Seq [] (imp (conj (natural 120) (conj (succAt 120 121)
      (conj (natural 123) (conj (fromTo 120 123) (stored 120 120))))) (run 121 123)) :=
    ((((Seq.mp.liftTree step).inst 120 (by decide)).inst 121 (by decide)).inst
      120 (by decide)).inst 123 (by decide)
  exact a.proof

private def secondStep : Tree (imp (conj (natural 121) (conj (succAt 121 158)
    (conj (natural 111) (conj (fromTo 123 111) (stored 121 123))))) (run 158 111)) := by
  have a : Seq [] (imp (conj (natural 121) (conj (succAt 121 158)
      (conj (natural 111) (conj (fromTo 123 111) (stored 121 123))))) (run 158 111)) :=
    ((((Seq.mp.liftTree step).inst 121 (by decide)).inst 158 (by decide)).inst
      123 (by decide)).inst 111 (by decide)
  exact a.proof

private def keepZero : Rule (run 120 120) (stored 120 120) := by
  let a := all 60 (neg (state p r 60 120 120))
  let Γ := [a,run 120 120]
  have h : Seq Γ a := Seq.top
  have u : Seq Γ (neg (state p r 65 120 120)) := h.inst 65 (by decide)
  exact (Seq.deny (Seq.gen 65 u (fresh (by decide))) Seq.top.weak).intro.proof

private def keepFirst : Rule (run 121 123) (stored 121 123) := by
  let a := all 60 (neg (state p r 60 121 123))
  let Γ := [a,run 121 123]
  have h : Seq Γ a := Seq.top
  have u : Seq Γ (neg (state p r 65 121 123)) := h.inst 65 (by decide)
  exact (Seq.deny (Seq.gen 65 u (fresh (by decide))) Seq.top.weak).intro.proof

private def digits := conj (vacuous 120) (conj (succAt 120 121) (succAt 121 158))
private def numbers := conj (natural 120) (conj (natural 121) (natural 158))

private def digitProof : Rule two (ex 120 (ex 121 digits)) := by
  let f := neg (all 120 (imp (vacuous 120) (neg (succAt 120 121))))
  let a := all 121 (imp f (neg (succAt 121 158)))
  let b := all 120 (neg (ex 121 digits))
  have h : Seq [two] (neg a) := convert (Seq.top : Seq [two] two) (by decide)
  have d : Seq [b,two] a := by
    apply Seq.gen 121 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.deny _ (Seq.top.weak : Seq [succAt 121 158,f,b,two] f)
    apply Seq.gen 120 _ (fresh (by decide))
    apply Seq.intro
    let Γ := [succAt 120 121,vacuous 120,succAt 121 158,f,b,two]
    have v : Seq Γ b := Seq.top.weak.weak.weak.weak
    have k : Seq Γ digits := Seq.pair Seq.top.weak (Seq.pair Seq.top Seq.top.weak.weak)
    exact Seq.deny (Seq.witness 121 k) v.spec
  exact (Seq.deny d h.weak).intro.proof

private def numeralProof : Rule digits numbers := by
  have h : Seq [digits] digits := Seq.top
  have b : Seq [digits] (imp (vacuous 120) (natural 120)) :=
    (Seq.mp.liftTree Induction.natBase).inst 120 (by decide)
  have k : Seq [digits] (imp (natural 120) (all 5 (imp (succAt 120 5) (natural 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 120 (by decide)
  have l : Seq [digits] (imp (natural 121) (all 5 (imp (succAt 121 5) (natural 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 121 (by decide)
  have u : Seq [digits] (imp (succAt 120 121) (natural 121)) :=
    (k.mp (b.mp h.first)).inst 121 (by decide)
  have o := u.mp h.second.first
  have v : Seq [digits] (imp (succAt 121 158) (natural 158)) := (l.mp o).inst 158 (by decide)
  exact (Seq.pair (b.mp h.first) (Seq.pair o (v.mp h.second.second))).intro.proof

def flatten {x y z : Formula} (i : Nat) :
    Rule (ex i (conj (conj x y) z)) (ex i (conj x (conj y z))) := by
  have h : Seq [conj (conj x y) z] (conj (conj x y) z) := Seq.top
  exact Stage.liftEx i (Seq.pair h.first.first (Seq.pair h.first.second h.second)).intro.proof

private def args := conj (natural 123) (conj (natural 111) (twice 123 111))

private def construct : Rule (conj digits args) (product 123) := by
  let a := conj digits args
  have h : Seq [a] a := Seq.top
  have n := (Seq.mp.liftTree numeralProof).mp h.first
  have x := (Seq.mp.liftTree firstLink).mp (Seq.pair h.first.first h.second.first)
  have y := (Seq.mp.liftTree secondLink).mp h.second.second.second
  have z := (Seq.mp.liftTree (cut zero keepZero)).mp (Seq.pair h.first.first n.first)
  have w := (Seq.mp.liftTree firstStep).mp (Seq.pair n.first (Seq.pair h.first.second.first
    (Seq.pair h.second.first (Seq.pair x z))))
  have b := (Seq.mp.liftTree keepFirst).mp w
  have c := (Seq.mp.liftTree secondStep).mp (Seq.pair n.second.first
    (Seq.pair h.first.second.second (Seq.pair h.second.second.first (Seq.pair y b))))
  have d := (Seq.mp.liftTree (flatten 65)).mp c
  have o : Seq [a] (product 123) :=
    convert (Seq.pair h.second.first (Seq.pair n.second.second d)) (by decide)
  exact o.intro.proof

private def numeral : Rule (conj two args) (product 123) := by
  let a := conj two args
  have h : Seq [a] a := Seq.top
  have d : Seq [a] (product 123) := by
    apply Seq.obtainEx ((Seq.mp.liftTree digitProof).mp h.first) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    exact (Seq.mp.liftTree construct).mp (Seq.pair Seq.top h.second.weak.weak)
  exact d.intro.proof

def byTwo : Rule (conj two (conj (natural 113) (conj (natural 111) (twice 113 111))))
    (product 113) := by
  have u : Seq [] (imp (conj two (conj (natural 113) (conj (natural 111) (twice 113 111))))
      (product 113)) := (Seq.mp.liftTree (Tree.generalize 123 numeral)).inst 113 (by decide)
  exact u.proof

end Multiply
end LTF.UP1
