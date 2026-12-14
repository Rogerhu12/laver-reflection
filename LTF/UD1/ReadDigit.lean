import LTF.UD1.CellBlock
import LTF.UD1.CellTwin

/-! D09. Both levels of the same two accepted queries are now
presented to the unique-quotient proof. The outer dividend is the
original code. The equality of outer quotients is discharged inside
Nested, prior to the comparison of the two proposed digits. -/
namespace LTF.UD1.ReadDigit
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open CellBlock (datum)
open CellSplit (observed)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def outerPair := conj (datum 94 126 161 2 96) (datum 94 127 147 2 98)
private def innerPair := conj (datum 91 160 122 126 95) (datum 91 146 123 127 97)

private def outerContext := [eq 147 134,eq 127 133,eq 2 132,
  eq 161 131,eq 126 130,eq 94 140,outerPair]

private def outerData : Seq outerContext Nested.outerAt := by
  have d : Seq outerContext outerPair := Seq.top.weak.weak.weak.weak.weak.weak
  have b : Seq outerContext (eq 94 140) := Seq.top.weak.weak.weak.weak.weak
  have q : Seq outerContext (eq 126 130) := Seq.top.weak.weak.weak.weak
  have r : Seq outerContext (eq 161 131) := Seq.top.weak.weak.weak
  have z : Seq outerContext (eq 2 132) := Seq.top.weak.weak
  have u : Seq outerContext (eq 127 133) := Seq.top.weak
  have v : Seq outerContext (eq 147 134) := Seq.top
  have x : Seq outerContext (CellBlock.input 94 126 161 2 96 130 131 132) :=
    Seq.pair d.first (Seq.pair b (Seq.pair q (Seq.pair r z)))
  have y : Seq outerContext (CellBlock.input 94 127 147 2 98 133 134 132) :=
    Seq.pair d.second (Seq.pair b (Seq.pair u (Seq.pair v z)))
  have p := (Seq.mp.liftTree (CellBlock.view (b := 94) (q := 126) (r := 161)
    (z := 2) (p := 96) 130 131 132 (by unfold CellBlock.names CellBlock.remote; decide))).mp x
  have t := (Seq.mp.liftTree (CellBlock.view (b := 94) (q := 127) (r := 147)
    (z := 2) (p := 98) 133 134 132 (by unfold CellBlock.names CellBlock.remote; decide))).mp y
  exact Seq.pair (Edge.flip q) (Seq.pair (Edge.flip u) (Seq.pair p t))

private def outer : Rule outerPair Nested.outer := by
  have d : Seq [outerPair] Nested.outer := by
    apply Seq.obtainEx (Seq.mp.liftTree (LinkUnique.aliasAt 94 140)) _
      (fresh (by decide)) (by simp [Nested.outer,ex,occurs])
    apply Seq.obtainEx (Seq.mp.liftTree (LinkUnique.aliasAt 126 130)) _
      (fresh (by decide)) (by simp [Nested.outer,ex,occurs])
    apply Seq.obtainEx (Seq.mp.liftTree (LinkUnique.aliasAt 161 131)) _
      (fresh (by decide)) (by simp [Nested.outer,ex,occurs])
    apply Seq.obtainEx (Seq.mp.liftTree (LinkUnique.aliasAt 2 132)) _
      (fresh (by decide)) (by simp [Nested.outer,ex,occurs])
    apply Seq.obtainEx (Seq.mp.liftTree (LinkUnique.aliasAt 127 133)) _
      (fresh (by decide)) (by simp [Nested.outer,ex,occurs])
    apply Seq.obtainEx (Seq.mp.liftTree (LinkUnique.aliasAt 147 134)) _
      (fresh (by decide)) (by simp [Nested.outer,ex,occurs])
    exact Seq.witness 140 (Seq.witness 130 (Seq.witness 131 (Seq.witness 132
      (Seq.witness 133 (Seq.witness 134 outerData)))))
  exact d.intro.proof

private def innerContext := [eq 123 134,eq 146 133,
  eq 122 131,eq 160 130,eq 91 140,innerPair]

private def innerData : Seq innerContext Nested.innerAt := by
  have d : Seq innerContext innerPair := Seq.top.weak.weak.weak.weak.weak
  have b : Seq innerContext (eq 91 140) := Seq.top.weak.weak.weak.weak
  have q : Seq innerContext (eq 160 130) := Seq.top.weak.weak.weak
  have r : Seq innerContext (eq 122 131) := Seq.top.weak.weak
  have u : Seq innerContext (eq 146 133) := Seq.top.weak
  have v : Seq innerContext (eq 123 134) := Seq.top
  have x : Seq innerContext (CellBlock.input 91 160 122 126 95 130 131 126) :=
    Seq.pair d.first (Seq.pair b (Seq.pair q (Seq.pair r (Seq.ax (.refl 126)))))
  have y : Seq innerContext (CellBlock.input 91 146 123 127 97 133 134 127) :=
    Seq.pair d.second (Seq.pair b (Seq.pair u (Seq.pair v (Seq.ax (.refl 127)))))
  have p := (Seq.mp.liftTree (CellBlock.view (b := 91) (q := 160) (r := 122)
    (z := 126) (p := 95) 130 131 126 (by unfold CellBlock.names CellBlock.remote; decide))).mp x
  have t := (Seq.mp.liftTree (CellBlock.view (b := 91) (q := 146) (r := 123)
    (z := 127) (p := 97) 133 134 127 (by unfold CellBlock.names CellBlock.remote; decide))).mp y
  exact Seq.pair (Edge.flip r) (Seq.pair (Edge.flip v) (Seq.pair p t))

private def inner : Rule innerPair Nested.inner := by
  have d : Seq [innerPair] Nested.inner := by
    apply Seq.obtainEx (Seq.mp.liftTree (LinkUnique.aliasAt 91 140)) _
      (fresh (by decide)) (by simp [Nested.inner,ex,occurs])
    apply Seq.obtainEx (Seq.mp.liftTree (LinkUnique.aliasAt 160 130)) _
      (fresh (by decide)) (by simp [Nested.inner,ex,occurs])
    apply Seq.obtainEx (Seq.mp.liftTree (LinkUnique.aliasAt 122 131)) _
      (fresh (by decide)) (by simp [Nested.inner,ex,occurs])
    apply Seq.obtainEx (Seq.mp.liftTree (LinkUnique.aliasAt 146 133)) _
      (fresh (by decide)) (by simp [Nested.inner,ex,occurs])
    apply Seq.obtainEx (Seq.mp.liftTree (LinkUnique.aliasAt 123 134)) _
      (fresh (by decide)) (by simp [Nested.inner,ex,occurs])
    exact Seq.witness 140 (Seq.witness 130 (Seq.witness 131
      (Seq.witness 133 (Seq.witness 134 innerData))))
  exact d.intro.proof

private def two := conj (observed 122 160 161 126 96 95) (observed 123 146 147 127 98 97)

private def together : Rule two Nested.dataAt := by
  have h : Seq [two] two := Seq.top
  have x := h.first
  have y := h.second
  have a : Seq [two] outerPair :=
    Seq.pair (Seq.pair x.second.first x.second.second.first)
      (Seq.pair y.second.first y.second.second.first)
  have b : Seq [two] innerPair :=
    Seq.pair (Seq.pair x.first x.second.second.second)
      (Seq.pair y.first y.second.second.second)
  have z := Seq.pair ((Seq.mp.liftTree outer).mp a) ((Seq.mp.liftTree inner).mp b)
  exact (Seq.witness 126 (Seq.witness 127 z)).intro.proof

private def swap {a b c : Formula} (d : Rule (conj a b) c) : Rule (conj b a) c := by
  have h : Seq [conj b a] (conj b a) := Seq.top
  exact ((Seq.mp.liftTree d).mp (Seq.pair h.second h.first)).intro.proof

def present : Rule CellTwin.outputs Nested.dataAt := by
  apply Edge.bind 96 (by decide) (by decide +kernel)
  apply Edge.bind 126 (by decide) (by decide +kernel)
  apply Edge.bind 95 (by decide) (by decide +kernel)
  apply swap
  apply Edge.bind 98 (by decide) (by decide +kernel)
  apply Edge.bind 127 (by decide) (by decide +kernel)
  apply Edge.bind 97 (by decide) (by decide +kernel)
  exact swap together

def uniqueDigit : Rule packed decode := CellTwin.uniqueDigit present

#print axioms present
#print axioms uniqueDigit

end LTF.UD1.ReadDigit
