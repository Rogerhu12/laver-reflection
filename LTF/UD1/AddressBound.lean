import LTF.UD1.Views
import LTF.UD1.Address
import LTF.UD1.BlockUnique
import LTF.UD1.MulGap
import LTF.UD1.Seed

/-! The same finite digit address is in the square and determines
both coordinates. Both results use a single copy of the radix d in
the two products. Only the local product witness is hidden. -/
set_option maxRecDepth 8192

namespace LTF.UD1.Address
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic LTF.UD1.PackingPrefix
open OpenB (read)
open LTF.UD1.Iteration (give fresh)

private def alter {p q u v : Formula} (i j : Nat) (d : Rule p q)
    (ok : (imp p q).allowed i j = true)
    (e : p.change i j = u) (f : q.change i j = v) : Rule u v := by
  have r : Seq [] (imp (p.change i j) (q.change i j)) :=
    (Seq.mp.liftTree (Tree.generalize i d)).inst j ok
  rw [e,f] at r
  exact r.proof

private def times (x y z : Fin 160) := read (B.ArithGraph.multiplication x y z)
private def plus (x y z : Fin 160) := read (B.ArithGraph.addition x y z)
private def wide (x : Fin 160) := x.castSucc.castSucc.castSucc.castSucc.castSucc

private def line (b d a n t s i : Fin 160) :=
  conj addLaw (conj (mem b.val d.val) (conj (mem a.val n.val)
    (conj (times d a t) (conj (times d n s) (AddBlocks.add (wide b) (wide t) (wide i))))))

private def line0 : Rule (line 121 140 145 141 143 142 151) (mem 151 142) :=
  alter 139 121 MulGap.derive (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def line1 : Rule (line 121 70 145 141 143 142 151) (mem 151 142) :=
  alter 140 70 line0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def line2 : Rule (line 121 70 120 141 143 142 151) (mem 151 142) :=
  alter 145 120 line1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def line3 : Rule (line 121 70 120 70 143 142 151) (mem 151 142) :=
  alter 141 70 line2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def line4 : Rule (line 121 70 120 70 127 142 151) (mem 151 142) :=
  alter 143 127 line3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def line5 : Rule (line 121 70 120 70 127 135 151) (mem 151 135) :=
  alter 142 135 line4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def line6 : Rule (line 121 70 120 70 127 135 128) (mem 128 135) :=
  alter 151 128 line5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def raw (d a b i : Fin 160) := conj (times d a 127) (plus b 127 i)
def addr (a b i : Fin 160) := ex 127 (raw 70 a b i)

def belowArea : Rule addLaw areaBound := by
  let Γ := [address,rowCol,square,addLaw]
  have z : Seq Γ address := Seq.top
  have r : Seq Γ rowCol := Seq.top.weak
  have s : Seq Γ square := Seq.top.weak.weak
  have l : Seq Γ addLaw := Seq.top.weak.weak.weak
  have p : Seq Γ (imp (plus 121 127 128) (AddBlocks.add 121 127 128)) :=
    View.recast ((((Seq.mp.liftTree Scale.liftAdd).inst 121 (by decide +kernel)).inst 127 (by decide +kernel)).inst 128 (by decide +kernel)) (by decide +kernel)
  have h : Seq Γ (mem 128 135) := by
    apply Seq.obtainEx z _ (fresh (by decide +kernel)) (by decide +kernel)
    let Δ := raw 70 120 121 128::Γ
    have t : Seq Δ (raw 70 120 121 128) := Seq.top
    have v : Seq Δ (line 121 70 120 70 127 135 128) :=
      Seq.pair l.weak (Seq.pair r.second.weak (Seq.pair r.first.weak
        (Seq.pair t.first (Seq.pair s.weak (p.weak.mp t.second)))))
    exact (Seq.mp.liftTree line6).mp v
  have g := Seq.gen 128 h.intro (fresh (by decide +kernel))
  have t := Seq.gen 120 (Seq.gen 121 g.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact (Seq.gen 135 t.intro (fresh (by decide +kernel))).intro.proof

def bounded : Rule arithmetic areaBound := by
  have h : Seq [arithmetic] arithmetic := Seq.top
  exact ((Seq.mp.liftTree belowArea).mp h.second.first).intro.proof

def supplyFrame : Rule arithmetic frame := frameOf bounded

private def entry (d a b i : Fin 160) := conj (mem b.val d.val) (ex 127 (raw d a b i))
private def compareAt (d a b x y i : Fin 160) :=
  conj addLaw (conj (entry d a b i) (entry d x y i))

private def firstView : Rule (entry 140 130 131 132) (BlockView.first 130 131 132) := by
  let Γ := [entry 140 130 131 132]
  have h : Seq Γ (entry 140 130 131 132) := Seq.top
  have t : Seq Γ (BlockView.first 130 131 132) := by
    apply Seq.obtainEx h.second _ (fresh (by decide +kernel)) (by decide +kernel)
    let Δ := raw 140 130 131 132::Γ
    have r : Seq Δ (raw 140 130 131 132) := Seq.top
    have z : Seq Δ (imp (plus 131 127 132) (AddBlocks.add 131 127 132)) :=
      View.recast ((((Seq.mp.liftTree Scale.liftAdd).inst 131 (by decide +kernel)).inst 127 (by decide +kernel)).inst 132 (by decide +kernel)) (by decide +kernel)
    have p : Seq Δ (BlockView.observation 130 131 132 127 130 131 132) :=
      Seq.pair (Seq.ax (.refl 130)) (Seq.pair (Seq.ax (.refl 131)) (Seq.pair (Seq.ax (.refl 132))
        (Seq.pair h.first.weak (Seq.pair r.first (z.mp r.second)))))
    have a : Seq Δ (ex 143 (BlockView.observation 130 131 132 143 130 131 132)) :=
      give 127 p (by decide +kernel) (by decide +kernel)
    have b : Seq Δ (ex 151 (ex 143 (BlockView.observation 130 131 151 143 130 131 132))) :=
      give 132 a (by decide +kernel) (by decide +kernel)
    have c : Seq Δ (ex 139 (ex 151 (ex 143 (BlockView.observation 130 139 151 143 130 131 132)))) :=
      give 131 b (by decide +kernel) (by decide +kernel)
    exact give 130 c (by decide +kernel) (by decide +kernel)
  exact t.intro.proof

private def otherView : Rule (entry 140 133 134 132) (BlockView.first 133 134 132) := by
  let Γ := [entry 140 133 134 132]
  have h : Seq Γ (entry 140 133 134 132) := Seq.top
  have t : Seq Γ (BlockView.first 133 134 132) := by
    apply Seq.obtainEx h.second _ (fresh (by decide +kernel)) (by decide +kernel)
    let Δ := raw 140 133 134 132::Γ
    have r : Seq Δ (raw 140 133 134 132) := Seq.top
    have z : Seq Δ (imp (plus 134 127 132) (AddBlocks.add 134 127 132)) :=
      View.recast ((((Seq.mp.liftTree Scale.liftAdd).inst 134 (by decide +kernel)).inst 127 (by decide +kernel)).inst 132 (by decide +kernel)) (by decide +kernel)
    have p : Seq Δ (BlockView.observation 133 134 132 127 133 134 132) :=
      Seq.pair (Seq.ax (.refl 133)) (Seq.pair (Seq.ax (.refl 134)) (Seq.pair (Seq.ax (.refl 132))
        (Seq.pair h.first.weak (Seq.pair r.first (z.mp r.second)))))
    have a : Seq Δ (ex 143 (BlockView.observation 133 134 132 143 133 134 132)) :=
      give 127 p (by decide +kernel) (by decide +kernel)
    have b : Seq Δ (ex 151 (ex 143 (BlockView.observation 133 134 151 143 133 134 132))) :=
      give 132 a (by decide +kernel) (by decide +kernel)
    have c : Seq Δ (ex 139 (ex 151 (ex 143 (BlockView.observation 133 139 151 143 133 134 132)))) :=
      give 134 b (by decide +kernel) (by decide +kernel)
    exact give 133 c (by decide +kernel) (by decide +kernel)
  exact t.intro.proof

private def named : Rule (compareAt 140 130 131 133 134 132)
    (conj (eq 130 133) (eq 131 134)) := by
  let H := compareAt 140 130 131 133 134 132
  have h : Seq [H] H := Seq.top
  have w := Seq.pair ((Seq.mp.liftTree firstView).mp h.second.first)
    ((Seq.mp.liftTree otherView).mp h.second.second)
  exact ((Seq.mp.liftTree BlockUnique.derive).mp (Seq.pair h.first w)).intro.proof

private def uniq0 : Rule (compareAt 70 130 131 133 134 132)
    (conj (eq 130 133) (eq 131 134)) :=
  alter 140 70 named (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def uniq1 : Rule (compareAt 70 120 131 133 134 132)
    (conj (eq 120 133) (eq 131 134)) :=
  alter 130 120 uniq0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def uniq2 : Rule (compareAt 70 120 121 133 134 132)
    (conj (eq 120 133) (eq 121 134)) :=
  alter 131 121 uniq1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def uniq3 : Rule (compareAt 70 120 121 123 134 132)
    (conj (eq 120 123) (eq 121 134)) :=
  alter 133 123 uniq2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def uniq4 : Rule (compareAt 70 120 121 123 124 132)
    (conj (eq 120 123) (eq 121 124)) :=
  alter 134 124 uniq3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def uniq5 : Rule (compareAt 70 120 121 123 124 128)
    (conj (eq 120 123) (eq 121 124)) :=
  alter 132 128 uniq4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def twoAddresses := conj rowCol (conj address
  (conj (conj (mem 123 70) (mem 124 70)) (addr 123 124 128)))

def injective : Rule addLaw (all 120 (all 121 (all 123 (all 124 (all 128
    (imp twoAddresses (conj (eq 120 123) (eq 121 124)))))))) := by
  have h : Seq [twoAddresses,addLaw] twoAddresses := Seq.top
  have x := Seq.pair h.first.second h.second.first
  have y := Seq.pair h.second.second.first.second h.second.second.second
  have z := (Seq.mp.liftTree uniq5).mp (Seq.pair Seq.top.weak (Seq.pair x y))
  have v := Seq.gen 128 z.intro (fresh (by decide +kernel))
  have u := Seq.gen 123 (Seq.gen 124 v (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact (Seq.gen 120 (Seq.gen 121 u (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

#print axioms belowArea
#print axioms supplyFrame
#print axioms injective
end LTF.UD1.Address
