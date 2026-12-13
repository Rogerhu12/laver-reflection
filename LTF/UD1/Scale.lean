import LTF.U1.Readout

/-! Change the local graph names in the actual recursion. Keep the
free operands and the result untouched. Each recursive transition is
itself transported on the same two entries, under its four binders. -/
namespace LTF.UD1.Scale
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic


private def same {p : Formula} : Rule p p := (Seq.self (Γ:=[]) p).proof

private def paired {a b c d : Formula} (x : Rule a c) (y : Rule b d) :
    Rule (conj a b) (conj c d) := by
  have h : Seq [conj a b] (conj a b) := Seq.top
  exact (Seq.pair ((Seq.mp.liftTree x).mp h.first) ((Seq.mp.liftTree y).mp h.second)).intro.proof

private def history {a b p q : Formula} {i j : Nat}
    (s : q.allowed j i = true) (t : (ex j q).occurs i = false)
    (d : Rule p (q.change j i)) :
    Rule (conj a (conj b (ex i p))) (conj a (conj b (ex j q))) := by
  have h : Seq [p] (q.change j i) := ⟨d⟩
  have k : Seq [p] (ex j q) := by
    have n : Seq [all j (neg q),p] (all j (neg q)) := Seq.top
    exact Seq.deny h.weak (n.inst i s)
  exact paired same (paired same (forgetOne i t k.intro.proof))

private def pieces {a b c d e f g h k l : Formula}
    (pairs : Rule a f) (single : Rule b g) (seed : Rule c h) (step : Rule d k)
    (last : Rule e l) :
    Rule (conj a (conj b (conj c (conj d e)))) (conj f (conj g (conj h (conj k l)))) :=
  paired pairs (paired single (paired seed (paired step last)))

private def under {i j : Nat} {a b p q : Formula}
    (f : (all i (imp a p)).occurs j = false)
    (s : ((imp b q).change j i).allowed i j = true)
    (e : ((imp b q).change j i).change i j = imp b q)
    (u : Rule (b.change j i) a) (v : Rule p (q.change j i)) :
    Rule (all i (imp a p)) (all j (imp b q)) := by
  let r := all i (imp a p)
  have h : Seq [r] r := Seq.top
  have x : Seq [b.change j i,r] a := (Seq.mp.liftTree u).mp Seq.top
  have y := (Seq.mp.liftTree v).mp (h.spec.weak.mp x)
  have d : Seq [r] ((imp b q).change j i) := y.intro
  have w := Seq.gen i d (by simp [Fresh,r,occurs])
  have t : Seq [r] (imp b q) := e ▸ w.inst j s
  exact (Seq.gen j t (by simp [Fresh,r,f])).intro.proof

private def recast {p q v w : Formula} (a : Rule p q) (h : p = v) (t : q = w) : Rule v w := by
  rw [← h, ← t]
  exact a

private def liftAddCore : Rule
    (OpenB.read (B.ArithGraph.addition (140 : Fin 160) 141 142))
    (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142)) := by
  apply history
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

private def liftMulCoreInner : Rule
    (OpenB.read (B.ArithGraph.addition (163 : Fin 165) 140 164))
    (OpenB.read (B.ArithGraph.addition (163 : Fin 173) 140 164)) := by
  apply history
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

private def liftMulCore : Rule
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) 141 142))
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 168) 141 142)) := by
  apply history
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact same
    apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact same
    apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    exact recast liftMulCoreInner (by decide +kernel) (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

private def liftPowCoreInnerInner : Rule
    (OpenB.read (B.ArithGraph.addition (168 : Fin 170) 163 169))
    (OpenB.read (B.ArithGraph.addition (168 : Fin 178) 163 169)) := by
  apply history
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

private def liftPowCoreInner : Rule
    (OpenB.read (B.ArithGraph.multiplication (163 : Fin 165) 140 164))
    (OpenB.read (B.ArithGraph.multiplication (163 : Fin 173) 140 164)) := by
  apply history
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact same
    apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact same
    apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    exact recast liftPowCoreInnerInner (by decide +kernel) (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

private def liftPowCore : Rule
    (OpenB.read (B.ArithGraph.exponentiation (140 : Fin 160) 141 142))
    (OpenB.read (B.ArithGraph.exponentiation (140 : Fin 168) 141 142)) := by
  apply history
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact same
    apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact same
    apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    exact recast liftPowCoreInner (by decide +kernel) (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

def liftAdd : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.addition (140 : Fin 160) 141 142))
    (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142)))))) :=
  Tree.generalize 140 (Tree.generalize 141 (Tree.generalize 142 liftAddCore))

#print axioms liftAdd
def liftMul : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) 141 142))
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 168) 141 142)))))) :=
  Tree.generalize 140 (Tree.generalize 141 (Tree.generalize 142 liftMulCore))

#print axioms liftMul
def liftPow : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.exponentiation (140 : Fin 160) 141 142))
    (OpenB.read (B.ArithGraph.exponentiation (140 : Fin 168) 141 142)))))) :=
  Tree.generalize 140 (Tree.generalize 141 (Tree.generalize 142 liftPowCore))

#print axioms liftPow

private def rewind {a b p q : Formula} {i j : Nat}
    (s : (p.change i j).allowed j i = true) (e : (p.change i j).change j i = p)
    (f : (all j (neg (p.change i j))).occurs i = false)
    (d : Rule (p.change i j) q) :
    Rule (conj a (conj b (ex i p))) (conj a (conj b (ex j q))) := by
  let t := all j (neg (p.change i j))
  have n : Seq [t,ex i p] t := Seq.top
  have u : Seq [t,ex i p] (neg p) := by
    have a : Seq [t,ex i p] (neg ((p.change i j).change j i)) := n.inst i s
    rw [e] at a
    exact a
  have z : Fresh i [ex i p] := by simp [Fresh,ex,occurs]
  have v := Seq.gen i u (z.cons f)
  have r : Seq [ex i p] (ex j (p.change i j)) := Seq.deny v Seq.top.weak
  exact paired same (paired same (cut r.intro.proof (Stage.liftEx j d)))

private def backward {i j : Nat} {a b p q : Formula}
    (f : (all i (imp a p)).occurs j = false)
    (s : (imp a p).allowed i j = true)
    (u : Rule b (a.change i j)) (v : Rule (p.change i j) q) :
    Rule (all i (imp a p)) (all j (imp b q)) := by
  let r := all i (imp a p)
  have h : Seq [r] r := Seq.top
  have x : Seq [b,r] (a.change i j) := (Seq.mp.liftTree u).mp Seq.top
  have y := (Seq.mp.liftTree v).mp ((h.inst j s).weak.mp x)
  exact (Seq.gen j y.intro (by simp [Fresh,r,f])).intro.proof

private def lowerMulCoreInner : Rule
    (OpenB.read (B.ArithGraph.addition (163 : Fin 170) 140 164))
    (OpenB.read (B.ArithGraph.addition (163 : Fin 165) 140 164)) := by
  apply rewind
  · decide +kernel
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

private def lowerMulCore : Rule
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 165) 141 142))
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) 141 142)) := by
  apply rewind
  · decide +kernel
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    exact recast lowerMulCoreInner (by decide +kernel) (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

def lowerMul : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 165) 141 142))
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) 141 142)))))) :=
  Tree.generalize 140 (Tree.generalize 141 (Tree.generalize 142 lowerMulCore))

#print axioms lowerMul
end LTF.UD1.Scale
